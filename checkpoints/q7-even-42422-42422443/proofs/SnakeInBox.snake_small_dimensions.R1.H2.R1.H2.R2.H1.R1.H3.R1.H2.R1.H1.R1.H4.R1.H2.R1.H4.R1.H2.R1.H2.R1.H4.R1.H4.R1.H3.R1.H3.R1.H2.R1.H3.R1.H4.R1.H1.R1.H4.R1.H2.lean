import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s33140 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3187075) (lf 999917874464882708) (lf 155653)) (node (lf 1384489) (lf 981884780365135916) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 8855446073854818779212) (lf 1712209) (lf 1712209)) (node (lf 1657386792662171728) (lf 1022431475628900388) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1646745) (lf 1035923580867362862) (lf 87971265249306) (lf 1646745)) (node (lf 11216124826914660876304) (lf 1026916379263402030) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 47834326425623) (lf 9150593986731289870426) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783927) (lf 1022431477910601798) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161240211) (lf 981896877879017548) (lf 91270471270436) (lf 14161240211)) (node (lf 136901614297257) (lf 918834384642424884) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555800609) (lf 738667311346778124) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293461) (lf 8117396131735627300876) (lf 3293461) (lf 3293461))) (node (node (lf 990879889287708812) (lf 1035951068658057312) (lf 14899675192) (lf 990879889287708812)) (node (lf 126457193447558) (lf 1026920777310126134) (lf 126457193447558) (lf 126457193447558)) (node (lf 1080990369708572840) (lf 747680008159674390) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3408207) (lf 96766553096206) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1335431) (lf 9060122629) (lf 7010483406417541988374) (lf 1335431)) (node (lf 1515689) (lf 112158508154924) (lf 1515689) (lf 1515689)) (node (lf 101553901350691461164236816) (lf 123151745466446) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974947) (lf 1022435873809694758) (lf 974947) (lf 974947))) (node (node (lf 13624270987) (lf 9060335668) (lf 999920073890824218) (lf 13624270987)) (node (lf 100067571941522) (lf 9371765740242601426990) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101272217) (lf 9372063002007264231514) (lf 15101272217) (lf 15101272217)) (node (lf 2089211) (lf 16846127196) (lf 2089211) (lf 2089211))) (node (node (lf 100065692762246) (lf 8926183502) (lf 107763145932836) (lf 100065692762246)) (node (lf 1040447) (lf 1144026463994478644) (lf 1040447) (lf 1040447)) (node (lf 1013431976714764448) (lf 124809469067276) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227943) (lf 5903624714399380570126) (lf 3227943) (lf 3227943))) (node (node (lf 6509830169) (lf 1080990363466727526) (lf 120959433146436) (lf 6509830169)) (node (lf 1712329) (lf 8855419040162426601526) (lf 1712329) (lf 1712329)) (node (lf 2056429) (lf 16845553686) (lf 2056429) (lf 2056429)) (node (lf 3359067) (lf 999907978457432078) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1613957) (lf 119855693643820) (lf 7674674279463350894614) (lf 1613957)) (node (lf 34637904994343) (lf 139646433148972) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839151171) (lf 125352647884878) (lf 5839151171) (lf 5839151171)) (node (lf 2056419) (lf 1022438073504071728) (lf 2056419) (lf 2056419))) (node (node (lf 79174434898054) (lf 139646903238708) (lf 7674638256163890004000) (lf 79174434898054)) (node (lf 93696104730988573316399126) (lf 95665833754670) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610245001371) (lf 1035953266943115364) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148555360443678942) (lf 5903633720499123699724) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10805780629) (lf 139646903238734) (lf 118758396592166) (lf 10805780629)) (node (lf 1515681) (lf 1144034160575987764) (lf 1515681) (lf 1515681)) (node (lf 15906676933) (lf 828740403405979662) (lf 15906676933) (lf 15906676933)) (node (lf 3391797) (lf 999881590177972238) (lf 3391797) (lf 3391797))) (node (node (lf 12013887651) (lf 136348502556792) (lf 12013887651) (lf 12013887651)) (node (lf 51132727140427) (lf 1035927978175676470) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584194637) (lf 990876587061379098) (lf 7584194637) (lf 7584194637)) (node (lf 3457381) (lf 999881590580625428) (lf 3457381) (lf 3457381)))) (node (node (node (lf 598041) (lf 95666437521454) (lf 7969930271034297679894) (lf 598041)) (node (lf 105015105872015) (lf 125352647884844) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443449541) (lf 1144034160575987798) (lf 16443449541) (lf 16443449541)) (node (lf 2007269) (lf 882809987213590590) (lf 2007269) (lf 2007269))) (node (node (lf 11879456911) (lf 1080963975053443126) (lf 7674728328156437577760) (lf 11879456911)) (node (lf 9076653869361651826838) (lf 9150593962542034059310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853197) (lf 137998105337868) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 999887087601975308) (lf 3260681) (lf 3260681))) (node (node (lf 14832378011) (lf 139646903238742) (lf 114361021104176) (lf 14832378011)) (node (lf 13758963909) (lf 1117024657037197364) (lf 13758963909) (lf 13758963909)) (node (lf 15504023753) (lf 693635713119502356) (lf 15504023753) (lf 15504023753)) (node (lf 3440955) (lf 7231844330904412749838) (lf 3440955) (lf 3440955))) (node (node (lf 56628540203047) (lf 95665833492524) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960662733) (lf 981896874993303628) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584210991) (lf 138003608764448) (lf 7584210991) (lf 7584210991)) (node (lf 3408241) (lf 8117306064141126238228) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548871) (lf 3416479) (lf 6493947550754970746902) (lf 548871)) (node (lf 3288670245) (lf 1080963973643681836) (lf 3288670245) (lf 3288670245)) (node (lf 53331750412361) (lf 8486529206778466173004) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194321) (lf 124809469263908) (lf 16175194321) (lf 16175194321))) (node (node (lf 1006739467) (lf 1080959577141149742) (lf 96767358402586) (lf 1006739467)) (node (lf 16174686383) (lf 95665833541678) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419557713690646) (lf 8855464095949909688410) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1693419988264583256) (lf 13288366150) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182836929063844724740) (lf 1008918475777507404) (lf 8117360116132747804708) (lf 10182836929063844724740)) (node (lf 1116994424628641944) (lf 1026920777309929524) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1585320401323098144) (lf 792710506875322380) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3490079) (lf 104463000387596) (lf 3490079) (lf 3490079))) (node (node (lf 2214780943) (lf 1144037459580928096) (lf 7969930293024530235454) (lf 2214780943)) (node (lf 5973286983) (lf 100063880265782) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 828744801452490774) (lf 909421) (lf 909421)) (node (lf 3539279) (lf 7231979438893234110478) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1597579) (lf 95666571690028) (lf 7969714098252183502870) (lf 1597579)) (node (lf 385067) (lf 123151745400876) (lf 385067) (lf 385067)) (node (lf 123709085556881) (lf 8322203726) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 15235072038) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 119855827861556) (lf 6789140497428692369440) (lf 1155085)) (node (lf 64324987297813) (lf 8265060175009817395246) (lf 64324987297813) (lf 64324987297813)) (node (lf 136904298930329) (lf 1026943868665102432) (lf 136904298930329) (lf 136904298930329)) (node (lf 208915598835820) (lf 5682236762817187397644) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 3825410071) (lf 123154228576334) (lf 8117504231320823922724) (lf 3825410071)) (node (lf 12819292335) (lf 8322138164) (lf 12819292335) (lf 12819292335)) (node (lf 827491) (lf 666610816820346894) (lf 827491) (lf 827491)) (node (lf 3457325) (lf 7674512145478718750734) (lf 3457325) (lf 3457325))) (node (node (lf 15100813465) (lf 126452897906790) (lf 118760544075846) (lf 15100813465)) (node (lf 6107537483) (lf 8412724203990356328502) (lf 6107537483) (lf 6107537483)) (node (lf 2056431) (lf 1022407285701640218) (lf 2056431) (lf 2056431)) (node (lf 3490139) (lf 999913476015652878) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 125351036813317) (lf 7969849206241004863510) (lf 319495)) (node (lf 34637770711055) (lf 1117012562409111596) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728707) (lf 126452159529038) (lf 1728707) (lf 1728707)) (node (lf 1859763) (lf 15235153968) (lf 1859763) (lf 1859763))) (node (node (lf 1140973581) (lf 918834388602028086) (lf 7231952427191074488352) (lf 1140973581)) (node (lf 101717107859607) (lf 1116988373153267758) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224362949183415074970) (lf 9372026978707803340900) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9408965512754617893054) (lf 7305586270103599759372) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14563942553) (lf 123154228576342) (lf 7305739412282139934768) (lf 14563942553)) (node (lf 5033746499) (lf 1117015860944044084) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 1022424877082640398) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359031) (lf 6789095451536813932558) (lf 3359031) (lf 3359031))) (node (node (lf 88253503491431971867082756) (lf 139646903238780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132458688525) (lf 9372026953419035902006) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693613) (lf 738678306463055904) (lf 7315693613) (lf 7315693613)) (node (lf 3424615) (lf 84672327663636) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1187975) (lf 918829990555516974) (lf 118757322850326) (lf 1187975)) (node (lf 8781505959783715651750) (lf 126452159529004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443285653) (lf 125352647884886) (lf 16443285653) (lf 16443285653)) (node (lf 8121147479) (lf 1022431477373730878) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027071633) (lf 100064618840118) (lf 108862389141536) (lf 14027071633)) (node (lf 31339772813337) (lf 1026916380874407982) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843421) (lf 137999715950628) (lf 1843421) (lf 1843421)) (node (lf 3195149) (lf 8117306059743079727116) (lf 3195149) (lf 3195149))) (node (node (lf 14832328845) (lf 1026940570734198874) (lf 14899609648) (lf 14832328845)) (node (lf 8412634141899923931268) (lf 1144050653250650164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175128745) (lf 1022408384810631188) (lf 16175128745) (lf 16175128745)) (node (lf 3350935) (lf 87970459942926) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120685952352403462) (lf 5234917420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8117504253868195217548) (lf 1117004865827684428) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735119) (lf 747687704741068836) (lf 8523735119) (lf 8523735119)) (node (lf 3359091) (lf 6789194534027151147028) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286739) (lf 3539325) (lf 7674539171474529533974) (lf 286739)) (node (lf 11879653543) (lf 112155421147180) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192781) (lf 1035940072803582028) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177905) (lf 1022413883576811558) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812062219) (lf 95666572329006) (lf 999903581216161818) (lf 1812062219)) (node (lf 1080961229026295952) (lf 819750795464851502) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526963769431) (lf 8855473103149164445786) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264353848) (lf 122059750137936) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1237015) (lf 1080976069681348684) (lf 7674674287159932289060) (lf 1237015)) (node (lf 172626681348122) (lf 1144014369366392884) (lf 172626681348122) (lf 172626681348122)) (node (lf 123710025212113) (lf 855760901658624012) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244321) (lf 999907978323214348) (lf 3244321) (lf 3244321))) (node (node (lf 4228079639) (lf 1080989263820882020) (lf 118760007204926) (lf 4228079639)) (node (lf 13490512069) (lf 1026920777310191670) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 1022431474689376278) (lf 909387) (lf 909387)) (node (lf 3260753) (lf 8117423154432903200782) (lf 3260753) (lf 3260753)))) (node (node (node (lf 7158066364012550996100) (lf 100059182366727) (lf 7010501420816051503126) (lf 7158066364012550996100)) (node (lf 95668988559498) (lf 136347495546924) (lf 95668988559498) (lf 95668988559498)) (node (lf 1080987069898653896) (lf 1144034160575987790) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2056437) (lf 1022421580829409328) (lf 2056437) (lf 2056437))) (node (node (lf 9887797121270329483268) (lf 126452763508788) (lf 7674584212968361459744) (lf 9887797121270329483268)) (node (lf 1499191) (lf 9150503890549486485550) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 1035951067919859808) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 7231763265011608305676) (lf 2089087) (lf 2089087))) (node (node (lf 5972893717) (lf 126452763508814) (lf 120957285662756) (lf 5972893717)) (node (lf 139650796011694) (lf 136347495612468) (lf 139650796011694) (lf 139650796011694)) (node (lf 1876195) (lf 693632414584619022) (lf 1876195) (lf 1876195)) (node (lf 3457327) (lf 5903633721598635327502) (lf 3457327) (lf 3457327))) (node (node (lf 15100813465) (lf 1117024657037197319) (lf 118761215164496) (lf 15100813465)) (node (lf 99739700883462732043010058) (lf 1008906380411404342) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859755) (lf 828747000475746330) (lf 1859755) (lf 1859755)) (node (lf 3375457) (lf 999920073085517838) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1368199) (lf 126452897726508) (lf 7305793441184017317910) (lf 1368199)) (node (lf 91277957943850287122137102) (lf 1035951066443415596) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832836819) (lf 1144046255204073550) (lf 14832836819) (lf 14832836819)) (node (lf 8389599349) (lf 1022425979412856888) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214731789) (lf 100064618528822) (lf 999900283083882528) (lf 2214731789)) (node (lf 100617327796375) (lf 8412697177994545545262) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 1080990362728530022) (lf 68725987057755) (lf 68725987057755)) (node (lf 3416479) (lf 7674539165976971395084) (lf 3416479) (lf 3416479))) (node (node (lf 221203) (lf 126452763508822) (lf 999903582692556848) (lf 221203)) (node (lf 14161600707) (lf 1080989262411497524) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 1022431474152505358) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522871) (lf 7674539167076483022862) (lf 3522871) (lf 3522871))) (node (node (lf 1026913085091496068) (lf 819750793317302316) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132458639373) (lf 112155958034508) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177957) (lf 1022413883174158368) (lf 16175177957) (lf 16175177957)) (node (lf 3359083) (lf 7231844334202947633172) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1187973) (lf 95666572017710) (lf 6493974574551758274586) (lf 1187973)) (node (lf 8781505959233624260750) (lf 1144046255204073516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098997070428668052) (lf 131949717749846) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8523800631) (lf 15235268670) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 1144014369970962486) (lf 114359947362336) (lf 1812111379)) (node (lf 11511025036863824265240) (lf 1035923580129165358) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139653010940122) (lf 138003205611608) (lf 139653010940122) (lf 139653010940122)) (node (lf 3162383) (lf 91268860657676) (lf 3162383) (lf 3162383))) (node (node (lf 14832378005) (lf 1080983766262743130) (lf 8117450199120411656248) (lf 14832378005)) (node (lf 56630687899719) (lf 8043699250522946633782) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175112393) (lf 15234924564) (lf 16175112393) (lf 16175112393)) (node (lf 3293509) (lf 7305649321597894688782) (lf 3293509) (lf 3293509))) (node (node (lf 127005338427555) (lf 126450682724396) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898083468) (lf 8412697194487219961932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114734831) (lf 828752498033885220) (lf 17114734831) (lf 17114734831)) (node (lf 3506547) (lf 8117396136133673811988) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 84672461881366) (lf 1335429)) (node (lf 12416524453) (lf 1026932871938015276) (lf 12416524453) (lf 12416524453)) (node (lf 101553310987325458780586000) (lf 9372026965513663807564) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974965) (lf 1130507971215212582) (lf 974965) (lf 974965))) (node (node (lf 11476770955) (lf 100064484048948) (lf 7969930273233320935450) (lf 11476770955)) (node (lf 450611) (lf 8486322024702932336686) (lf 450611) (lf 450611)) (node (lf 12691900403601495359512) (lf 9150666044325327929434) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712114393) (lf 14496325720) (lf 16712114393) (lf 16712114393))) (node (node (lf 84023517546404981246148614) (lf 112159112527948) (lf 104464611000356) (lf 84023517546404981246148614)) (node (lf 516151) (lf 1008918473160097844) (lf 516151) (lf 516151)) (node (lf 123709890961617) (lf 972854491970469900) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195173) (lf 118756651761676) (lf 3195173) (lf 3195173))) (node (node (lf 1288063580436119566) (lf 125353386279012) (lf 8117459212916736180292) (lf 1288063580436119566)) (node (lf 14027399365) (lf 100063880331318) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 124809469149206) (lf 614443) (lf 614443)) (node (lf 3473751) (lf 7674728318260832927758) (lf 3473751) (lf 3473751)))) (node (node (node (lf 565253) (lf 112159246352428) (lf 91269531746326) (lf 565253)) (node (lf 11068532859376786292748) (lf 125351037157420) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1080987069898621072) (lf 1117015860944044110) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056439) (lf 936845486160740400) (lf 2056439) (lf 2056439))) (node (node (lf 1171471) (lf 136348502523956) (lf 6789149504627947126816) (lf 1171471)) (node (lf 34638307581975) (lf 1026916379263615022) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765561280206010400794) (lf 1117015861212676192) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 210015244632126) (lf 5903624713299868942348) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 10268893333) (lf 136348368306254) (lf 101166210285606) (lf 10268893333)) (node (lf 12819308721) (lf 1026940568519524404) (lf 12819308721) (lf 12819308721)) (node (lf 1876069) (lf 738668410858405902) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 7010438366023221690382) (lf 3244337) (lf 3244337))) (node (node (lf 11476967587) (lf 131950456045680) (lf 999920078051573848) (lf 11476967587)) (node (lf 14698504387) (lf 9150611981338590085174) (lf 14698504387) (lf 14698504387)) (node (lf 9224444023323630321834) (lf 882790196004290586) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3514795) (lf 6493929535256949604372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335879) (lf 136348502523948) (lf 7969885235038023893014) (lf 335879)) (node (lf 131403519221903) (lf 1144037459110920236) (lf 131403519221903) (lf 131403519221903)) (node (lf 14161584277) (lf 1008926169741606998) (lf 14161584277) (lf 14161584277)) (node (lf 8389566517) (lf 1022438074040942648) (lf 8389566517) (lf 8389566517))) (node (node (lf 5436088337) (lf 1008906381149601846) (lf 8117423164328507850784) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 9371927869829187059758) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567320846489067596) (lf 1117024657305698416) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 3383707) (lf 7010483400919983849484) (lf 3383707) (lf 3383707))) (node (node (lf 14698111115) (lf 136348368306262) (lf 107763951239216) (lf 14698111115)) (node (lf 11953832472922519257092) (lf 1080990361923141684) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143297191) (lf 138003608616974) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277113) (lf 6051252710184853962766) (lf 3277113) (lf 3277113))) (node (node (lf 1368103) (lf 1026916379263352876) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1035940071326990412) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 1022425977802244128) (lf 1957999) (lf 1957999)) (node (lf 3506539) (lf 999887088138846228) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1253521) (lf 1008901983103090734) (lf 7674566195271317061658) (lf 1253521)) (node (lf 62125695672361) (lf 819750793317351470) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106587159) (lf 139646433460310) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114800375) (lf 122058944831556) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403111059) (lf 112159246368844) (lf 120957017227296) (lf 10403111059)) (node (lf 11511308765289616048152) (lf 9372026949020989390894) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17047486687) (lf 693631315072991244) (lf 17047486687) (lf 17047486687)) (node (lf 3178773) (lf 999895883695128588) (lf 3178773) (lf 3178773))) (node (node (lf 1220749) (lf 1144034161046044762) (lf 8117504242315940200504) (lf 1220749)) (node (lf 109964519030918) (lf 9150503894947532996662) (lf 109964519030918) (lf 109964519030918)) (node (lf 16712081609) (lf 720658410395402262) (lf 16712081609) (lf 16712081609)) (node (lf 3342663) (lf 91268994875406) (lf 3342663) (lf 3342663))) (node (node (lf 8486285992611741450374) (lf 139646432870444) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920481182758551622) (lf 981896877275037772) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718383) (lf 882795693562429476) (lf 17114718383) (lf 17114718383)) (node (lf 3424633) (lf 999907978860085268) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 120956211920916) (lf 90119)) (node (lf 2751782949) (lf 1008906378532012076) (lf 2751782949) (lf 2751782949)) (node (lf 44535523156041) (lf 9150593979034708475980) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657386792662171696) (lf 972867686110003236) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1646761) (lf 1080959575597105157) (lf 7305649328194964455450) (lf 1646761)) (node (lf 11879702697) (lf 1035923578652360750) (lf 11879702697) (lf 11879702697)) (node (lf 65426780905495) (lf 1008926171620704346) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 1022435875957178438) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 981896878013235276) (lf 7231916400593078714404) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 100060793061428) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555735073) (lf 1022407284762116108) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162391) (lf 101164465455116) (lf 3162391) (lf 3162391))) (node (node (lf 2214813719) (lf 1080987064797626464) (lf 107764890763326) (lf 2214813719)) (node (lf 1646665) (lf 1035927976699084854) (lf 1646665) (lf 1646665)) (node (lf 1117019166727536808) (lf 1022408384944848918) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3440975) (lf 7674674275065304383502) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1597575) (lf 100064618266629) (lf 7231844335302459260950) (lf 1597575)) (node (lf 1400875) (lf 1144026463994478636) (lf 1400875) (lf 1400875)) (node (lf 123709085556937) (lf 125351037157454) (lf 123709085556937) (lf 123709085556937)) (node (lf 974931) (lf 990883184131145766) (lf 974931) (lf 974931))) (node (node (lf 11476885643) (lf 8926183476) (lf 120956614574106) (lf 11476885643)) (node (lf 31339638579237) (lf 918829986730311726) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711885001) (lf 1144034160576266330) (lf 16711885001) (lf 16711885001)) (node (lf 2056411) (lf 1859806) (lf 2056411) (lf 2056411))) (node (node (lf 1253401) (lf 9060401230) (lf 8117459195324550135844) (lf 1253401)) (node (lf 4228309039) (lf 123151745400884) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976714698912) (lf 9396051980) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260711) (lf 6051198666989325418510) (lf 3260711) (lf 3260711))) (node (node (lf 6509830161) (lf 1117019160351539302) (lf 14899773508) (lf 6509830161)) (node (lf 1777865) (lf 9150566945342316298294) (lf 1777865) (lf 1777865)) (node (lf 1941707) (lf 720660609418657818) (lf 1941707) (lf 1941707)) (node (lf 3391835) (lf 108861181181966) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 119855827861548) (lf 101165136543766) (lf 1105927)) (node (lf 26941189316623) (lf 1008926169741606956) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839151123) (lf 1144039658134208590) (lf 5839151123) (lf 5839151123)) (node (lf 2056403) (lf 124809469362224) (lf 2056403) (lf 2056403))) (node (node (lf 95667176464518) (lf 139646432870407) (lf 8117360113933724549152) (lf 95667176464518)) (node (lf 101717107957911) (lf 1144009971320078382) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 9371981942711529554020) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1148555360443678910) (lf 6493929530858903093260) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12416393365) (lf 139647037456462) (lf 120957419880486) (lf 12416393365)) (node (lf 1450145) (lf 1026943867054456884) (lf 1450145) (lf 1450145)) (node (lf 15906676901) (lf 1022418280012775438) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 82472901722126) (lf 3424565) (lf 3424565))) (node (node (lf 8338730055520019054755) (lf 1144050653720461432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 9371981917422762115126) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194605) (lf 138003608715290) (lf 7584194605) (lf 7584194605)) (node (lf 3539301) (lf 82473304375316) (lf 3539301) (lf 3539301)))) (node (node (node (lf 598057) (lf 819750798618968110) (lf 8117504223624242528278) (lf 598057)) (node (lf 131403384938639) (lf 1144039658134208556) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564237461) (lf 1026943867054456918) (lf 14564237461) (lf 14564237461)) (node (lf 2023543) (lf 891817186468347966) (lf 2023543) (lf 2023543))) (node (node (lf 14026940559) (lf 1080963975187660854) (lf 8117450185926272122912) (lf 14026940559)) (node (lf 9076653868811560468630) (lf 1008901982364893230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810651) (lf 137998239555598) (lf 1810651) (lf 1810651)) (node (lf 3293449) (lf 87970325725196) (lf 3293449) (lf 3293449))) (node (node (lf 10403094669) (lf 139647037456470) (lf 999917876343930928) (lf 10403094669)) (node (lf 125907840344261) (lf 131949717749812) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023721) (lf 1022401787740766228) (lf 15504023721) (lf 15504023721)) (node (lf 3473723) (lf 7674566188674247294990) (lf 3473723) (lf 3473723))) (node (node (lf 88858040197222780681601030) (lf 1144009971319816236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323533) (lf 1008918473160179788) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 10738229280) (lf 8523735143) (lf 8523735143)) (node (lf 3441009) (lf 6494001592850987663380) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 155659) (lf 3441021) (lf 6789095455934860443670) (lf 155659)) (node (lf 3825541157) (lf 1116992771199516716) (lf 3825541157) (lf 3825541157)) (node (lf 62128917192783) (lf 1026932873548824652) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194289) (lf 15235055652) (lf 16175194289) (lf 16175194289))) (node (node (lf 1812045835) (lf 1116988374025961518) (lf 7674674281662374150170) (lf 1812045835)) (node (lf 132503030849681) (lf 1144009971319865390) (lf 132503030849681) (lf 132503030849681)) (node (lf 12618104419007622332438) (lf 9150612001129799385178) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1693419988264583224) (lf 15235334214) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1243022086067363844) (lf 1026932874152804428) (lf 96768029491236) (lf 1243022086067363844)) (node (lf 172627486720042) (lf 1080963973643681844) (lf 172627486720042) (lf 172627486720042)) (node (lf 1585320401323032608) (lf 1022413881831981068) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522847) (lf 7305793435686459179020) (lf 3522847) (lf 3522847))) (node (node (lf 4228128791) (lf 1144037459715145824) (lf 8117504245614475083838) (lf 4228128791)) (node (lf 5436416069) (lf 1144014369366589494) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 882787996981035030) (lf 893027) (lf 893027)) (node (lf 3178833) (lf 7305766415188206534670) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 8925904940) (lf 8117288050842128351254) (lf 1335443)) (node (lf 352267) (lf 125351037091884) (lf 352267) (lf 352267)) (node (lf 132505178579089) (lf 1035947767908483150) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 16845684774) (lf 679987) (lf 679987))) (node (node (lf 9887652990688889487364) (lf 123154228576308) (lf 7010501426313609642016) (lf 9887652990688889487364)) (node (lf 11363716797751741530148) (lf 8412634127599762243630) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1117015867454455960) (lf 9371972933313251541088) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 208915598835804) (lf 5903597691702104670220) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 5972893719) (lf 123154362794062) (lf 114360215797796) (lf 5972893719)) (node (lf 17114325175) (lf 139646433083444) (lf 17114325175) (lf 17114325175)) (node (lf 843875) (lf 1022398488803180558) (lf 843875) (lf 843875)) (node (lf 3522861) (lf 8117234003248553295886) (lf 3522861) (lf 3522861))) (node (node (lf 1319057) (lf 1144040758115811430) (lf 120959567364166) (lf 1319057)) (node (lf 5302214723) (lf 8486511180285328752694) (lf 5302214723) (lf 5302214723)) (node (lf 1958091) (lf 747682207182929946) (lf 1958091) (lf 1958091)) (node (lf 3539291) (lf 114358739402766) (lf 3539291) (lf 3539291)))) (node (node (node (lf 581639) (lf 125353251864620) (lf 8117423158830949711894) (lf 581639)) (node (lf 91276186993368266130636814) (lf 119855089664044) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1728659) (lf 1144040757645852750) (lf 1728659) (lf 1728659)) (node (lf 1728691) (lf 16845766704) (lf 1728691) (lf 1728691))) (node (node (lf 2214731791) (lf 100064484245558) (lf 7305739403486046912544) (lf 2214731791)) (node (lf 135802102669463) (lf 95665833820206) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956382669815962) (lf 1117018060235931748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 7674521151578461880332) (lf 3162371) (lf 3162371))) (node (node (lf 14564139161) (lf 123154362794070) (lf 7674674293757002055728) (lf 14564139161)) (node (lf 13356277955) (lf 123153624596532) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 891790798189281294) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 7010456380421731205134) (lf 3408183) (lf 3408183))) (node (node (lf 88255274378863047984037892) (lf 139646433460231) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132727140421) (lf 1116992771468492854) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501005) (lf 1022407286104293408) (lf 8389501005) (lf 8389501005)) (node (lf 3457383) (lf 6051252713483388846100) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1253511) (lf 95666437734446) (lf 999920073622388758) (lf 1253511)) (node (lf 8781442908838841073806) (lf 1144040757645852716) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269854691524) (lf 1080990361923141718) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8121147447) (lf 972881979761164350) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 1144014369366392837) (lf 7969930276531855818784) (lf 14027202705)) (node (lf 66524279136309) (lf 9371972905825460846638) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305037) (lf 138001058127928) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 999889286625263628) (lf 3244301) (lf 3244301))) (node (node (lf 1810587) (lf 1026940570868416602) (lf 999903583229427768) (lf 1810587)) (node (lf 1630279) (lf 139646433460276) (lf 1630279) (lf 1630279)) (node (lf 16711999689) (lf 1022413882368851988) (lf 16711999689) (lf 16711999689)) (node (lf 3547567) (lf 6493992582353198022670) (lf 3547567) (lf 3547567))) (node (node (lf 96218610196643) (lf 119852807651372) (lf 96218610196643) (lf 96218610196643)) (node (lf 8707800064226900869260) (lf 112158508236876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 1022408385884373028) (lf 8523735087) (lf 8523735087)) (node (lf 3391859) (lf 7674638249566820237332) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 7969687076654419230742) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 112155958018092) (lf 12416524455) (lf 12416524455)) (node (lf 62127843418129) (lf 9371981929517390020684) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057660081) (lf 828753597545512998) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5033385995) (lf 1144009971790233646) (lf 104463939911706) (lf 5033385995)) (node (lf 1466419) (lf 8043600166933097791534) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 9150621008329054142554) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693419988130136120) (lf 13959454800) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 5838675991) (lf 1117004865827602437) (lf 8117396144929766834212) (lf 5838675991)) (node (lf 1414164371210584090) (lf 112155421147188) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 123710025179345) (lf 891789698677653516) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277089) (lf 108861046964236) (lf 3277089) (lf 3277089))) (node (node (lf 4228079631) (lf 1117018060839911524) (lf 999920076306743358) (lf 4228079631)) (node (lf 14027399367) (lf 1035927976699150390) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 972859989528608790) (lf 909355) (lf 909355)) (node (lf 3342673) (lf 999903580410855438) (lf 3342673) (lf 3342673)))) (node (node (node (lf 106501) (lf 100064618266668) (lf 7674584207470803320854) (lf 106501)) (node (lf 24741897609229) (lf 8322138156) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229187940496) (lf 1026943867054456910) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007267) (lf 882802290632196144) (lf 2007267) (lf 2007267))) (node (node (lf 13758472331) (lf 131950321729588) (lf 8117306070738196004896) (lf 13758472331)) (node (lf 34638441930791) (lf 918829989817319470) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558296054712647754) (lf 9371981940512506298464) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 210015244697710) (lf 7305550241306580729868) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 3825475609) (lf 126452897726542) (lf 14899511332) (lf 3825475609)) (node (lf 1564857) (lf 8322203700) (lf 1564857) (lf 1564857)) (node (lf 1892579) (lf 1022401787338113038) (lf 1892579) (lf 1892579)) (node (lf 3506479) (lf 6051207674188580175886) (lf 3506479) (lf 3506479))) (node (node (lf 15100813457) (lf 131949717749765) (lf 999920077514702928) (lf 15100813457)) (node (lf 13758980291) (lf 9371954895824997842998) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 1022418280818081818) (lf 2056395) (lf 2056395)) (node (lf 3408225) (lf 120955809267726) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1630343) (lf 131950321729580) (lf 7674728322658879438870) (lf 1630343)) (node (lf 91277957943849737030778894) (lf 1080987063388209196) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564352197) (lf 136347764326478) (lf 14564352197) (lf 14564352197)) (node (lf 8121131109) (lf 1022431476971077688) (lf 8121131109) (lf 8121131109))) (node (node (lf 3288473613) (lf 981884783251111990) (lf 101165807632416) (lf 3288473613)) (node (lf 105015642742935) (lf 8855419035764380090414) (lf 105015642742935) (lf 105015642742935)) (node (lf 68725718605901) (lf 9372026979807314968678) (lf 68725718605901) (lf 68725718605901)) (node (lf 3482023) (lf 6051252709085342334988) (lf 3482023) (lf 3482023))) (node (node (lf 221195) (lf 126452897726550) (lf 104465416306736) (lf 221195)) (node (lf 8338874188302428700867) (lf 1117018059967332404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911047) (lf 972855591482097678) (lf 16040911047) (lf 16040911047)) (node (lf 3178809) (lf 8117261024846317568014) (lf 3178809) (lf 3178809))) (node (node (lf 1026913085091496068) (lf 95662746484780) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928551661581) (lf 981896874993238092) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177933) (lf 828750299010629664) (lf 16175177933) (lf 16175177933)) (node (lf 3391851) (lf 7305631310497920057364) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1253509) (lf 981880385204600878) (lf 6789122479731647971354) (lf 1253509)) (node (lf 1450033) (lf 136347764326444) (lf 1450033) (lf 1450033)) (node (lf 1098999269451923604) (lf 1144046255204073558) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986798679) (lf 16845881406) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 112155421147141) (lf 999917875270189088) (lf 1812127763)) (node (lf 11511308765289750364184) (lf 9371981913024715604014) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 15034212570) (lf 639588119544446988) (lf 15034212570) (lf 15034212570)) (node (lf 3211535) (lf 7231916387398939181068) (lf 3211535) (lf 3211535))) (node (node (lf 1319053) (lf 1117012563281772634) (lf 8117459206319666413624) (lf 1319053)) (node (lf 56630151012419) (lf 8265060179407863906358) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175112361) (lf 16845537300) (lf 16175112361) (lf 16175112361)) (node (lf 3342661) (lf 7674584203072756809742) (lf 3342661) (lf 3342661))) (node (node (lf 127005875298467) (lf 131948911951916) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535523106831) (lf 8486484170782192386124) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194287) (lf 1022418281489170468) (lf 16175194287) (lf 16175194287)) (node (lf 3252619) (lf 999903580813508628) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 6051252714582900473878) (lf 1597573)) (node (lf 1384613) (lf 1035940071326973996) (lf 1384613) (lf 1384613)) (node (lf 101553901283135817486237712) (lf 1117004866096398412) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958563) (lf 882796793074057254) (lf 958563) (lf 958563))) (node (node (lf 13624254603) (lf 100064618266676) (lf 999913476820959258) (lf 13624254603)) (node (lf 417827) (lf 8855256906177794457646) (lf 417827) (lf 417827)) (node (lf 12691900407449987383320) (lf 1080983765658763354) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16712114361) (lf 15235481688) (lf 16712114361) (lf 16712114361))) (node (node (lf 819738705199775878) (lf 112159246745676) (lf 7674728330355460833316) (lf 819738705199775878)) (node (lf 8523341879) (lf 1080976068271767604) (lf 8523341879) (lf 8523341879)) (node (lf 123709622460577) (lf 1022435872064864268) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227941) (lf 120955675049996) (lf 3227941) (lf 3227941))) (node (node (lf 1288063580436086798) (lf 1144039658604183652) (lf 108864805060676) (lf 1288063580436086798)) (node (lf 14564270277) (lf 1144014369366655030) (lf 14564270277) (lf 14564270277)) (node (lf 13355938164704931299370) (lf 138003608682518) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3490135) (lf 107761669537806) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1155205) (lf 8926117932) (lf 7010555464011580047382) (lf 1155205)) (node (lf 11068532857727317475340) (lf 131948912230444) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8855446076609772716176) (lf 123153624596558) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023651) (lf 1022431476434206768) (lf 2023651) (lf 2023651))) (node (node (lf 5301985295) (lf 8926494772) (lf 91270202834976) (lf 5301985295)) (node (lf 93696104730989123407855654) (lf 1035923578652573742) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558295504352788506) (lf 9372063005305799114848) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1720444884563640382) (lf 6051198665889813790732) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805780631) (lf 136348502523982) (lf 104464745218086) (lf 10805780631)) (node (lf 12819308705) (lf 1080983764853276724) (lf 12819308705) (lf 12819308705)) (node (lf 13134604257418382426180) (lf 1022407284896333838) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3260721) (lf 7231799294908138962958) (lf 3260721) (lf 3260721))) (node (node (lf 12013838499) (lf 1144046255673950320) (lf 120960775323736) (lf 12013838499)) (node (lf 14698504331) (lf 1026920778920919094) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 1022425977399590938) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 6789077440436839301140) (lf 3375461) (lf 3375461)))) (node (node (node (lf 598023) (lf 8926494764) (lf 8117459187627968741398) (lf 598023)) (node (lf 105015105904807) (lf 1035953265466703916) (lf 105015105904807) (lf 105015105904807)) (node (lf 14832836805) (lf 1026940568519524438) (lf 14832836805) (lf 14832836805)) (node (lf 7852564533) (lf 138003608961080) (lf 7852564533) (lf 7852564533))) (node (node (lf 5436219409) (lf 1026920779524898870) (lf 999903581618815008) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 8412724199592309817390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 9372063014101892137072) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 7231844329804901122060) (lf 3178761) (lf 3178761))) (node (node (lf 119857170497674) (lf 136348502523990) (lf 999907980739133488) (lf 119857170497674)) (node (lf 13758931139) (lf 1117019159478976564) (lf 13758931139) (lf 13758931139)) (node (lf 9076870067985174806694) (lf 9530269710) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309881) (lf 6493974567954688507918) (lf 3309881) (lf 3309881))) (node (node (lf 56628003282983) (lf 1035923578652311596) (lf 56628003282983) (lf 56628003282983)) (node (lf 121510062301381) (lf 1117004865827618892) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211047) (lf 1022431475360464928) (lf 7584211047) (lf 7584211047)) (node (lf 3539307) (lf 6493992585651732906004) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1384593) (lf 1026916381478387758) (lf 7969714100451206758426) (lf 1384593)) (node (lf 62125695672337) (lf 95662746533934) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426915254343) (lf 8412724223781565628506) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130791) (lf 13154148420) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 112155958018053) (lf 14899478560) (lf 12013723795)) (node (lf 12416639145) (lf 1116988373421981742) (lf 12416639145) (lf 12416639145)) (node (lf 17047478490) (lf 1022401787203895308) (lf 17047478490) (lf 17047478490)) (node (lf 3195157) (lf 96766418878476) (lf 3195157) (lf 3195157))) (node (node (lf 14832279693) (lf 1144034161180262490) (lf 114361557975096) (lf 14832279693)) (node (lf 1035937878814244998) (lf 918834387863830582) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712081577) (lf 1022405086409916438) (lf 16712081577) (lf 16712081577)) (node (lf 3342667) (lf 6789194530728616263694) (lf 3342667) (lf 3342667))) (node (node (lf 8486322021408760414342) (lf 918834384642424876) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322920481182758551566) (lf 9371927886321861476428) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1144046262788341934) (lf 1022424878559035428) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3449251) (lf 108861583835156) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155655) (lf 3375485) (lf 14899380244) (lf 155655)) (node (lf 3288670247) (lf 1026920777309929516) (lf 3288670247) (lf 3288670247)) (node (lf 53331750412365) (lf 1008918475039309900) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510795824) (lf 1022435873675477028) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7379454317793767374980) (lf 1080959577006932014) (lf 999890387076431898) (lf 7379454317793767374980)) (node (lf 132503030849705) (lf 1080959575597154350) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104419557713788998) (lf 9371954915616207143002) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2039929) (lf 990900776317190214) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 1008918475643289676) (lf 7305703376888051138596) (lf 1220629)) (node (lf 16711622825) (lf 981884780365135924) (lf 16711622825) (lf 16711622825)) (node (lf 53332287299617) (lf 747674510601535500) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326231) (lf 7674701295563557027852) (lf 3326231) (lf 3326231))) (node (node (lf 2214813711) (lf 123154228805728) (lf 999907981678657598) (lf 2214813711)) (node (lf 4899528773) (lf 1080963973643878454) (lf 4899528773) (lf 4899528773)) (node (lf 1117024664419893416) (lf 792716004433461270) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3457359) (lf 999900281875922958) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1204363) (lf 139647037456389) (lf 7305631311597431685142) (lf 1204363)) (node (lf 3154485291) (lf 5772001324) (lf 3154485291) (lf 3154485291)) (node (lf 132505178579145) (lf 131948912230478) (lf 132505178579145) (lf 132505178579145)) (node (lf 974899) (lf 124809469280294) (lf 974899) (lf 974899))) (node (node (lf 13624369291) (lf 9060401204) (lf 14899429402) (lf 13624369291)) (node (lf 31339638464533) (lf 918829987267182638) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711884953) (lf 8486529217773582450784) (lf 16711884953) (lf 16711884953)) (node (lf 68727329366109) (lf 2056414) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677910037) (lf 119855693643854) (lf 999907979933827108) (lf 1677910037)) (node (lf 8523341879) (lf 131948912164916) (lf 8523341879) (lf 8523341879)) (node (lf 1013430876934635680) (lf 15234859020) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309863) (lf 6493920524759159963662) (lf 3309863) (lf 3309863))) (node (node (lf 1297089471455625232) (lf 1117019160485757030) (lf 8117504250012521594950) (lf 1297089471455625232)) (node (lf 1663051) (lf 981884782647132214) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 1022405086678351898) (lf 1941675) (lf 1941675)) (node (lf 3440987) (lf 7969930266636251168782) (lf 3440987) (lf 3440987)))) (node (node (node (lf 122887) (lf 123154228576300) (lf 7231979443291280621590) (lf 122887)) (node (lf 34637904994319) (lf 1026940568519524396) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107586579) (lf 1080990361923141710) (lf 6107586579) (lf 6107586579)) (node (lf 2056371) (lf 138003608895536) (lf 2056371) (lf 2056371))) (node (node (lf 95667109314694) (lf 139647037456436) (lf 999895885037305888) (lf 95667109314694)) (node (lf 105015777091751) (lf 981880382318886958) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956933029675162) (lf 9150666049822886068324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1148555360443547838) (lf 7010438364923710062604) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14563877013) (lf 119855693643862) (lf 14899527718) (lf 14563877013)) (node (lf 104465954111648) (lf 1035951066443415604) (lf 104465954111648) (lf 104465954111648)) (node (lf 16443547845) (lf 855762001170251790) (lf 16443547845) (lf 16443547845)) (node (lf 3473717) (lf 5903651735997144842254) (lf 3473717) (lf 3473717))) (node (node (lf 1351717) (lf 1144050653854679160) (lf 1351717) (lf 1351717)) (node (lf 51132458688581) (lf 9150666024534118629430) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389501029) (lf 15234973722) (lf 8389501029) (lf 8389501029)) (node (lf 3359079) (lf 6789095454835348815892) (lf 3359079) (lf 3359079)))) (node (node (node (lf 79791760605869320014184452) (lf 819750798753185838) (lf 999913476552523798) (lf 79791760605869320014184452)) (node (lf 131404458745999) (lf 1080990361923141676) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443449493) (lf 1080987063388209238) (lf 16443449493) (lf 16443449493)) (node (lf 8523817079) (lf 1022425979815510078) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 100063880069125) (lf 7674737335355692335136) (lf 11879456909)) (node (lf 1515577) (lf 9371954891426951331886) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 137998776426518) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 7231862344203410636812) (lf 3326217) (lf 3326217))) (node (node (lf 1269909) (lf 1008926172224684122) (lf 118759067680816) (lf 1269909)) (node (lf 15369576645) (lf 1144046255204073524) (lf 15369576645) (lf 15369576645)) (node (lf 16712081639) (lf 720657310883774484) (lf 16712081639) (lf 16712081639)) (node (lf 3506491) (lf 8117288046444081840142) (lf 3506491) (lf 3506491))) (node (node (lf 88859811084653856798556166) (lf 100059182432300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793800333) (lf 1035940071327055948) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927759) (lf 15235022880) (lf 7449927759) (lf 7449927759)) (node (lf 3457393) (lf 8117315071340380995604) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286731) (lf 3473789) (lf 7010456384819777716246) (lf 286731)) (node (lf 3825606697) (lf 100063880069164) (lf 3825606697) (lf 3825606697)) (node (lf 53331750412305) (lf 9371972922318135263308) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507191877809) (lf 16845668388) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2885787659) (lf 1116988374160179246) (lf 999900282681229338) (lf 2885787659)) (node (lf 16174686377) (lf 7527091332868290822190) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 1026940570130219098) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 16845946950) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1220755) (lf 1035940073407561804) (lf 7231952429390097743908) (lf 1220755)) (node (lf 172627486720026) (lf 1116992771199516724) (lf 172627486720026) (lf 172627486720026)) (node (lf 1585320401054597152) (lf 828739303894351884) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178785) (lf 107761535320076) (lf 3178785) (lf 3178785))) (node (node (lf 4228128783) (lf 1035953267547095140) (lf 999913479236878398) (lf 4228128783)) (node (lf 5973286981) (lf 981884780365398070) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 891795196235792406) (lf 893003) (lf 893003)) (node (lf 3211601) (lf 7674701296663068655630) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 100059182366725) (lf 999887088273063958) (lf 1597587)) (node (lf 11745452195) (lf 126450682937388) (lf 11745452195) (lf 11745452195)) (node (lf 132506252353737) (lf 1080983764853276750) (lf 132506252353737) (lf 132506252353737)) (node (lf 13651122103079349665842) (lf 828759095103651888) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 9887797105876965343236) (lf 123154362794036) (lf 7231862355198526914592) (lf 9887797105876965343236)) (node (lf 11363716797751741530132) (lf 8486421103894734667822) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1794139) (lf 8855473106447699329120) (lf 1794139) (lf 1794139)) (node (lf 208915598770268) (lf 6493893502061884063756) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 2214797333) (lf 125353251864654) (lf 999917875538624548) (lf 2214797333)) (node (lf 17114325167) (lf 123151745466420) (lf 17114325167) (lf 17114325167)) (node (lf 811075) (lf 675618016075104270) (lf 811075) (lf 811075)) (node (lf 3408175) (lf 81373390077966) (lf 3408175) (lf 3408175))) (node (node (lf 15100813457) (lf 1144040758250029158) (lf 14899789894) (lf 15100813457)) (node (lf 6107553867) (lf 8855446061760190873654) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 1022408385213284378) (lf 1958059) (lf 1958059)) (node (lf 3277149) (lf 999917874062229518) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1171591) (lf 125351036813319) (lf 999903580947726358) (lf 1171591)) (node (lf 91277957943850287122169894) (lf 1144034160575987756) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 1117024657037197390) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 882806688678707256) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473615) (lf 100064618463286) (lf 7674674284960909033504) (lf 3288473615)) (node (lf 105015642841255) (lf 1144009971320143918) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810525) (lf 1144039658134405220) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 999881590043754508) (lf 3260675) (lf 3260675))) (node (node (lf 7969822190145161576596) (lf 125353251864662) (lf 8117396151526836600880) (lf 7969822190145161576596)) (node (lf 13624713411) (lf 1144037459110920244) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 1022425976594284558) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424567) (lf 7231817309306648477710) (lf 3424567) (lf 3424567))) (node (node (lf 88255274414891845003001860) (lf 139647037456508) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388872717) (lf 9372062982216054931510) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 1022408385615937568) (lf 8389500973) (lf 8389500973)) (node (lf 3506535) (lf 6493974571253223391252) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1384583) (lf 95666571952174) (lf 120956346138646) (lf 1384583)) (node (lf 8781505959783715651726) (lf 1117024657037197356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 990910679371776148) (lf 126452159529046) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8523800679) (lf 138003609010238) (lf 8523800679) (lf 8523800679))) (node (node (lf 7674638256168252850316) (lf 1144014369836744758) (lf 8117504229121800667168) (lf 7674638256168252850316)) (node (lf 66524279119913) (lf 8855473078959908634670) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810637) (lf 138001460781118) (lf 1810637) (lf 1810637)) (node (lf 3260685) (lf 90169349013516) (lf 3260685) (lf 3260685))) (node (node (lf 10805747853) (lf 1035947769988956250) (lf 104465953177656) (lf 10805747853)) (node (lf 47834058006599) (lf 918834384776822838) (lf 47834058006599) (lf 47834058006599)) (node (lf 16711999657) (lf 1022425976996937748) (lf 16711999657) (lf 16711999657)) (node (lf 3195205) (lf 6789140487533087719438) (lf 3195205) (lf 3195205))) (node (node (lf 100617059377319) (lf 123151745187884) (lf 100617059377319) (lf 100617059377319)) (node (lf 8707854109071898132620) (lf 1144026463994560588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449731119) (lf 792723701014855716) (lf 7449731119) (lf 7449731119)) (node (lf 3424627) (lf 8117360107336654782484) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 8117261029244364079126) (lf 1138821)) (node (lf 1384615) (lf 981896874993221676) (lf 1384615) (lf 1384615)) (node (lf 62128917192777) (lf 9150666036628746534988) (lf 62128917192777) (lf 62128917192777)) (node (lf 16174948529) (lf 1022418281623388198) (lf 16174948529) (lf 16174948529))) (node (node (lf 9597722763) (lf 1144009971924451374) (lf 999907979262738458) (lf 9597722763)) (node (lf 3691421747) (lf 8264961095818015064110) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 1035947769384976474) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130777) (lf 15235416144) (lf 16712130777) (lf 16712130777))) (node (node (lf 5838659603) (lf 1117004866700378188) (lf 101166076067876) (lf 5838659603)) (node (lf 1564735) (lf 112155958018100) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 1022425976460066828) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293473) (lf 114358605185036) (lf 3293473) (lf 3293473))) (node (node (lf 4228046863) (lf 1117018060974129252) (lf 120959030493246) (lf 4228046863)) (node (lf 14564270279) (lf 1080963973643943990) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 1022435872735952918) (lf 811083) (lf 811083)) (node (lf 3408215) (lf 104463134605326) (lf 3408215) (lf 3408215)))) (node (node (node (lf 172037) (lf 112159112134700) (lf 999889287296352278) (lf 172037)) (node (lf 26941055082509) (lf 139646433083436) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080978823225868432) (lf 1035951066443415630) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007251) (lf 891809489886953520) (lf 2007251) (lf 2007251))) (node (node (lf 13758505101) (lf 131950455947316) (lf 999889287967440928) (lf 13758505101)) (node (lf 34638441930775) (lf 9371864819434403758126) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558296054712647706) (lf 9150666047623862812768) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 1720444884563640382) (lf 7674485122781442850828) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5972959257) (lf 131950321729614) (lf 96768163708966) (lf 5972959257)) (node (lf 1564849) (lf 139646433148980) (lf 1564849) (lf 1564849)) (node (lf 1859779) (lf 720654012348891150) (lf 1859779) (lf 1859779)) (node (lf 3522863) (lf 6493929531958414721038) (lf 3522863) (lf 3522863))) (node (node (lf 2617548835) (lf 131950321827952) (lf 120960238452816) (lf 2617548835)) (node (lf 14698520779) (lf 8486529194683838267446) (lf 14698520779) (lf 14698520779)) (node (lf 2056363) (lf 855768598240018458) (lf 2056363) (lf 2056363)) (node (lf 3440993) (lf 14899331086) (lf 3440993) (lf 3440993)))) (node (node (node (lf 139271) (lf 131950455947308) (lf 999906879482658838) (lf 139271)) (node (lf 97318524510351) (lf 1117015860944044076) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564352149) (lf 1144050653250650190) (lf 14564352149) (lf 14564352149)) (node (lf 8121131061) (lf 972878681226281016) (lf 8121131061) (lf 8121131061))) (node (node (lf 5435957261) (lf 981884783385329718) (lf 7231979448788838760480) (lf 5435957261)) (node (lf 135802505322647) (lf 9150566940944269787182) (lf 135802505322647) (lf 135802505322647)) (node (lf 68725987057741) (lf 1117019159747559526) (lf 68725987057741) (lf 68725987057741)) (node (lf 3514795) (lf 6493974566855176880140) (lf 3514795) (lf 3514795))) (node (node (lf 745499) (lf 131950321729622) (lf 7674728336952530599984) (lf 745499)) (node (lf 1613893) (lf 125352647884852) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1022435872199081998) (lf 16040911015) (lf 16040911015)) (node (lf 3211577) (lf 999883789201260558) (lf 3211577) (lf 3211577))) (node (node (lf 125355399856260) (lf 95663283355692) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939109294114947140) (lf 1008918473160114252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676941) (lf 1022418281220735008) (lf 15906676941) (lf 15906676941)) (node (lf 3441003) (lf 7674566191972782178324) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1384581) (lf 981880385338818606) (lf 7010483408616565243930) (lf 1384581)) (node (lf 26941189365777) (lf 1144050653250650156) (lf 26941189365777) (lf 26941189365777)) (node (lf 1098999269854576788) (lf 136347764326486) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986798647) (lf 891820485003231300) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 112159112151116) (lf 118757993938976) (lf 10134659219)) (node (lf 94300641405253634983526424) (lf 9150666020136072118318) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 139653010940122) (lf 1022398488668962828) (lf 139653010940122) (lf 139653010940122)) (node (lf 3244303) (lf 7674638245168773726220) (lf 3244303) (lf 3244303))) (node (node (lf 14832377997) (lf 119855693922394) (lf 999907981276004408) (lf 14832377997)) (node (lf 56630687948871) (lf 8412634131997808754742) (lf 56630687948871) (lf 56630687948871)) (node (lf 16711983305) (lf 693636812631130134) (lf 16711983305) (lf 16711983305)) (node (lf 3162439) (lf 8117306060842591354894) (lf 3162439) (lf 3162439))) (node (node (lf 127005875364007) (lf 136347495333932) (lf 127005875364007) (lf 127005875364007)) (node (lf 43435743043599) (lf 8855419052257054507084) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718439) (lf 855774095798157348) (lf 17114718439) (lf 17114718439)) (node (lf 3375481) (lf 104463537258516) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 6493974572352735019030) (lf 1138823)) (node (lf 12416589993) (lf 1080976068271767596) (lf 12416589993) (lf 12416589993)) (node (lf 101553901350691461298487312) (lf 9372062994310682837068) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 958547) (lf 1022425978204897318) (lf 958547) (lf 958547))) (node (node (lf 10403045515) (lf 112159112134708) (lf 114359544709146) (lf 10403045515)) (node (lf 12282388643) (lf 9150404811357684154414) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 9372026973210245202010) (lf 15101272265) (lf 15101272265)) (node (lf 16711884985) (lf 16846094424) (lf 16711884985) (lf 16711884985))) (node (node (lf 83573018345606) (lf 1144026464464650316) (lf 8117450188125295378468) (lf 83573018345606)) (node (lf 516143) (lf 1117004865827602484) (lf 516143) (lf 516143)) (node (lf 1013431976714764496) (lf 990868890479984652) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309861) (lf 14899314700) (lf 3309861) (lf 3309861))) (node (node (lf 1288063580033433614) (lf 1144039658738401380) (lf 114362363281476) (lf 1288063580033433614)) (node (lf 1646789) (lf 8265123229802647207990) (lf 1646789) (lf 1646789)) (node (lf 1958125) (lf 10067140630) (lf 1958125) (lf 1958125)) (node (lf 3227993) (lf 7674737325460087685134) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1220741) (lf 9060335660) (lf 999895884366217238) (lf 1220741)) (node (lf 1433647) (lf 136347495612460) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1035953265466703950) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 972874283179769904) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723237347941498886) (lf 9060712500) (lf 6789194540624220913696) (lf 81605370723237347941498886)) (node (lf 93696104730989123407855638) (lf 1080959575597367342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610379350171) (lf 1144037459111149664) (lf 122610379350171) (lf 122610379350171)) (node (lf 140204310257855) (lf 7231790286609372577804) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12416393367) (lf 8926494798) (lf 108862791794726) (lf 12416393367)) (node (lf 12819243169) (lf 1117012562409111604) (lf 12819243169) (lf 12819243169)) (node (lf 13134604257418382426148) (lf 792711606386950158) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3309873) (lf 7305586271203111387150) (lf 3309873) (lf 3309873))) (node (node (lf 11476983971) (lf 1144046255808168048) (lf 14899937368) (lf 11476983971)) (node (lf 981896882577490058) (lf 9371972910223507357750) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584194661) (lf 1022431474957811738) (lf 7584194661) (lf 7584194661)) (node (lf 3391845) (lf 7305586274501646270484) (lf 3391845) (lf 3391845)))) (node (node (node (lf 598021) (lf 9060712492) (lf 999907978994302998) (lf 598021)) (node (lf 96218744414351) (lf 1080989262411497516) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482329) (lf 1080983764853276758) (lf 16443482329) (lf 16443482329)) (node (lf 16712114405) (lf 15235219512) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956877) (lf 1035927978779656246) (lf 104464342564896) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 8486511175887282241582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977997) (lf 1144046255204171888) (lf 123709890977997) (lf 123709890977997)) (node (lf 3211529) (lf 7674566187574735667212) (lf 3211529) (lf 3211529))) (node (node (lf 10805797013) (lf 8926494806) (lf 108863462883376) (lf 10805797013)) (node (lf 125907840311491) (lf 126452159529012) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175128805) (lf 15234875406) (lf 16175128805) (lf 16175128805)) (node (lf 3359035) (lf 6789122473134578204686) (lf 3359035) (lf 3359035))) (node (node (lf 56628003266595) (lf 1080959575597105196) (lf 56628003266595) (lf 56628003266595)) (node (lf 130306155323589) (lf 112158508171340) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523751535) (lf 972865487086747680) (lf 8523751535) (lf 8523751535)) (node (lf 3285391) (lf 7231862348601457147924) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1646737) (lf 1026916381612605486) (lf 8117288053041151606810) (lf 1646737)) (node (lf 11215841098488869093392) (lf 95663283404846) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 8486511200076538052698) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 15235317828) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 112159112216652) (lf 6789149506826970382372) (lf 14161207443)) (node (lf 12416639129) (lf 9372062977818008420398) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 720652912837263372) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 7231952416195958210572) (lf 3227925) (lf 3227925))) (node (node (lf 1810581) (lf 1026943869269082208) (lf 999917876880801848) (lf 1810581)) (node (lf 1035937878814244998) (lf 9371864823832450269238) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117024664420122824) (lf 738672808904917014) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3457357) (lf 7010555459613533536270) (lf 3457357) (lf 3457357))) (node (node (lf 8486322024707362447494) (lf 100060793061420) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12322920481182758518798) (lf 8412724216084984234060) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1974385) (lf 891802892817186852) (lf 1974385) (lf 1974385)) (node (lf 3473785) (lf 8117504222524730900500) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 286727) (lf 3391869) (lf 5903651740395191353366) (lf 286727)) (node (lf 3825541159) (lf 1035927976698888236) (lf 3825541159) (lf 3825541159)) (node (lf 62127843434573) (lf 9371954907919625748556) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 1022438072698765348) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1138699) (lf 1080959575597105159) (lf 999895884634652698) (lf 1138699)) (node (lf 11879702673) (lf 1116988373152989230) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713788950) (lf 8486529214475047567450) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528305946681) (lf 1022438074980466758) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1243006692703223812) (lf 1008918473160097799) (lf 7674638258362913259556) (lf 1243006692703223812)) (node (lf 16711622809) (lf 1008906378532012084) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401323098192) (lf 1022408384273760268) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408159) (lf 999903580276637708) (lf 3408159) (lf 3408159))) (node (node (lf 4228128795) (lf 123154363023456) (lf 108864402407486) (lf 4228128795)) (node (lf 5436416071) (lf 1116992771199713334) (lf 5436416071) (lf 5436416071)) (node (lf 1117024664285675688) (lf 1022413882503069718) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3490127) (lf 101164599672846) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335435) (lf 95666437472300) (lf 7674566193072293806102) (lf 1335435)) (node (lf 368683) (lf 119852807864364) (lf 368683) (lf 368683)) (node (lf 132506252353741) (lf 136347495612494) (lf 132506252353741) (lf 132506252353741)) (node (lf 811091) (lf 138003608813606) (lf 811091) (lf 811091))) (node (node (lf 7453250302387237781643) (lf 119855693643828) (lf 6493992592248802672672) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 8043699246124900122670) (lf 64325255864357) (lf 64325255864357)) (node (lf 136904298930377) (lf 8855464099248444571744) (lf 136904298930377) (lf 136904298930377)) (node (lf 1711436585663037532) (lf 5534662810227242549260) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 2214797335) (lf 119855827861582) (lf 108862657576996) (lf 2214797335)) (node (lf 8523341871) (lf 136347495546932) (lf 8523341871) (lf 8523341871)) (node (lf 1859683) (lf 16845471756) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 6789068429939049660430) (lf 3440941) (lf 3440941))) (node (node (lf 1319065) (lf 126452763689062) (lf 114362497499206) (lf 1319065)) (node (lf 5302231115) (lf 9371927874227233570870) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 738675007928172570) (lf 1958115) (lf 1958115)) (node (lf 3473755) (lf 8117504219226196017166) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 123154362794028) (lf 7674701301061115166742) (lf 188423)) (node (lf 25841409253391) (lf 1080983764853276716) (lf 25841409253391) (lf 25841409253391)) (node (lf 1794259) (lf 1117019159478976590) (lf 1794259) (lf 1794259)) (node (lf 1859795) (lf 11811971120) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 918834388467810358) (lf 96767761055776) (lf 1187857)) (node (lf 105015777091735) (lf 1080959575597432878) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029609626) (lf 1080989263216902244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1148555359906676926) (lf 7231799293808627335180) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12416458905) (lf 119855827861590) (lf 7231952435987167510576) (lf 12416458905)) (node (lf 4765294659) (lf 1080987063388209204) (lf 4765294659) (lf 4765294659)) (node (lf 15369543845) (lf 882783598934523918) (lf 15369543845) (lf 15369543845)) (node (lf 3522869) (lf 6493947546356924235790) (lf 3522869) (lf 3522869))) (node (node (lf 55528894341157) (lf 139646433460229) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 1080963974449463350) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 16845586458) (lf 7315693645) (lf 7315693645)) (node (lf 3408231) (lf 7674539170375017906196) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1106053) (lf 918829990421299246) (lf 114359276273686) (lf 1106053)) (node (lf 7010555477762724118670) (lf 1117019159478976556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832672917) (lf 123153624596566) (lf 14832672917) (lf 14832672917)) (node (lf 8121147495) (lf 936853182742134846) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 100064484622390) (lf 999907979665391648) (lf 14026940557)) (node (lf 31339772813353) (lf 9150611976940543574062) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305037) (lf 137999044861978) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 7674584201973245181964) (lf 3178765) (lf 3178765))) (node (node (lf 1269901) (lf 1008926172358901850) (lf 120958090969136) (lf 1269901)) (node (lf 15369609413) (lf 136347764326452) (lf 15369609413) (lf 15369609413)) (node (lf 16175128777) (lf 1022405086275698708) (lf 16175128777) (lf 16175128777)) (node (lf 3522875) (lf 999887087736193038) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120682653817520134) (lf 112155286732844) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132676) (lf 1080976068271849548) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 16845635616) (lf 7449927727) (lf 7449927727)) (node (lf 3482023) (lf 91269397528596) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3506557) (lf 7231817313704694988822) (lf 548875)) (node (lf 11342766245) (lf 1144014369366392876) (lf 11342766245) (lf 11342766245)) (node (lf 62127843434513) (lf 9150621000632472748108) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177937) (lf 792724800526483494) (lf 16175177937) (lf 16175177937))) (node (node (lf 5033271307) (lf 95666438111278) (lf 7969849208440028119066) (lf 5033271307)) (node (lf 16174686353) (lf 819750794927980590) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348809) (lf 9371972930014716657754) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496543863466033208) (lf 1022435876628267088) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1253525) (lf 1035940073541779532) (lf 7305739405685070168100) (lf 1253525)) (node (lf 172627486654490) (lf 100063880069172) (lf 172627486654490) (lf 172627486654490)) (node (lf 123710025212121) (lf 1022418279878557708) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211553) (lf 8117459182130410602508) (lf 3211553) (lf 3211553))) (node (node (lf 1812127759) (lf 1035953267681312868) (lf 114361960628286) (lf 1812127759)) (node (lf 5973352521) (lf 1008906378532274230) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 1022425977131155478) (lf 892971) (lf 892971)) (node (lf 3244369) (lf 7969849201842958352398) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 100064484048940) (lf 87970996813846) (lf 1597603)) (node (lf 11745452171) (lf 131948912164908) (lf 11745452171) (lf 11745452171)) (node (lf 132506252353681) (lf 119855089664078) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023669) (lf 1022418282294476848) (lf 2023669) (lf 2023669))) (node (node (lf 9887797121270128132100) (lf 125353251864628) (lf 7305649331493499338784) (lf 9887797121270128132100)) (node (lf 11363716796102272647188) (lf 8855355985369596788782) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 51133398278171) (lf 9150621011627589025888) (lf 51133398278171) (lf 51133398278171)) (node (lf 1711436585663037532) (lf 7010402336126691033100) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 3825410069) (lf 125353386082382) (lf 999920074561912868) (lf 3825410069)) (node (lf 140200551833775) (lf 131948912230452) (lf 140200551833775) (lf 140200551833775)) (node (lf 811043) (lf 1022399588314824718) (lf 811043) (lf 811043)) (node (lf 3440943) (lf 5682272792713718054926) (lf 3440943) (lf 3440943))) (node (node (lf 1843361) (lf 1117024657037197317) (lf 999917878491414608) (lf 1843361)) (node (lf 5302214667) (lf 9150593966940080570422) (lf 5302214667) (lf 5302214667)) (node (lf 1859787) (lf 792718203456716826) (lf 1859787) (lf 1859787)) (node (lf 3318163) (lf 118756785979406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 126452763508780) (lf 104463671476246) (lf 1237127)) (node (lf 91277957943850287122169870) (lf 1026943867054456876) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569875) (lf 131949717749838) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 891813887933464632) (lf 2007157) (lf 2007157))) (node (node (lf 5435957263) (lf 100064484311094) (lf 8117396142730743578656) (lf 5435957263)) (node (lf 105015642841239) (lf 8265123225404600696878) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332555817037) (lf 9150666050922397696102) (lf 53332555817037) (lf 53332555817037)) (node (lf 3293443) (lf 82472767504396) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 125353386082390) (lf 101166881374256) (lf 1269787)) (node (lf 13624729795) (lf 1035953265466703924) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 936826794463068174) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473719) (lf 7305604285601620901902) (lf 3473719) (lf 3473719))) (node (node (lf 92370051022980) (lf 95661001654316) (lf 92370051022980) (lf 92370051022980)) (node (lf 51132727140365) (lf 1144014369366966326) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 792721501991600160) (lf 7315497005) (lf 7315497005)) (node (lf 3539303) (lf 6789122476433113088020) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1646727) (lf 95666437799982) (lf 14899396630) (lf 1646727)) (node (lf 8781505959783715618958) (lf 131949717749804) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098999269854691476) (lf 1117024657037197398) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8523800663) (lf 12751495230) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 1144014369366392839) (lf 999913477223612448) (lf 1543675923)) (node (lf 66524279119897) (lf 9150620984139798331438) (lf 66524279119897) (lf 66524279119897)) (node (lf 140202833862875) (lf 138001863434308) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293453) (lf 7674593209172499939340) (lf 3293453) (lf 3293453))) (node (node (lf 1319061) (lf 1035947770123173978) (lf 7674728341350577111096) (lf 1319061)) (node (lf 56630151028807) (lf 918834385313693750) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712081637) (lf 9932922900) (lf 16712081637) (lf 16712081637)) (node (lf 3227973) (lf 7010501416418004992014) (lf 3227973) (lf 3227973))) (node (node (lf 100617059360931) (lf 125351036878892) (lf 100617059360931) (lf 100617059360931)) (node (lf 8707854107422429315212) (lf 8265123241897275113548) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 1022413883442593828) (lf 16175194343) (lf 16175194343)) (node (lf 3473779) (lf 96766955749396) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 999883789738131478) (lf 1204357)) (node (lf 11879653541) (lf 1008918473160097836) (lf 11879653541) (lf 11879653541)) (node (lf 101553901350691461298487368) (lf 1080976069077368908) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1085498367919390896) (lf 1022421580158320678) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403029131) (lf 100059182432261) (lf 108861986488346) (lf 10403029131)) (node (lf 434227) (lf 8412535048407959912494) (lf 434227) (lf 434227)) (node (lf 12691792317210438467608) (lf 9371981937213971415130) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712130745) (lf 16846028880) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838921751) (lf 1117004866834595916) (lf 999903581887250468) (lf 5838921751)) (node (lf 4228309039) (lf 981896874993221684) (lf 4228309039) (lf 4228309039)) (node (lf 123710025113761) (lf 1022431474018287628) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178789) (lf 999917873928011788) (lf 3178789) (lf 3178789))) (node (node (lf 1288063580436119574) (lf 125353252061284) (lf 14899724350) (lf 1288063580436119574)) (node (lf 1646791) (lf 1116992771199778870) (lf 1646791) (lf 1646791)) (node (lf 811051) (lf 990874388038123542) (lf 811051) (lf 811051)) (node (lf 3424599) (lf 7305793436785970806798) (lf 3424599) (lf 3424599)))) (node (node (node (lf 303109) (lf 112155286667271) (lf 999890386807996438) (lf 303109)) (node (lf 11068532859376786292772) (lf 123151745466412) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1080987069898653840) (lf 1080987063388209230) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007219) (lf 1022425978875985968) (lf 2007219) (lf 2007219))) (node (node (lf 918813498284261508) (lf 136348368306228) (lf 90170691190816) (lf 918813498284261508)) (node (lf 31339772698647) (lf 1008901980485697582) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558296054712582170) (lf 1080987064193646688) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 210015244697662) (lf 78074720927756) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 5973155865) (lf 131950455947342) (lf 7674674288259443916838) (lf 5973155865)) (node (lf 1564833) (lf 1008926169741606964) (lf 1564833) (lf 1564833)) (node (lf 1859747) (lf 1022405085873045518) (lf 1859747) (lf 1859747)) (node (lf 3211569) (lf 6789077437138304417806) (lf 3211569) (lf 3211569))) (node (node (lf 11208532131) (lf 131949717749767) (lf 14899871824) (lf 11208532131)) (node (lf 13758980235) (lf 8855464076158700388406) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 1022421579353014298) (lf 1663147) (lf 1663147)) (node (lf 3490145) (lf 5903633724897170210836) (lf 3490145) (lf 3490145)))) (node (node (node (lf 204807) (lf 136348368306220) (lf 107762206408726) (lf 204807)) (node (lf 97318524477583) (lf 123153624596524) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832787605) (lf 139646433460302) (lf 14832787605) (lf 14832787605)) (node (lf 8389566565) (lf 1022435875017654328) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288604689) (lf 1008906381015384118) (lf 7969849211738563002400) (lf 3288604689)) (node (lf 135801968320663) (lf 981880384600621102) (lf 135801968320663) (lf 135801968320663)) (node (lf 1567305453124927564) (lf 1144040757646032998) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 3547567) (lf 6789122472035066576908) (lf 3547567) (lf 3547567))) (node (node (lf 14698111123) (lf 131950455947350) (lf 8117450194722365145136) (lf 14698111123)) (node (lf 55530505183301) (lf 1144039658134208564) (lf 55530505183301) (lf 55530505183301)) (node (lf 15503777959) (lf 990869989991612430) (lf 15503777959) (lf 15503777959)) (node (lf 3227961) (lf 84671925010446) (lf 3227961) (lf 3227961))) (node (node (lf 125355601207428) (lf 1008901980485435436) (lf 125355601207428) (lf 125355601207428)) (node (lf 114912724082885) (lf 1026932871938031692) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957302001868) (lf 882793494539173920) (lf 131957302001868) (lf 131957302001868)) (node (lf 3457387) (lf 8117288049742616723476) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1646725) (lf 1008901982968873006) (lf 7231844337501482516506) (lf 1646725)) (node (lf 62125695688749) (lf 139646433460268) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106587207) (lf 1144050653250650198) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 972885278296047684) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 112155421147143) (lf 999920074293477408) (lf 10403094675)) (node (lf 11511308765289750265880) (lf 1080959576402952238) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139653010940122) (lf 675616916563476492) (lf 139653010940122) (lf 139653010940122)) (node (lf 3293455) (lf 8117360102938608271372) (lf 3293455) (lf 3293455))) (node (node (lf 1810593) (lf 119855828140122) (lf 108863999754296) (lf 1810593)) (node (lf 98531217821732469624815622) (lf 8855355989767643299894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16711983273) (lf 1022401787874983958) (lf 16711983273) (lf 16711983273)) (node (lf 3211591) (lf 90169483231246) (lf 3211591) (lf 3211591))) (node (node (lf 6715398561535624495238) (lf 8321925164) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028197523471) (lf 9150566957436944203852) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040911023) (lf 1130507971080994852) (lf 16040911023) (lf 16040911023)) (node (lf 3408249) (lf 8117459186528457113620) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 6789122477532624715798) (lf 1204359)) (node (lf 1450153) (lf 1117004865827602476) (lf 1450153) (lf 1450153)) (node (lf 101553901350691461298454544) (lf 1144026463994871884) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958515) (lf 1022431475763118118) (lf 958515) (lf 958515))) (node (node (lf 11476787339) (lf 8926117940) (lf 999917874867535898) (lf 11476787339)) (node (lf 12282388627) (lf 819750798014988334) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 1117012562677792858) (lf 16711950553) (lf 16711950553)) (node (lf 1121531563521802424) (lf 15235514460) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 100065759912070) (lf 1144026464598868044) (lf 999906880422182948) (lf 100065759912070)) (node (lf 8523341871) (lf 112158508154932) (lf 8523341871) (lf 8523341871)) (node (lf 8302034753247350751392) (lf 1022438071088152588) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162407) (lf 5534689832924518449166) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 1080990363332509798) (lf 8117540277710028996676) (lf 1318945)) (node (lf 14564335817) (lf 8412697182392592056374) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 15234940950) (lf 1941731) (lf 1941731)) (node (lf 3277145) (lf 8117459183229922230286) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1351813) (lf 8926183468) (lf 96767089967126) (lf 1351813)) (node (lf 26941189349391) (lf 8322203692) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107619411) (lf 1117018059967332430) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 1022435874480783408) (lf 2023603) (lf 2023603))) (node (node (lf 783705509597364358) (lf 139646432870405) (lf 7010555469509138186272) (lf 783705509597364358)) (node (lf 93696104730989123407757334) (lf 1116988373153202222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610245066907) (lf 9150621013826612281444) (lf 122610245066907) (lf 122610245066907)) (node (lf 140203773386943) (lf 7674512144379207122956) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14563877015) (lf 9060712526) (lf 114360350015526) (lf 14563877015)) (node (lf 1515697) (lf 119855089664052) (lf 1515697) (lf 1515697)) (node (lf 107598678076771388835266596) (lf 1022413881966198798) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375413) (lf 8117243010447808053262) (lf 3375413) (lf 3375413))) (node (node (lf 12013854883) (lf 136348368339064) (lf 14899970140) (lf 12013854883)) (node (lf 1679437) (lf 8855473083357955145782) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 972862188551864346) (lf 8389533805) (lf 8389533805)) (node (lf 3424613) (lf 7674521155976508391444) (lf 3424613) (lf 3424613)))) (node (node (node (lf 598033) (lf 139646903238700) (lf 108861718052886) (lf 598033)) (node (lf 105015105904783) (lf 1117018059967332396) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832836757) (lf 119855089664086) (lf 14832836757) (lf 14832836757)) (node (lf 2040053) (lf 16845832248) (lf 2040053) (lf 2040053))) (node (node (lf 10805715087) (lf 1035927978913873974) (lf 7305793446681575456800) (lf 10805715087)) (node (lf 9076626847213796245654) (lf 8855446057362144362542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305051) (lf 1144050653250683000) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 8117288045344570212364) (lf 3227913) (lf 3227913))) (node (node (lf 1319067) (lf 9060712534) (lf 8117504237917893689392) (lf 1319067)) (node (lf 15369543875) (lf 1144040757645852724) (lf 15369543875) (lf 15369543875)) (node (lf 16711999717) (lf 16845488142) (lf 16711999717) (lf 16711999717)) (node (lf 3391803) (lf 7010483402019495477262) (lf 3391803) (lf 3391803))) (node (node (lf 56628540137507) (lf 1116988373152940076) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724033677) (lf 1144026463994495052) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211023) (lf 1022435873407041568) (lf 7584211023) (lf 7584211023)) (node (lf 3375473) (lf 7305649324896429572116) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1384601) (lf 1035923580733145134) (lf 999887088541499418) (lf 1384601)) (node (lf 11216124826914795094032) (lf 1008901980485484590) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 65426915254295) (lf 8855446081551400173658) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783975) (lf 16845930564) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 112155958018055) (lf 8117315080136474017828) (lf 12013756563)) (node (lf 16711622839) (lf 1144009971320455214) (lf 16711622839) (lf 16711622839)) (node (lf 53332555800657) (lf 1022405085738827788) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277077) (lf 7674674273965792755724) (lf 3277077) (lf 3277077))) (node (node (lf 1810573) (lf 1026943869403299936) (lf 120958627840056) (lf 1810573)) (node (lf 126457260597382) (lf 1008906378532208694) (lf 126457260597382) (lf 126457260597382)) (node (lf 1117024664420122792) (lf 1022407285433204758) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3359055) (lf 7674638246268285353998) (lf 3359055) (lf 3359055))) (node (node (lf 8486322024707295297670) (lf 100061329932332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920480632667160590) (lf 8486511192379956658252) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129722499121) (lf 1022425978070679588) (lf 62129722499121) (lf 62129722499121)) (node (lf 3539321) (lf 114359142055956) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p33140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8842b78c690b6a16a41998341067e0c1c17f8e731bce185c725813501ae35cc75085011b8e48849238e2b04d2090443d52478d420c1c4ce920b26020c7c43e4dc78d461a84215842f186632ac5fe927d18f535ce2d4861702fa35cc01a8e9d0c8618c4238804107b60da41a58e8d02d6012c1c48dc700ca03c4370c6e1020e1f7437f479f80ca491c3cf5303a6061b7a983c38f026a141424d8421260b1e74981c7f30f1d4c062da85a92462021402682708e371fcc38d499d9336267404252ff81c60212634c6a1199a0c842b28c6919814bf619a861698d3310433685e30a561aec40d87e70f964b0c63452fb90362d4c96152f98296021297bc28906894bd6147828d01094bce113830ea5e317cc13652ef861e1d9c25d52ed86a20de223ac2e305b603e409e811c88db11b431a8474a5d70d441a5846aa5d30a640aa91f9096a1d9e3b3876b0f554b96350867f0bea1b0a907c31b241d4b1633b92c48f2f1fec3cb481390262d9a969c5df080e166c95a83f8a4e31ee43c352698ed61d9a409c81313e947863a78b538fce1f2a409c5bb0b4616844098815100a2d4c5b492d324e2133458e84d309aa2cf45a4844709de130a5a9c3211026205440282270b761aa430c861f0cae0c2c5a987670ba21dac5b0881f24d1204e113875d10264b945b4832123c20c2a973c31b24b94b9611385a10b3a4b8c586868106561b0a971c29906320c2a970c8130eba4b7e35a862506154b76190830aa5b7201496cc81510261aca96bc32123c94b569008804a5a716ec35652d1887e12ca967c155096d4b3640487b2a59720143bfc8150efd498e2959262a59319b42f186b2a58f16bc32384c8a58b045c16052c386ea153293bc7b724ed4b0607080c0a57f10442855285873a02123e9c7a30fa64a1295ec3b5088e138426452bba48e019295cc7110eaf1fcc3ab52b78436161295ac7d310121e023adc7af0eb54ace21f8486a563177435952af8be6185a3ebc7d70b354ab62f886c0a55717cc13452a9822e41ba953c37523591b463688806a4d70ea42e5926a8db31b6440286a8a54b0d9c1f35293a5261e5a951c6370c9611ba950c8150f4149de25b84b50b2249da94fc5e90d714a762f886c6a41f19c435b47b79026205c36c86d1100a1e8c90746d58daa1eda94dc0f902414a662ee9208a52f173494586b2a52b11242258030a5271fec40c52918d4e4a3e933928d8cda178c35a45518a561542945d2670d594a2619786c2a50f14cc29b81f8a50b12cc313859a8fa31b643e8859aa5071abc940c59b100a20543e847a98daa1ea293fc4a1010949f62e584d323f749f435388050db21e8440991faa4fb0eb42f486190c3a1acc21bc437096549ee40487a287670edc1d98030886f10dc3d15279a4ca206293bc6230d6549d629a8537006149c62ea8b6724e22d4a939c66f0d651df63f3877ca4e3195c354526f8c0649b640388090fc149ae40b86d10f46204c36c880509a61a9c30e84b2a4d3177435a5267a49e204a39ac3ad164d1b4e295875f0ec61b44369872d0f8e1f5c129855107ea166a36bc6d70e6949963fd87c8a3a347442cd526386ea1542930c7cb0fce1e6292fc59b0f4e1f9c3eb525d85320c2a11fc58f0b32181c11f83faa4b708a492cc2990625495e09f811aa4ab038c0615253887e0eb425d52518f42493e40a88048e631f9c398524d84520c7c12986bb0e621f9c40d524b818a030c01280790239492617b80650eb2491e3ee86e0a48b0a7c32680fd05b9490e1a5837a87b3010404d83d9016d074601f820f03a1490637d923f90061c3a91ec22f0b71471634191c4a4770e4c21a5239807a050c04252378aae0e5c91445598a6615642dc41d1836e074291ac053246943962898432a1bf437c1c3838521c1437e872838b21bd48d61a7837884b7096c0de8230a467470c1bf839107260f9a914c051245148c60288213010948be26085b8a45b0ed42dc522b90061cda914c1fb005e0df2913c3930871489602983970109488e29986a10cfe193238cc8030e31487e028921ea4430144109921f83f60064042521d80a208440fe477590021dd290dc6a10cf2483290cc4230109485e189819d242b1d7c4048706a427484425b830d0f42187c36c88050d5d48463ae87650db21b5440287a9241f12d425b861d0b1a1aba906c5f9065a1b0a0ccc31d01760662905c305060e0212904c671064a1aea903c3a1010948162c586af100a1b643ae87e90616165c316458b8b16163c316830b24071fb43fd8760a40320543ae51ffa3d21ad221bc6d1102d10c6218807d086d14fe294865b0b9214fa8fec6a3076a13228fdc5e9075a1acc31184b2a3f3055418951f7822e065a8fac53106ce15228f9c65923e3173435451ef8d6e1ae431291ed8b260c2a8f2d1e50db220148ee875f0da247ae40b86b70d7218642c486a8a3bb0c3430f91dca3d3205c8f3c8090ebd47963ae881323c70c348f0c6250d6d477e14b830a8a7f071c29f51dd861e163c35451db873a16128ecc7a10f461b643688805102e475e35385890d6547560aa8229096a18ac18951d38d6a166c40b91d190121f4a8e7c6510b961aa28e6c2990621472e0aa830ea393205440951c78daa20728e2c5330bee07d42ad51c3869e0e028e0c6810d9115fe1d3837507f115f62be80830afd) (ReplayFast.packedGroup 6 0x7641348223052e4b72393c7270aca269c2b789970a52223c2f38e8d252e239c33a81e10a9e1f1440a87bb0ade265c29488bb0cb614f42e4885aa5f70a84326529791760bfc33e888f00ea019c2b2801903f23a342b789970a52196c19b82db052608a442d85c90a7a1eec40a875d063a0c2a3e0c229062e0c2a3a2c65f088e11ca393c56f132e14a4393885b0b920a2490d89c91176196c0e3853d0f761f0440a87e70eba1d1492a834505ca0bfc98c82aaa4ab0ca44738c69844e4b9a3f5c2ab0f821f9c3a24727911e3a3445d8565134e179c020856f132e14a401e865b0e4e239c33a81e1052a153c3e287c7102a20243dd87eb0a7a18b42e3843d1232197c27684728e4f15bc4cb865b0a520bfc393834510b60c542e482250a7a0a5c63487c28e4f196c294827310b61724112853d0f7e1fec3938236a4571efc3fd8726a40716b430b51d38e621d8a864c7fb087a4bea74ed2030c593a5e15290c89c8b019472280b09d1b22ec2b78997038e216a73fc5f10d8539ce40a875d0615349e11885b898d349a4185490d807a01042388473091a133428347d392ea1f2622384e308e51e863d088150f62141a2d9c1c7117516a63e487fb0f050ce619c803b0082159463485790d461a842da85b30b52243420086151ce60fbc26687d31cfe349c42f4e7f8b8a1a8c693883b23f621023e9c52912ea27244d3885b127a089c33685e30b920eb43e988090f021f1c40b83fb0a9e1aec05c824903b209ac4474e73807a010432186311d1a01c42194d27807600fc6934e0d8fce1f02693ce4b1c1a08d4693490d867200f401d80410aca31a435186a10c8616cc2d486310c2e0fac7398473099a39fc48e890d106a19b42f192969cff00ec0208e7e9d1b127c2384e7f9d2e39fc1e68d269ce714a44ba89c9134e246433685e30512171c1d4885b111e089c18f91d29cb7178c2a646df8fe61b7c0324e2b883e35ce98180648c731efc3fd880a867331a419c8d730b52185c2bc86a30d4218e4318828f25ea482c986869e8e0720043814da1895202126b9c5650a5201340298d730d3a368472d8e2a9cbf20243f5862c9cb73a5c74683f31abd38ae02989231d3a11f47464da1809e36826b9c051009e1a8c35086450c7218c434f82df1ae6368471582b71cbd38ae0288e2a9ae7123447888d511be23342f188d1087e0dd493046fb89a247ea19cc579067218e43188d730d3e185437d920a8dc31b8403246fb9d3a392c2da85a9009e013402880531b42357c715826b1d1a090c23e88708d4f200c37d43398af231a419c8d730c2a15943428069018e039c07480e30d4d1e762698c068dd31ba491582808d4f195c2e285291c963a746f38d271abe04d40198089008a1e74353880d0fce1f0429e853b041208d41c680650156391692386dc8f3b3a7409a86430c621334280846b24863a341c4849b0f3a1fcc6e3c711034935ce34e86150af64c3c289931f009e366c0268d591b8e013c31c864500a20b7c2d485b5009a09ac72d8d731c89389e15b88649b8f01447134d73856e090c43243398aca15ec63485790b520ce430b8dc70c7218c434f85a90b6a191435086a3263635cc98f8e7324aa0ca4992826b03f6009c015815b24ae4c82992c23d0c7218c434f931f0d461a842fe868501c609840428123029204fc27a8e5b1c8a366c6f08e27041a035c15b827f05ee4c8e3ab8738a4ab18e4318869f0b5216d432286a1263635cc9929255264548fe91f86e8a64b14a457f8af10bc619b435d881b0fce1f2c56592c315814c8e31c86310d3e39cc2d485b50c8a1a8498d8d73264638ac6af82431c954c8e98f86a303fa0b4c0fc80270056056c990c6a30d4213dc6ac8d9b031e370a98fc4a9263b10bc0424d738a52013c0268051139a26a413582df0bc619b444888e903c235cc2a74e738c7218c434f8e7326370c5498d931d010a05241a2531d862a37de07483449b8f16a419c86170af237dc17f931b062a16d42d48dc704da038c9054dc78d42371c18d831715fd371e3508dc7179d4c6e18a86a10c8a18e40278051139a0b8c18d88e89bef16a419c86170af631a42bc83070a72075c98d885d1bee22f298dc085085e4c3a6fbc1c7066637da3afc74b10121d7c1855319852e0a6458753158ff61d32988c65b26031fec97dc7ed0c591d064048740a4f31fcc3ce46f190021bc219ccc690af218e431893110d3e0c1c19c4d73a4f21aea19cc57b0aca18e4318869f262a14a419c828b2602021418a89a90bc619b497d895e8673159431c86310d3e4c5417f833925ea48744d4889111d20c7c6b9531796a61d8a98ac6a1139a0c1c97a5313862e2f3a930c673090a49842a65311893e4c3a97dc6bb25f624fa984c78d248f200c3744e198636371e18f8a9e9ae7078470c4c698c6218e46b9869f0ade31a42d493111b8e185c9239308a6170dd449753098c7218c434f857b0af24c22923c6a30d4213f49854dc78af215ec35186a11b8e3a8428c930a9b8f1a8c24f931309a2371c923531392d631ec21584d517e14c4631886391ae61a7c254930f8d461a84985530d89524c2e2788ea492d725ac4b48084a6131294147849f248f25f44bf80848e2b1cf40d287af0e2948865a987449ae715bc6b99221067e392a910c205041238ac0e88e0c9ae71a7474e85650af2)) (q (ReplayFast.packedGroup 6 0x1fcc3b747218fe61c8237ec7f30df91d463b587508e8f1dac3a3472b8ed61caa385c76b0e151e6e3dc879a8e131ee438447d78fce1f5a3dfc7e70fc91ebe3fd87f88e871fec3a147698ff61efa1d8c76907611dce3b487728f271da43c947798ed21de239ec7af0e791c963d787248e3b1ebc38e476d90061db2365c8010d951c7e400871e8c5b1fc431647d58fde18b23bdc7e90c59166e3ed859a8dcb1f642cd46e38faa166a1d8c77b0761019637280648dbb1b8c03246db8dba0192366c6db00c9004e36680128d9f1b3c009534f903e1ad23d1c32102aa0c34315830f0b3218942c986b5102e20243d184ba8a7b14a429e533580a64cd2999c04d26654a3e29a928ea4af013c92b530d8d424c3273fc6a11cfd4b0602692c09e9f174c7a752ed80a64bb294ec6a125394ab635092aca487014c921529b809e4a6a9a6c5e924e5096e051825aa46f085491b520d8d4248320fbc05103ed07e602881f883f701440fd41ff80a207fa1c0c05307010dee029837a86f3014c1bc437f80a60dfa8e1c05323851b1635086c48d871a8436146c78d421b1a360c6a10d811b2635086c8a3831a848e041fd80a207f2263c6a3098d131635184c489971a8c26544c38d46130a264c6a30991070e29b81c286a714d41a940c5809a03122adc5330ab50476027811c8243013c090411f809e047a061c04d018502fe02680be8183013406040b7807602da08dc04f0235073e01f81ce83af00fc0eb41d3807e074a0eac03f03a90da602083688a9314c42a45337809a4cda95ec6a32579408e01f9022a58f1a8c963528780a24a1a2fdc5fb15362e545df837f170a4d1c05d837500f645747d1858101ba150c7898a09269708d489352b5a56a166a99fc1552422472a745c37517091f2e3ad82f68bf71f2c2fd8a9b172a2efc1bf8b85268e0dd403d915d235a07f435f913d0482461a3e5cbbf1d162e5454d8bc9064e14ac339928d10361f9c3e585e725862e12745c6a115362e545df837f170a02ec1ba8fa31d164cfc06253498b962dda9a3ca9b172a2efc1bf8b8501864d1605d83751f451b2e36580129c57036c715475d900a20543ae91dea687474c1294e2b870e38aa9a0c0bf267f027c99ec0a10b71201e40488070d510df61be853506a2193299dc64d02064ce62d885af014e49d28e3c43309de0ef23c3c5e30a9d1aee2f483fb0d76471c3c3533781c64cca99ac34f06f54cce05080c0a6630134028826a846f17240e38236a65f14a42958cc0a65b0e9c20283faa657197c252869e86073e54121913a86030c0c18053299b421492947c39507360d4a6d0c4a71b41487e09f813d0d3d41f632f84470c990c0618080849fb342d47ec82a521a141de7ea8f2107e63f4a811c06d0042074a7b0c04f00a20b8a3a2cf612046063c83b46d3a0fa40ac0c78f648b670ce43698565243616cc2b7928f0b9a1d1490f88af11b626344cd82270cb20c6c994521f80e201d4039856500ee487c14485f324364cac13482230b6e4cc4996889906364cba996c6570a5217340e38297265a14f4970831b0f7e205446e87fb0eba1fa4336880b062218b4357814f095e10f426684c911a54cc632b85290b9a23b446089ab052a19d40e3853d25c21efc40a87fb0eba1fa440591cd0c5a1abc0a784af087a13342648978a657195c2e6856524360c549954745a51e1b4c1448565243616cc2b782ff06520d140bb93310e8a0c844cd47458642089c32b85cd007a010446081c7052e4b8440a875d062205543a28978a663173499788af131a266c113865926514cbe2e686572657089c99688c111624ca62f18e8ca51f1b4c2b285b30ade213c42585c51056196490d885f0d520c849475327905e0c5c41347ed8a56179c33a932e8da70ce42d9856f0da64c343f68861115e23042e28657264308a499247ed86721b4c98685b30ade19643f685cd264221ec4cd8225264b0c7c9985321867216cc36987ed038e4c34992889306424c82992c31d007e071c88c47ed8fda209a966d2cd100d1fb618e93248da716cc2b78315265215943f68861115e22c42e2822905320c2c0f086750bce1b4c44f47ed8b664ca42b283150ade4c9c2e687ed10f6263411291df03c219d42f386d312591fb62d99329264e173414a86590aca0c5401e80410a524cac43f8227061619d43ae8761102a1fec40287ed0d5e18b4266865f087a11ca995c5b3264e071c2e68659062a4cac8ef532f83c2153a994c3150ade4ca42e6932f10c222bc44c82250cae0cac46093318bd63a32997c3150ade4cbc43d91df0eba205440291f2a65f19642e68315265b071c14b822706164cae3ae881525c14a5e01e8041252d4ca64159327862a4c9632c856f104e212c8ef85c50db14c8601f9118a637195c987c5c50d514c3633c8e7ea60714440c0474d8ec219dc08b87fb0e9a0af2970c5290f7614f2394c7e70e514b760e39114a52f127c2364f4f8076010421383f080cf22c400b801500ce006c03b84ef114e056c1be88a3113e055405d83751e9d477e11491de92d701cc038807500ee13bc4b5894d125a49560aa9252a49f10fc25a4e8d8d52493c97047858fce1e12393c4bd02b51b6636c875c8b6715944d3856f132e1c9c2f9885b0512486c4e485b31176178c33685c90a52196c29e87bb102a1d743e292550a9e) (ReplayFast.packedGroup 6 0x158c5e485e927722f1433286b3102e1b4432892a5261d4f0e8bb847d20854c3e9878bb6a54b2f1432892a52782473c5bb53c1876a17541b393490a260f9a9dfcb850ac62f249dc8bc508922eb45e385e90cca1acc40b86d10ca24d8c5bb92bd25af053c96b53bd891a1a229dccbc7170a158c5e4844927722e549a688170da2206c706851d0abe2edc2e286570a764a941aa849f2777111c23553b98ac613e29d8d2670d514eb60dd81ce9617175c2dc4563978e11245ca84ef175a147497285630cbe2f14248864f062a2e1491e8b770cc24af45db8b0b029e1714316c2970909158e224851d170a18b42b18bc6a6bb0d2c1bc4563972a13bc5d68bc509224b943288447244648f45bb856326ba4d06270844726920d9c1d184ab028a11ca91ec4d526c610149a0880e8c5b11242778bad0a3a4b9433f8b850a66157c5db8bc70b8a195c3f2856316ee10c426a840509c646d22b1c293062a4af42b0c14f090b1aa496a830c889311245d08b85075a2e5432f8bc5087e19845db8529161619a432793b50f4a0a5c98044498a3a13ec2fa867f0d422e845ca843f09e62e141d693b1178a19a45e3865126b62ddc2738449176e14a42e284850746108c2b0880525424ed22b0d3ad0d5d12169db836b06f20d449759223091a0a4c242879b0c5911265ca935b16ee139c29988e311c217541b385610ac615249dc846b0892112c1bc855b036e00c41d9923d03ed4ee627388e311c2144c25083f1016a02129dbc5f50cfe156c10a8586a76313ec5d084f3178e147433f849f0ada1a7c2b5855f176e2e5421f8b85075a195c9ac8b7727624ed60aa84baa763139c32b85c511c61e9c706853b06aa11b491c8429272b06b429253758306413a9afc32d25c9469e87890e907e63da25dfc21503ed17ee0df81f68a3b2e149af9375234e17ec5df8b9506ea46b41ca839309be14729afcb8517424d7c5df5375970a469c5df939517424e741da8b9506ea46b41c0835126e94e565df8b8526bf1794295939517291dce1ac877300c9469e5df8b9526be469c5e28bad172a12442fd8bbf170a0dd49d853b38fde1a243c8c7910fe94ec64708083010201f491283a323514ebe87a90e908fa40ba8d3cbbf175a2e542fd8083010201f44708b8509e60dd432f84a3088e0e84912839d234e11ac20284e116ed4eb626693ab835e149272fc321052e1ad472f8816a7531ea431653a7813a02fa9d2c65f09461a7a9d1c6d10fed3e8605d8fa0a74304f408d539d96ee2eb45c28431080a46da9afd39d26bd4e7e0d9920aa73b13bc5d0939717094e6e11085808bf72efc2fd935ea6bb17145db45fb8bf64d749ccc2210b094e5e2f2852b272b19cc1ba87ef27270eb421f87c70f9a49ec938879b09760ffc0c7848aa72309b4137822d03f54d5e9ab84b6a71f0c848ff87a2a71b0a5c1864e45838e39129c5c09d01894e2636e873d04fd4d1e827847d232117ee2fd807f268e16129c3c5cd0d5d4dae2758524a68f2efc9a385fb095201fc2c0865d0d3e19e49afcbc90bc62e54339852b170a1fbc932881906421ad29a3d36b0bf601fc9a38584a693111c270836708d54d1e2fd807911c613e490d93468e07046438186cc8bf717ec9b552a5899a13749a486ae8bf74d7c5df852b0bf613bc5ca8bc9170a178c964881b16a61fba2fdc5fb09f5425e2ea92a48bf74d7c2fd8bbf11c623845c2837f023e2e541ba909720bd4e1604e92c0a12f0cb49bd9187068a06540c881b31f46425c9c1c09d01814e062fc937f8cf21b029bec6d10d5d4dee143828301094de640786aea6ef0ed49bac4e109854d7e9af936aa6e7133c1d492d0a6e313849b7c44709854db6268926b237e13b45bb536b970a2efc5ca837f254d4c1e2679306a6d30cb49b3c5f90d8d4d9614b8312a6bf4d7c27c536389aa4d862e586aea6bf2e145d68bbf172a0dfc1ba935d178a12ac24891a8a6bb486c2fd457f880a15fa9adc65126b3172c269931f26af4944357535581c6030a9a9c7850f4d4d460c2850aa6831b54283531f887e134c983c3a909654ba626e84c2a5c342940c1906ea5a73da40c58f42a587087c2c05289875a12ca930c0f90235496e32886a8a49b1b7439e82809d17172c26a92909537087c32e85808bf717ec5df8a9b11c63a2c1bf8b85268e02ec0708fa29d173a2c5ca524b89221a22919c229062547560c490e8a1cb087c2c2507d81c2030a7b0c2250fad17ee47185fa822b47443e341138226045472dc6cb0d99391632d92e09c57012c715481580663912404c3a725a508fe2f6823e90070c748ea4801809a4d023fdc52b24c11fe6216931e8fe70c6497444759ec211d23f8c0d9260d1fbe33992c28fd317ac92647e780a648ca2bfc5e50afd1e1e29587868fcb1a8c83e47dd8d424a223edc52b1cb51f66027924a8f8b0c5c92d47bd873e439229dc5290a751536295854c839700dc0e541cd806e07320e4c03703910d6601c8358815f00cc05740ab806602aa056c033015902c601980b08233011c08c4109806a042205ec0450179079602481e483cf01240f341e38092078a0f4c04903d1042e01a810a820f00d4083437780960dda2a7c52b0a9d1ee640487bc8ef720543bd4791902a1f123a4c8150e91004e3ee80128e471f7439146ed8fba1bb239dc7dd0e751dbe3ee87908ed7))) (q (q (ReplayFast.packedGroup 6 0x3e8c1be865f0cc20854a8a437d80963e8c6af839706f948a60248f7900963e8c6af8d5d2a2207ec01595172452046aa8bc04b1f46544432f86612a2b0e5c2c15513854a3cb2a88c04b1f46020c03f837b005a046aa87c0e9086551cea538120a453020403f837b24520d4416b9472aa1b084c0fd550b836e073aa84c6590cae2a02a83cbbf0ab5541610d8548aa0710442058aa2aa03194c29d54ff81be4e9aa7ec6130c1a16e2a7dc43f097553e608b906aa9ef15ec04254f58ce21ad296cd2d90fe953ce33e82dca9e310fca7852db89a24b6a3f7c52b0fdd53c626892518d5e494494454ef8cd2134424894ed8d5e4e8c34454eb852a19dc3bd535188160eb42ef85bf09a21abc4068805101e1e1495086d507f64d4425b54e9822e419a9d9c5df0a564ecaa73c13d023d539640694e38f7e18026e3c6df1b8d53861d383f8a9bf0dd482f54dd86aa14eaa6dc8190f5e1a228fac66123e953660fc82daa9af034c13e80ab248e1cdaa6ac6890f2215328f6d1ed0d69534e3d787e2a9a31f5c3ea54cf89de1b02a66c21b03ad532e1ce8368a9930dd49a6881b0f0a0fe2a63c7a9101e1ab2a62c61f0c32187432793150f2e0af424382e5091a1a7aa61c3750ff553062ee85c108221802a5fc227061552f61da83b906d152ee19291f6a973053c8f254b78ca2196454354b58baa0f9c1f780e70aee15d404254b38cb21aa2a58c41109aa141a2fdc7ed03c21f3c3a882c08adb15b42fd855aa95b52b4a5054af8af616cc04254ad81f603f4a55c6990d2a1932a54c11b294f03f407d864ca94b08b40f894a38bee09a2a50c13f02394fe62ce85ab07d50fc62c093f90b0d0fa61f885a307d1527e08482f1293b1d6c380549b8a820f741b445538aa60deaa4cc3a10876525e30786090b7151ee1ce85d328f51de62e885828a33146430b47058ef21c12a4ac04b008e4172364c5f50d91524e28291bca9231614a47c07f0955523603c84aaa917039c21c5489872e0dfaa43c62f0c7a11baa42c59d0b560fb2a41c14909555206041807b0871516634e858485c316fca2c42d985c218fc16c547f88a61184326547d805202daa3dc54106d151e606e9454a8ef03fc326471d81de041a02fc06100be018c0e4871d0e021bbca3ac109001602aa165c2b103cd0b0e16582c30c9951ce168864ca8e3072ca37c71d0ddd51b6a1a8106a8d7151c0e9546981e2041aa33c71d0e01519615b81b503cd518e04480bca8c3025406e80c0a8bf192431d82dea8bb1ad4a2dd1e90615085e10b81d2a8b349bc35754578cfa0b6a9f6c4d127d94a160209284a8ab025405b5453840a079aa28c6390a75513e06680cb2181513606c80cf1eb5107601a8039006e3f7220bc41700be1072a25c20317095126163811ea4870e4492154478f5e2062a22c1b50391510e020803b07d5485618e82290332485418754018ce25002a20c5cd0d5950fe09d811ea87b037c061543b831e3d7aa1cc40517cd3b5e1528ed6a86f194435554358dda1bfaa19c6650d6d50c62e586aca85f03e408e542d852a0af2a15c22527cd50a640e880f0d721adc2c486190d5d509e08b82bca84b08a48e554238cca50028f1c7ab0f5249a440e91e2a843071c32d853ca83f1664189541d864e1ada8f1c32123c5506e19385eb0d711f7634085f90fb950663339300a82f0a740fc5415863a08a48fc54138b1e1abaa08c0d10161503e0aa8310a81b071c15553f18b964fc2a05c65f05fe1a7aa04c3ad0bda0ffaa03c5f50ab550160f092c4a80702ec1d382530dae166aa00c6af24ce1ada9ffc659270d4ff605d8fb5271642929fdc6790d894e762fc939ca7f319ec2ad53f78bd248229fac6770cd631ba8ecd1d924ed4fce09c811aa7e3173450e53ef8cea47860f087ed23c20aea9f6c7b70d6d3d862f68f60a7d70c6414c81550626166496753e9844e4b8a9f3c0bb0bda093a824c183030e41229f2c77b10094f8e14c92c4a7c302ec2f6932ca7bf19449b152b3891a045c95953dd822e19dc95953db875a02ec2f683faa7b30a6418653d7a4220c329eac13f023d4f4e21f82290fe54f46237846d279f19841b453cd8b3212ea9e5d32305014f2603c843aa78f04ec08d539d865a1b226b9c5e9253e10146b9932ca5d3089c14b83109ae706342854bad876a13942644b859ae6106a5bbc5c50cae1aba28ec09f018911269ce8bad0a3a11249dc8bc9278e2e845e3863525d22ddc32f8b85178a17a433293caa78f2f1c28e844927722f249ce865f278d4e765e393c91742147422493b917924e745e28665175a111c5c292e90bd22ddc9e5c6b3102e1b448e753c9978e147422493b917924e749e3cbc50cca2e145d6851d08924ee45e485e924fa1acc5bb881b10321e143cb84e7035e0eb487d85210a4612342008b9507f6062495953c5828e0212974c3b525d14efe26f8520a73b14745d684490cf615ac47188e1093e1a7c9cf937189d214825d6cbad08924e749b6c3b526e12eb628e844917422eb49dc8bc9170a17a45e3936d09a247ec35985c50cca2edc2af8bc4a77319fc2fa86c0a5b74764259858d0b224b6c3575293a3d21ada284c1870a11475e94984868ac71ecc3d886d12392475a224cb850ac62f242248bc70c9e17a432f8661178a2edc332930f8b8a4a969d886b288932f1c22493bf170a) (ReplayFast.packedGroup 6 0x594604181f8ac9f176c333854eac9b199c345564b8bbe180ab06c6730a560eb41ba960d0dc958a62959628ac931c9436752fb805a00bc97d5647845e08b401843d5880e0f52b22cb530fdd590e2e4853aac8314ac2f287d6ac7f17943e8435d805e0d74b05563d853e00c2b1dc4b92c73166418756378bbe58c2b1ac1f505b55816b0291c49dfb3bfc1e58efcac67020403f8586ac63101c300562f8426099ab16c761097258ae2ca9300ac5319cc98056278f4a1eac98092690b2e0c4ab12c15525dd47062fc832f2381588e016815aac4304040ad4f01a2f20f34780522d8ba648b2b0fc0e5016d58762e787d6ab2f03e4acb561b8f7e181ab0cc7490fe9585e2ce85ab07cd58561aa83e6ac27178430154a383ea528a90cd21909854b0613492c104e1584601480c0ac1f07bc133539387d20fb402083b28aa317941ba93930aa1476e10a91db0a9158363cd848aac171524a8281ceac132d4c2a84437a4e610fc21b56078fa21f7ab02c221072e161ab01c7310e9d58060fa95ed05c60b6c016813d02394bb614c8155087e3a749ec5235a38a0e5c9769235099114f62e286570a7957fe26f95fdabf2544426284c7089e57ee1dd8030abf311341dc84c2a433191c2dc442988524862afbc64b098557d635492d525c557ce33c86c2abe34ec4739c8050b2639caaf7c1550d721adc2c985910c464bbaaf6d579238957ae3549267241d57a632d95e2a6af0ea42699356abcf089413b95e5a3e608dc3958810a7634ec435a531d885a4c723aec75d296552fe14b94beabc70bac335868aa80717b4a014113808e044aa2ac12d28a952be2bc94aeabbb16fcaee5551870a5542057c203015d527e097949e8adb18fc2b653b38ce64eca404c5c1101147fe33891feab331994acc54c98bd25322a48c3a3292117ee33a85faa6bb0e649ae53c189ce4f029a0c6612681577e2fa95deab8704bcae1554d825e55322aac2150aa957860968106a8b30884a2c540b8cfa502aac1c21b2b0551ae10d946aa9370e84a4d555b8292556a1f1c0dd07c5558609c9560ab030884ac05445873a5112abfc2152afd543e28d950eaa0316f4a804553872e154a3f7c5e50fdd518e0649462a89f033ca27544d81b65132a24c13d28914fc62df93f0a69319849a447878cda1e1a3edc66d0fb50df6022837c8d9319fc364533587264cd219cc5a1067147fe18d91ff25cd577e33f9506abbb4ec4a7a55db8cf24ab2aecc7670621575e2c4858f28b95756341855aaba718f426452f9843a4be2a3ed47d06d157461c780db0d99573e1c9837eab070e74ac155cd808e04ac36f55cb845e098c99e55c981c64e0a3b5c1370dbd002601c876b0dbe00241ac55c781c24e9aae2c5fd0501570e152810aa47f48fc0d255c18dda1eb2adfc5fd086956f61df8432a76f4edc2be55bb8a8e5332adcc73b0e2551de0739476a40f087c90355b7814a028c2dc55b581d6087c30a8290ab6700bc0e955b181c610ca3afc5d30b710b0614c875f058156be12a80e110010f561d383d4ab5b18d431e869ea91b0e4c1bd426f80fa5232133c26f0b5a099a127c5e1049d56ae310859aab5314ac2ed87d0ab4f207c35c55a589f2131aa5dd4bb0e16207c90455a38b7a14eaad0c0df2705567e07e942f0991567631b82dcab3716fca5955998ca24a9238ec1250e39565e09e82c7023556569239574a8ef0f7c05b4101820251daac8c0892b21564e2be91f58baa47d2ac8c0c90159563e01c838b257556362fe8430ab1700b41bc558988560da2ac3c02501814e8e9d1868eab0b038c06047058a26185a08cc1190e0a0dda2aac55503f217cc2c255838a8e160aac0c14b0d3a0c22abfc55703f555f62ab8380aaf70e4c1bc5579872e0de2abbc0d5079a02b2abac08b015955ce1108084aae3138cab7c447099155b606f80c0aad7138c2795569a94e047216ac2cf05aa1932ab3c39506f1559638781a4aac70f2c1ac556181ea0472aafc6810d89557622384c4aab70e7c28d84aaaab3005c00f8084837706ec1505557802a0074042549da93a042aaaac3d10159554ea5394a0aa1f0e7ca87434d869a0da2aa8c04b068e1dcaaa7c2210b0531ee5fe8c7b09a632a2a34c12d28d1542e04c809b0b71515601a81a50e1e1c4435386df000a041aa22c54706d1083e107950a8dc300d43704777827e50ba1f1c3e328a909661ac876d0eed095612a82590b7102be057946f2889553607882a50211552e03f80810aae1612aa4c3970aae4cd2aa3c0490dba1d6c17840fd81fa0472aa2c0f924ad550e21c84330ba60fbaaa0c39126b9481e0759206aa7f1ee43e3545f809e0144a2f553d81963542a9dc6ff020d54ce06e9532aa73034404580aaaa6f14c429b8216aa6b034406c8d16a8eb1b7c36d86eb0d4e51d2a99c095017d54c61ca9520aa5f18549cd552d8fae1d8c1884da99b6636a41528d62aa57012c0238d8eaa53035c9264e599baa140472c55278746160aa92c5990971548e298853703a95486299853506f5547e74d8e950a0a37921edc3db2a3b0e641b4551b83f609a2715c3f31c5554663d592690619545e1d086152a2b03ac21c551182b2055c01852298bba199435a437d808e0df47a1479f8f3e125a6afc59d0b4a09b21bec04b00923e8c7bc855700923de4027922905ae0b440248f790096)) (q (ReplayFast.packedGroup 6 0x5e9611291d0af4708a4b2c57a1870e1082bcfd62709754dae213936aac2b1334b0a52df8bd20e9c3eb876310364b7ab04d609091547f60a791fcaf3b177435c424f844a09dc127579ba41a2bd2bccc117242d5b8e33896e290074a849008802af2f17cc9165795865a39fabc9c2d30ab558d631b862f2c695e4630885b88fd307643f4578f83c20c8c89d578d8be2533aba0c6350c5e13bcba094ceaf170e842c157898ba62862bc3c5df0bc22b0abc2c49f2f07197c34f5781831a3ecabbfc5bf25495df61ca837aaef717a4952577988d605c42385429899e49aca1486b70f52188c983562186565a429f6d2cd0a154de6adb9620a4ef50d438e47b78f6e49dc9f686b90f5218642c49378aeef045c8365775804a0472bb9c0f92ee302740ad576f821e11b2bb6c3f320cd5dae330836707d25414214576989a61ab2bb3c42707d15d96195955eaae70e84ab957639f6a06248375761888e136c261575f85fe19f434f575d893e1492badc6650d655d662688b76aeaf07041505273a88e49cabaac78507fd59ae1da966aa7534dcc21f93a8aea7124491e5751887e4a2231cc53d0c722ddaba7c355020a11cab9ac5d32e695d3607786e0ae970ea43eb47a386421e8ab54c5312d510d762ea835ca45b1a8c9165341a6824f0633093c0addf19bcb77566b9e9e59aaa10c5c9284151661d19458aa8f00dcaa347eb8b9250840e387eaae9304b437056c3a6d213bcb6151e185324782ba3c4ef0b3a168cba2d4cf0c7a130aba1d6df14455b0e2f8920d065a0a24957867f2d860e84ad8574189be5cfe2d584c2ae7b4f84b9dd2710ec95ce650a96d9162d5cde1cf8432ae6b109c30b45978f4a1eac98092690b2e0c42b97c0812e5d4eae21384eb27555cce93d92d0ae63177c62b56df8b9a5b7ab80c0790865534eb8094d32e555cbe03c8434ae5b1ecc283572b8bbe102c30057298bb61802aecc2272bb15c9e36b8252aa4b0c64a9247c185321f02b92c22906155c8e1a58368a83f479c93d941eae4345fc8bd850321a55c7e218918eae3b102c303571b8bba1802b8cc5c114415c5e2f4961cae2b102c60b54e1880a5382b89c3a7185d49fe271955c86cb1984239846f06ca49fab88c46f08e612741b4436186c20e8c236541fa83e12ea0dbc1b728d5596e2e5965aae0b14a42e39704ae1f088418453c1a7824db2b86c36908e55c2e1d484cf259d5c268f38c68ae0f16ac1f757058bd608a43eb56d98ca60a6417581c7297e5b643b044b18c4e12c4b81c2270b861f5ab80c6530d112f5e205841117ad5bfe2088b12adfb0e6c23956fb844e2782b7ac11718bd59c61aa8472abdf57bc18d82990cd659c43d796f513ee578e32a95e2adf3124428355ef98d249a440f920e8f471e8c8f495ee8b2349a440f87650f5210fc35a859109755bb621396ecadef17cc13556f58cd61944b7156f38802185ab78c5e9164947fe11391feaddf17a435a56eb8bd65baab71c2990636575c35496e32dc947fe2ee91feaddb174c95756eb8bd22b02b74c4eb084e148aa15c27728550ede05983b707d9502605d9408a85b0baca1656e7ac3a206ab72d5d727615b8e402859324024b9ab70c2292db958b686981891f0d56961da84e52b49549614c81552d6658b4a9256ddadba0c2ab6fd3e92dbb4b5435756db8b5609aaaeec5dd2bb9599e090929b2ccd5b663a182aaacd7174cb3556d58b3a5b52b6bc5bf0d5d5b56a4283ef073210e2b5dc3230a565aea10ec21d24715b4e03c8290ada3010401d83eead9f5a5491456cd844e47fab65c31906422ecab04d6090f315b269b092672699504e8f386d128260c2aae8c6cb2ba15b1e3e293170fd95b162f996c384ce08549c856c18bd24ec2b5fd4612b920fb2b5ec3a108655aee0f09402aa4b5494189561d874e5872b5cc21503f95ade0f0964ead6b16642ca8e9d23f15ace18c829902aa589ab58c66525615abe2ee9272ad5b172437256ab863a477ab54c5330af948ae2de8277284208de9158236ad4f0a5c15756a584e60b941a256a3864252fa957c289255d5a8614b866528bb0c7c2f5822928b95a7e29585e329a15a7605c8270ad370c44b4cd2010f755a5e0aa94152c4e1d84b1584baad2b205c8f394bead270bf40d38344acb30eb4b2c56918d025a3e27986c4ad1b0a24133568b83de0b6ab44c64b2c7a0ee426555fbabf257ec261568782b20eec265568583de4b02b41c5e90d6558fe295963ea64b089c2e69324abe30c8414b95d72be252ca7c7c31d01763e3a9f2c29727ca52cab40c4f3238159fe18e875cacfb089c18e827727cd59ee340832b1cfd509618e9424acf3301461d8407196d59deb3b8b18ac7b0a74b1e5677968e101c5915675844e57d2b30d1e72cc2474285fc5b7099140ee2038c209efb42fc81d81891ef959ce2ee85bf276159c63b0881923d948c62159230acdf1774acc566da1ea3ebc0c49068ac8f1a04361444f876a13945d692c7089a113cb2385b8acd701dc020803b00e2550ca2150d99f22412c0c490d8ac37102c2ef961aacd3010401f8548accf113c5d65665884e174c26e9663876a0fb2a0cc52b28311d1e3a38810acc3165c314830aacbf1db43c6565d8cba582aa13c677284d596e1d387d69f63063c7d856598bda1f5ab2bc1e50e461c4ab2ac05100a6156ab29c5db0c05) (q (ReplayFast.packedGroup 6 0x18cca64c39b08dd002e00595e0a7eb1a7c1d192c2a7e708441a252ff863a2be292bc3a30b0148ae1cf8438a3bb089491551d587425f6285fc39f25fd42de8999169046a3c72782c5bf23f53bfe85b8ee3046a431a777d0f9237614148da4cdba2c244ac11a8f1483e700bc0f9837a99b3140c28091b0999f15fc2d487ee998b15e4a7b4cb5a36e46b41f98fb4993301ac03795db09553206268972d24f61b44983861d1f4131be1d394c8989b1994a6d8c158bd25d6a5e2d1d520bd2d862fa867f2ca92bd62e697a489af570426b4a6d872a562c92b47559dde3c1477f82c5042607da008c12f05f21d543538719021200440e649b1926e24d401849af89b655723ccc321283a47a491947338cfa1f9229ec47d20dd124e15b81e6881303d49f943ab8b6e1694b684251841a54a2089cb611932044c66d8cd9064232d4271881723ce1b4412892bd029e4772128cc4d04a213f460a843107550ebe27e8405086246ba0eed2c52c06094a0edc2992f31044e0898af518de1f745e28299063231340ed81d9258a1d3c5a98ae103b9076e6268b611932044c57a81db01720ebc0a784e316c2326419685f90d8609c431e90be875f09445b08c9902262bd42fc8c6f0fba2f1408b93f505320c641d792e504e2333c11185a50a560dd42f2831314da1d8c3b087652c3a1e5c3848c150912065c27087e70a0246aa1d7c113065a2bd20edcc8103b50eae20284d52369076e626811303b617940eecccf0cfe5e6a0edc11315ea31bc3ee8bc5022e0a6418c9217029e31349718b61193209443b18785265a4af460a411383b61d843cb93150ec61e14398831d045209444d889af18de0eac62685ed01764f9c9f08253182a07640ee8ccf0bea4b942ad836b02264fd41958bc4822708141288c6f0ec21e5c3b187851c1a2d8464c89b1135e044c0da934119b214f466241dd840a02ec2f6867306ea077408943ab8d0219fc5e28ccf03c2498a0edc1db0f822f120edc1db2f66333a0edc251189a076c3cc878527c20eac60a41db989a08a418e96f303b60774be6873327ce02ec12885e70a5626c44d78c6f0ce60dd40898781075630541d391d10b9633621d5c31d04522d8464c92bd029e0c3a089c3fd07fe102420683af0756044c24584890886124cae857cd989a02ec12885e7135e1c249388c6f0ce60dd41fe83ff081210341d783ab0226066c2828488ade7313405d85e704a61cbc9328ae118dd5a760ec969cac7304f4a1755aba8b6206a5b0ca6d16c2336412884d127fe201490092a1044e5f02261d639242509461288a5509861e8c64c4251989a31bc52a84c319320eb466d8251178a0a6418c8155087e12ec3d5926923f232061138a6c84a30cac640424b84a2164c1254e258a6e07fc712424d8bce09329f1c227063e4d862f58e8ca0bb4a8431392889f43134c9b044c389be130c66d8c6f189a0c8453697e116c1130e2618c4d0b5613bca6793b90c7a1a046378ccf238613145e283752536045c82e44c389de57e426184c70c7a31bca6793b9189a17e4667838106ea2bd4626938b1f413206358868119021e9c3c28c6f189a1f7436286c325ca2bd427785d9199e32641ba80bb075a0ffa931c31927c5494e1d6975126a60ffa65dc1851f2532e6a1f8344996b4a7c6264591887e1644a0f8313102e164c35a4caf83c22b843e391e70f81320666d8c810d8a13bc0aa8c989903336c36284ef18de32649298c4c98730cb497b4c03852e1964b6e4baf8cde1ad25a4c61f0d510b0608b82c095c319cc9314a5599725f6c64084e315c2053c5d78a5525e649a440897cc95c32d2465d8c390b560e942d18baf2f9e49c452a8227297e1d8c934873118062b8405d85ed27ce50ac1fd82732de632d2601c81f2fb632041da8c030b9630e41d297d12cb656ac29586b5195d32eebed956f19012ebe1908baf19755f9e96386a3098a13241dc83bb09f258f4340864caceb1734b3a57e583e65752bf1c67523c15f86a5f97dfa3d25bbabedd7db19715f7611493e723a6472a059c0b307dd4a0629485c525024c6abedca550b9a089c5a482970cb2055436cc6d906214816313861b0c4218a490257a784525e9abecc5330a62160aa2dce0d28413a3674697d90c3e516abecc6b50c323a32bebd2e503f15f562df86a8afa7171c32b84d30d5d5ab629482272d595f462f485e5195f32ec9af8caeaf9f295465c880f2f9b47cc5a457cb8ab60d3cabc424d862e1f040f091d304995f262df875caf8f0d7c23952638bca498abe2c3ad096d5f0e10a82d8abaf0d7cb054e73abae5b9473986a8975f0c7418c8ae10fba2eba39cd2d52e491b0627986c083933e1c821818921a5001e104827d0e721c6c36f800703915f060aa940f0c5612d2bdfc43f27695ef697992d526355eee0aa83ad2f461d8c3d397b9af765052383c31d02aa0eb40cc87070ec61e9cbdc57bb8c5612ea383c1a1017617b41d6831d045214a439887852f465eac9f3825327b616f410284092a5106660aa83ad03321c1c93d91e72f7312ec3159232a9ab19a41ba85e529a95ede402931aa49719a492557ab8a525eaabdac5d3084e13761da84dd07cd5ece19592e4af6357bc5c457afabde2f02bd6d5ef178d5eae2e48f60a57304cc0d292b905e15ea6a888baca3df0c848f75267a4ce1ae2bd3c31d061d) (ReplayFast.packedGroup 6 0xd5e1ab859f255e08548ea435785122f246d9832906ae0d125e4c2ff2a3d2e6e0c48d3291e334dc3fcc183030a34ba13ac7f9063209d2477c5a70b620134028827091db08d4a6b48eb8c0649b4bea427584ea2c4413a88ed154223ac5e78a0f044a09cc29895e5177923b6475828911d6360c6d696a891d709d43fc83150a6614dc47581ff2bc22a82475c7f9062a09d42d385b11b6609a23fccda91b6e38a46c1863b04ea23c42d3859f179e23ac30b87f916fa10ac99594ae8ff309d431d86331b0615ec34f88ed11e2169c2cf86170ff22ecc2998bc31736333c5c548eb84ea14c46d48db71c5218ec3198d830d3e0e8c342853311d623bc5e485810402493499892492f0a2eca924ce491cba379474a80d702661054924533184ea14cc5e185db0a622ef42e2840129ca4c6a926c3371ce138a6b548e71066e09d46d48bcd1b6e169c2cf85fd0c2e36cc8ea820104364cc413a8531177a194c47588ef1b06392472e8e0b1c52379474d80d702662f3c2e2931b101a383429d838d2a8e071c926533184ea14cc6d48bc30cce14c45de8653091a1a243fb86d126362f3a6d4cda91b6f0cd47384dad8c7614c4299863327e936a62d885a72fee09d46d48db304d536a6bfb8da91b6e16c42d393311b0609d432385310c6627e45ab88c105321734113865727d25b743b184cd1c1a574429d8b4106aa055423984091b5936de6d48b6a9a6f35ec0c78d369b5b5ff46db82611b595ff601e85370a6a027407b80309bf716fc2e28cc89b5314c4c0097ff2ffa14dc0ea82950b62169cbfb933104ea36cc134833727ae600c6d4807700ea01046fd980523a936a6ae8817f0a6e14d4a8895d102fa36a29ebc15509a24f5abffd7ff19556016298859f0a6601d42d985809b5314c429b81d51b0636a40c0815509c6600ac00d8070b62169cbfb82751b6609ac2988d832662167c299857d255e60048ea80c1270601d403f8025023636b40aa9804b00f360c31d9784b00b600c26f95d0b0072934a218c8eaffb3334a218a76afef5fdc4f1853115d6510c5454db38a6614dc10a81fa9b5b36b46bb82b71b655fde14c85330a625c943b1926916a620443f68cc32636335aaf0ce29300a39c21edc5310a6a0f6aa8fc5330a6e54326c1d7fd0d3a14c42998d8327360e84a8f83412a5f13a42924d839b0654bcbfb4d83affa1a7429982750a6e08840fd95e13006601c13a8533009e23c44d6889503c2258c7108d8308fa3872c03d7fd060e547c2d3859f0c2e10bca5758038b4e14cc13a8537044207ec2d8833304d160062d385b10b3e0a2c13580e30c2d547e199951eafff510c52c551f8b4e547c2d8853304ea14dc11081fb067e09a2a97c5310a660e84a97551f8a6609d429b822103f60ccca9198012a3e600cbff98071ce15ffe2988aeb2ffe382ac03c5310a660e849cd8615300b090472458038a6609d429b822103f638a2c00c2750a6632cc5728bb303c20c5c70b551faffa1a741a0951eafff2a2c0e389e2affb14cc13a82210a62160c0408308ad331cac11d5443a8425a64a5f4dfb8b5e14c42cf803b1336217c4609443038e37ec48e57fb87465e6e10f97d89bf7380468183cd1bf509d613a82212f360bfc8ea97f78b4e167c19f8616afeb1b4498d57cf8a6214cc11097ceafd3169c2cf8616af9f0e742c157a98f3a32f2a01ccff1ba208d46e54da59aee34cc0c48da4a5ef08540fc4d49a8421da440591f291870e8cbec452780fa01ecbec4357a8be18ec324852684eb517cbcd863b0c9209d41ab83370a4f0b7416d813b0a4d0d5e31d864906ae0cf416d45278b4e14c42cf85330c2e0e840748215295e160a13ad7f504ea230cbcd97e928be0d1418a83290cb217342938531052e089ca5f96dd0ec61334706942113362bacae88c8f2f46310a461c2752fea548c2988ccd2f9e50846e587bb24025f3213acb6b2fea548c13a48bf9c5e37cc11a8d0e8e0f082c1068dee86af14cc29b97f684eb09d4bcd835725ee2a2a1abc6490c760b6c11e96d084eb089c461853316be230445f853116ae1734a2f979b0b4e191c2cf85370a6a0c5419a83290c2e2a2c1d085e704ea2d341ab8b2116561c1cbd48b4086af14c45ab86571182149c26a86af101a1f5c1d48b4109c6574213aca8b0a622d5c2e6979b0562149c29a842726aa2cac1b48b210176500c6a48d371a8634ec69f820706ae04cc13a9546afeb5fd44fc57f986aa11c2bfaca772f3618ec32485330a6e5fd418a82db068a5fde146828903f15fd6a2f979b0a4e14c42998a6310be29ac2e297f313c6179c8ef82290ec6300c3eb84cd2ba229341d68a34afe70ca497b57f1841a035c14057ef87be0da2bf6c5cb09aa1ab2bf5c4bd09ed5fa631d8649051a0a24943833505b5562602085310a6a0e64ac48300a67305b40ae9338afb7133c65157d184ee2bfabe7cccd038e29dabcdd79b05fe5aa2be6c297297e089c0c38310af4b0a94a4f579b8c7614cc298857d2f0a13e4751523fa47e02b2bccc0370416371a3ced79909a21e72bcccc8509aa2fea059c5af0b3e02ca1f8c3a307e1574629b85352ba15d6e14b82aaae5b382c72482351a495bce7058e5d054a35c2b68c215250d583629885332c0701f403d8580abc314cc29a8380aba3544496355c182ca04340bc9338ab1710fcb06555d8c8e))))) (q (q (q (ReplayFast.packedGroup 6 0x36406b8e3a8933035c0d243b781a251a4a1a9574820739f41ab839b0b3e116c23194c90b5e040c6b583ec842f39f41ab84631ae1040e0b380e51cfa4fd41ab846307360b8c02086470c92085c37a804d012a49d44778102842f059c73e835708c60b8c10b8d6328c20eda10bc0e50932059c07285370a62085c73e93f506ae0e6c1718041102a4be43fc8707030a35dc73e835701ca01041cd88ef827e211e10f80848e0f0b8c0968e7d06ae0e6c6a18d331aa234ec10595211a9a012c1c387068ff30b8c08887f8902b0b8c02788150ff31fe45cd481585c634bc0c28d768fe30e1c95d475782161a9cab2435786ae578473e473dab2a1b6a383c0f10dc11bde11092848ddf013c936435785c639f402086470a6214cc29a8633073a0da4237810f077e548c37793f502c602d467a83572fb21604912804f009a010c02886850bfa348437a86f71d1e38147418d551c420e1c01b83f328951bde3f88dbd03063642377c6470a6a39f429895230c6611bc086810f073a0da417185af0b3e0fb437b8d6b1a56342c3778e3f1c8237bc09a85010e0e36cc39e82031c211c1ea918e7d073a167c298853506d216bc1f68d6b1bde14cc383939b1a36109c4bf88ad038e211a39ec39d1ad638fc2998db3023638446c380492486341c71b47079cfa0e742cf85310a6a0da42d783ed1ad60b8c695810d077e010429b945f0062021c91f46ef9a160b8c73e839d0b3e14c429a83690b5e0fb46b58d2b0c8e548c319846f021a0efc08780410a6e1c1c40a804f023600c404380ad0dd61bbc92387570e7a1c3c68d88ef2a463a6c68a82351c15346e1ce85310a664e6cac497ce9a2b571415885310a6615f4342819f034a0bdc72c48159cfa01041ce85310a6a0da4323863308de043ca91859f0b5e0fb43838d0b05c635ac69586f7077e14cc6909243102a3a6a383cd6b0a6214cc1008707041208142c08df3246237aa40ad52b102a08d47038d7f1bfe14046834815aa5620540588389248e3a1c38785010349342e1718e7d073a167c298853506d216bc1f68d1b1a3e14046854d078712341a685ce7d073a35ac68595231a06082437b8d149a6f0694adc827c9a2b0b8c09a8e7d073a35ac69585332486345402583891b8d34ae06b80d11a15348609a81271b29341e23e879e99f7012c0248e1c99eb020c036835691df04d40998e568def00dc0198d028deb0364a9e43b7830a34aa1abc0410c8e14c42cf85350c660da423783b7021a49d2171c2e306ae3792373c2212471126604a80c087b7169c298859f0a6615f4bcd861686af06bc6ae80df0c764e0c061920d06ae13dc751435789c64b1a171ce7d06ae126473e80b92a8e39f41ed816f05c6057c96342e38c8e0f6c319846f0dea4fd437b80510c8e18cc237851b0c76192419b82e311de0d0ca9194af1a42390c70486e7046a20a237bc6470c6602e4020863b0c9219040af933a8deb0e64074851b087201040278149198a12aa373c0b90b4e16c4299826d1c86090c71244998a66490c6ec83f31bb614c429a839906d20efc9fa8cff2b221bac37e83db0c8e18cc24c8d6708de060438e87771af5126693c93f519fe032401983990082118c6ef83890dce35ec23e95cd0256080424c86852fb11b9e05c804f2b810d5e73e853306ae1b9c9218dd88dcf39f429885350dee0e641ed93f506d20efca8f8d1501920224ac886e70de202f405c86470c6633d46c7804f1a6e11bc37a83371cc933d6ac886eb0dfa063c38e8dbb02ba35b237bce7d02e65572376c6ed01550d5e73e95d106ae5aa237ac0e90a3618ec18a832704ea39fc21c46f3824a5d321abc39d06ae03240668e1727ea35ac68543578a6214d41ce8369077e0d5c37586f52b22385c9fa8d6b1a161bdc05e80910de51bde11e82432da2341a1abc3570112024470b93f50de7057c67d4357817238546b485310a6a0e741b483bf008a02f437b86f30e7a491c0568e1727ea342c67a85fd04fe0d5c1028d0699eb1bf4298839d0a6616049cd82010436343c68180372b861dac67a84631a35385e0b98d169c2b0e746b595469ad308f4b688d691c3e090c1248e3b067a39a26b4c23d2da20e749fa8d6b1ad200cc68382431a1535ae29885332bc935a66b5823d2da21bf40228e11048a385c19d8e15041a1dac71084631ad2570ca918dea9ad71bf4022824304925fbc30a8e311ad60cec7174d6b8dfa14c429b82070ed638fc2318d6b2b8607546f7476b87121daabf7c531073a18ec29986330b0215f49cd92c3043638bc6f795c31ad6118c34f56a98a6214cc29a8ddb07324fd41b48cff077e022406480ad0dce1bc405e823d2da237341218dd12bcb185496155d1aba23792af0c5310a6a0e742768368aba339f405c84012a8f05ccaa3555d8172551e0bb9546a993191c29885350c6653241b455478b5e14c42cf853507da0da4037955d1a6f043469b551f8a66490aa57c63b0b4e1b0c27853f58a6214d41cc97eea67305545fc4c7d98fa2ffc2698cb0a6630514943c39f095549b607a92748e4704a415b81e305ee1c8c3ac524d81ea5282924c21104ae4a1a8eac08b01a602aa714c70f0d4e570a6dbc089015536b61e780b09b53088434e91d49b0702fc012811a83c7081c15b81e29a7f032c06b8d3e9a6f00f499c435786ae5b425e4c03d2b81) (ReplayFast.packedGroup 6 0x11c611982e1125209d44c286652d0610ee329803d0082206440b87af0da21a245bb848d099a11b2170c39114aa2454170840512710b8613a8391046629544df891505c225cc26a8b77101e1b5469d42e1a4fa24e2119c39104ea01c401d803f008201dc1708a551326245433085491abe16ec089843b0466215a170c39104ea01c401d803f00ee11c44be89051abe261431189830876194426688450bba0b841398cdb080e24a2238c275072201c401f804100ee2e6c33085491abe188c2dd843b099a11c448c8835122219449c3880523925ac2238c03b007e01046b48471136a08ce2ee84111e2a44ac8ce8e930c020f1c119960688e3199401e80410ca24f7c40588050f5e4a84344924b091a11c421e8447260e25126b4c85b10a64f7c2ee8cf5882253925cdc3911216265c9ef8805239209d460a892c875726fc01f91f51326171452a80710076010403b89390df625cc2708cf4872309d401f91f500ea01dc1c885f3173629544c989bf1272171437d89732fb20eaa5cdc03f23ea01045cd88ef0ca2199401e8d690d1212342368d6b099a13844b491fb125935a632887f70da21abc2668d689ad700fc8fa88ef0ca200f4020846d099a1abc31c88052392305441d8d67838e227a5cdc99710b624f460a87c990363834a1088ba872301dc038803b008213b44bf4275807e01d403b8b9b0f9209d41c8891d1aa347d42c3462380e600f402080771a410e465cd82750f92270c4e4865100ea01dc6b389790752134c7d0880b100a1ebc9508d5117361f244e18651007a0104259843d0c460e426b3cb9b04ea1f244e189c90ca226ec6b396d7101a1efc2e096371281359e223803d008201d403b84cd08e63546330858684eb2e6c2f98d5f133623044e48d6704ea24746a884d312f109d6266827507563d3c4bc84d1131135a6039803d008201dc2368f4f0955359e5cd8d5f1336217c9ff8d63a8b620326afc03f008219842e88548875713841d5922c9aa32e6c4e4885f007a00fc0208d5109b611b446081c71aaa35766ae911d225e0f3428991289abb00fc02083d1079e447c289911a9aab00ec01f80411dd23b9477583cb0a263b9a6a8cb9b13121f246a88405128135464e1898927be203c36a898909aa34ee01e80410a0e123469d47c9807a010432f87c9173625e44b087f9131235546a8891c9aab2e6c01f91f5133625e43fc89c90b8a2624460865b12c253c44a04d51899e4dcc3d4880f1182217c9ff89c89a8714a49884d3f892219a43464d3b89c611b2699c5bb0b8a16fcb3489909a5700f402087c89a4312ac2364d158b7e1ab25cdcb9b1a2a48325cdcd2b09da13a427184cd173532062088c8097372e6c48089652436172c4b98841114e19449ef96df044e0a5c402880f11a65b7490086d52cf60c444b88187257d2e6e6908155173534be0c381851f19348690d8d209737484469287a9101e50c490d8b9b122934ae27684e3099a25d448c83a910b622ec14b81552bb24b3a692d2cf0b325f025cdc6511735348652a8965130a24140aa86510b964d5a68fc18f2059346e32584729a2b00f40208d0f8c5e18f42394d0ba0ea50ec81044b582aa546425a4d07a98a1e92681c117298933d61da954307d12e6e9ef9387106925fe21c83e891df17142e6884a906f1944a7747f989d24a5a2accd5f255d08de11b942087234ef4238437b85fe0d1212ec321052e5b920fec651239e1aacbea8901099a3d3c4b841f38092525481b81f303fa174c2ea839083fb07cca4a825d0ba207f42ac9065009240dc0f9825d0ba2074481a837b1d9a0f3441b82350c2240f22acc1f30c1e09760228f41292a097483283e381c648ea12ec3e306f63b3412e81f3008a3d040249037042a15042a19055206a0f3441b82350ff240f21f1c049206e52541c8c215072e155c2c0425d84ba0dec766425d84ba01147a08049206e095c81e8235041e40d21bdc0451e8207cc02a805b00b20f8c0bf817302f24194835902d1f82140ca2a425d808a3d04024903704ae40f411e800300b2535ca308ecc83fb41540fcc3912e4507ce0228f41009240dca4a8d9b1b3207cc12e82632a9216e20f9c37b00f6012481b949503e6155c0fe41f3808a3d041bd807b00fa012481b94951b3607cc022851d1e8107ce0f981f90ab2028605080c486f701147a08049206e52546cd88ef017e00a4013809f01421564b28837a91df01147a08049206e366c6cc95cb0181205612b82110ff3038414846f589d2521a1dbc5dd0b8a566210bc3b7042e0b8ca9a43b7819651846ae43578ce20a642c842e3874235aa10bcd2b28c234fa081c2e31cfa0d5c231845b0dea532410b83bf1a4a0edc08186eb0dfa1c746cf87771b89040e1718e7d06ae116c23194c9077e349408185310a6e50440ea972c8deb39f41ab845b1d3e39f49fa86f505c61c1e2818e948deb0b8c73e86f527ea040c6958217025a1c1cab282e31cfa0d5c231845b020634ac10b812d29920efc353800b0216343c15295231a051c1e1ab8da90de9002e92386a7001602b237ac3571cfa1bd434e97ce8deb1bd473e8357073614c429988150b02080410d92430e0e0b8c10b812d034a515438783870d4e1fe2383c2171ca638047148706902b040cbf447f9842e37fcae18e508e0f1bd41718217025a069237ac10305c6)) (q (ReplayFast.packedGroup 6 0x16ec30146fb879e4552372c623072222ec37296a1137d1b961c888bb0c461bec11285fd0bd600ec01f8041109614a42e481c70b663bb489085d312320f1c1e886e52262138c3d4895d25a225d2381c29728b91bee1c8885a8c470e440fe888e8b3716fc2ee822706423a321e2c66527610eae18f870287230eac1c884cd078a5abc0fe886f1146196448596d6878b16fc945439187220f1431143c989aa10448da43c5878a00f4020846d091a0e441d5865f08e6111c1e496af129232044a243c9903a49ac36a94b112c90f161c883ab0b7e00f402083c5120a0f2432f847311fa111cb578901102e134436886ac87930e4431143c587220eac2fe80710076010403b897e87230eac2fe803f00ea01dc27492971aa213a41c892970756177448a865111e90e461d583c50722193cbea4391878a0eac2df85dd1ace0f241c897d50ca21fe44b943c99ace5da44a243c5900a47243fc83c512b24d3449c43c5900a4724b5883ab875622cc32c88d28477172c29481c7047614fc1e293ff101a1ca446787d6878b0f141e896990b3508ee2e587bb0f861da43e8872b101608ec1e493fe8757357c37d83ab0b964c8441a48cf878e08ea41ac1fd10c2209c6a4887a8f0f199434646fb8cae196449643ab87561e1c41a883b1abe253446788ef0df5233e270966a8f0f0eac42946fb90821bec422470384524d821d5c787121a233c4a891f3100a47240fe83ab129a24544708866875747cc40291c907561c0c48a43aba3e620148e483ab182a19948f98805239207f4a0e886a92a324340fe932510c125362738f4e921b194432c88b68f0f243432b86590f0e24b66af88ae921b233c0fe85b30ba64c94433490b900a480446b48e18cca507246bc31f23bd234e42988cf83fa4c9444248a78aba1fb44d1484f8ba620d23e9c2971a851f2614a8d4286f70a24194837a8f0f2644488865d04e9153e4028549a40247248f74437ab564b2213ac03f008217542a441fd84ea10dc2a7895d0cde1f4c3e4854f04ea01040fe895d0cde1f4c40d87bf16a6197c01f8997109615242af85dd0b3a16942dd89a70c06233c3c347d383fa09d496486b3134e17742b289b48a9f07f432f8041007a153c427892d0b7e1f4c453844708e6133435648a78a9e24b42df81fd0a9e1f4c33e82ff2f0a1aa4356865911561344453484f8a9e4c6c3e9c275100a4724964884f0fa65abc41f47d383fa1594429454f84ea1f4c2a792c912a24d34498454f808207f43e985cd0cbe09d401f881b102e2d4c3df86d123e6228c458866f0bc64c6c457856f0a9222cc2ce85a50a9e180c467c1d904e60ca413447d383fa09d42b2855f0fa6205c36891f3263622ba3e9c7d31a9222ccb5788a28fa72644b57894c886f10dc3e981fd0cbe09d401f88db11ce233c8fa856f118e238469985dd2d5e0e4440d88d30f7e359c300841111ad212e4cb856f13691f4e0fe843704ea1f4c4cb856f136a47fc42d47d3886e1f4c496884b04ea17740fe865f007e47d42af883f106a0e4442084471ace242c422881d08221b54486492d83fa212c2b788528fa710dc3e9881704ea2e6c2f481fd1216157c4964b9ba41209d23e9d70904e91bce02386f288771964952443788761f4c0fe82750cbe4a5c6b384cd09ce2ddc4ba895d12320ea421b85dd0bc626d42b289a68fa710ec0fe8275007a010432f87d3119e235c3378b9b08e610f422388d311ce195c96d4b9b8fa613345bb88e68fa71f4c98d89848fa72e6c40c88170f2e4c6c0fe865f007a01043e9895d24f609d49b9891909da19c401e8041256611b25cdd20f04e911c632b9362887709d421d8671100a47244858471256209d440291c912aa4d3449a490b84ea19c435992c90bd224c2238c56503f910ee40291c904ea233c9a688ca85c3214c2b2884e84671774bbf41fd807a010411982e1121607f4330843b1176265c0e3847109d235542364471807a00fc02084e91aba11b221dc90b05c2173c0fe864f08761aa440291c90cc209d423885e9074e4d344a68227250111c613a801b2bde232caf692c9126107f621d81fd117619540fe843b117608cc6b3897505c20ea448585cf1ace25d44ae843f04ea199400d95ef044e0a5c473969f2bda269a0fec2331ace10ec170847103fa08cc6b3890b04ea10ec40688051c1a4724453942112d25ac46af897088e309d43288665007a01047d0880b0f5e11c4344490b85c208cc13a8b9b0cc2216c6b3890b1081359e01e8041088e136c2394b9b84ea10ec332884b173620ec9a6883e9a77111c26d84c8921749f441d4471891a13a4236443b846613a41708275007a01044ac843b132619846af89bf08e6044c22385dd072225ca21dc9bf05c2171c13a865712b219bcbbd893887230ea4269843685c308cc01f807500ee0b8421d891485c308cc13a839108e2242c3308d5f123234cc48886510bba23d426684db05c2240247ac665007a0104236848d11fa49cc3444471807e01d403b843ba3ea10ea1c8c23300ea01dc29c83910877139c7a7858687230e444028835123247cc44e439191fa09d48e4934d11e90b868fd88f4846709d41c8823305c21994238891908761c0e60a88f485570bac14a82aa8c73011c381447188e209d4170866504662e6c60a883b127a13546b38638973710ec3e4c7c910b5) (ReplayFast.packedGroup 6 0x1f8465a91bf124e134449f47e189ee014c0268cb512551f461ce83670b051d7e9b993530afd1d5609e80fd0586047a39ec01524151cae99b80c3018210e4219809f0be61d7a36dc0152ae51b06019873c8c0f16f42df8bba8c070e2c01c80d902661b6a2d4c03301921b3225cc07d00f616121e9c6690bbe0dd4170c54d0b520fe2154c0152b5a08849e2427585b2505c16e41fd8cbe11ba03bc0d12ae901d62de86690922534a039c5df0f7e58c2038c3a70bbe0fe2033c41126e64a843d896f880830a541758622807f1d9493487a9102212e42c686ac807b3d7485c8243217900ee00a8846803743347ae83f32195006601c83cd07161dca00bc1891d51005613a801525ca019c00c804100ea01dc2c085852be61674b2e4015807a019c01f807500ee00ec00a8d511231005615485bf002a0b84301801a802b01d40398275065600ec184801b05c20a5400b811b062a0aa400a807103fa02fc447888b296e16fc17584851f0e063c821403b80360b8414a8275065601cc00b811b062a0aa400a807103fa02fc03380770ff210e401d888f10d621dc32c85bf0816419c242818f1f550f1e32c96e0807701c403b80670ff210e413a867905c20aa401d8041078e0fa427093f90d810f1e01e801b0e562462170c27506560aa400d81fd11ce1f0c43142a980ce09d41708075055201dc2c042a9807a019c488803f23e900f601e8067126a0aa4208892900ee09d403a82e1078e161400d893d04ea0b84498852b0cb2006402086792cba167449086c3299e19cc18a832b124a4bb446543c780ce01dc03a8580855300f441d81fd007a21ac03389350bc224f42e5801b0cb201c403b83bf086a00ec0208075044a09dc1488ef522aa38e41e883c7250500f6038807700ce0efc21a81fd007600fc03a803d110a101c1488cdb104d00f63e885cf044a0f4c1d382750036019c01e8407136a47cc40696412772267a01ec07100ce07f403a829100ee0efc21a8015017e006c01d803d105e08d43aa8eb4807b173c112807100ce07f403a82910bda0e9c03b83bf086a006c01e803f1fd6441c71c82a923a258743f0880d0c0e1aa44da43d3905602ec1e947d180ce214c3e8885a905709d400d8067080e10144da89830cb213bc4aa935912e11d560fe803d0076006401f8ebf1dce3bd4152824504861d521e9c07100ce07f403a82910bda0e9c03b83bf086a005405f801b007a00ec01f80411f323ad47b98f2910563dfc1fd83d3046a0aa43c0937d10b520be033807100ee0efc21a801503fa02fc01f80bb1ee51f462e0801b0cb21f44354482b807601047cc83d11d691f4620385c10bda539213ac01b00ce09d40fe807100ee224c4e489bb1282178432c85bf0fa2262421c840b105e24744159362905f09d44e485bf03fa224c2f0803b00820fa426696d7105720343df882f0c0d1f4613a80671376250400d87d1101a202c3c287af105520be13b885e905709d44e4865903fa224c41584e709b624744bc840727b520ae13a803d00824a5c23689c312c2123433486888fa309d403389bb139216fca59801a8f8716fcb3f472b8b7e180e18b875c8b6706340ca901c87230a94853401b914607f44308275118201c400a801b00ee02fc44f82e106f24d1445842e183fa006400d80772f660de4aef406784ea01cc038807500ee019c301856f0b66174c17082b12cf61cac4e4885f133a2474112823b0bce15944d542e18c06019c32f85650b66174c2b787f91a560b841c888e7132e269c48c895d130a25d414a865b0fa10b860fe85650ba616ec2b7865905c21f0c43d886310fe219c437887710e614a414b87d08f87089441588db11ba1f0c463482b844a20ac4828901062e1344601482b844a20bc11d85e7105625b2417c96910570c5c2698c0285c317f441782e1109e20fc4228841052a14ac3e8c6752751180e13a86030fa259ec6af899a8fa3180c03387d104ea01cc038807500ee357c41a899c8fa31f44425882b1abe265a425c1fd1116264c3e09317114d20ae14a827503fa01cc038807500ee0bac3358d5f10f625a43e083170eca47843d4898d133a4ee44b593d712f91f466af88da8c07019c301882b2cf61cac3e888e6906b01cc01e804100ee34acba084e31a4120ae301872b00ce09d44e487d18b8a59fa395c27503fa224cb3d88628c07019c32d81fd052a180c44582eb0fd6209a301c07500e60ac418480670a721cac18b86028e571cac18b96d910b51cae175803f25ba17140fe82b1264e1d72033c82b04ea2304b3d80671176243445b889903fa21842e682250e5619ac45d81fd10c200f402087c105320c5c3b096dd125a133429490c908e5019e13a88c12cf622640fe8861117601c400a856f2bb616cc2b288af0ba6195c05f889d1056019cb6f84d511551f0e2f3823a8e57193c13a81fd118222ec430882b2cf6173411295f511311b96340832b0d850936114824c8c47196ca0646039326510c42b43918a5214ac4cb855d134d09d637281fd00e201d4148839104ea00fc885439187221b944da872b0c4509d61c886e5136a188c395839111760e4442d87c307221b944da86230bd607f4038803b008201d411285c3038e0a444cb91591df6391c32e860304ea1f8448c83c723a11f0e1c88623137e199438188ba8e5709dc42d4603acd2))) (q (q (ReplayFast.packedGroup 6 0x43841e88edc94330a5c14c8b10940b0a64580499b8822266a4f7c0e10109004610582a5002127662ee96f081bf037c0708344939356d46fb49c3809e014416c49bf804a0a824ddc051042a02124d5c22724b11aee05d86ba934f524c8db49a395be101c55b499b880e28a2148c07d01060a423cdc31916f91a96352879a92b300e401b80331dc9223e2e48e4490df19e498683330d3d21365088a1b0fde284a3fdc5e90d6a5bbc94686711725097e12f93370b711ede18e8a8a8f37283c18b89e28d4b0c7c18d89d08967163430e86a5096519d632c96e2832f29840cb8a63147219bc19086b7102e213c4f742bf864205543db424b87720eec01841b3a536413a0d8c1b3036224520cdc1b50406072ca33871c832f19d44ec824b1472066c52284ef149e28ac0cb8a5d0bbe0afc52f8491241a19fc52d8375276618743fd42bf8cea486c4ec41978cea27644d38a39057e2814125819b148a045c51584ef149e19dc2a583750fde333c3e68a1910de1c243cd8489091a124495e84e114be053c94d87e712b24c3418a81968337066c5304675909a296c15f8a0503c219d42f38a391456045c57083752c121f3c3158751111d213611e82bf140a21345158a390176045c1cb8379005200b406281211e85213615f8a05053208a42fa867f0ab6076415f8a05064628ac51c85ed01760772424c0c50186009c03d81f68e5f544c7bb42bf86564b94b3d857d0d020cac36185a70d420bfc15f81d905b60b6431b95530d3d0afe340832b0d8628ac2ec92e514b61f744ec8229063a02ec129872f24ca2b8451c424b84965d94502424ba772296c9b489d90bce078415f8a5f04964fea15fd36913b24ee452d81e10bce0afc94e824b94720c54114829904950afe9b489d92772296c52e96b716a61ff4af189ee8497266c0ee419b94560eb425689a313b217b405d819b149e13cc26892d124a61e9c1b583750e621e1452d93db0cfe17d42ad86c90816076418a8a5d04a6576c2c7883714bd066e51589a313b202ec2f683ad1092213427e89ab0f4e1e943d587310f0a4c543cb870b27b60ffc1c3836b06ea296c33f85f50ab60764bd98a050646045c33b93dd0496066c15f813701b626d61068dc6935710fc51583ad2769268e21f8a2b075a4ed44d187dd1409268e3d287971346297c334843f022e122c1ba89a7a6be296a4d1c5f9087e0eb433c95f30fba0c5450281550532045c33b84bb1a0e589a4cfc229063e0c3a4cec50b259a1ab24cdc0bb1455265e326846b06aa040a4c9c66924ca1ebca0c854d08ee1a22346c2eb0cd61a324c8c081279126362e084112e5126260aa93d8930b172ca63937293070c5c1e3497f8aca32524bed6fd08dd25e6341924292eb08d4a9c497381e25e924b8c3690cc211ba4b6c0d52ae9202629583751011239e473962e8d734d0434a93488c4b207435b881d0d72164c312876523f125ae35c85e918a525a6315830c92cb06a40a64961aa1602da4aec2772c25256682d850120b10f960198037007200d47f08ebb07ca3f724aac1ab034e2452490c6591241254632f849f129b19e434f49498732039c21a49459d9e3c6423e8f1292830e6421a493d885e4e5249cc6792f1924d608b91d7241124c62d59760925b0a549f74929902e1b44bea492585fe19f4bc248cb860e0c1446584290a49248601b80352d4d24769ef92cb27c11bbe8d283cd1e1d005600a86ee9233005485f4915802a3312488c0152fcd243600a976a86cb00541b2490b802a58f2482c0152bf5240600a9688889f005422748fd802a57fa214c015085123d600a95fc91df005498e48e7802a4be2470c0152a21237600a920691b70054a7b48d3802a52d2467c01526f5232e00a939e918f005499d48c1802a4ca2180c015060122ee00a8da0916f005497a43b3802a0eca459c015252922c600a9274806300540184085802a021237dc8b10df6457c1e691568df70f4437d48b19dee3bd41e58ef2915f4e5c50a48ab955a2a8c9cb8aa6914f08141069136814b02941de48a38c8e59c408146358c8e18f4321863528e5227e93397d4913b1f74beb4899a5a606540c6902e83b70c640ed43af877e0eba449c5e52b151fc602587f0911f0c8ca02400b81a2002a1e3c297078d1dae025876a8e47081c39145918cde1642445c31d2fb9066618e81988b7b16f4b1b48858ca65352038c40700e1019e2678066846f089c11b487f8cb25d6a43dc5ab2f9521de18b97e28213049408448738bba5e1a437c5d12f1107ce02381f290d70ca414181ed04cd219e18e969690c71f74b6148618b565b5242fc6832c011fae32d87ea90b71a8c90c4857807255421eac5c107a90426077810880330f3400486eb015a000c00780188fe303643f84853a1f6465c0c68fb4909f1b448f382972966163c185483fa0da3ecc0c490f8904f061479f47e1904e2734413898b12861f8441f891e90973cc41f990248fc321143f04847afea205a422c447108313e49bb483b9dbe43b41e690e2904f20ec41388a11082205c36891f310792106029920f28364b2449988cd238a21b241fc04d09aa10147d38053236a0fcc8d5483b927e22f4190929f102e479ca5f885c904f13e44134835826a04cc346482f879e3ac2415cec7079e414a413c053009a32d23fcc4ff21dd1f8627b8053009a) (ReplayFast.packedGroup 6 0x37aa522d1291e8a3ff24cdc21b2759257672b884d10af3d5c0c49018909b06140c18f428e532914394818503063cd2394cf5b031e40721a6c41522fe41b478c90028473268cb92876316a61efc4ae884c8153127c2798f39088e17f421884a30cbe19e4350885709c635ac451818108e616dc2d58fa101520d34361855f062a48346f789a31e1a08a48ef87630e522d4c4268277047121364cd884c9457409c7b1818f20f1215e24f84f30cf2138c6b585ab066e1b0a25ac43f0969209e8338fff1ad23c52369cfbb1456209c369445ba142060c83543eb90ae1174228845b07d6193242bc8a310ad3e5e26889849ecb40ac0ca8f649a4f00d46e34097812e02da2ebd1f5212e083c43d434f914636f4ab38661005200bc1a785d71a4d3d360df922287cf167c2d783e68767167c2d783ee86b70ecc1ad8f4c9e370e1c78d958f03123e5a6efc0471bbd3eee51590149f73052c1844fa1827e3e824f7c083291d087e10f89ee9867111cafc936d2e192f5e5eb8c3317ae101c5fe4fa18d4204749ea8681294d3a1e4598fa09c8b39147434395872a0dfa42bd47f07d11a4e1e588568d231a4430c86929f6f089ca964cc5844e33127d0c6612f8e00c2741d5591d053dfe2fc826a9ee7030404fc027013e546a7a9c5f927212c5e58f8b1709a22c627a8c8d9081623327a7c4531de60da27a6c03111660d4a7a5c4d109aa2fda7a3c68105b53d161529178924324847ea43919f9a0e4485e4f419fd6452c15291069e7b0ea4b894f398b7e170cb8c4f318b7e5394acd4921a19a0a9485848e589da0fbc1f380b50871225e4728921112d3b761d192b69d7b00d401c80331d7939967328edc9e5f140c7c84ddf8096377a794c26f244d3c6e1c3838b20a13a1e7438fb702523f3a78cc20d0de53c362fe967708165bfa585c3a30b0e4edc03f8f0c869b0d54081834d16153c4e38e95c32065399606b8e649dbb399406d80d31db93aee01a803700663aea787c0292c450b360df82cd05413c361ca84aa9aff54cc68548a38c66228a685cd7f1a15346e31b8d1a9d1b3a3411845ff8bfe268c13b899b144259fc4f34f0b824e04cc8204ef58d0209d2779c53525f51b8674386e09dd33d340c4900e8dc31b8437980f1200d38e601c80d91dd106d67f18fe91fb606d47dc4d7b81ae38e2685cd0b1af63d140ca90068ee71dcc71c4eed8306062c8484d3781ae34da722c12d1c8937ce104820d21511dce06d8df28b5301142d4400f80721b7c37583d12aaa003c3b945a9811200cc36f85a90dd609dc0554eebab6e00c2774c38b1b8d3b9e10582a51bfd3b964df815a9daf0cbc16c45a98b521bc4a3140178306005a754c0471d513b56028821101093b4e76b8ed29d9b10fca924ec79d8e42226c7c5fd1b1e2952763d0c7030640fa75fc411081623e2758d2611d5b22647ca90dd0312413a754c0451e613a6e809818b211d3a3e0138e8d8056056a745d20d20f938ee06c8e3a9d0f04bc0968125203d3a0eaab815a9c93392c724864c93df01344f741e3aaae02da0dac1b503c535fe6bd8d7f031a062c7974e7d835610e2734c31915410bd615b82f49ccb399406880d91de9399676a80d5218138de71b8f5b01923b5272cce591cca03540678eaa9ccb3b740648f629cb3034406c80cb1d69395e8408f69031e40ba728cfab0312419a722c133024e3eea721d59710a5390602680dd010938fe9ce95329c77032c7d54e39a89e51347bf4e3781a2032c7564e318cee4bb20d6c1a9035a0212717c3a3095538a6281916091d716fc32888ea9c4b3e048638189207d3886268899c9c3b4c6c32b94509c2f3f547df81891e5138564cd8a1708162842708cfd51f8e06147944e099f763f3c0c48f269c0f08346ff4e058bee59526f7d09d1bde43c26ffc12f293a0be26fbc22f267a09aa4d1c5fd2a06268c5544df3819a3d8a6f7c18320cd37ae7a88189202102c611a80b09bbf011479e4dd9819a034c7554dbdaa820de41a8c35108e536ee06b80cd1ed1042e096810b248212623abc12d0ead36ce35386029b5304fc2554da180721dca1f5c59f0b5e0faa6cfcd9f229a08248894d9f841608348844d9ba27208148a74d998b7213049bc4d9582665e6249ac66f1269364624893dc9b1f044c208840b17b508de14b82372d4a1faa6c3c3a92c4935fe806907503123d2a6bdcd7b0326061c0c88f309af7342c0c281831e7129766bd8a5d03063d026bdd07f14ba3d9a6bbcc35156e21dc5bf4d6d87e6107a377c4011ada1bbc8cc4d6d879e0f2c7854d6baade13ca6b4d2770155359e6b38d691e360f2c7864d69879a0f3c8d04d67a33a3c541e891b49abf3adc1f98f129abb3cb41f98ffa9aab082c106910a80330e2c00c4d519e5a3f240c78fc286b70d6c018474f83c20dd43a74d438fc65caa699c5e529852d2611385cd16920c2a695c155254248049e691ca9a4319dc21f84d32a49347e32c8e8a86af05541ab4147828e03a436d4d07844e3a32662c3ad0bbe4a02640c5cd27c52e6e2db85ad09de5d123a7c0bb0bda4b140ee874f0b325d5248cc04d123106e60dc81ce97270d1cab14a63804a02fa530c03528e9297e2a395b3288929760c28d1e94b701fcb694a4f8e6250aa522cf4720e2062480449bf804e26fa51cca03022e28da515c1110da6060c0c48f529453)) (q (ReplayFast.packedGroup 6 0x16ce7be85b31e6a062c7ad4a5d809601147cf4a39a29a0a948844a2b8ca25f52514cec1046a406a50dcf251ef60a947b549bf93760b62005c6a70e3a002c764483b9be6429c10590bc815302a441d48279dfa0f3c1e8916e84d316742d282688b03083c9d682da815302a45144465825a3fc2125c24b2add116e22d90f688ab4b8487d41c181c64e9a008c01103821154ab094610b02058c1a644558382117c2318455002255849b4846507d2556c9aa81650699119600881c108be11549dc85fd0b020e8ca4884b9104d11560e0816500224dfc2c081c12ac2169c9c0867927721a8423284550c9a257406180c500f63f0c4df41c183824f5400897648d33059c1a641c18b02070434c946102d2257234cca2b073e00440e08a1b0b021a649dc85fd1dd210d2515c011143616049dc85fd0a46524250dc011038219e471f858111cb059c4ae458180224ee42c08011066e4fea457c0cf01b63e0234cc26f01ce148a0e0c699002217f40e093b91dd11a660e08011277217f434c83a3292212e42748827886a148a34cc011277207042c0c5fd035e5242186d2010619151634c913c8997376471b44519e2a43da1a6ca5d214907062fe801127724dfc24f84a3038216ac2ce84ed11ca0d3443041c180224fec26584510eee4e049c5849f0bfa10c419a81c08997057c228c6a100224dfc2d386790cbe1514228864d0b56132c24f93811f421604b108fc08b0305dc2a2c0111b4a4fea1a7c9bf018907464f889db0eba29a2054c3cf07963b6a008c0a902ca004206fc1b90b710046054816701be004405485fd09da3ba42fa867f03a2144c7948b0b0ab6083c8fa41d19dd219fc2fa85330d420fa41a7954103a10d3e1f485d50a8a598c9bc42119d96062475a41d187464eda06fc0a9002207449c1938b00f61f741968fb901bd07461a7850f114612742508515015213bc7478f0f2ace13f42fe80111ad61ddc3508ddf276e160433086bd0d7e0ccc196832b066a4de40e88e452a0e15042c2820104210fae70b871d1e264102108cd6707d63bfc1088cda869f17f400880a9104e0cb435f86bd0f5a1a8427984bf097a055c0ac8b0b074652443308e87069e3d342ad48278bfa004497294908b034b941d190e51e75150e77190f9079e43c2108ce3904210fc6130938a8023127c00843eb943628444578a1283a3086c741960d26f2150c0e883f0802317f4008839f29160faa2b6c0cb01a23ada1f5c011073e19e405486a10bfa197c90d83eb0d7e0cac27984bf097a11cc21894811f92228c1b394ab0ada160234cc2b720bd17fe26a84cf15ad151e5718acf09a62aa21f5d2e52d1e1b0c25e8431087235ec1a6c3672c0508e61148d8684233e6c0c49056802302a40b38010838317fc72840118d321a741d186790d0a02a43bb86a10bfa004435f821124360cac0e08fdb07d6151c25e96631b7a4e2c84b83e90b7615b41aa85812586085410d82391cb2209c18a8eff1c4a28e4281834c904f065c7738e1d141a27840f08a688a8f03fc77241c180220cac35f867901521a8434c83a309e612fc25e88a308e60404a558f4f054215040e08d988473336c732882684230cdc008c6990d3a0e8c33c868501521a842fe92e52d1e1b0c51584bf097a169c2fc94ab08e60a4c1088345258614e42a38f390022268c18e823880233ffc895801122f53f3e97297c31de93c567d9818920d917fe2ff8e248e9f0c8c3a74e519ca243c2413cfab1e2a02244134a2bad1e1b0c25e94848423057c054c0a91f9e1454289850f042255842318a2b07d13d1e869902f056e42ea774c3a30b0a086cac942119fc23f3c28a946104220cac77442119fc202a405a8fcf0a1e1454a3085131fc60cfc7ee8d0b042252849ea80fb1e8d3f8e7e792e50a2a17f4a2c83449fbb3f746854f53a5ca1f747a94fdda94204fc9ea95590d020e6c7ee4fe19f9e143c28a81809fbb585c3614fdb876a13ca7eac125025e410a7e7c0a9257a13ca51cca39052e27b413b8a7e947328e413b8a7f28862b6a42bc8570306417a51cca391406275c2fd8a509b4b0cdc0c048f191e236926ecc0d71bb13f360bc83e89af71674b8347739af61dca7e4cdbd06f211447794fc785720adc8b64ee7a2023f9c77391388567413c81c82b320853f0e17f832b1de93eee7dd891b099e25da7ddc909130e134c4b34d699f5642740c7906690cf10fc433403b81ca00ea054cd691f76127428a95610152051419a821f1a150f6e6f59081205e064486e40a99ad217f40548d6b0d423eec28a956107463cec1ed846508aa1af4196832b0c9a3f064df80c512b93eee6b480a91e8b05147174ef58fba3bd26f5cdeb2126062c80c4deb830e4dd26b4cd690a1e55aa3d6c06f00d612aa26cc0d92b1e0f2c3d684d89ad335a41a18dea9ad317f40548d690c5e18f435e897d1e8a3cea7b1d46103013d1628a94829ad70e7c2898991095535a605485fd1ad6145424e8d6927aa0cac79d4d699ad614546b44f3ba5ca4e641a24f19830a3e526b5cd6b066e0604906832b2a663ba69ea895c9ad71b0cb4785ab2add02a6054817d1ad51c8e12187229caf05542424d6b8152127cab0867909e635ac1dd816f12ba483406247458e8a3ba40c281831e7537ae0c094792c3e0094a5083351a1535a60c08a2ba8c22572426ca2b109a) (q (ReplayFast.packedGroup 6 0x1de25c2c3f31709447e8c7850523210ae6305979085670acc15a82b8a17304a4099902ea09b17c485c41f7837a07da178c20d04fe4c8c17850498eb21cec13f501f916611ba7abc6a3245d366e8268d9a9e9341240c681871ead028605085b895232a745488491152936a61d18da89e6f3d2479b8f5d031e407a79bc18503063cda760c1951d813f1e89d8fc7209d4476369874507962132181c13b06051de63bc8616a2270a940035053a0a64642888d003183d442630b91018bde160a87ed3d1073a11b287bc9ef1f710c0e08e811f005603eca6c42b9857244e2124ca0b13be093453341ff8606454c89a82491f0107de0ff81f6a1e7169490150cf854a42ba0ffc56903fd3f5e1c4838d233509661a3838504b20dda232cfd7026611927ebd0cf025e3f5a24bc497260a107a876c209041a081487e4393872610ca871c3850712467a7e5c035006e3f2a814d0290aae12e2870c23503953b4e52a8b4d2bde2c1a75cced31d714366223846e81bf533410d85d501bd350e932858d1a85435e86b8bd10822309286bc40b2871434e113963e906f492c41b87f70b1a5cca3c8c6690fde1e443474237846e510a864c4052e2942ee1ca90baa1871f0496a94368d1b19543464b85870e2e12860c52b0bce5d2a85fcc7505d62e6285ec6510cb22cc23e4c6770f9142ee9758380a173174430b4f618b9a3d82570c3750f0a2d4c1ff969d15c109c62f28270a16719445b4865919bd08de18a82369f4328c4af789fc83e308b40f84e199c323e82858c6510d1142a609e94a8a14f56d41a2427186ea14ac21f928924a6423c3d380b904462d4c83a8270a1472c3caf78b66a1435ec4629509f8ad202123cfc1d90cfe21ea207c5bf0ca2199cbea88eb101a202c5a987bf0f5e593c2a686012c9a1a24102836f081e04dc3cf4f138a523c4a4b4c9692c7542062ea90808b2f18fc34f44bb8b2e12ea848c7a9101e50c2847c3ad24be5d42840c3670cc2582a83dcb73080e2dfa039c5c100e50b861ba82e0932f18ec4cb50798cde4c3a83ac1d915c141c64c9880aa0d74c6c35485cd032d0f561aa83d4a0b719649f2502b828a12aa776c67705324c02469c36711a506fe0df8bbe83d707ac1334351aefa490c1a849c3a0563bb486d42dd93860b72826c207041a44d2819c6330c8e5fe40815029872e552c4dd4e9ba19e3f5c15290b2932f18cc3248647132d3a3604090328147028c7464e6d9d3641ec86b81912051269e4d390fa8ae315cc2b88084914f082410688a7041e4442309ce6d21f50c06027813d0602047a306d3370c261834ad7502b9dda40aa7c9cf932122063c826505988da0e649e85057a14241ac0c89192a0ab0a74a795053a31e13fc8ca5051873a26ea81ed09f0a02428265dd03d030e32ea81ed091031a3d52776d03d1dd9412e14495c69ddb3bb480b46978d361a5c3265049a1023da40c990dc859f03ec1678120a07b061c0c1904ca06f53f42184e9ba0923a6a7b2d197031641ba79fcf3f1eca4362803c2e5200d1d1e15787470d5140d632c82970db140ce03c8438a05b46ec836847d235540ae83f8191205940960779748a04318f4235501b863e48ca80cc44703f9405618c8a0ea02707d416c501186424bfa807c0e7012d40365f6811716f9402e0b1846c87270e641c983529dd3173477441f183e209aa804c2fd05f60212803c6551ff9400e60d95ef16f53ffe32894229ffb199496c868a9fc7194c34547f98ff23f8a777c2272e95336666c8eee9f833f048df4ff18cbe4eea7f5c8171693479c3688b489fc73f8c87b4fe9885610940424fe781025c027f1d1b30a0a46e27f0c4471fbb13e42624fdba322140486e4cd999b243d427f90f08ff33f6c3fc90f29fb7140428191ae9f93039c4b04fc1a1f614048de4fb18b4616ac30b4fa1a6262bfa794cf2919793bd619592e51dea4fcc16c4f9f82060f441e58d169efb0c847be453f8a7e5d3c1574f7da97e47a4a19472b81c61caa7bdd06b1f6242820fcc1f90aba490a775ce8f1e1e03e477545ff8bfe2a9c2688ab29e93402c7a4818920e53d6e2e68f5a9ed7173414b8f5b844e1b6279fcf3f031606247c84f3fa096063479f4f4d9e86090c81c4ef981ae034477c4ef79dee430c0698ede9def035c0688ef69e77099c2f981f103d64e4279cc39f2b613cd614b93192cf62d8a794d5ef17613c9693495a685170d0c19a88b7009e01347564285850a0a2c0424f158b961354202899c89671ab425986aa9e272ddc2e297a310193bf614c829716093ba62e281969dcf17a42e78227297e4b7c9348621269d3b9618c84489db73a3c0c04eb5a6660952736c187232d39668df91b70a0643ea71fc5bf24de345271bc3350686214a181c303048209147bc4de79bce387670e819103263d0a70ecf57032a40626f3cf95209e063c8494de18eea0dda6e1c5fd290135666f08dc3030a3562480d68712012c2e5858de69c2f5d8c87d490ba2660a9480242dd92160b726f9d09b030e463200cc0d50031227e2ee889e9b5b03546d640b181a602c21abc31b06ad37662e28e1c857f134415f4d998b7e5caa2a8c6730aa1361e101946494bf086c52f42198432073a0eec32303b9001e01b800685c3179417046c181a21b0212ec65904b9113e351844e9ad73ecc87c818521452c2e73681871b85) (ReplayFast.packedGroup 6 0x482401c6771d991fce268829904521fcc30e84d102aa200c91988050eca1abc3d4858d259d2f460aa83ad2f712dbe27993b8962b4cac9d288b6954b487c6834a13890211dc83449bfa35211e482f48ff937e048218fc31f1dcd23ee2e09636895f179429583ad0b9a089c7db90d329a22014257938691d7176c475451d97d6103e78d8bed162a284c5f3840f17d2486c3e18aa4881f284c5f38bd10bbe16fc58a8f1b17da147427e88ff11f6103cb3f8be526be2a92509cb1514262f4411385cd0cb23c6c5f68be10d0257d45b74be1844e173478d8bed0a3a39fcbc6831517c252fc1d6876324d259044088be524b615945f44f498ca21994b394f1b97a217a419080d51425349627d85208a3f13a428f451d962a2fac28e8bed17c70c84445c549109e20148f5451d8a3a2c545f58be32cf62f9cacd880d0f7e36645e8463989a2349228ecb6f17d62c5432c96751425028628e80a0888b0eb42f680bb284a08a418e8155111606643b1876525de035c39887850e121114129940927b606741028387024e18e2775c8ef116e185a4c9c9930fc50b06114867303c20b02695c43f1a55190e208840b17a518c6318864308dd3ad640c920e9d470f741eb85b89d3f1944a76426ba1e609aa309c61321493a5614492af065207d41344e8182d61152738c6572dbd39a6114933e9cbb31746168c91195e2b4a729c31d1cd100ee044803a85b718dc16d4e4986423ffa71cc31f1ffd376e2e88dda9c63172c2e28bf0942b17342e58a149c3f4d346164de58bc2379232ec65d05224b0a705cb3f2d9e292a35dc3a70d75381e335942c8e0f0ea40aa87069c03171c2e781969bef1e9433c94c49bcb08a4a0a86292e95378633982e09bb7088c2dc4265841a4f2c17b425fa6aa099412f4dd58382385a6e6c2df029a26ea6e5c1552425005600a8f569b8b0054a4b42b9802a0ae2050c0150141037e00a80de9b6700548544da9802a40da34bc0150d2d0b5600a82d48c1b00543064d71802a5e5a6a6c0151f91345e00a8eea9a0f0054ab44cff802a37da12fc01504bd258600a89608eab00543aa472b802a1caa161c01505851cce00a873299f700549bc4cbb802a56da5fec01524592f2600a95ca84ab005412a4a17802a554a080c015020126fe00a94a6932f0054a564973802a5262496c0152955200600a88008fcb00543f2490d802a49122dcc0150b71193600a864c92131774b5892091795241e2df971a920317342e58a2291e308a49b248e785321212463c2eb125918ee31d811291870814a9448bf8bba178c66848b18242047c01280790181228e32890788e0f478c25b46498532485a323c12112b9151e35b941b2866151a320d29b1d5918ee64e95ef174118cebd78cd68b4f199c2d345ff826a04ac81745b1a0fa16be00a80e11d69169e2ed854c8b3f0c7457e459797122ca41758c528a8f19bc56445378cca1a2a29ac535197641fc0c98f668a6b32ec86d45338c6e165a01dc38b007514c618a8f4889b3192c480421f8106087a10bc4e7042d02ce09480b283e317dc0f844a980c63c6a1f3c39b1e9d0bd617f89be85c7140c26c409f813e4e4210fc06d11cd085e2ea890c82070c6471840db8bfe151a06ac5cd1a0d02ce10382f4814f082c4b94015843e029c00a403b879a0354abb93090841005600a9131007502be6f086cc8077087c0818355007602cc458810d043e228a01dc03b015e0b8cb5e40af932e087c451814507ce00ec00a81030a6214cc29b8535042e376cbfd82e30746167c4dd838b0796036caa78201043637346ea8dcb00920434018808702f233fca01800f015e0bbc50f4217842e087c4518145002a040c29885332ff60b8c1d1859f1376553c100821b02f23e7c2d385031c3e394c68b9531009204cc25445a7802a040c2988a55120e2ff450b8b19117e0bbc0e38e391c0112a6254800e8b3f0054461403b8076265c2898ea28a4f597c1ac403b932e0054bfd803a894f0f2c21043e79d3e087e10f801522610ece034806f08710b8e00a8526843f05dc10f816b066a37946e281871ce1087e0be84e9002a40cc31d85a70c8e192432085310b3e14cc319857d1b5205fc0b584ed118e3ce430b403b802a169c298859f0a66185c2be4015802a00ec053c16f114500ee0bb801582060d5467d870707660f9c1718997002a33ec1f3870702f205141d1821f1d3e3e7c0b28bc9258e24247dd84d1120500564cb8707028a0f9c253821f007605942d885af014e005447844a982060e141c58e808077129c254803b003a587a1f3ccfb02060d5438383b319f635343838179132e0f9c1cf810306aa16bcaa18f3900d22f221d9c17907651c1e67d88a287cf33ec081835507ce353429989970b4e14c42cf861724ae086c4518e9f02f23e7c6b887071bc935c6b968a169a9b127c4cb4cfb82fa33ec1718d4d2a46381a67dc9971ae205ac67d4d718b4e14c42cf85332a6e086c30b925699f735344cb8e490a6614d4bbe8cfb0206379474a8e0b1ae2371472e820b1b665532724cd4d1c0f1a1431d86470c9218cc7248d711cba5bcc7034d4d8d3a265a67dcd4d249233ea4cbc641132e05f48194dd180de01a421940db842e376c06d8dd09a9b012c0228d4c800f08d4003513180de01b4bec512f8be21de2894cf09223208d48a951218aba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1994a6d92288e032044acd44c78caa194c5aa40df81be47d2262c4ef098e13142d5863d299d1bde2f88bfc8d2717ac5d746038bbe0e9c20383fa889f13549b1880d100a203c3c291c90daa35ca1e4c0bb0bda4f9c461825283672d9c050c0a103662cf41e484ef26d25d949dc8a87161a2d6c14c8b270e9e2cc21e4cb69164e0c842f4860281430f2454380a1022606cc59e844f16d21774190860381aa27d2227c11314aa1f741968b0d1662045c18c8b27209e102cb33971e87932954050811303662cf42278b1d09c610c41e4444f93ea06cc59e823d14aa02840898c8104ee2da404692bd066a0a44008814f164e545418e911f242902860d98b3d01422da452a881311720c843018a870be627d48f28549029e2014227944109aa2c72301c1b3167a02843018b6881431a8c40985f12cf62c34598811706321a4c5438b27014202ec7ca8f43066a599c08f8fe70c2d1a4eb3d8b0d06322cc408b8813065a218cb33904e83671e8c5b48693150e1f741968b0d1662055418c81170366424a349c2290f462da418e8693161a0cacb3d8b271cde044c2df97ba8d2705548e687650f522cc439a94fa8c0732044fa458ba63e134c848456d89a2143e68a88052542480431c445f89425dba20cc133081b035c4da438f82aa5c2c3b389aa871b0c847294385a23e43721acc3371bcd0b8e86e8f1921250a9e3b3970a85471ce4354416d9ac652ca09dc56f268102ce32f84a312fa11b437b95ac815b03e49e340398c5e4082007c00f1f0e0d047b4800f1f0e013c7a1833303163e52007c039001e229201cc02100da02b402782a51e5a05bc00cc16512b9003e028804f1d9a3de41038f430252014c7d18d5b06fa11f424184811f5e3ed405980390032100428988d902763cb4231845f1f363ecc1c2816d1eee0a8c15393010f6a05e475b800f0ada14320b6c06b009e3d0c0298fa308fa3ebc7da8513250e01bc03490230ade10e209dc0b3004201b415280ad839e3dda00cc03906b21bfc0278f4300321c7479640199f56013c7a180531f4611f47d780511ef2081c094837d08c6117c7cd8b930eda00643018eb702da3da201cc04f1e86014c7d18fb508fa3ebc0288f79040e04a41be80ad1f560e1c01c850f0a2a3ecc7b48e3b204a3cb423186931f3500e605680b3009e3d0c0298fa308fa3ebc01087ad0d0a19f401c8f9b08c651ac39740b3815a0b8c09d8f9b009e3d0c0298fa31f6a11f47d780511ef2081c035806f06fa3eac05984ab0a1e14545c98f690eda180a1acc0531f463eac1c38051009e3b344118f431f6a11f47d78f79040e04a41be87f125763da428a88d9081a2332171c051009e3b3444d413b815a013c7a180531f463ed423e8faf00a23de4103806b00de0df47d58387016612ac23185151e5a3da40778e3b2e9102ce0298fa3070e013c02882e505b23d0c7bc820702520df434280b30eb2208417192ba80733eac027805105ca0b647a180531f463de4103812906fa00e409d80b30eb2563c171c7f1115e0cf47b4413b9f56013c172805105be0b6418a82930276266c7bb413b809e3d0c0298fa308fa3ebc240848300a23de410381291ab60df415282a71e5a162c22f816f20b63ecc1718f68815b013c7a180531f4611f47d78fb500d21ef40298fa3009e3d0c23e8faf00d63ed428992870d0a01447bc83bf015a3e1c09482071d9a04ec7cd8385068e0d643e58770827701ac943868500a23de40278f4308c60d9c796871d0e021d6c05982a520463dda056c47d1f5e1a74943408d811a431c056903f027642240c8838c82770234863813b2b423e0209dc08d218e02b481f8195071902b60af80ad22c2013c09d8147229d04ee0569161074204ec02780ad22c203a4042908902de3fbc1c782b1287d0e3e053821b22150e3619b9152815b05bc7f7815f211203c41a0914f025e05cc0bb8efb22ce0f3ca36896c811f0e844dd408d833e0e347638e252b9245841c7809d20663eec7238e4b22ce38a469381a51df61c3c38983cf248e1dbca0880ad083210842e1808f011a592c2ef96069c970e340cf816b1d8d349e1c6819f28c238921c7c38707164574aa09158871b45a47ff819f1c96558408e8081071e45841c695c928c24c0c395438d9f9245941c79161071a55847ff811d027a3fbc090837d1f02032c0c2818d2112454c1698d9b1a4e14040b59166871b0e341c4915926ba4572693c0351f76371a1c7cfff023a01e41c79153030e063484493831f010e3e7e49165071e14147ff811d027a55840908fbb05a644d46cd804901b2349c7f74fff81f242240c28f81033e00947e480c1018a01e4071811f0fba13e427d84df0a493f267dd8fc91ffe45a48a9877729424f54844802d004a0b4c0c291351b363e04024946101820314ab38efb01c61f748ae916109f20e1c28786c1079e459a819c0c701813ffe7e4944922a53f260c3877721113eee093812d207e55847f74fb792c21744a3e4b939f663e6c7d5838b172513fe27f91bc9f3f17cc47782850c2d3d9e30a85249eaf127c9d54f4f809e257278dc679066a39fa081c5290cae040a449c22511253b9e2fc86c29d9b3de415b8f428a07140c7284bed8cfe156a5f5ccb70922044a5f4d41f0f291a1e15e8687090d2f9e08b8e06916f128424e88b697cb053c4ae4be1804a) (ReplayFast.packedGroup 6 0x4af45fe814f044640d445242478ade253c2e28b6112a6248c2f2852b009a003c0298051228646ac1de83f52a2e20343eb8223048e3dfc438434780760d1c027906d00a646ac200847d0a0e1ecc368806b02ea4a1c5b083b3077b15bc45c4347807601a40378347087210cc64c84f30be22ff400e80210e7208c21a3c4d100a6013c1a3905f20d214048178b61007601a4037843306d2057c95e434789a22d84026800f007601a403783470902120c23e8e99087210cc2f8836926922ff411183bd06ea0fd41fb9281131d0ef649788a10b8a416a1b4c96f06ea249a1a3c053009e46a428093af009a003c0298195066e461a0bac053009e40b20b1c0cf12f627340b1898b02e3134427891be82c700ec0b184ed123d058e034806f2b79033e01d806900de2114219403b8076058c06789bd13722f8c45a40cf82c6013402783690fc2033c70b97eb12b905861a38890819f058c1b483cd077a1f84026800f00a2013c0b0817102ea379c6b4833b067a366c6a8808d1faa125c026800f019e0144495886d082a090c2d48ef0892f02ec2058878877b17743f084cd009a003c029804f077a058470e8de71ad20cec1948f510ce21ad440b927b23ce125c4108829056e1ed224bc92b1d7e4facad28926879b1f84026804f13160ef40b08d690816250a1dec04d009e385c393895c86d3058c0d785451286013402781af12ba053c44c85452f3a205c8f392f3107905ee527881a82c700ec0bd816306d20ef4466811712450ef65b0804f00da01bc7e1858486d3013c8278369065623321b4cb6112660144027904f20720cb40f0886c82f700ec0b1817a868f26a40f088e882f7014c026800f1042151441487db01760cec196832b1c4e1ed20b1cb6100da01bc0b186850b09058e0b18b61009e01b418e888d06323f0c4324163862a2d84036806f1dce19e42c2403b807621f40b1817b1cfe1a0440988cd064621b20bdc943064e204c4364163807621f444a817b261a4a741b483471cfe1a0431e863f0d4217f4035805300a2010c026804f001e413c8c7913b230e033c1c3816308363fd43c78035024a1b7c103869722d90da6035806f09de248c49d892b095612448c84347877e4c341de892282f721f44a1803b231e014c8c3804d001e033c028913b009e413c44a887d0bfa010c010806d068e15740bd8ff5006a04941b48b850406073c88c436980a6461c027904f070e013400780cf232e17f41b4878f031e107c84984d52852465425e896f1a3e22a21b4c04f209e1bf438e417b8076463c0299187070e013400780cf009e413c43e85fd02c605ec8c1846308ce4644829847d0256125a0b1c0cf08361e34923818f2b22424c0b18f08868f014c8c38387009a003c06780512276013c8278043004601bc8119119006e080c1a3918306d20efc5c286f302563fd42319190868f014489d820300a6461c1c3804d001e033c027904f068e230c7fa817b0a4e106a0bdc3cb079a46540bd8f0891870e1c06786f2912b21f449f4829809a003c029804f105121f601d8053009a013c00787db032a20a6bb6905e8fb7463c1f991868ee3134c6e5453b89aa39c2135c565135214ac7ab891b12be5c5c40d96ee83c713a4bae403b84d624fc29d826b139a2d84036806f0ee214ec13589cd0be200ec2e992fc807709ac2b7891b00d601a4037806d03c6008c1b4802103a609ac2fe803b10ba0cd466d403b809a003c02983f3080a357c01d919a84d714ec13587db062a22542b788210be20134007806b00d2008c036806f2cf61ce419a8617011a174ca3d824310d2078c43e88651052359c32b84cd2dbd22562b7892f0b8a195cb3d8739119a21b414c82a290430134007805300a244f41f9913e8fb714ec3ed826b9286013400780510176151444a833d0be609aa3edc06d00de2d843b8c335225d15160268053234e003c0278e5103120fcc82f43bd803a008c1de8b61009a003c029804f0a8a249c4b7837520be02ec08b88750fba23522a2c5f116c21a849ad9359263e24ec4d2861b0cae1e9c2f2965b1bb6265229dc53b009a003c18a8051009e01b40378771253e206c40b8b531042236446189170a8a0fcc833913f056e23a43ad85828a8b014c028804f0a8a1f6c474875b1351245e368865120d5230e29d8821062a4a7c40b86d100d601a4011806d00de27044ca8b77099a230c2e9891706d2078c6b348d9862a4a7c40b86d110321ebc2f488d913824c6c4ca48d98cca23643288ffc91b33f8c4cc4821809a003c2e88821255e02ec44848c38a7622bc957888c90432084457c04d104702ec0074821862a17442f492af01aa20a23dad17b07e645da3b8c315127624fca1988170da24c6c497855d126620f42f1831501a914ee18a8053009a15943da8cb5236e208440d88171c1a1b442b7892f127e2ddc32b85c50a761dc41e58f5711f11dc6358892b2eb21dc449347b58d62208c7ab87b490471ac441188af09f522e60298b772356253c985898e915f137c011806f093e3fc444dc56f06d1208e35884f890434b2494f893290270144026968c8e4f007c00e87268f97173415147bd938257bc47447b589da1f823d6c321253d1dc627187e08edb19ec702475b80a601443a7c5ef2ba91ce6b3d85f116c201340368289065a4e4234bc6972e1d1cd62ef971c8e5f)) (q (ReplayFast.packedGroup 6 0x47c31a846f08da00b404093ce89bb1794b20822315c112ce26884b286c713ac13584dd2cc60d8c34bc0b5009d198e0d784270ba617c49b585070c2d09d617f867d0672197c55285650af609d2324c62f2b3917fe2058b6c8b533eaca1e87d9271637ba12ec66d04b9164619080d48ae310a4bf9449b8ace17bc241807b093515ae0aa82972a3253ea2b1c3211ce515462a497b68a8b058c3bc453d9df243140698ee08a4f038c400435f893e19ec2b583bd2f0900c61af8030816713443288836801f003c059451b801e2c52283c00f116d13660078f9e8937003c7754147801e051a24bc00f203d120e007909e8903003c469447b801e15c210ec00f043910e60078fe88853003c8044415801e345a142c00f0509103e00784d88497003c12543f9801e4e4a1fac00f1d0d0d6e007835a835b003c0d641b1801e06c21e6c00f12a90ef600788ca8553003c15443b3801e1b6a1b9c00f0dcd0da6007891486cb003c4884217801e085a19ec00f06c90b8600789048537003c47e426b801e10a2123c00f11e9058e00788ee82c3003c47040cf801e2372042c00f11b501be007928480db003c467406b801e2302034c00f1175014600788b28063003c018404f801e0212026c00f0e7900ee9988d0e8047102c4ce4021a9ca496a007c00f004201ac01d80231372204c123893f065221743de822704d5008e01d806b004206bc007804d009e008c4098d0b029e0c8442a92f324d2207c034402380d60ca418a805100d2206c40b8b5323ce01b43f7806f00d6003c42888330eda008a037c3151fd601a2036c83d27d22332034c00f00a219bc35b403b8076100400780510cde01a400780510cde1774359881723ce003c42e96a3117901ae035889100da26e4028893f001e0c9cb77881b0e6250ac42e406d80a224fc00783270cde008401d8401084e1aec48d406b801e0c840368021007601ac21388af10d20e9c00785e900a21004b77881b0f0a0fe41ba88810eb6159443295ef111901b6450800f00a219bc381886c80d701ac49b88af111101ae00780510cde00ec20080698bba16fc95894e31035014e81c913d08fa4502028c021035e01340278be5001e0c848f2895e80430b840288021128d0146026804f05c2003c35884f5064201b4035806f00d23a0c7c9834d06760cf40b080cf0d0a014415f815512be3d542c89085202e421c846829b0e45008600782e1019e00ec01086b100a613c41b491ac82c3252c00782e112ce10fc01d80cf004226042f1852b0cde261c45686591cbd033e00786b1019e003c0b0895b0cca257c328894b0d6200ec200894709a2158c8ec850b029e067c278816282c3003c17086b100d600ec94384f102c10bb632c80a085c3003c35880ce848f0c840074175835e385a0b1c04d009e0d320b0c053009e04ae0b191bc804301a403780208087284c4df4023abde2162010c5650871007618b87f2801f04ac00e800e803f137c262401d835e010c00e893900da01ac03780691d0601347a7401d8086486c0278b6100da3f0c0d7803b00d201bc21a84eb02c22d840358069003e0074010802300da01bc74184ef0a4200444d0895711c626c4657888882c3010c02781af009a342c09ac33312a1010e02185f12cf61ce401d842716c2100409a84ef2f1a137c5cd9747253a216c33184c5062a0e940a781611266254c42888df110202ec08b82270c9105860b096c710e20b844364161919a0b84468413596c204d40ba89a9127e257c0b0855082eb2d840ba890f081e20e447c824710d2173444941758b96134c176837302ea21b449190c10f4e4c7a0bac52b09a6172c2f2908f02ea5aec4684373809a013c499895311be220408b85ed017634b484742ed85da21b4112883c85db0134411817590e24d6c446413592ee25bc42189271206285446a8875044a5aea021c06d00de2d842c2400f808604ac01d804d009e003c09a81750a2641a40c490f482eb010c09a804d009e385a09ac12b0076145c28d91bc808704ac01d8053009e010c213891f026a145c4b181638a7a46b209ac9cd0b960134007848d00a6013c09a8963118a06246ce905f08f6284c82d413580a6013c09a40438256123402781af02c617fc0214163809a003c029804f019604d69d78962808700ec20089bd02562734462865909fa06bc09a89c502c616fc246882500d6014c0288043009e01b44b18669275e371c17693c30d160c243fe87bf0c0217642ed95d51359058e026800f00a6013c1c48bc4826b04ac274848d007613f44e681af009a003c029801d009e1a140b1896312f605d49d784d3026a032c0d2870f0e22491c93c959109362514a3b8fd682c704ac27490191fe2058c1a3c1652579058e01d8069004601bc44d8434825700ec034806f02c604ac2768432848f147408b88c8825704ac026800f007601a40378439127e02ec39c889082570134007803b00d201bc0958439125602ec39c887882570d1c5b0803b00d601a40378953048e12ac4ad8651076610e449185f1025613444a39349257a2ff44a7814f0446229414b85c50db104ae1df804d001e014c0288043009e01b48a1906d235646ec1b9836f2a2e1f44095808d234203341028da08767374401d4247807601a40378433007601a40378439068e00ec2f8856f129e171412384d1128e) (ReplayFast.packedGroup 6 0x5941b981471aea038c6bc81851a59005e2978529041208d4a388974800339ec000801700ee05bc6bc40778272033c03b816f1b9d01de2978529041a02bc07995bb00ee08d40e5946f23a901de0b78dc8802f04cc00b8cf701ea04e40678d09010e01dc682905101c633cc0b2818519f1021e38f870d02fa347423180991a3101de1068124802f04cc01980d1002e021c0458139019e01dc707820701964d7471a40778266083408c850109321c34387871f248e04c40b28dab12ea01dc6f483bf14bd04c6106813901ea0496297852b024904660be80d10066388c0bf80cb809214bc29583890dba1c9416584088117005c0998d81040e022c6c280cb02fa365a065c20719ca00cc099852f0a56140424c81910e1a363438f834b0aa60794a4d823d0486149c696408b81a205f46cb85010a5e14acada823d2cae0692043c01701a200cc09981b70116021c0be8d970a020694388876b037a3632043c0d10a5e14a409c80cf20a2038c0438165019608d40e5871b0dd654e4083cdb71a61032e69e81851b5d021e09c905101c606dc69c8185010d022e10581e71afa04e4067401788d211642318d9302ca04c46df40019cf6022c0e68001030605946d540019cf600040e68017025206dc19a81e7042a032c0c18107031207a408c849883d336bcae48d3c82331c3c38c81650a5e14a412a8dae820f14040c484671aae0fc46e040cb830605946df814512320624698408782ca369a00bc1b70002073404380cf20a2079c07182c5020e0344019811105ca14bc294823503961c5c38c80ef0e6e09f408c818b019633b400b4119823209142318d52823305946da40cb8252026c0c58e62810f06dc0e68001019604640f381bd010d079e105820d1bd9021e06880330252026c71a80871bf904660a28e3d1c06083404340cb828a06dc00081cd0196079a00bc0171b69032e06880330252032c3ba80ef0232026c74481bd8aae490a08cc11105ca018c105837719d2369c00b8dfc8197034401987530196082c083c18b1be9032e30a81290136032c17b82b1056a33b40de8e6281971a148148e88802f0d2c2a981bd293632ec4bc82dc8003022c1d08d05042a000467e80e90282013a000c08b1a0a08540008d19028a24640b280168003022c68281b71a02082c01b8129020e342430a83351a220ad400080cb102a33ca083cce10252035c04d80011a260ac40de40018a5a14ac0838d130712026c23e80010231041e1a585572919022e0838d2304321c940f4808b01e509568708da681e705940b78da2811700cc023852f0a5a022c07986ce83d300cc10c871f040e04a402380d30d9a1c343a982b705ee118c0b28129022207a424a8498820f095468483d7073e00cc1d080e9009e086c6f6815d020e36ba1ebc141073f373c162c18302ca36ba12ac0cf02820cd46f1818b1cdd0866103852f0a56124a0f3c16503cd021e09980d10a5e14a411a808703960efc38c870f0e6e0694bf884fd0bfa26420f4cd9303cf060c6df41cd82de378a0c8c04b071210620bfd35d1d0904c66788131030e39aa098c2d5081104960f382b10235041e04580490a5e14b42958d8701e65922078cceb07c60f741eb818304aa07046d840ef808e00cc297852d0d9502c60b78dd2815f05bc67e409b808e11f405740998a02126204ac24303c9021e2978529046a072c38d86eb016101162fe89408027004c0bc94611a52059c6b08173030a3592009c045002639dc3b681671b72021c6a3839f19de39e4289872a810f03c401a852f0a5a1ef2009c0350a5e14b409881671b7203c404a80991c3601240098087012256146a34099813248dc73a409981e204c401a852f0a5a012c009809128c2351a04ac13102ce36e407881070df21c7c15880991c36025472681cd041e37e204cc52f0a56079c0f48205047a56d4719409585920b146c581911cc101160229477091a04c404a84cd020a18c404d809907be039c6e28940808b039c1ef8167073200d4297852d02e651dca3c83d928fa009c0128087013203bc330878d039a05fc10c8453008a004c091812d024a1ed46bc84290235011602380451a5a338c6a0813f0586046a3c6cda70f1a024469c47bd808a0244009476d825a05cc6eb4219806a14bc2968d530eda37720bfc3df01ce03c40bf40ef82e6059c01a852f0a5a08643da87bd002603bc0788d75294236fa3dec04b008a4d746a547b5825a04bc6e9478d806a14bc2968da71a723724078876d808a04b4009417f99ce36fc6d8897309420eca04ac16702fe3704078809528ed1d6e10481ca812b00d4297852d010e025400980451aad1cf61ef8948843b03ac10e43778a5a14ac23e83768d97022c07986ca815f14b42958389015d06f61a58553293655fc2ab81bd266a16e20e6c20b039a519cae141cd8a5e14a415281cc8b5f13cc26485ab2be613e21f0c60d08624d541f085ae8e7317a41fd47278bba5cc2376d7f12b721262084ce6723a1017e2489188801b011c10582a514c2042402f86ff001a1bb2391cecf1d6e0624771462189d201aa30dc31d075a0554bdd86270c361884314979e8dfb3d5c88097348027004ca9d46f391fe1b9e9ea8409290d1b7eb5183211e490d6e2b287e7053a0a7c1ad46db89e64da235dc6512ea5028632c865101411aceab093d50242))) (q (q (ReplayFast.packedGroup 6 0x19b438141b7879a0dea081c0d1036e159427e83390ade032c2fe82ff0cfa0ac4342865f281612949d2857b079a2a941b48103299a031c2d1860f037a39040e0957109ea11520e0c08d02ca05ac7228ebb2e420d4417982651aaa37fc7fd87591dfe1fc466d41bd91ca03b20dbc565037a06dc2b780d103820c848ef9269103e072c9468cc083974a34a218a688383333453b831d288506f60db84fd0ade0344774940b094a09d42bd83cd062a040c2e983ab078e477c26a92011446223c60641b78aca06dc2b780d1037a2ba45788aff086e27820dec1b70ade03440de8be315d506f60db80d117c6278c13a8315288506de2b780d115122a2c2a88a80824b030c27c8e168207034427c8339132e040ca9986988207034406583a3009e13e433e865f0ade0ce40818165271605ac0768c330c1233ea081c339132e034427c845481a70a6411485e703c21fb4b6385fb0f9e063cb9340d1acf619e490d833901a21594069851d020604945468aad022e0dd432f8aa502b7522482f412581a2034c28e85650cf24c3418a856f024a59ec06980d10ade2dd498683151602510c4fd412584521f0409281170ec2304460494c50b8a57d2081c0d12cf6486c069851d0aca2a8c5b6812517b1034e2b2967b2436034c33c92ad09de040c0ad8c21156e30d40928b7e82b7040c2b2967b2436056c08185652cf615bc90d81bd036e2b0455c853b151d06f661e8b830a7631220dbc1030ade179c0db8125185214ec61141b7844e040cb3d856f17122e0411d8b0282b7274c51289fd024a28b2081c1030b8e14a41d385652436034c33c92ad09de4c3418a815b0fca0a4c0db8229044e275a0dbc30b0ec659043eb85ed15b905fe226835282b7040c2e38529028e0e9c90d815b15962bc42f2857f24e25ab44f0415b8206171c2948147074e486c32b84d50d5e203440287852402056c869857f13a9056eb3d921b15324fa44ed41038ade040c0cb4147874e08a49f085ed2569040eb3d921b01a619e495684ef0ade089c2e7810317522b6cb5d85651949040e2e78227243615bcb3d8679255a034c2778103261a0c5426a920518062a041d393e10bda2bd43c04103977632a4574973d0f81036e776876081a7040c0bf815b01a259ec90d80d301b6051c28e84d518b1051e0a384d5173a04942b28c7c828f2dc40928146820705fc0ad80d12cf615bc26884d301a6147463d810316e505fe0bf815b01a259ec2b7921b01a6036ca1287610eca1ea40db851d099e319a0dbd7bf087e0ea46058b7b0f922c5a0bfd67b24362b5c5d28c5f024a25fa0adc15b02fe317c0bf815b01a205540db94250eca1ea425b83a90a3906de90d8aca82ff034498683152cf6486c0bf815502fa4844bd393d9151905fe0ad80d1261a0c54b3d856f243638c45c68c5b158a0a6432b96e082fb172c1d4877082b7486c2b7967b261a0c54068815b02fe18ac14c81b702fa08e454f41b782fe187c90d856f2cf64c3418a80d102b64d6477e417f81a219e4956930d062a59ec2b7921b096a05f4718817f15262b4408b86770cae504c3a582bd05ca5e14279417f896a08a4b9296dd0ec2195c6818b9e82fb59ec90d8ad7174a045c33c930d062a1f040928761298a15944018c9482b7056c5bd8ab327a62fe20adc15b151a39a45b8415b82b62aac55386571005056e1148125267e051e2b28bf281a7197c24f886e81a3032c2f885d30c2e10ac2bc804d0cf215ec995843881973c6c1468343051e0a2406580d101a613e419880c302d614d20a0c51107c104c62ea8362824f0c641c7400f80fa003a092c323058104661c584a6820f195415540f580f6087a06cc0d9095103ce23083e681e315bc89040d79d9a3e1a069c28901ae0d0c19a816701a603c409f8d7e81e315e414540ef8946129402740d781a6032c06b83430302551419a828f05124e9c75640d781a60514251828a81a70d0c147828d01960cfc06882890c220da430583352b5a0ce4087814d10024a6c2d7853481a301a4067c4e91ecd032e17f867d0a3502c618e8a9e815f0c843db409b85663f1a04cc63319a9025631782da81170c842cf408784ae41f203bc3a31375005e080815a80270b2408f4001802635bc1d08e7b000201dc09c80cf002e0254716816506e636bc07181851a79005e03b808b1a1a02c409c80871a82038c037821b1be2005c05740878132034c297852b011202ac375871b0e42026c6f881b7010e384a04dc52f0a521d6a04cc2350195022e1d0816506e6051c0718de30666022c6da818d1a61022e22c846901ea4e84161818519c501de1d08077011602640b28373028e368c071818f1a69026604a852f0a5614a46868dd301d20504047806f1c26080410d8df1046a072c38b871f01de07946d8823d048653fc6a04095812a38b46e98141019d02560a18147019e373a045c0770742022c04c80950136032eadd8df08137050c06795bb1bd90266684821d1a1902560cf83a1012a05940a18373019e038c394409581a200dc0938e2d0c2a033c0a28e55031235040788e4f0136080c0c18e131b62095c0e0408b8a5e14a406b808b0412025411a801703961c6c3758099015f05946d84099874205941b980e3020d02561d08d0d02ca0dcc67c80e3030a33ca045c165030656ec6d34087840a025203bc3a11b12) (ReplayFast.packedGroup 6 0x133450680b113f61acc2698a0109de13149b48dd5040502c60d7936b0a0e5cd2056c0ad13fe283c50696af102e1b442df94b313c902b6056813b016227fa056c9e5015a283c5058a0d0b7e05f450385db141a19444ff829720e252ca0beca0d0cfe4b9490683150eba2742056ca0d141619442ee85bf13fe19a4952401f93fe283400f8a0f015a282409d8a0313fa3c149a68a011036205c3be86d12dae2ddc3278651032e282c0db849f088e136c4fd83d508d502b6056813b140605f4b7689fa82fb27fc0be801f141e2834b6489fc82fb283432b8651032e15bc50540ad93a2007c50789ff0cde507440b91e711ae279200fc13b140606bc274817d140213bc00f9369015a08ea0bec271141227fc50689fd02fa19a4328882d10620554be287a70f4a1cc43c28b530f5e0d244e88229063a0664a04883506da0f221a4c9ff065a4b943f78a0684e304ec50181af141a16fc1ec8a0113fa186c4e885f9065a4b944ff8271140d04ee09d8a0f047f28345f189e4827704ec11f8a0882770d24500813b02f90d264ff8a0d016605f209dc9ff141a04ec4fd86bb13f904ee37b8223141a04ec77492bd029e283481a89e4847f27f411f89d1243617f45068a0b0ca24d4450089ff0d7601d44fd819704f71384233423f941a1f0c4f2413789a25b5c40687bf0f0a16fc2059251047e189cb2c40938f5e1efc5a985cd044e1b642ed866711d656a4a0c85a72c9a1a244c6827904f60d2404984b1071204dc1d8806483cf19840f344ffa37e13fc8db45518f462cda136c5f904d9122ea1082b4808f012c023848a8a7f053cad24499827e126217cd04905f114ee69d927f0b461c12293c32b060f1a8417f8306884737ec2e58c19036f13840db4307a816265c7e7430589c61ccc14f829d049505f60688a0a8163149c29d80d10892004490d81af09d21494200817d174a02c454f8b89161e10fc0aa93db052e507c3c0417d81a2112490d85bf02fa29e4581861b160905f606884490cb200440d784e90a4a486c0be8a9326b22a344a88423077905f614b85bf035e13a4292840104520c7418587630f7e2544182830704d605f42f082770c0905f64fd817d140114ee293921b152a2c1c5ce831d0ad60eb45bf452781a2112490d8527152a2dfc583831d23be1d8c398967d1405149e0688449002213bc1f1451b9d5a4e2c1ed4511a70611420f3d1f506ba079a0e3c1c70ed21d0c29f44f5888e43640b28364896f0e749db40e780f2039c24044a9827e1202253d78329ba00e224cd3d50cfa341a160c60d26aa0b04ac24495904e3c048b84493862a52fa243c10f04d51206a179561030111f63d795e288d30e5c2ab82152afa1de4017855488cf0ed49e081e888b31f143b394fa88a71fbca9f942082f70c9c0bd8692886f573ca9743ef8cd210fcb1597be87cf3a74a0743e3835e4dc21f0c31d07bf0dd405d8f8a87bb195414b886687b313bc16540ff8c960a7407f82e087af2f3453a967519bd0f1ebd68cdc873f172c32893a30d5d0e3e04d844886f73d9487d40ad815a55149b8403f8d561ab430e861f0b1e00fc1884377874203a402743739f5214147d64363a54210fcbdf85950ef50d4614c831906a10d6e427874b1c0d0d4621f96b52f7e10fcb5940218b7e00821a5c165290d0cbe8468f85030a434217bc14b0d3a38ba179d5ef05690b8e07496bc85bf0c645f342dd852e5084113969a85b714acb7342c58f424dca160c5f304d90ade133808f0ab10ad65c88bbb056e0ad45de42b797760adc5db80d11772194477482c1058a14ac3148bb50cfe4b94bca831505462a5a160c43f173e18ac21e8bbb1dd2065c16082b7176e03445dc84910ca2138c5c0923d044e2dd48fe86d8858b0adc5db80d1177219a45dd8ee920b62c22160c2c117510b0e24f937085832eec15b8bb705822ef416180d117710b0e32882c1177a0b0c5ba82c1177a4d645cf84ef2ec24ee45c091c3254e2ed2161c2b70cc62eda15bc2b7177a0b1415b8bbd0bfa4b942be82b7177a486c54b82c317750b2e0089370858b0cb419a8a97011a09dc0cb42c38c0e59fc58442b7856e2eea160c2b517750ade2ee8591032d0ad65f18b08856719fc350832f03ea581476b80952c66243408e42ab9be643ba149c21b009d0a3629882e2802704f4009428b82b219e43f285f10ba60d6c10e427d84421bf213ac5fd1d1909b61178cff179209b2132c29d2d15095e57f80bb18ad09563309222848b3fb47f282431e5508ee9c5845084732cfc5d282eb193d087ebd4879d2fb6307a10cc0cb068906c60d88219093e1334292842f085a013210cc49f099a5e14a43857b0432043c0b142198af208640f1421d82ae5d5c00a42198af606b2103d0451f12062486a42059d5e3b140c48ed8840713a429141e986ce175484b83ef0742522a0f3c20f031d07961138155242218e418887a90c3e203c9c341e182aa50dc0e6d211100a4a8431c41cba0de55148de41b7876a12042529348831f55e42ad4103a816127c0e68315039606dca05848d02060ce406882ff0cfa2d3453f8b2d132e1a4c3378819102e1e5c8f39725133e18ac149848705be063c3f441cd836e09d20e5d40b036e040c2b781cb093e2b6ca2189d6839703448ef9269103e127c0e586932ffd072e51b944318c5070638189e0837b)) (q (ReplayFast.packedGroup 6 0x4b94139814104d2044c041801101d61b9412440eb8d420cd41a185ad0b5641f4146816702d6336407588611b5109a619a92e5067e0d0c17a801104d23bd490e838e84d3149c9ea41eb9d5a1ddc1464141866a4b9419f8a550cf23a2c0a08011072a319456f8cad07c230da0a0d2e505e9032e19a92e5067e0d0c0658a550432486c1a08cb681971a8408e83350686032c14487dd24362f2c089831900220e147ed83d502824652065c33525ca0cfc1a180cb03d619e4745826915ee0d0600882f58cba2532134c67925ca0c741348011072a31c466883df189d09a6299838483d7044c0418a7281974b94065967b07b203d20a4c5c30ca247c4475880d2c362e0a08ec343066a184c08e833506860524bb9885282930cd41a1837a823b38dc070938324fd03ee52a8f4b193e133c60d4077835e0524251948303560da40d781ab245605dc0a4834303560cdc07d811d00ee099a08ec149035601dc07d839b035e128ca41862b0cbe0cdc1a0811d06821264a1f864528ad047616c863c81f70e6c0d784a3290605240d5804f0c560cdc07d811d05ea0e348cb411d866e128c0d58149009e06bca4180fb023a0e6c0b7862b0c660d0cad094612ada009403b826907f2465c82b8321043d0476013956d03560524251804f066e0d0c0f581af29060d04015811d20aa0e6c315863d82be0e347c946338cbe15dc619462b835e0e6c27c44a3835e05242518e2e87370e6c3508337035605bc0d783410292520c02793fb0cf2197c2bb84f3142e3f3c0af86328737057c1cd833702de06bc0bb8d0f0c5518ce32f87e50192138c95e94cb1a3518c627c82468c575a3c36185ab2ae1189e5ee87ef1821187641583d107963b2a265ce652b92132a30ac1af19be06cc14b90b314ea0f5c7ad8329029e0f6c146956128c20c02308c0a12ce918362db96da8c1710a41a246078aba15cc2a2427d9f62425c13e460589c607f40b28fdc835b06b49b845fb834e06ac02743038cf20cac17f830306891456113851486bf139c1af45e78d2e085a149d4cd0aea0a4a2d7c4e31fc1168627483672ece117c05a847a89671eac40884b28b3f2d2c53f8b4d190227b22abd7750181155601381ce8a2f058c957451586365f7c97340df8d42037c15945019ebe3cbc7c643bd847a3e3c3ec938b287a39b2035c49f2f0a01ac1de447599ea4d8a21ac7650e121ea43b0879727ba493c28091f6854f0a9c8fc40ab81ca29cc05589de87330e6421a4459a15640c40c48f6e886b3ac4146439994b6571c0708d8307b509b619a808c81cb020c07285c304da337c176d67f036509b62f082158dbe06ca072c08315fa166c57d40838b8617f410a80e514aa09b457d81b32b36203440287852542480411394bf206a053c31c8193030e2b5455f85df0816020c1fd84cd074a55ba136c0ab03660c74a5f87630e6259f46294215866a0cac046827715f62a74176967481eb31d451e80f518ee164407a8c770bd2309a07ac21501ea2b2210acc750fba0852117c32d00d903d663a80f5022659ec10acb97147a42f4b3a40f598ea02ae3e181b28107044c011c5bf004501b603680e526ce1f7497286a10512020cb6282150a2e0b04ac28c3904d2009ca86406d81ca4d9c1178515093a128421b806d015603d47a940ab81ca4d9c1178515093a128403684370fba17e4af9826d015609a2136c0e526ce08bc28a849d094201b43ee86a10bf257cc13680c100f6080a117c22f01ca1f742ab422f81ca3b9c31e84e90c5e11ac2fc86a104e20e64ac280e3086a08bc751408381ca1f742fc92e500fa020c7b98f52842b03942fc95f325ca185c897821504d110de036834481cb03942f896470aae1f649c5943d07b50396072847525ca167c27485551cba31745698c9108920dd405d96472abe10dca1e851708b110de2d08395086d16867d190e90fb24e2c6f5459f81ca11d461684e90aa903969728475095a16846228abd063a05542cf909301723a3c06992f7089207fc1a180e51d59168697284750b422bb49cb8ac68b4302ec2cfc31d02aa3e549c5909288b316745698c2d08b20c7405d95410fce3e447c68f8907962fd222ccc5d15a630b41f08c908523055422c40e58b3e13a434086a12ac206041488a5b067e03942d045a7868a14ce34f83a115350c0e17f975f0a6653cc04a82150605168676a80951a0d167ea178a5b2d2511d6008855309d215542cf8681035e0a34756942f2ac201fc747889d254611d22cfc0110aa6155e0d783d48aab13bc36286c70c7a5cfa2a9c4e9016112c687c97812329119e08b82eb20851136638844915ee313c6578cd087b32f2c66a8afb195e314a1eac64105190f26146943f1bcd0ec6269813a857316942d185a10572528a1c4c80d2b350c06274818082332d0465181a7035606bc6428a4d0b9a52cc4068e0d0f7e5084647847b193a366461840fb823a047c18080fb14c607b4a2b400980121e3c08c434998022fd42688c1683cb13440f2406b810601f41d0806a84e306bca97423fa6664e0c69d423b8be24bf2109c3a30296013a101c3090689066614c8bc681931a8c2268ef28157084c7dc40898112032437480aa82fb1f649c589c282770eb49ff880d100a41747b040b1a6aa50f429240adab925684292401f847e283c09d8a03015a28242f881af003e) (q (ReplayFast.packedGroup 6 0x6642d5816883330d9c0cc81e6822b04549a091f504360d9c33083bf06ba266c107957903ba077c2c2854b03da13c475291ad234609640f9868308123d1409541f38cc221ec326845703d107b633f85f503cd077e1b383a109da3f320eec11503ba02040bc821683bb139c8fa821b06ce16140ee8039028a179a0eec4e723ea086c24385d6822b06dc2af810523ea071406581dd0b9a089c0ef8b2f16762d64592852b0bca1fbc1d6811483bf173408291f5038a196414b874683bb032c4f98a65145e28ec32c8297055e48843f7419989da343a0b4c4ed03d1046e14b865507dd032e065816919b9032e08d8af701962f1c638832b060e044c334819919360f745b1419982362bdc0658bc70656313c05d806d18e20c1c5f58cb7077a0c7403b826f2456138c061850082d32d8c08d8af718e219bc381411b98e22d8c08d8cdd0cde0c8453792932d450526aa08029005e18dcb0585a52581046e06587dd178d03e621f83e681970ac40658cdd023632dc07c81490225056e0a785ae8197032c1928c710d62045c33b89b3136e2d8c14a81dd19a222fc9468819102e4c543cb91e7057a4b1417482e703be05a42238199196e056c302814f091a4734a5d8935091208ac0d1844108860dc472d41dd81962d8c2af8cc71d6a1da4a108a6e83330a5419281170cee313c9fb881b10322d4c98a82bd05ca5e1433d87ef19a1032e1928c7102262d8c5f393151032032a0b4cc7106ae326a0adc4fd0b5d052627e844905320c6463881170d0a12440a483c71936056c0a792bd189e10c486484e30d664184823807704de0cb4061884c82b7045c33b815b091205a457b822903b602ec627416986d60c642fc8a6f13561d8498a9263189e07641ba8bed19a1056e18c879523ce26ac5374149863210fc6c8815517d1046e036811b0cfe0cb4226411b989e31c4224811b193613bca6793b90bf2113208dc06d075a0cb41488af681f319e4350811b000e4ee4279832d01f1032606483788237313c2248c71022e33441ba865f11fe056a07cc44915ee08a40cc80f9189e053c2f680bb18e21134ab8879f03b903e61148c4f0176076c63840cf82d2402a053c38722e6448c1528ff6813f5bac35a4053a51a014a043c6650cde03d202dc3430106141c0674059885a54ba02bcfdb096101568518b6a80a7199466a404ba0365bec18940139f0641040c490cc800f01b4972930d0cf23b9c009800700220e6c5638c6b004a0bfc5ca96b92f1d001e33c8ee7009601549fd806d2d1e001c28d943d0792057425e9018809302ec2d4401380da004c1cd82f7004b020c1a24013804a004c33c8ee725ca1a84025808d00aa5ae40ff943d068a1a6c0298db30482012202ac6791dce4b9418140538d360bfc6d996b900a5012e0368082804b4b94a4440138cf23b9c972806d0026009456e8ab706ea1fbc3e387cd24f649c40388aa92912012cba891ab09c22b3a025c0130cf201b40128ee70d8616742d58ae325ca2b7455b87ef0f8e1ee436883750f9a49c40388aa90bb216fc93287e30c0210040258adb261a13340f4404b96ee195cb0a95a2804b004c33c86c30bb23b9c97280250096102c5788f311505012e2058de11a861fba012c6791dce004c36185d925ca2aec0128a7a80934d1c8c34025802219cc2958ac10b7e19e4350959b20b620345a9854d0cbe2a9450940138cf23b9c9868abd25ca2bb41ba852729123b948c34007a9ce32e2002ca292039000e0f987d90092000c0fa81ed03e60b5c1588261000a012cab08007005202741c08581014d001e0f980070092000c0fa804b018255b403e807906fe50bc84a818721cd001e024800303ea0984025918506fe0e0403e961080070124130823d000a021ca3081f30812000c8b591511e0e3fcc02a820f222d000e0f98409009209841318003010e518400993c70236020403f80792706030404f86c9000e00940c084e916161caa012c48d0a3e0aac28296ca800f012411e8005010e51842aa8006802707cc204804904c208f40028003091a021ca30802b004a03e4060956d00f6038c0fd851f05561b24b658505041e001a002c049002607ca001c04903e6000c15882d305a20b2402b924d000a0e5442f87d8800b012c7fc9175009601240028059293e0a940a4405783e6558402481f300060b248be82b1000a0164800949f054a083c896405580aa015c02d82352225000e024808728c207cc00180590096212411e824914da458c78b826911da44b2134c20f009109268ad8f1129ae08d40a4c20f224901260249144814f42548ba8ff9014e4492003c05500ae016c77090c51fb2001c85a41419dd21aba08ec6690cee2de2075c805101e480436a85090621025633e8095154a0b62065d79d2866044a041c11d010613e205fc41108162f7204dc1b709e1020e19a8083017e020c04d907d067e0d0c77a8335051a059c0b58a5b0901026e04183350686296c1cc408381060cd4972833f068609cc14487dd01961a141ea88150136047c04090e48197112400f85c3019623ac0a48baa81974c645878bc1173219542ed89932ca5020e19f8335068609cc065808305120a1c3ee921b14aa044c2df83d5102a06ccacd880d0f7e1cd45c383d50136561c0904083866a020c05fd67b051e0d0c1ea904b017e2f841ed4083866a) (ReplayFast.packedGroup 6 0x2521a0d47b01290cfe28c8094867317f4a4843278bfa4e62191c33901290c4e9568094860f17f42c243038aba025217ac57301290ba62b4809485cf159c04a42d78aca0252169c60f01290b463048094859317cc04a42af8be20252155c5ef01290a3e2e980948513174404a42878af60252141c579012909a6215809484c7109c04a42598bfa161a128c5fd0af9092621780948483109404a422b885a025210bc6170129084e32a8651151107ce57d8ad71596019c55940cf819e0fa20f6c541096d079e20583fa83bb0cec03b869e81d30cac0ee40d982aa0362035c4e700d5039e07480e683c313440f040cb845a032a0efc06d2d1d0776036969080b3127402c41bf89820292069c32301a5003e040800e836f583c79d41a389d2117a07fc0ff081d0666193869282ff016c8264175836e4d02094c2210425044e1dc817e81b34844187858f0985018603080d881df04cc12840d782661bb2006c1290019032e01396848193178c451409583be025406580d703da20140aa92a10192134cbe28c508193077c0648a711ac62d9206bc095095a032c0ba84d109a603bc98d80d703ba0d2206bc0ef00da0c5408980d681df02540aa8805240203bc036831506564f6422440ef812a032c0ba84d309a212b41a480ef194e294c6b18b4682eb02540aa80cb007e201495092012f8a25a431c831500da30da089c0950196162c69588052636085c2b5858d2965035e0658b2f23e628ea064cc1901de332204ac17501ae4af40a78199019603240898651012a0a6418c848481af068c06b80950192044c06586512cea294a0d1c0c90196044c328809503461354b3a8a1c834705d406b8431012a0ac427186b32eee435c8da419981964fc406580ef1dd105d662e80c90226035c63f80cb0ca2066206bc0d7012a0ac4064863b0226032c036832d15a608a418a865124ba49a4408822a81af032404a82b101ae3b9408995ef012a098c08b80cb0192044c1ad8b6481af13bc26d84c5012a0ac40f986e726d24e2c0ba40c983ce001c19981e7012a0ac4120921b000e0cd433c86a3011a035c5638abd110e220c32f81f30fca5e0c9d2811711fe2b7c0df80772086366c7a38133034603249c4836d20bd035e0f380950562090490d86790d460924612865f0fca02ec47f81bf069e035a124c1e7000e0cd404680950562090490d86790d46045c32f87e511fe06fc1a78f4c83cf096424f809504c6045c33b825905623b9412086a30196197c26d90191fe21bcc082954103ce314414c8249057a1d2c3a08b650cb20ab2124c11705ca5e1433d94df19a5079e04a8263022e19dc1588ee50532079c17282490579079e1348259012a5e1433d81e72412205c8f393e9145d09a604a829904c6045c33b825905623b949fb881b1032205c5a9931523ce0af49f482e52f0a19ec3f78a6484c702546398c2527ee205c8f393e91475096604a82b11dca09042d7814f27b209040658259084649a440894b316c9096604a82b11dca090406594b90b5d090659d80950482327433a80ca84931d2c98a91e710324b9c2c994f48483090463f895105ca01b418a8c5d012a045c33b8299057a1d2c8f382488483090427e865f18ba025415888052392483c64e86a10cf223fc27992a884934fa452341fd868e07f20efc0cb17c60c844ec81de812b02545d0825918ba0924195806d18fe032c59d8659022606660cc82408493032c59d8c5d0cb23274124822a84b33174492852718fe32741208249900a472470f422b81964c6c3548c890b9608aa120c0cb26365fb4644822b81de2fd210bcb1b01de2d420f9c4ef1262533a0eec0ef194d02562248095124a044c0ee81f3102e1b44065865101961aa483580ef27e107ce08983212865079e2f485e31889077606581dd124a079c6288b6509b62be40fd8329042e03bc60c85cb19a631cc538822703e5085e6398cd319921fbc3e387b9284229c20fdc329238a0524b02963520260e5cab08dbc83e7314429585e503e6053c69d83a50b6e16ac1dd91d125821f1c83a41f381960a5c08986510db1079e0ee81e7047a40440f99269102207b20f9d1df16c907b60658b6523e629c20f3c1dd019608f480885eb1116077e06a89f283bb13bcbb241698d4606bc0344095812a032c2238b47052e138c32c8a531eb647cc6b1814f194e037e3308364812b025419580070226032c06f8b2f164a124435d8b1b257a03bc0a78b5113e62214bde8b59063a0acc54240df812a05a404a832b000e044c065865101be07740ef93f12cfd077e0658abd0d762aba0eec29701964af4077814f1eb6032c4ee8ee92cfd037e0658297012a0cac00381130ca217e40ee92bd076a03bc06f814f20d63ba47ad9035101a2994517859909b90776065865127e252cc0ccc80b0f5e492a0b4c0cb0656001c0898651184a138c14b81990a3a10c486b84d51e2a462c0c381688333032c95e814f02d33d6c51d4095819602545b292d70b5d025606586590b5e053c04a8f6b14e102565f180ca80d30bfc33e8329068a0254141828703ea188403485a6829357b48e281f510be17dc0a4411588aa0b1c8c040ef822a47d410d836701de139c687846d093e128476e826b0bad03be8fa821b039e04541b3819902d20ed4276846d07463b7407780b507d239f476d4199822a))))) (q (q (q (ReplayFast.packedGroup 6 0xc617482e7009d002603682af0d42018427480a300620604a30805b06ae0ccc1bf80a527aa002436940a5872e1494115843108d90026157805b06fe0d5c03686bd09d213f4350851327aa05fc3b9884d0e52391479b80f3041a1d1488e838b001100c6036832d01a20d5c27482af014a02c49aa8849018603141d1817f00f600a40188582814b55844ae80a380da0184350800b09d20294292837b1e1e06fc207832d01450296005806d00c21af427482af0d42144c0b380d31ace029207bc4190929034e7878461068233ea052c06109d2059c068800b1e1e559c2898e8f029e01b418a82af089a147419a821705120d5c196811d2bbe22acbd3876316a6189c050806510ce2fc45fb973916e1019614b8a0480c3002c28d937127aa018403280f72ee2385a032c51b26e201840a293d527720d3c157834d00b64da41d1851908850186030851b26e24f541a693692a660c02030c35d00161a84787936902d6148c05180a5081d00c633f818e8027270c45885348017002c00986bd26da19fc33c86810c7e18bc22382af00b60cb401889af09b65d1c0d780590a422e6cafc82172d72128425181632e22086c07b81c305c100c6009832d00b6002c35e936d0cfe19e4340863f09c6091c9b785b707b25ae40e195831fce4a1c01c40138026002c340862f0d42138c379806d0cf200c40308165290e43dc0124061aae2145c6854031888e01dcbbc815f0a75004e00586b905120dc400586b900da19e4340817f1fce0e84219970f1391002e00586a1088e19843268347055e533c189803100260d22018c4e30cc2111c1b2829f053a0564260816100620fd4947902a80271a841898447001619843268289055e0874ab88517059e05d4a67817f05c62572005c2af0016117c111831309c6533c0ae83930a8a130414796bf051605640a784470d420d241ab838506c207dc18a929b043a08c4326802f0c9e063c293954f08da0d540e48013061e1d8c7068061021a0bac65f964314cd01864f89643169d004e009859700c23ba447340619bb20ad2009c013056a007cb2187bb24020c3a009c0d327b21d8c5a987ef01ea0bac53e400b8d420abc0ae84e300c25504223835701a20e14079800b00fa01ec4b8802f2a0e160a005c31300c2550415794cf02ba0e4c2a2838527160d241ab929b1bbe1a840798333029a391406884e30982016c0b384cb088e4144a03823b19b253340378a551d7608040e980651c12004c6bb801b034a371c38783870806002a0e9cb07165a2c8c08b84f080cb0bac15a8237003d018602d8313055e533c0ae84e308da111c239865f04de5cdc1c98545270627bc3bb84c100c200bc947835303a612ac0a582af299e0d5c23481670392019420d853280cb29546b38b7305d62c62030c2af299e09bcb9b89ef029e559c04b81d706920e1419981c900ca01840548bd5242a2aa2030ce451d7a377c3b981a50e1e1c4c353876f07d6018420c86fb08410196032841b8a0620fa032ce451d7a377c3b980a921be20ec03292bb0f261bfc1f591a7083515162718447257a55c42d183bb07721504a65847308da197c1d1826f13de471c23d4541ac3e060229dd2bd2ae20ee4a65439382ba138c03b844702be4af4ab883b921f908ee1c9951c82bb05940ae823b2ae1145e2d185b10a2d08eeab085a30692097c4ae415d855e533c0ae92bd2ae2168c1a481ab2d7a08ea299cf471dfe007a17cc20d05f1149e4f78582835306a41b4451b8d020c4a28cc07b0185097e350825f0475145e99b83d88a13063476045079e4238ac7e94505983e16f462b450195c602ec61d44d79ca21c8c41f83cf09ae36b2278c4f10eae212c81344f19f7e3c7c1f98fbc89cf2eccb3a8a5889c3176c01044dd85a6097a26ccf2914a9133e33c80112f05131622c818d03163cca261ca391fd912f65ef8b2b18ae089c2e7903489731c5413f4211842212e40c48f9907a23e9a25cc61d20c512de0728a72892f007caf78a7289175f4453b410d8916007a028c4470c0900c624b8051021a00c42354171895a05c204ad6f7012907b62fe81ec83f717f40fd41698bfa05a2034c5fd00d1016602c80948963168404a44a38c0e025202dc05b012909f613e809485730ae404a449b8a2e025211dc23b0129126629d8094890f1d3c04a44838bfa1cf2160c2c1012911a6234809488f7442404a42b38bfa0aca13dc5fd04f506c60d8809488bf1bdc04a41e98bfa07a210cc21901290a2e1458094856f0adc04a410382060252068c0d10129115eb328094889b5d9c04a44498dfa0252221c5450129110624d8094887315c404a44319f6e0252217cf57012910b626c8094885717f4b974427afe60252212d2ab0129108e74a8094881f371404a417f82fe02520fbc1f7012910263bc809481e303c404a43f98bfa58ca1f7c48301290f9e2ac809487c34a7404a43df88f602521eecd7101290f667d88094879b4bc404a43c7887202521dec5fd2cf107e60fc8094836f06dc04a4285850a02521d7c5fd276d0e6e2fe91da87330f3404a4397927a02521cac5fd09710da61b48094871f17f41d74385af2a02521c0d7b501290dfeb9a809486f74dac04a437190c602521b6d2af01290d76b74809486af59ec04a416382c602521a7d5db01290d2673f8094868f15bc04a4085810a) (ReplayFast.packedGroup 6 0x432c80d503da2df40218c1d144603545be94bf0ec24c548068e06808703540d897428003035403a81ed16fa403400080d506b63072000c07503da052426f86b301aa2df428e86770b7e06bc32f849f03c643647f8810506aa5504000804320b5052606a85bf052e196472b8bfa80eb0a5c32c80d500ea2fec0aa8f5b1445047618e91df23a659f2077c329029101d606a8bdf0a3a137c4928c1d14561f0c4068ab516a607ec3f78c12808f0354023807501de2c84acd88052402288c0ad92e881df03546038bfb043e143a03ac0d500ea2fec077810300ca0354590865902062df41a38c0d14465b7c9f484cd0ec2111c12340ef81aa01d45fd8c1d0ca22c8414b8a2302b63d6a03ac0d5180e0794511404780ea07240aa851d087e090c0688357023a092c0f284d1249e1e943cb8047003e0554268924f0f561c2c3d28797262a079402d8299063203948fb93dd284e0234489848f01dd092e52a80e516e5090e28e856d0486486c55487c31631090e0698b19014219a414b959b06c620120e4c07517de14745e984f303924ee49b48bf3154e32bc1ab8b708393563432191b680eb002c04984e32b1a147400881c904860cac125849123120c741438aa300ea2aac33084f4850f147400580112816138c04981fb09c22f6427a80750cc23022125c0112816028428e8bdb0366177c14b959b0f8620344028ab10f0a48040fd8a1f181e3d6ca5f837503260ff2121c0110a3a16fc35991b11d26419c08b847908fe416c580423f8632045c82341c980162c6427180930a3a072452a8a2b09c21f0c4058bff15524c540fd82df16e506fe27781be81ab0c84125823f0486222c08185dd01aa279a125c23f111606cca1988171692279a07fc4f901fd091e32f81c6848708fc1218675162617a4b6689e6808b197c24f84df088e11ac02281e2848708fc5f18b00847f08fc58f82430206306c7be8a20847f400c11f8b1f068e28845bd8bdd0bd2302cad59208847f2c7c5bd831b2532205c8f3823e84872c7c2ee86df144108fea5f8a208477085c14494cc843b0a3c1f642039eea090c87f4201812613ca079c0f3185d07f66e1837683db0c843cd40bf817e0ef20ebd2c906421eb4a198c4683a70a3c1b64093888e024a0c8d5611ec5024e200809309ca2eb40b383e92a820ed41f6800b03da024c272800b002207f206fc1652031024e06f84e30125037e0058f0d00160ef42df81c901ba2014900880b262a2954271844703220b7c83d8e1525d235240a780df17ad0726005815d8cf2004400383332f05024e005841108162f747868659001610442058bdd0b7e23dc47982972b3659fc406880b100a268c0e483150632057400381fb1b1e28440498bd88393002c208840b17ba566c4029201297e38520c8d03b0a39003e007865f00ee0aa423740e180b60d12063c01f064a29da056c2e5094d025e008800881133b240c48eb280fb0824044407b835e137c03d81bf00fa02b428984a9012e2572056c0ad088e137c03d952f20b2558400c40ad837e00b426f802f0496025c2898190812f053c03e84df00f600cc25684fd0a4a078c25081eb0eee021c0eb83150e46135c72886b7079e205c8f391e52d462c7a03ec4df00fa00b40178167049501f622384df00f601f469d895d0b560eecab0854107b2126482c407d82c2056426f807b0012403c04b961f0a4a078c03e81eb2ace07dc15581f12fca0cc203dc6a30a2e34ec9c582c9047e01f403c807b01c206bc12481e30886108c21685bb047a0234a3084df015a1ddc0a780c7001213f4101831504c20ccc0b28d9b03a6391413f87150a85037605086a88067137c0df84fd035e016c02c808d00de0644250851307b234ecacf8159006601ec06381f70606072406280dd047a108c10183f102ca0ccca668e450a66366c25c41c9837e06bc0c8851300b60f6469d81c9006507de03d805b08120b249c581c982ce03b2019c05b037e064428983d91a76053c25084df2b3e02340d784ad001213f411f812907be00c404b837d03ae072472894cd2912135c39190b91dfe08d425e8033079e1034893836f1825064603781af00b2137c22386a3072e54bc11f82d305a2064403f810f0346521c9e8833d2a8252f4014802f0b0634ec2dc855b0462096c21c83d4832306bca9782d105a6137c1cb823f00b6023402c86a309fa058c1f783b31376086ca448961090259b40e4895d0e46059401994872546373429980d703224d2a037c4df050e127c80c8ff1072e043c03741d7907e50bc6b541bf835e137c0df829b004e0304071852283a7444403280a10909070e11681c30c1a57da0dfce17053600aca5093be82bb17fc5b9414d829a13cc9dc80f302aa0534279936927fa05720a6c01107c601b400880f30d7a05347878e8f241a06bc074952f26321004abd95df02ba4f6cb9d941482bb2b2c9cb8af0829b01b435e84e90022053490680b0829b13a40d7952f12ba5584180848308d903ce61480d301ca03a45c440e582aa10fc334829906a2045c18c941f0e961e5434340d38146034c2b68a5500da0cb405540d38146292407280d30c225a045d140d3949208bc07240a582aa10d48e640a381464d7c25b40a3814601b419684b68147327c66a8a5514e6170c62983ad2e56434c3ef40618eba2bf2004c1af0011)) (q (ReplayFast.packedGroup 6 0x19c07380112b36202c3d780a10b7e123405586892cfe19a456640b1893e137c03b849d066602c40f5938b020b0c9c0fd958081e7127c24685dd17c60c8436f979d1032205c3d786d101e60b9453986550f0d03ce2ee849f00ce566c03840e78e4e01c462b8aff023a29da038c32100e230a4565811d147d01c63378baf102e479ca5f81c080cf137c008848d01ce4f54079807100ce041466f846718f104161908909214220643d7868d01ea5f84539406789be039c03340718b7e037440291c9020a177403841058b7e037440587af09be039c0798659002212341eb868d00cf019c00f40f380ee004424681b300aa128424e80a10b7e037421b880b062a1ebc44f80e9966a19a485840678b86137c073801100ce06cc02a80a12cea59bc58840e780ee0ca4074406789be004424680e70e4e1b7c66f8c5718f219549d98cd701e652fca218761199a4c54077806681e701dc18a80e9868a02c49c281ea81cf089c2e1807709be127c06e9035100a053c90084930161035608a861281a731b45cc8877159502fe76881831d9502c6146819107b502b62ba91f506ce086c0d185e6814b1d349f440a38a5253ac14a87bb0e7e02b43114093a6c6201490085bf063249742c9847480e316fcb57959901e901be2768000807f055426881cd007d019666f8c79197a12445e78b6b05be5864346405f98f2001c0008c5700ca01bc038805f194501c627e805080df019427e84f918f2315c000840519be124403891af0b5e111c27181652bf24162032c00118ae101463c848d00e213f427c91b709f2543c79c973709c6039c70b405f8ebe0b5c66b40078002001c02484fd00de0194ac68c7918ae104427e85c109f20e3c7488093028e328c57f815500bd024e63c84fd0922014466f4075830a422a039c4e319b101be03b804909fa001c03282f700dd01c627e80011946087c162406f804a09b4194848a80cb001c0248c7900ca13f45e78319053201bc246805100e101be003804909fa31e45e78319053201bc038cca3043e12d2037c00718f22f3c08b804909fa16bc27c81ca80cb2f3c66f806709221d445b587ff0d19012600387270091017e1d4806500e24d4ca7d4049800e32f4003800100922f3c18c8c5700e61d8c02f4067979e0c6466f8be716d5017e53b94bf16d501260038c79138e272c00085c10562012418a832915fe08a402f8c5704ae0e9c30187810f12479c8e886d70a5a14bc31493e704a648cca29815302a2592202fc2291012315a024c00718f20004024805f18ae0e9c203806500e21dfc3ef816919be0f4c2828cd701de3332032c36b06ea471466b405f800e31e40008ca307520554bdf80070f5649a45b592e914ed012657f8229063a170462b8257074e101c301878123a2399c9aa8d44800f00042e0806f00ca019c04980750092319c195800714aa563461d83a707a632c402f850115c6180c114831d02121e0203ac32b0bc2177c2ed8c491582001c02f404980de019c049806500020cacac687dd0091017e07782b280930044003804918522b04629831d00bd012600380110b8201245658afb092246c2033c06506560004037806500ce10442e0958d09e6470400380f3009207ca033cc830656001c0a6406580de019c5d880650126563403a94e918cd01d65d88c67022e56340088075000250fc8788121005a047c040837911624a6c5d88c67022e30ec051909d0d4234bc0c286bd0c06353c7ce88ff0f0611dc3278eec8147419494d943f1162426c87781851f5101d6ac680a280cf01bcac6806700de0194049800100ea138c35990668147418494d943f1162426487581851f4901d6049801123620444049807501462e6418c918e814708fc2488bca80eb00442e084e301263a4c66c833b22f6165c19681471522045c56540678cf201bc0328011000e5634271865f03ba3362032c06f002201945d296f50002320c208958d09e6419494d943f1162426c877818506e50196037800100ce319c5cc829900ea0c5c032407580ce2b2c90d814c80cf01bc00085c100ea2ec49b980670f4e1eac5e59269000e3794052407580020ea418c80a280df00040df806d062a01bc03a80a5045e2b2c56b8f3d014719dc08b80e506a2028c6fb97be814b0cb454f4075837e03a2037c1bf01d2004411e8553000206fc79e85c1008e09c4215811f00de30bc1488c2880df08a42f085c10176186c30196f50f0234b48e84047974a011c5c4406584520a9a024c31d1cce051a023c61b153d000600080d5183e011c005835717f22dec032851c808f03540008c1f00920cac003851d002200040238c051836124405f958d2361012606a8001183e2dec02383190a3a00440328bf9012601bc5598bdd2b1a0122037c0d50002307c0238093180a486c1968c1b092256348c4406581aa000460f8319008e301405280e50452306c90d8ab2808f03540008c1f037e01b499c832b065a2dec5598bdd045202ec0ed851c8087127c2748397035201bc6924001808e0004036832d06560c5400481af037e13a400880650d6602c4021813501a5010e2df86510ac22572000c0d516420004274804301aa0a5c32c81af120201d40708427062a1d7455a407581aa06bc02c8a23020630741728429072e123428e87eb0cd2303434783030ffa304cb228bde8087) (q (ReplayFast.packedGroup 6 0x166c5d9400d801a181200ec009056a32ac5a18675002332a40048011197a17745a586df14ad0046004801d0022320c65e83031962178c0818a550cca4e3a008c011003b0d1c00bc00909b100460048b4b197a040c52a8665052e002c571815b0f31002e330828900b60ca400585b7045a55c4aeb81608017002416486a30b7210941dc81ef02c216ba004c0110012005c00580d114a9002e00b80110012002c00e802b00722cdc16f874b23ce4fa452140398056039400e402b805619440088357003a19a400b800900162e745838155052e10fc25d85990b2a03e2015c0110012005c0058c83003a0d5c0728bb0803b007400b801100122cb200ec01d0caa005c008800906ae2e3cb3a8a36803b005c008800918cd005e008800b06ae00ac01c8315002e097c2dd828f0512000400e80ab008e0a641538ad7191a14a40a38c2e808f00440058046803b00740088039002e097c147800127be135440292a12e1602c200ec0110072005c12f828f00020a24015835701a20024005807301f6025c03f801d00d9005e00880d1015e005c07a40af80720c54015801106ae002c05980af0ca2134477e80c1109e1fdcaf18a930f96007a060cb052cea27aa057c017166600440058357005600e405783331e6a0c54055830b0ec24c543a18017159603045d28b89112e1112060c2eb2c5a381a059c0b301630044005801706ae00ac05840b380720c54015801106ae034400b8009001613cc9dc80d9166642fc06940b198be2b148618b8c80db049c4ef403b89aa4fb49ef403980220024005806c80570044004800b0db5005e01580110012002c068803b002e000407d80b0802f00440bf80d10012002c27683670072005a058c01101a20d5c015800b00e6025c0588a4901425b7a058c011001600ac068835700e6261404bc0b1193d00ee00880d106ae00ac004800b0076000407d807300fe025c058c12714e5025e008800b01a20d5c004803b01f601cc03f80011a42079432b819680ff292464f8e71191501ce5d18bcb03ca007a036c4f307c100ee00880d106ae016c00482af00160a3c276821709e6090418993b90a4e18bc37390bb025500ae0088009055e002c342802b00e601b4000828f09da016c1ab821709e60c4c1f0936927720c5401c836716720ad456888c7190d00e60088009007600e2036c02b0022002c1ab84910cd21a140368ba5167e08e416f86552c321a3a036c5cb00d901ce015849100e61a14008805b0a720024157800b00fe0004147821709e6090429391bc80ff19a424880730022002c2e3806d192a333c6174073802200240058b6e80db135474f402b816610fc248802b01ca0044004800b09e62e249dc8d33178100ae0088356802f13cc189401382d60d2a008c02b002201b419680970aa50046009801100561a840ae8a5500e6053c04e816b02ca11b41aa807f002e19840588a2b16960b7465440b1901a201470692012a024ba45a14017a90e436400b407f82ba01cc0b5801100260594a4389ed14ae1f0c90689d680e701cc009832b065a09b403f89ed14ae1f0c4eb407f94aa09dc1098ae32cea2a52039c073015e0092039c0af0d420ccc1ed92e50eaa19841284013805602bc03f801304ea5724071855707b5004e00880af00fe004c03984f2802700ac05787f902fa05ac8e0801280ff00ac057832b065a4e2c458935508aa08046f7402da97e064c974402b815e00ac03680251d5a58e4146402b865a0cac05780b100fe06fc00882cb005600b4a9786bf0d7a2efcabc83a1031e0ebc1ca90812b7d01fe0588011015e01fc4ae8e1702d60594279846d21b255041ce8661075d01fe195811f059e18d41fc8255010201fc183402d805a3c3c323402b80563a3c32340b18666133a057c337015e06ac0d7817702be02c4a1e9333241a574c27940b182be05dc0d3835901fa02c434086e50b5613240ef40b182be0f22057c15f066e4da4bb2943d079102ae113822913c1019e0338077015602bc9ea8777058e184a057c0af0156052c03380770182385a057c69d0157019c03b80af1c2e02bc03b8067001a004405884552302053c0b28e8f01ce01fc03c84a1039e4e9c48580aa81cf01dc03380af0162030622a816b1c5e572429140b1815e01dc033800d0cbe115475297710d2a0402057c067015e5284225877727aa04fc03b8ea50c260b54194845d2a661202057d4a1089600ac3bb93d5027e01dc0338d59065e14d416a86610cbe07541368e2f2ac213f487d890b02164012033c00d002213ea006c0af00ce1a8c03b8011088e138c2d7815705ee24b40128083001a03040588330818302bc22384e30022019c35180ff1259003600880670b5e0bdc03b802502b2003419480c4801b02bc223801100ce16bc17b86a3125a266c27c807702ce0594041848d200a072c78e90b70a7a44cc006918081630b340dd82a109f2070a057c06700ee004413785af0eee049400880670b5e05640ab84e313de09bc041816507460ce412c83f5018207c2055c1b3004a0c54194805501425f547a4880514320c32033c4df093e02ac033849d020a06cc1728011091a02bc058869080cf02ac24f8011091a019c05781b30162039c7a4872f0cca2a2430f945c81cf03a45b540b183661fdc3fa86d1239228ac2a38b6a8157127c00880f30162) (ReplayFast.packedGroup 6 0x5c204dc009013501560048054837f002430a41198012046204cc009013106ee0048256836300241c641a9801256920cdc0091ca5064e0048900811700240454191801242ca0c7c0091c310636004901483070024352417f801228620bec00910e505b60048ccc82bb0024588415b80122a820abc0091785054e004833082a30024579414d80122b320a4c0091669051e0048b8a826b0024625412b80122b0a093c00915f904960048c5482430024650411d801213ea08ac00909ed04460048a8a821700245a0410980122b62083c00918c104160048c96820300245d340ff801230c207ec009179d03ee0048cde81f3002457f40f3801231e2075c00919ad03a60048c5681cf002453b40d98012328a069c00916d503460048b2a819700245af40c9801227e2060c00914e902ce00489e28163002452640af8012290204bc00914d502560048c4281270024575408f8012323a03fc00916ad01ce0048cc280a30a3c164828506d209a410b404d801256941ee814f0446473201fc05b007e008c00881b3009a0ca4b4980511dd201cc00081d304d2090415b808f0e5616d4212407389aa3922028c05b06525a4c181828903ae0db440b82f50da20f1c9ef8000809b0024011803f03660284008804d0606075c40b86d127be0004276817502e20302026c023007e06cc33280a11dd257acbbd8b02807f0044011803f02060d1c028804d0002153cbf6404d8012016c0468323068e1a1411e81d3299a09a4120872b07320da40268dbb02460be48c0911509ee08d4ad281671e050146004801113d2007c0cb82bf0f5a19c414c85290cae27ac40c9301089e10f44208000807f166c0118011057e00344f5402397c6002401f85cd0cb200448f988052402008c0f29675052e3d6cbe68c311716053cad2800109aa26742088d630016310a011c009007e47cc4029201101a1efc2e686590022025c028800103ca59d414b82271eb65f34a5f814f2b4a2e9c03980eb0046040c650849118c101ce0048805240252fc18a84cd1ac6323c1b390810196583ca308d7a80a3004401f91f3100a4804be68f14807f01cc01f832900a100fe004807300222f8c03f8ee9007e05d4526407f852e00445f18073008e52cc406880501261efc03f80b9012e088c6cc83cc81270024008880d100a1e14950920100fe18e411185930b3229340f383dc80ff002400892a1240218e4188853f149901ce0048011008e196400084d50b96113c357880d0f0a01cc03f932d0b2617946018a6b03ea405203fc07f031a3c5203fc4d50cb2172c357880524024e340c28f1480e7004402380010b96135432c86af101a1efc04b807f062a0ca40398c03003e02e41118093012901fe00880010b96135432c86af101a1efc03f809784e61cd402d407f89aa19642e586af101a1e14202826701724cb42c98c03206a061c4ce40738012172c26a8659062a0ca400f8297280228d460194130b261e04996406d80da11440b5834c80db057c0bb8f7a80a3002432c8011052e2f8c80a93d7149a56940a7862d02ea3ba2023c00917c628d200bc009146900460088009002e320c3d18cbc8023011c0288017166e00444f6822716460eb42f4928080a300245a64047808e004498d880524025a8c00b87a31485011e0048a591a92004200bc011008e014403685c9002e05b45d8401780da089c02882970022196c00b844709c6197c0e3876125c501b600480510022196c0238a5714b25b8c00f40518012011c5838b4d165a27b428a8b22802f002400b8047801201440238cbd18ce295c0368819269a30ea036c0110ed25082023c00900a2011c08180110b8a03740368d6314b101b600885c5008e040c06e8805240247240288297010e0c848f640518012011c081801114aa138c02d8b4d16962cb42cf80c906522d14a528630808f00240068047169a01b45a540478012011c65e8a570bba1b7a023c009002229546a483b714b100ae0048050801b0024006401794aa0044b65801717663b4cb6c8a58802f002400880170b8a5b2c52a86530cca57bcb608b7e803b002427c4011805601fc008801d020601cc02385dd0abe025c12e8a50812f007401580730022040c2df8659008e1aa440292012d4501fe008801d0056040c2df80730cb2011c354880524025a8c0cb4073802200740158103008e01b62ee859113d9011e0048b4d0012004400e802b1956040cacd880d00da32142df867d05fe011c57283290abe0994659908114b214ac2ed8eef0001011e00e802b008e0042036c009169a002400e802b0206004452c82270b7e40d40a78304808f1f0c081402b801200ac5a68297002229543288a5923e6089c7ad8805029e4804a0785af190900ae004801114aa194402385cd0d522014900802b2d46167a015c01d0056295433280110ca201b4119800a80db004402385cd14aa1944354880524025a8c2a8404794aa199400886512be227b2015cb43052e004452a86650ca2158a00ec011003a00aa01cc29505d619ac3a19315020e0ab415e819b057500ae0158a5500121944273402b80123b4c0048a550cca194414b96cb1ce50076008802b00390036223800c805700240158b4d14b20d1c01c94bf24d21c0201cc0092d9500ae004802b068e177401c86592d96577201cd6cd13d900ae00f8009068e)))) (q (q (ReplayFast.packedGroup 6 0x249402280190b7e09dc034806b056a134c126800106be01ca034d1dd008b01240168021003216fc00180b3022254240498045002213a4492849f02b6053421f80a2808b012400c80212a1200b42688141101a1efc6cc812a804300b400c80490006008402280b3019219644928011026e005a022c0030abe0064024806902220544022838880d309dc2f08021005a000c492801109a238fa010c003005a008426884d3002202b4000402180920064001806f0cb200840ae8111049a01a2037c0490b7e00640bf80030d5e2034402920100ae0114034c55f00d10116113802d0b7e14ac2ed80452e9601ba02bc0b303065c92022c5db0a5600b42df8003044e5c0cba583a5000202b40f4402d80ce000ca058019000600b402281af09d254bc9aa815300ae539c06f8d0a80af00648534045803201240018045034e06ac1a1808d0336054c01097c902e60a4c89480b2808b004400c80490106066c02b8044810700640a940578022139486e958d223d011666c815326aa015a016c019009204240588277005a020c04640198006025c0d78019023a0b0a00cc097035e000c274816900ce54bc009842b023e406400c8044812f040404b81c881df04544d34097802201242df800308020404077800109aa1ab4402920102363e5c4ce800d012e042a08dc6ad100a480405781492f9a2672080c003001f06ac0b78177001d03be033801101aa019c00884e5003a3f0206ac11509da3f0204bd7cd016101c6a5f80b080d701fc15a8983012501a62df804902a2032c4c181568093012403487a30bba0c84bce88170da2566c2c889ea80d301a4024c04906425e7440d87bf09fa5304004800080d31e8c2ee81cb14950126190806b00e25e7440b91e72d4628fc0088069012e0b94038832100d61a8c024979d102e479cb518819262a0a5ca13801e812f0044038832100d65e7440b91e72d46206c5a98003007228fc3f797850cf629a2038c06b002201a4190800316522cccb77881723ce27dc0bd8c69151205a4587406b802206bc033952f08020c84bce881b0f7e241a034c02d0021006607180188027000c0d7806b00264af2016c1af0059012600181af0bba01a4038403996525a8c519402d80ce04749b84021819209dc0884003809202840018321009224a4bce800380420124050800302ba59d406440038042025c0bf8003037e012405097d5101a202c4028785240200b43d7818d0072007a016d3e9044e4ba4016940f029e04040a38603257a0002067c15d27d2032204bc049014200842df817f0362025c06782a30221033e01081b1009216fcb3f94b3109e056c40587f72cea00e204bc0610365008602485bf012e008417681268043012432880972faa203440287310f0a48040108001019e02cc088812b005a180a067c5bf2cfe0c74064942b01a100860018049012e00840d780cf0baa19841b39505023a019c0d1826b0a3d033e32897d5100a48044068e0d0b7e04c4059967f0191008627586512faa203470685bf02fa019c13d92bd01aa540401083550802033a06ac0932cfe01fa04bc049000606fc32880d500025f5440687bf012e23ec00b409780021944bea880d0f0a2014900811b012e03bc0d0409780021944bea880d0f0a2d4c4029201012e202c3d78329056206bc27e852b0bb61384475964d04e609e413384e928f2104cb8183c107863b7cbe692b8812f07640fa964f012e0686065802d0c0604d208dc6512faa20343df88fb002e1944bea880d0f7e23ec70680d12842025206ac003009206fc19480a12faa203470688052402035403392a11016046c098804901425f544029201101a2d4c00184eb257a07ec0a792e9029203443f780ca82371ebc27580c9015e065c334811b2a021f4c34580b106aa10f417283b509924eec0d1942f0c9104c61138131052e5084a07808e8263042c03f8cc501a1035600183290baa03bc09880d5034104c603381af05f60bf4098826b023a147a0d0c64905b2083c1cd40d586520354132908081ab558403386f48093000c0d081c303aa13f402480d501d203cc07780eb272e09ec06c40d581a613f402480e709d605b406a82dd029e03a4079923508a603aa0eac0e701f603f418c80d3297e11f43b041c3834203e40dd831d01ce093c39691e7297e034a0d0c1a114e6177410a41a1864248a440b91e710361efc5a995ef0386068400f89f7052e1e8c5258a33147e1fbc47d8a6900020ed40fd9571029e012a0e1c3210bba1b7c0e1922910362d4c0d0805515122ccc59481fb0fde2d720e5c6df167d070e914881b0e6250ac3328703165100e6af486550071068600184eb0002137c26683210e0e382c64f416b993e2cfc7be8a4a81ab034c0b680e701b200960aa82dc8007072c001827503f9000e0ea81151d4a072c0e183bf002243ec0d080d5004a4604136820d02d642940c28fb528c21cac0018f1d07061b020b5c2752b9205ac0b384811c2d03560ea81150396370c13a82e506120354ae48e431c2d075600481c28397070c0e481cb039b057c0d441cb8392004408a817700ee13fa0e4c1c309da004400e8e5883870044000958d082200748db41898c3a06242668211079620ba0e0d03d20fd0026004884480cb0024032405f8012017a021c009008501860048060818f002406341718012) (ReplayFast.packedGroup 6 0x460048003000e0bd417481af01c20c5401580110026009404c402d801213a4016403b8942013a01cc0870e0500ce0048003055606bc29283a30a46016c1ec811d03ee55ba016c02d0012000c0d7852300f60472016c003001206bc02d824905a20b4c0b1802d067e144c09f851108b500b600484e91d42002400181af02c60384016813902ca000c26e86d2805b0024001801900b606bc16982d11a9a3bdc2908163024608ac12480e112ca36949c18cbb082a12fc00a929b0372096c2138d9f1d763a6c2618231034a00bc389957912e21cec52e827f1b8e091410190e3054a45ca015c0090006010a012d5ab2519008e14b865928864d64058866f1ce5006627e80088027001c1798cca8023125c003400f812a01fc09d81968013000c004805b002600640078011068a0086172801d8ca214dc7fe87f70b12201a008c0110012006400795ef062a50cc445881724f6479c3688b4927be000400f89e90652273c5e889eb297206a2007c00f036600245f18019803a002400c80c9004249a401196ab016500863288011102212cc9ef906b016205d400040198006007401080d1001219448f888052402089c009805b00220784067810b004a0b941a28427062a0444187891d029e0062012c01d00420044004865123e2202c3d78d3f0291008600180090ca247c4402920110161d0c11385cd00b6004c81a94bf029e0c541a282e510fe07140c380230a6254cc77f401d801e06cc00780090046022c03085cd0181004e0018009003a00fc011819f0022004c0008f1501a1004e0018009003a00fc00985cd033e00440e984011c42073408c401d8006008402d81ab0186004c0b9833703fe083c00e90b6804300440078009002617340cf81e502be037440285490256042478a801983520002009c0030356002400982c90186006401080bb063a0cdc7ca4021808e27a200cc0b317c6273a009c0030356069c0cf800f00b6002400880190802004c00083c705d20f7c0cb802109da05c40e680b080430024007884703ad0066001821707be00c41478197000211c40098805080a47240eb80168027135401d850b01821ecc3d883210da247249b186190d6d003e001800f02064f540098077094a0024008869d0432054c00c8001004600fc00e84d502ba53e40a440138006003c03b81032ad64f54740400f8056000c1cc8003001e040c008801301de01e408f84cd01c6045403640138006003c2768011022a269c1418432801f004400780208013000c0088009002600b400084ed022a00cc01284ff034e06ac12080848067000c009802d000213b400481150022129403b8e5904d20da2016c011005a001c19086250f525c2a016c0030026040c0048007167e2e941928347191a510c5254025801203540084021822a3f02009c0130f46001a009c00902d6001a005c00300b60c54305818e8013000c00580070026040c58789f70636089c16b800916521fec5ae80010bd20b6a009c003000e021c02d800b002200240008b33165206cc2488405074e3054af7808d18de206c40c881d16ba1e143d786d500261ce42868b55098e033441a970505e234fa005c0030042040c003800b06420094b5192692886207c15a928d06062f02012c007004a1d8440c93f70071009600383212d2a000c003834727ee1da4a108c408043002c01296950041009619080068017002c0018103004a0b5c534400b94e6001c00595ef003d002e00383210042206c40b878523ce000c14b8007064228cc00580010352053c025936504460f72005c003000e17a4008805b27c2538499689e106d602e419483e7238a21ac005978a804b007c14a8003000e031c946881723ce206c3c2801f1466009400081a9029e01340254025802215fc51f4021800e50cc4b5400d8bd2178c6154007800600341a3800301e603ec006800701fa039403280d9096200ca00cc00305060142006c0f302da003400380fd01ce034c07d80410e7e1d2416f400d82da003406c80d301ce006432d800701fa0a5421e84e30cbe071c3b093e88033001c07e86770cb60a54294945b0fa9003600380fd01a6196c0738529087e53ac44740078006001c08180fa800f03cc00380d9087e034c14b8655001a03acb1487a524aa03a2006c00301a619540798669000e036421f8297060605b4294877b0f760032009c0030605001e0748003000e03ac00980192ae2053c01084872a820e04019402181a607640fa80f9037608a42f6831d268623c200cc003076a00ca009c0110012017a003c0d301e6001c0b687ef0f8e1ee4006d42101cd001e07981750002039c1d385e50a56089c2e786e324ca1fba001c0490032008406c8003000e019c009800c8043006402480d301ce00940248019000e05b48fa80190092001c001816d005a073c056801100420064024800702da000c033817509da026c06c8e8f02aa0702016c049003205b42bb800280430064024816d000615d42bb85fa80330124016802100ae0064008804500d204dc04a406980920114016802100ae0064008813700d2579c00b4069805a0124010805700320044022813701a1015e32b865900fd0066024802d0042000c492817f008a006402b822500d2057403f8149063201ac92e4057832e007c057805700d714a421f80da80d3012401680210006)) (q (ReplayFast.packedGroup 6 0x5e0018009001a08840b18023001e0a241b680170162186c059401780060024015800d0442058c011800f06060a241b6800703220a5c00b8109024e054433384ae802f000c004802b001a0b9411081af02c614942468023001e0c0c00381910c36048408286670d1e1fdc8f396aa801f000c0048023005600341108309035e058c29283a300b61124a9380010846006c00b800f0012001c0d78237016200a4059400f800e023c04984d3001d006e0018009001a08840b1802b061206bc29295270846016c1d18449000211ec2dd8023003600740cb8027149229cc4ef802989a63c4a00ec003001200ac0068221061206bc0b185250746008c02d847b0b76112400095270846006c1728237063e2ba400e8ae6804f000c004802b001a088418481af02c614941d1802300b611ec2dd84490002549c211801b0bd2401a00dc02b004e002401581af003608dc3328c3e804f28cc51389d31462134c71c40238012000c015800d044206bc0b185250252016c019837f00f5006e00481af0e0608dc55c4017801206bc00b82370129004600180090a260b4c16881af01c211040d1810f2a82259437a97930d6500360048003001a006c03d400d8012000c01382490036000401684cd035e038418a811d0a42004432c85cb09a612841ef8031005200340838023011d003600683c4805300240018027049206bc01684cd023a148400d8001002212841ef84d3005600a46454011800600240d7802d099a009c08e85210456092400d8001002200ea014c0030012006c00081af01c20c54015802301e9009e00180090032006c000802d099a06bc070805b07b214942918035005251e47328027006e031411e8261023a34ec0b28e450072069449083cf1d7100e60018009035e016c732870d0e1e1c4c38f86a70e7600e47a081b5079e1c747614039800643b413f4037813a55bc08e40278006086c0e7823b004e0b2406240298012000c0d7802d099a016c1ec85250a4600d400d8001005600a4a6695bb0436073c11d8027006e01e405b8189015100de00184cd00660f7a01ac13f007100a600481af005200d40b3884c806b0064004800300b606bc01480350ee600f478581a50e261cec016801b099a149401b8f4119b60a0201bc00300320004266817902ca118c24a86fb01ae02fc1e88235223500d645391070416452a014c003001200f40d7805b0ee600b4266852307b2006c00083cb006e00a401c80431bbe00d401f804502f2391402040458032256407b4035899a018c1c3803502f21bba021c009000606bc01684cd00b60f64291801b007a00dc014803900020f2ca44803101da059c3a240298012000c0d7805b0ee61334292800100f2048c09f8145008255e401480b70311010600c841d0796377c01a8063007e1034104910c807f000c00c805b228e36548814037801200b40d784cd0a4a12840048003003200b400d803d006e016c0fc81af0ee61334291852507b2000401c84631bbe391401a8a1b034a018c389876f083e0fcc8a48d95220900de00480030032016c0fc8001035e1dcc26685230a4a0f6401f803908c6391401a81a500c6082410687131eda443c3b78d6c806b00240018019035e39140d287130ede010401a803700ba3f7c6b68f228083006400481af1c8a069438983cf0fe202240b38856807f00240d784a10a4900f60018009035e00b426685250036000402d883b007e00f41c889211f960f2c02080450942010a022ce972159010e0048003035e00b4266805b07b2149429180391d52006c41d803f007a0e444908fcb00020f2c02083cf1d72059c3b981f90dc20e1c86790ca808300640018fd103f2141a01ec03d000100fe0048003035e016c01684cd0a4614941ec801b0002048c01c8e45007b05e423180a88073567c08e401b8012000c00c802d099a06bc02d83bf04c6074c1bf82ab290a585c05a953302ce05e4add92430ee600e401f83910036248441d8f5d1f9641cc8658417012238ac3c581230de2414401e80bc807f00fc0968f27030a3f1201fc0090032000c0d7805b0ee60694389876f007e01048bb403f80ea3e0a01cc009000606bc02d826303a600b4266837f290a54cc1559617248656ec0bc8167077e00fc01c81331c2200640048003035e016c3b981a50e261dbc6ae84168073002400c8003077e098c0e9802d099a016c1bf94852a6606bc0b381792c2e56ec1559243007e00ac1c8892110763f2c83b850705de049401c8abe807f00240018019035e016c01a812f054a00fc1c8892110763d6471590ae807f00640048003054a04bc0d7805b0ee60694389876f007e44ac020c01900065e8201fd083030a3dc2016c009000600640d7805b005a13ac13181d306fe0aaca4296172a6605e4add924314ba1dcc23283e51d3629146cf80a71b8d00b6001800900f6000c0048001035e00b417a8e0101c20c5401580110cb21abc40688051c1a4724900803f065204349f48041131201c2020d3f71f4100fe0018009035e000401682f51c02004432c86af100a48040708315297e000c00481af000200b417a8e0100221964357880524020ba40708315007e4a440e8403f80e202cc30d80168023002400181af05ea380417480e1062a00ac0038f3d265e004421396eb0026206c012c0ab0fad004e0038053013d) (q (ReplayFast.packedGroup 5 0x240018005000e002c006800104c6074c4f48c8114f50036003800b000a005c00185cb001a00ac0d995ef07562c0c2138a7a801b00140058007005600840d9400b800a034400b800d0012000c02c84e900160044214800f04920e9c13e8000802300140648005029200140ae800b05ca05fc18c80a4801f005c00380090006001400582e5005606cc050805909d210a41248397019212340a487910cd2032c347830308461ff403f97ab0221002e00380170006001407080c9062a17341138149001e002c0ae8427022217b405d96610e5a1e0412983ff03b20dac1ba84870195003e00283a7075a000400a810a8017005c00380050012000c00680e1062a0324113925d24d220443b287090ec21e5c3b1802b0366002c0a48669091a1734b2080cb05560c0c1bf807f000214a4be9965b021612640a78117033a0fdc244400b802e001c00280030012032411385cd01c20c54274952f0a420dec00083a70016057492e87632c820044065400b800e002400b8003000a0dec00083a709d254bc20083970192089c2e680e1062a016421c81110bda02ecb30800e800f002427480050016001c599400b800a005c004800300160154213832905fa0bec24d816305120ae4a938524800f000c002800702062c3c4fb85151651002e0028b330026001400580010b9e27da009c005000e2a242f580130642066440b82292cc1004e002800b00020e9c594400b801a005c0048003000a10bc275826303a60dfc1bd83d905560e8c00d800b00262ca45ae881b16a61fbc5994017835e002200ac0030012115c0b392bc801f1e041fd400d8006016a002c009001a003c0a5808102460bf409e8143000a088408e81ac800b002400181af06f6000413882d305a208840d684e900b61a8c6a6833303020b040ac84bf002a3cfc0dc801712e200bc118823d000a08142848ea703163aaa002c5b30032007411a84c51eb20654002401d803e0c940c640198006006422c8235041201f469b8f5e802f005c0d8820507a2081a00bc00304ce06dc91b811302c1003e00484e90012000c02d800d0442058c1ec802b035e149424683a30252008c0078289060603c41b685d90036000400b801d0b96173c0138a7313c219b4014944728390076015801d1e7a009c295866d005a00a401287fc805b1c0c57d4029801a0b9432a868e804f3354b508af0803b0034172802b0cb200747fe802719262bbc1d88a66804f19b421d401d8056566462381bd157d005e0018009001a08840b1805b07b206bc2928129003600040078303004600ac24682e5000e064c00b80ff024a04d42698667073d006e00180b50439) (ReplayFast.packedGroup 1 0xac00280010016003c00395990365000600085cb000d000600080050012003400b800b0006001c217837b014206cc2468c4c801f00342f4800a801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33140 : (runProg 6 (evenMask 217) (s33140,get4 s33140 0) p33140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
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
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [48, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h29 h47 h64 h78 h94 h96 h103 h106 h107 h116 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u93 := (R u29 Z1447 29)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s33140 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R Z7164 u47 47),(R u1 Z5 1)⟩,⟨Z970,(R Z5094 u86 86),Z970,Z970⟩,⟨Z2030,Z5689,Z2030,Z2030⟩,⟨(R (R Z2880 u52 52) u64 64),Z6378,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z4236,(R (R Z7306 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R Z1208 u32 32),(R Z5202 u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2204,Z5820,Z2204,Z2204⟩,⟨(R u121 Z3038 121),Z6630,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4482,(R (R Z7500 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1429,(R Z5315 u90 90),Z1429,Z1429⟩,⟨Z2467,Z5973,Z2467,Z2467⟩,⟨Z3418,Z6835,Z3418,Z3418⟩⟩,⟨⟨(R u78 Z700 78),Z4656,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u78 Z700 78)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5458 u103 103),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u116 Z2715 116),Z6181,(R u116 Z2715 116),(R u116 Z2715 116)⟩,⟨Z3682,(R (R Z6981 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3910 u90 90),Z7193,(R u65 Z26 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R Z5136 u86 86) u126 126),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z2056,(R (R Z5718 u103 103) u107 107),Z2056,Z2056⟩,⟨(R u57 Z2920 57),Z6430,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4272 u90 90) u103 103),(R Z7392 u47 47),(R u65 Z214 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5221,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u106 Z2281 106),Z5836,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6700 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R (R Z4518 u103 103) u107 107),(R (R Z7545 u64 64) u128 128),(R (R Z545 u79 79) u107 107)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5362 u90 90),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R Z2503 u128 128),(R Z6018 u47 47),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3501,Z6886,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z765 15),Z4696,(R (R Z7814 u64 64) u128 128),(R u15 Z765 15)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5484,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u117 Z2739 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3733,(R Z7019 u47 47),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4158 u86 86),Z7242,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1134,(R (R Z5164 u86 86) u107 107),Z1134,Z1134⟩,⟨(R u57 Z2097 57),(R (R Z5741 u103 103) u126 126),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2939 121),Z6478,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4310 u90 90),Z7428,(R (R Z329 u79 79) u103 103)⟩,⟨Z1367,(R (R Z5266 u103 103) u126 126),Z1367,Z1367⟩,⟨Z2336,(R Z5855 u126 126),Z2336,Z2336⟩,⟨(R Z3258 u128 128),Z6749,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4550 u103 103),(R (R Z7626 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5396 u90 90),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u116 Z2598 116),Z6057,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3564,(R Z6914 u47 47),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z854 65),(R Z4724 u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1926,(R Z5501 u126 126),Z1926,Z1926⟩,⟨(R u53 Z2756 53),Z6277,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3780,(R Z7050 u47 47),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4190 u90 90),Z7278,(R u4 Z156 4)⟩,⟨Z1172,(R (R Z5181 u86 86) u126 126),Z1172,Z1172⟩,⟨(R u106 Z2176 106),(R Z5795 u107 107),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6569,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4354,Z7462,(R u68 Z366 68)⟩,⟨Z1392,Z5295,Z1392,Z1392⟩,⟨(R u106 Z2379 106),Z5874,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3355,(R Z6790 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z682 78),(R Z4618 u107 107),(R (R Z7677 u64 64) u128 128),(R u78 Z682 78)⟩,⟨(R u106 Z1749 106),(R Z5412 u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u116 Z2695 116),Z6105,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3593,Z6938,Z3593,Z3593⟩⟩,⟨⟨Z935,(R (R Z5071 u86 86) u126 126),Z935,Z935⟩,⟨Z1964,(R Z5672 u107 107),Z1964,Z1964⟩,⟨(R u53 Z2810 53),(R Z6340 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3827,Z7091,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,Z7176,(R u1 Z11 1)⟩,⟨(R u4 Z982 4),(R Z5098 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2035,Z5693,Z2035,Z2035⟩,⟨(R u116 Z2891 116),(R Z6390 u47 47),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u1 Z176 1),Z4240,(R (R Z7342 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u96 Z1217 96),(R (R Z5206 u90 90) u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2214 u47 47),Z5824,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3073 u52 52) u64 64),(R (R Z6649 u64 64) u128 128),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4488,Z7508,(R Z464 u42 42)⟩,⟨(R Z1444 u90 90),(R Z5321 u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R (R Z2477 u47 47) u64 64),Z5981,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3465,(R (R Z6855 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z710 15),Z4670,Z7782,(R u15 Z710 15)⟩,⟨(R u4 Z1827 4),(R (R Z5462 u103 103) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),Z6189,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3688,Z7001,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4124 u86 86),Z7197,(R u65 Z30 65)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R (R Z5141 u86 86) u103 103),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z2071,(R (R (R Z5723 u103 103) u107 107) u126 126),Z2071,Z2071⟩,⟨(R u57 Z2927 57),(R (R Z6446 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z228,(R Z4284 u90 90),Z7400,Z228⟩,⟨Z1308,Z5251,Z1308,Z1308⟩,⟨Z2287,(R Z5841 u126 126),Z2287,Z2287⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),Z6715,(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4526 u103 103),Z7553,(R u4 Z554 4)⟩,⟨(R u96 Z1584 96),(R (R (R Z5371 u90 90) u103 103) u126 126),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6029,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3531,Z6895,Z3531,Z3531⟩⟩,⟨⟨(R u78 Z797 78),(R Z4704 u126 126),(R (R Z7826 u64 64) u128 128),(R u78 Z797 78)⟩,⟨(R u53 Z1879 53),Z5488,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2743 117),Z6238,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3739,(R Z7024 u47 47),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4165 u86 86),Z7260,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1146,(R Z5169 u86 86),Z1146,Z1146⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5745 u103 103) u126 126),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2943 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4324,Z7436,(R u4 Z335 4)⟩,⟨Z1375,(R Z5282 u107 107),Z1375,Z1375⟩,⟨Z2346,Z5859,Z2346,Z2346⟩,⟨Z3263,Z6757,Z3263,Z3263⟩⟩,⟨⟨(R u68 Z590 68),(R Z4594 u107 107),Z7636,(R u68 Z590 68)⟩,⟨(R u1 Z1672 1),(R Z5400 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,Z6070,Z2611,Z2611⟩,⟨Z3572,Z6921,Z3572,Z3572⟩⟩,⟨⟨Z885,(R Z4730 u126 126),Z885,Z885⟩,⟨Z1933,Z5505,Z1933,Z1933⟩,⟨(R u53 Z2760 53),Z6293,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3787,(R (R Z7067 u64 64) u128 128),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4208,(R (R Z7286 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1177,(R (R Z5185 u86 86) u126 126),Z1177,Z1177⟩,⟨(R u106 Z2182 106),(R (R Z5805 u107 107) u126 126),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3002 57),Z6578,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4364 u126 126),(R (R Z7473 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1397,(R Z5301 u126 126),Z1397,Z1397⟩,⟨(R u106 (R u78 Z2387 78) 106),Z5898,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨Z3373,Z6802,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z687 78),Z4626,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u78 Z687 78)⟩,⟨Z1761,(R Z5416 u90 90),Z1761,Z1761⟩,⟨(R u116 Z2699 116),Z6118,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3613,(R (R Z6945 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z943,(R (R (R Z5077 u86 86) u90 90) u103 103),Z943,Z943⟩,⟨Z1972,(R Z5677 u107 107),Z1972,Z1972⟩,⟨(R u53 Z2820 53),Z6349,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3833,Z7107,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,Z7182,(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R (R Z5127 u86 86) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2044,(R Z5700 u126 126),Z2044,Z2044⟩,⟨(R u116 Z2898 116),Z6402,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4248 u126 126),(R Z7367 u47 47),(R u1 Z186 1)⟩,⟨(R Z1231 u86 86),(R Z5213 u107 107),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2248,Z5828,Z2248,Z2248⟩,⟨(R (R Z3077 u52 52) u64 64),(R Z6661 u47 47),(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩,⟨⟨Z493,Z4498,Z7516,Z493⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5326 u90 90),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2482,Z5993,Z2482,Z2482⟩,⟨Z3471,(R Z6866 u47 47),Z3471,Z3471⟩⟩,⟨⟨(R u15 Z717 15),Z4678,(R (R Z7790 u64 64) u128 128),(R u15 Z717 15)⟩,⟨(R u68 Z1848 68),(R Z5475 u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),Z6210,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3692,Z7005,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4131 u86 86),Z7206,(R u65 Z34 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5145 u86 86) u103 103),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2077 u103 103),(R Z5731 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2931 121),Z6458,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4294 u90 90),Z7405,(R Z254 u14 14)⟩,⟨Z1341,Z5255,Z1341,Z1341⟩,⟨Z2313,(R Z5845 u126 126),Z2313,Z2313⟩,⟨Z3211,Z6723,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z561 4),(R Z4534 u103 103),(R (R Z7563 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R Z5387 u90 90) u107 107),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6037,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3540,Z6902,Z3540,Z3540⟩⟩,⟨⟨(R u96 Z803 96),Z4711,(R (R Z7836 u64 64) u128 128),(R u96 Z803 96)⟩,⟨Z1893,(R Z5492 u126 126),Z1893,Z1893⟩,⟨(R u117 Z2748 117),Z6249,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3758,(R Z7031 u47 47),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4172 u86 86),Z7265,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1154,(R Z5173 u86 86),Z1154,Z1154⟩,⟨(R u106 Z2163 106),(R Z5749 u103 103),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2947 57),Z6506,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4336 u107 107),(R Z7441 u47 47),(R u4 Z345 4)⟩,⟨Z1381,Z5286,Z1381,Z1381⟩,⟨Z2351,(R Z5864 u126 126),Z2351,Z2351⟩,⟨Z3331,Z6773,Z3331,Z3331⟩⟩,⟨⟨(R u29 (R u15 Z611 15) 29),(R Z4602 u107 107),(R Z7657 u47 47),(R u29 (R u15 Z611 15) 29)⟩,⟨(R u65 Z1700 65),(R Z5404 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,Z6078,Z2639,Z2639⟩,⟨Z3579,Z6926,Z3579,Z3579⟩⟩,⟨⟨(R Z913 u86 86),(R Z5058 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1942,(R (R Z5654 u103 103) u107 107),Z1942,Z1942⟩,⟨(R u117 Z2780 117),Z6302,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3801,Z7074,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4220 u107 107),Z7295,(R u68 Z164 68)⟩,⟨Z1181,(R Z5189 u86 86),Z1181,Z1181⟩,⟨(R u106 Z2186 106),(R (R Z5812 u107 107) u126 126),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3012 57),(R (R Z6598 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4368,(R (R Z7478 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R Z1415 u32 32),(R Z5305 u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2448 u103 103) u107 107),Z5934,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3382,(R (R Z6817 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z691 78),Z4634,Z7708,(R u78 Z691 78)⟩,⟨Z1773,Z5446,Z1773,Z1773⟩,⟨(R u116 Z2704 116),(R (R Z6166 u64 64) u128 128),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3639,Z6952,Z3639,Z3639⟩⟩,⟨⟨Z956,(R (R Z5083 u86 86) u90 90),Z956,Z956⟩,⟨Z1976,Z5681,Z1976,Z1976⟩,⟨(R u117 Z2834 117),Z6357,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3840,Z7124,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R (R Z7187 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R Z5132 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2052,Z5704,Z2052,Z2052⟩,⟨(R u57 Z2914 57),Z6416,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4254 u90 90),Z7383,(R u65 Z207 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5217,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R Z2266 u42 42),Z5832,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u116 Z3092 116),(R (R Z6685 u64 64) u128 128),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z517,(R Z4506 u126 126),(R (R Z7538 u64 64) u128 128),Z517⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5356 u90 90),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2491,Z6009,Z2491,Z2491⟩,⟨Z3489,(R (R Z6877 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4688 u126 126),Z7799,(R (R u15 Z729 15) u47 47)⟩,⟨(R u68 Z1857 68),(R (R Z5479 u107 107) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),(R Z6222 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3721,Z7010,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4144 u86 86),(R (R Z7226 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1100 u30 30),(R (R Z5159 u86 86) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2081 u103 103),(R Z5735 u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2935 121),Z6469,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z281,(R Z4304 u90 90),Z7412,Z281⟩,⟨Z1358,(R Z5262 u103 103),Z1358,Z1358⟩,⟨(R Z2320 u61 61),(R Z5850 u126 126),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6733,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4542 u103 103),(R (R Z7587 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u96 Z1637 96),(R Z5391 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2560,Z6045,Z2560,Z2560⟩,⟨Z3547,Z6908,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z843 65),(R Z4716 u126 126),(R Z7843 u47 47),(R u65 Z843 65)⟩,⟨(R u117 Z1914 117),Z5496,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2752 117),Z6261,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3763,Z7041,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4180 u86 86),Z7273,(R u4 Z146 4)⟩,⟨Z1165,(R Z5177 u86 86),Z1165,Z1165⟩,⟨(R u106 Z2171 106),(R Z5789 u107 107),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2953 57),Z6518,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4344,Z7457,(R u4 Z352 4)⟩,⟨Z1388,Z5291,Z1388,Z1388⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z5869 u126 126),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3341,Z6784,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z634 78),(R Z4610 u107 107),(R (R Z7666 u64 64) u128 128),(R u78 Z634 78)⟩,⟨(R Z1734 u42 42),(R Z5408 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2658,(R Z6092 u47 47),Z2658,Z2658⟩,⟨Z3585,Z6932,Z3585,Z3585⟩⟩,⟨⟨Z917,(R Z5067 u86 86),Z917,Z917⟩,⟨Z1957,(R Z5658 u103 103),Z1957,Z1957⟩,⟨Z2806,Z6322,Z2806,Z2806⟩,⟨Z3808,(R Z7079 u47 47),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4228,Z7301,(R u68 Z168 68)⟩,⟨Z1195,(R Z5193 u90 90),Z1195,Z1195⟩,⟨Z2193,(R (R Z5816 u107 107) u126 126),Z2193,Z2193⟩,⟨(R u121 Z3026 121),(R Z6617 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4472 u103 103),(R (R Z7485 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1420 u32 32),Z5309,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),Z5965,(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,⟨Z3412,(R Z6826 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4646,Z7719,(R u94 (R u78 Z695 78) 94)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5451,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u116 Z2709 116),Z6173,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3651,(R (R Z6970 u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨Z966,(R (R Z5087 u86 86) u90 90),Z966,Z966⟩,⟨(R Z1998 u47 47),(R Z5685 u126 126),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2847 117),Z6369,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3860,(R Z7155 u47 47),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R (R Z7169 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R Z5095 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2031,Z5690,Z2031,Z2031⟩,⟨(R (R Z2881 u52 52) u64 64),Z6381,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z4237,Z7313,(R u68 Z173 68)⟩,⟨(R u96 Z1213 96),(R Z5203 u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2209,(R Z5821 u126 126),Z2209,Z2209⟩,⟨(R u121 Z3040 121),Z6634,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z436,Z4484,Z7504,Z436⟩,⟨Z1430,(R (R Z5316 u90 90) u103 103),Z1430,Z1430⟩,⟨Z2469,Z5974,Z2469,Z2469⟩,⟨Z3422,(R (R Z6838 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u15 Z706 15),Z4658,(R (R Z7775 u64 64) u128 128),(R u15 Z706 15)⟩,⟨Z1818,(R Z5459 u103 103),Z1818,Z1818⟩,⟨(R u116 Z2716 116),Z6182,(R u116 Z2716 116),(R u116 Z2716 116)⟩,⟨Z3683,Z6986,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3914,Z7194,(R u65 Z27 65)⟩,⟨Z1023,(R Z5137 u86 86),Z1023,Z1023⟩,⟨Z2067,(R (R Z5719 u103 103) u107 107),Z2067,Z2067⟩,⟨(R u57 Z2921 57),Z6433,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4278 u90 90) u107 107),(R (R Z7394 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1290,(R Z5247 u103 103),Z1290,Z1290⟩,⟨(R u106 Z2282 106),(R Z5837 u126 126),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z546,(R (R Z4520 u103 103) u107 107),Z7548,Z546⟩,⟨(R u15 Z1570 15),(R (R Z5366 u90 90) u103 103),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2504 u128 128),(R (R Z6025 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3503,Z6887,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z767 15),Z4698,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u15 Z767 15)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5485,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u117 Z2740 117),Z6233,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3735,(R (R Z7021 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R Z4160 u86 86),(R (R Z7247 u64 64) u128 128),Z88⟩,⟨Z1135,(R Z5165 u86 86),Z1135,Z1135⟩,⟨(R u57 Z2099 57),(R Z5742 u103 103),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2940 121),(R Z6482 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4311 u90 90),Z7430,(R (R Z332 u79 79) u103 103)⟩,⟨Z1370,(R Z5267 u103 103),Z1370,Z1370⟩,⟨Z2342,Z5856,Z2342,Z2342⟩,⟨(R Z3259 u128 128),Z6752,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4552 u103 103),(R (R Z7629 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5397 u90 90),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u116 Z2599 116),Z6058,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3566,(R (R Z6916 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z859,Z4726,Z859,Z859⟩,⟨Z1928,Z5502,Z1928,Z1928⟩,⟨(R u53 Z2757 53),(R Z6284 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3783,(R (R Z7052 u64 64) u128 128),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4194,Z7279,(R u4 Z157 4)⟩,⟨Z1174,(R Z5182 u86 86),Z1174,Z1174⟩,⟨(R u106 Z2177 106),(R Z5796 u107 107),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2999,Z6573,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z367 68),Z4356,Z7464,(R u68 Z367 68)⟩,⟨Z1393,(R Z5296 u126 126),Z1393,Z1393⟩,⟨(R u106 (R u78 Z2381 78) 106),Z5878,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3357,(R (R Z6792 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z683 78),(R Z4620 u107 107),(R Z7679 u47 47),(R u78 Z683 78)⟩,⟨Z1750,(R (R Z5413 u90 90) u126 126),Z1750,Z1750⟩,⟨(R u116 Z2696 116),Z6106,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3594,Z6940,Z3594,Z3594⟩⟩,⟨⟨Z938,(R Z5072 u86 86),Z938,Z938⟩,⟨Z1966,(R Z5673 u107 107),Z1966,Z1966⟩,⟨(R u53 Z2817 53),(R (R Z6345 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3828,Z7095,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,Z7177,(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R Z5099 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2038,(R Z5696 u126 126),Z2038,Z2038⟩,⟨(R u116 Z2892 116),(R (R Z6398 u64 64) u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u1 Z180 1),Z4242,Z7347,(R u1 Z180 1)⟩,⟨Z1218,(R Z5207 u90 90),Z1218,Z1218⟩,⟨(R Z2215 u47 47),Z5825,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3074 u52 52) u64 64),(R (R Z6650 u64 64) u128 128),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4490,(R (R Z7511 u64 64) u128 128),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5323 u90 90),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R (R Z2478 u47 47) u64 64),Z5982,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3467,Z6856,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z711 15),Z4672,Z7783,(R u15 Z711 15)⟩,⟨(R u4 Z1831 4),(R Z5463 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),Z6201,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3689,Z7002,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4126 u86 86) u90 90),Z7198,(R u65 Z31 65)⟩,⟨(R u53 (R u29 Z1043 29) 53),(R (R Z5142 u86 86) u103 103),(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨Z2072,(R Z5727 u103 103),Z2072,Z2072⟩,⟨(R u57 Z2928 57),(R (R Z6448 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4286 u90 90),Z7402,(R Z249 u14 14)⟩,⟨(R Z1310 u30 30),Z5252,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2293 u107 107),Z5842,(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),Z6716,(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4528 u103 103),(R (R Z7556 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u96 Z1586 96),(R (R Z5372 u90 90) u103 103),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6030,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3534,Z6897,Z3534,Z3534⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4706,(R (R Z7829 u64 64) u128 128),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u53 Z1883 53),Z5489,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2744 117),Z6241,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3741,(R (R Z7026 u64 64) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4166 u86 86),Z7261,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1150,(R (R Z5170 u86 86) u126 126),Z1150,Z1150⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5746 u103 103),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2944 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4326 u103 103),Z7437,(R u4 Z339 4)⟩,⟨Z1377,(R (R Z5283 u107 107) u126 126),Z1377,Z1377⟩,⟨Z2347,(R Z5860 u126 126),Z2347,Z2347⟩,⟨Z3317,Z6758,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z592 68),(R Z4596 u107 107),Z7637,(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),(R (R Z5401 u90 90) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6073,Z2613,Z2613⟩,⟨Z3574,Z6923,Z3574,Z3574⟩⟩,⟨⟨Z887,(R Z4731 u126 126),Z887,Z887⟩,⟨Z1935,(R Z5506 u126 126),Z1935,Z1935⟩,⟨(R u53 Z2761 53),Z6294,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3789,Z7068,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4210 u103 103),(R Z7287 u47 47),(R u68 Z161 68)⟩,⟨Z1178,(R Z5186 u86 86),Z1178,Z1178⟩,⟨(R u106 Z2183 106),(R Z5807 u107 107),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3003 57),Z6581,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4365,Z7474,(R u68 Z379 68)⟩,⟨Z1398,Z5302,Z1398,Z1398⟩,⟨(R u78 Z2389 78),Z5910,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3375,(R Z6803 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4628,(R Z7702 u47 47),(R u94 (R u78 Z688 78) 94)⟩,⟨Z1765,(R (R Z5417 u90 90) u126 126),Z1765,Z1765⟩,⟨(R u116 Z2700 116),Z6122,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3620,Z6947,Z3620,Z3620⟩⟩,⟨⟨Z944,(R (R Z5080 u86 86) u90 90),Z944,Z944⟩,⟨Z1973,(R (R Z5678 u107 107) u126 126),Z1973,Z1973⟩,⟨(R u53 Z2821 53),Z6350,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3835,Z7112,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,Z7183,(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R (R Z5129 u86 86) u107 107),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2046,Z5701,Z2046,Z2046⟩,⟨Z2901,Z6405,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z193 1),Z4250,(R (R Z7369 u64 64) u128 128),(R u1 Z193 1)⟩,⟨Z1235,Z5214,Z1235,Z1235⟩,⟨Z2249,Z5829,Z2249,Z2249⟩,⟨(R (R Z3078 u52 52) u64 64),(R (R Z6669 u64 64) u128 128),(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R u15 Z500 15),Z4501,Z7518,(R u15 Z500 15)⟩,⟨(R (R u29 Z1473 29) u61 61),(R (R Z5352 u90 90) u103 103),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2485,Z6001,Z2485,Z2485⟩,⟨Z3472,(R (R Z6868 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u15 Z719 15),Z4682,(R Z7791 u47 47),(R u15 Z719 15)⟩,⟨(R u68 Z1851 68),(R Z5476 u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),Z6213,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3696,(R Z7006 u47 47),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4132 u86 86),Z7209,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1082,(R (R (R Z5146 u86 86) u103 103) u126 126),Z1082,Z1082⟩,⟨(R Z2078 u103 103),(R Z5732 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2932 121),Z6461,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4298 u90 90),Z7407,(R u78 Z263 78)⟩,⟨Z1346,(R Z5256 u126 126),Z1346,Z1346⟩,⟨(R (R Z2316 u47 47) u61 61),Z5846,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6724,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4536 u103 103),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R (R Z5388 u90 90) u107 107) u126 126),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6038,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3542,Z6903,Z3542,Z3542⟩⟩,⟨⟨(R u96 Z804 96),(R Z4713 u126 126),(R Z7837 u47 47),(R u96 Z804 96)⟩,⟨(R u117 Z1903 117),Z5493,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),Z6250,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3759,(R (R Z7033 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4174 u86 86),Z7266,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1155,(R Z5174 u86 86),Z1155,Z1155⟩,⟨(R u106 Z2164 106),(R (R Z5750 u103 103) u126 126),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2948 57),Z6510,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4338,(R (R Z7443 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1384,Z5288,Z1384,Z1384⟩,⟨Z2356,Z5865,Z2356,Z2356⟩,⟨Z3335,Z6779,Z3335,Z3335⟩⟩,⟨⟨(R u29 (R u15 Z613 15) 29),(R Z4604 u107 107),(R (R Z7659 u64 64) u128 128),(R u29 (R u15 Z613 15) 29)⟩,⟨Z1706,(R Z5405 u90 90),Z1706,Z1706⟩,⟨(R u116 Z2645 116),Z6081,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3581,Z6928,Z3581,Z3581⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z5062 u86 86) u103 103),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1943,(R Z5655 u103 103),Z1943,Z1943⟩,⟨(R u117 Z2782 117),Z6305,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3803,Z7075,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4222,Z7296,(R u68 Z165 68)⟩,⟨Z1182,(R (R Z5190 u86 86) u126 126),Z1182,Z1182⟩,⟨(R u106 Z2187 106),(R Z5813 u107 107),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3013 57),(R (R Z6600 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4469 u103 103),(R Z7480 u47 47),(R u1 Z398 1)⟩,⟨(R Z1417 u32 32),Z5306,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z5953,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3384,Z6821,Z3384,Z3384⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4638,Z7714,(R u94 (R u78 Z692 78) 94)⟩,⟨Z1777,Z5447,Z1777,Z1777⟩,⟨(R u116 Z2705 116),(R (R Z6168 u64 64) u128 128),(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3641,Z6953,Z3641,Z3641⟩⟩,⟨⟨Z958,(R (R Z5084 u86 86) u90 90),Z958,Z958⟩,⟨Z1984,Z5682,Z1984,Z1984⟩,⟨(R u117 Z2836 117),Z6358,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3854,(R Z7142 u47 47),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,Z7188,(R u65 Z23 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R Z5133 u86 86),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z2053,(R Z5705 u126 126),Z2053,Z2053⟩,⟨(R u57 Z2916 57),Z6417,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4256 u90 90),(R Z7385 u47 47),(R u65 Z208 65)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5218,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R Z2268 u42 42),(R Z5833 u126 126),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u116 Z3093 116),(R (R Z6686 u64 64) u128 128),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4508 u126 126),Z7540,(R Z540 u79 79)⟩,⟨(R u29 Z1566 29),(R Z5359 u90 90),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2498,Z6010,Z2498,Z2498⟩,⟨Z3491,(R (R Z6880 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4690,(R (R Z7802 u64 64) u128 128),(R (R u15 Z730 15) u47 47)⟩,⟨(R u68 Z1859 68),(R Z5480 u107 107),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6224 u47 47),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3722,(R (R Z7015 u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4146 u86 86) u103 103),Z7229,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1101 u30 30),(R (R Z5161 u86 86) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2082,(R (R Z5736 u103 103) u126 126),Z2082,Z2082⟩,⟨(R u121 Z2936 121),Z6470,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4306 u90 90) u126 126),(R (R Z7422 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1363,(R Z5263 u103 103),Z1363,Z1363⟩,⟨(R (R Z2321 u47 47) u61 61),Z5851,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R (R Z3237 u47 47) u61 61),Z6734,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4544 u103 103),(R (R Z7604 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R u96 Z1638 96),(R Z5393 u90 90),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2581 u52 52),Z6046,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3548,Z6909,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z845 65),Z4718,(R (R Z7845 u64 64) u128 128),(R u65 Z845 65)⟩,⟨(R u117 Z1917 117),(R Z5497 u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2753,Z6266,Z2753,Z2753⟩,⟨Z3775,Z7042,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4182 u86 86) u126 126),Z7274,(R u4 Z147 4)⟩,⟨Z1166,(R Z5178 u86 86),Z1166,Z1166⟩,⟨(R u106 Z2173 106),(R Z5790 u107 107),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2955 57),(R Z6524 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4346,(R Z7458 u47 47),(R u4 Z353 4)⟩,⟨Z1389,Z5292,Z1389,Z1389⟩,⟨(R u106 Z2375 106),Z5870,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3351,Z6785,Z3351,Z3351⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4612 u107 107),(R Z7670 u47 47),(R (R Z651 u79 79) u93 93)⟩,⟨(R u106 Z1743 106),(R Z5409 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2665,(R (R Z6097 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3586,Z6934,Z3586,Z3586⟩⟩,⟨⟨Z924,(R Z5068 u86 86),Z924,Z924⟩,⟨Z1961,(R Z5660 u103 103),Z1961,Z1961⟩,⟨(R u53 Z2807 53),Z6326,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3809,Z7083,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4230,Z7302,(R u68 Z169 68)⟩,⟨Z1198,(R (R Z5197 u90 90) u103 103),Z1198,Z1198⟩,⟨Z2197,Z5817,Z2197,Z2197⟩,⟨(R u121 Z3027 121),(R (R Z6625 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4477 u107 107),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u96 Z1425 96),(R Z5310 u126 126),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),Z5966,(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,⟨Z3413,(R (R Z6828 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z696 78),Z4648,(R (R Z7722 u64 64) u128 128),(R u78 Z696 78)⟩,⟨(R Z1814 u103 103),(R Z5452 u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u116 Z2710 116),Z6174,(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3670,Z6971,Z3670,Z3670⟩⟩,⟨⟨Z967,(R Z5090 u86 86),Z967,Z967⟩,⟨(R Z2001 u47 47),Z5686,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2857 u103 103),Z6370,(R Z2857 u103 103),(R Z2857 u103 103)⟩,⟨Z3861,(R (R Z7157 u64 64) u128 128),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),(R Z5096 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2032,(R Z5691 u126 126),Z2032,Z2032⟩,⟨(R Z2882 u52 52),Z6382,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u68 Z174 68),Z4238,(R Z7329 u47 47),(R u68 Z174 68)⟩,⟨Z1215,(R Z5204 u90 90),Z1215,Z1215⟩,⟨(R Z2210 u47 47),Z5822,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3052,Z6637,Z3052,Z3052⟩⟩,⟨⟨Z440,Z4486,Z7505,Z440⟩,⟨(R u96 Z1438 96),(R Z5319 u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2472,Z5977,Z2472,Z2472⟩,⟨Z3430,Z6850,Z3430,Z3430⟩⟩,⟨⟨(R u15 Z707 15),(R Z4666 u126 126),(R Z7779 u47 47),(R u15 Z707 15)⟩,⟨(R u4 Z1822 4),(R Z5460 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2717 116),Z6185,(R u116 Z2717 116),(R u116 Z2717 116)⟩,⟨Z3684,(R Z6989 u47 47),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3970,Z7195,(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z5139 u86 86) u103 103) u107 107),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2068,(R (R Z5721 u103 103) u107 107),Z2068,Z2068⟩,⟨(R u57 Z2922 57),(R Z6438 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4280 u90 90) u107 107),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1302,(R Z5249 u107 107),Z1302,Z1302⟩,⟨(R u106 Z2284 106),Z5838,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3175,(R (R (R Z6708 u47 47) u64 64) u128 128),Z3175,Z3175⟩⟩,⟨⟨(R u4 Z548 4),(R Z4522 u103 103),(R Z7549 u47 47),(R u4 Z548 4)⟩,⟨(R u15 Z1572 15),(R (R Z5369 u90 90) u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2506 u128 128),(R (R Z6026 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3505,Z6889,Z3505,Z3505⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4700,Z7819,(R (R Z784 u14 14) u32 32)⟩,⟨Z1871,(R Z5486 u126 126),Z1871,Z1871⟩,⟨(R u117 Z2741 117),Z6234,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3737,Z7022,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4162 u86 86),Z7257,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1137,(R Z5166 u86 86),Z1137,Z1137⟩,⟨(R u57 Z2102 57),(R Z5743 u103 103),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2941 121),(R Z6484 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4312 u90 90),(R Z7431 u47 47),(R (R Z333 u79 79) u103 103)⟩,⟨Z1372,(R Z5277 u107 107),Z1372,Z1372⟩,⟨Z2344,Z5857,Z2344,Z2344⟩,⟨(R Z3260 u128 128),Z6755,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4590 u107 107),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5398 u90 90),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u116 Z2600 116),Z6065,(R u116 Z2600 116),(R u116 Z2600 116)⟩,⟨Z3568,Z6917,Z3568,Z3568⟩⟩,⟨⟨Z864,Z4728,Z864,Z864⟩,⟨Z1929,Z5503,Z1929,Z1929⟩,⟨(R u53 Z2758 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3784,Z7057,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4196,(R Z7280 u47 47),(R u4 Z158 4)⟩,⟨Z1175,(R Z5183 u86 86),Z1175,Z1175⟩,⟨(R u106 Z2178 106),(R Z5798 u107 107),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3000 57),Z6574,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4361 u126 126),Z7468,(R u68 Z372 68)⟩,⟨Z1394,Z5297,Z1394,Z1394⟩,⟨(R u78 Z2383 78),Z5886,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3359,Z6798,Z3359,Z3359⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4622,(R (R Z7681 u64 64) u128 128),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u106 Z1752 106),(R Z5414 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u116 Z2697 116),Z6109,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3595,Z6942,Z3595,Z3595⟩⟩,⟨⟨Z940,(R (R Z5073 u86 86) u90 90),Z940,Z940⟩,⟨Z1968,(R Z5675 u107 107),Z1968,Z1968⟩,⟨(R u53 Z2818 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3829,Z7103,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,Z7179,(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R (R Z5100 u86 86) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2039,Z5697,Z2039,Z2039⟩,⟨Z2895,(R (R Z6400 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z181 1),Z4244,(R Z7350 u47 47),(R u1 Z181 1)⟩,⟨(R u96 Z1226 96),Z5210,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2242,(R Z5826 u126 126),Z2242,Z2242⟩,⟨(R Z3075 u64 64),(R (R Z6652 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4494,Z7514,(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5324 u90 90),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R (R Z2479 u47 47) u64 64),Z5985,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3469,(R (R Z6862 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u15 Z713 15),Z4674,(R Z7784 u47 47),(R u15 Z713 15)⟩,⟨(R u4 Z1833 4),(R Z5473 u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),Z6205,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3690,Z7003,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4129 u86 86),(R Z7199 u47 47),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),(R (R Z5143 u86 86) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2073,(R Z5728 u103 103),Z2073,Z2073⟩,⟨(R (R u57 Z2929 57) u61 61),Z6449,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4288 u90 90),Z7403,(R Z250 u14 14)⟩,⟨(R Z1311 u30 30),Z5253,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2295,Z5843,Z2295,Z2295⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),Z6719,(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4530 u103 103),(R Z7558 u47 47),(R u4 Z557 4)⟩,⟨(R u96 Z1588 96),(R (R Z5383 u90 90) u107 107),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6033,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3538,(R (R Z6900 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u78 Z799 78),Z4708,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u78 Z799 78)⟩,⟨(R u53 Z1885 53),Z5490,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),Z6242,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3746,(R Z7028 u47 47),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4167 u86 86),(R Z7262 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1151,(R Z5171 u86 86),Z1151,Z1151⟩,⟨(R u121 Z2126 121),(R Z5747 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2945 121),Z6501,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4328 u103 103),Z7438,(R u4 Z340 4)⟩,⟨Z1378,(R Z5284 u107 107),Z1378,Z1378⟩,⟨Z2348,(R Z5862 u126 126),Z2348,Z2348⟩,⟨Z3323,(R Z6761 u47 47),Z3323,Z3323⟩⟩,⟨⟨Z595,(R Z4598 u107 107),Z7639,Z595⟩,⟨(R u65 Z1692 65),(R Z5402 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),Z6074,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3575,Z6924,Z3575,Z3575⟩⟩,⟨⟨Z888,(R Z4732 u126 126),Z888,Z888⟩,⟨Z1937,Z5507,Z1937,Z1937⟩,⟨(R u53 Z2762 53),Z6298,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3791,Z7070,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4212 u103 103),(R (R Z7289 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1179,(R Z5187 u86 86),Z1179,Z1179⟩,⟨(R u106 Z2184 106),(R (R Z5809 u107 107) u126 126),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3010 57),(R Z6592 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z384,Z4366,Z7475,Z384⟩,⟨Z1409,Z5303,Z1409,Z1409⟩,⟨(R u106 (R u78 Z2392 78) 106),Z5918,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3376,(R (R Z6805 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z689 78),Z4630,(R (R Z7704 u64 64) u128 128),(R u78 Z689 78)⟩,⟨Z1770,(R Z5443 u103 103),Z1770,Z1770⟩,⟨(R u116 Z2701 116),Z6142,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3633,Z6948,Z3633,Z3633⟩⟩,⟨⟨Z948,(R (R Z5081 u86 86) u90 90),Z948,Z948⟩,⟨Z1974,(R Z5679 u107 107),Z1974,Z1974⟩,⟨(R u53 Z2822 53),Z6353,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3837,Z7114,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,Z7184,(R u65 Z20 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z5130 u86 86),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z2047,Z5702,Z2047,Z2047⟩,⟨(R u116 Z2904 116),Z6406,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u65 Z202 65),Z4252,(R Z7380 u47 47),(R u65 Z202 65)⟩,⟨(R u57 Z1239 57),Z5215,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,(R Z5830 u126 126),Z2259,Z2259⟩,⟨(R u116 Z3086 116),(R (R Z6670 u64 64) u128 128),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u15 Z506 15),Z4502,(R (R Z7521 u64 64) u128 128),(R u15 Z506 15)⟩,⟨Z1553,(R (R Z5354 u90 90) u107 107),Z1553,Z1553⟩,⟨Z2487,Z6002,Z2487,Z2487⟩,⟨Z3473,(R (R Z6873 u64 64) u128 128),Z3473,Z3473⟩⟩,⟨⟨(R u15 Z722 15),Z4684,(R (R Z7793 u64 64) u128 128),(R u15 Z722 15)⟩,⟨(R u68 Z1853 68),(R Z5477 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),Z6214,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3718,(R (R Z7008 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4142 u86 86),(R Z7212 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,(R (R Z5147 u86 86) u103 103),Z1088,Z1088⟩,⟨(R Z2079 u103 103),(R Z5733 u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2933 121),Z6465,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4300 u90 90),(R Z7408 u47 47),(R u78 Z269 78)⟩,⟨Z1347,Z5257,Z1347,Z1347⟩,⟨(R (R Z2318 u47 47) u61 61),Z5847,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6725,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4538 u103 103),(R (R Z7577 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5389 u90 90) u107 107),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6041,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3543,Z6905,Z3543,Z3543⟩⟩,⟨⟨(R u1 Z814 1),(R Z4714 u126 126),(R (R Z7839 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u117 Z1905 117),Z5494,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2750 117),Z6257,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3760,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4176 u86 86),(R Z7269 u47 47),(R u4 Z144 4)⟩,⟨Z1158,(R Z5175 u86 86),Z1158,Z1158⟩,⟨(R u106 Z2166 106),(R Z5751 u103 103),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2950 57),Z6513,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4340,Z7453,(R u4 Z347 4)⟩,⟨Z1386,Z5289,Z1386,Z1386⟩,⟨Z2362,(R Z5866 u126 126),Z2362,Z2362⟩,⟨Z3337,Z6781,Z3337,Z3337⟩⟩,⟨⟨(R u29 (R u15 Z615 15) 29),(R Z4606 u107 107),Z7661,(R u29 (R u15 Z615 15) 29)⟩,⟨Z1712,(R (R Z5406 u90 90) u126 126),Z1712,Z1712⟩,⟨(R u116 Z2646 116),Z6082,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3582,(R Z6929 u47 47),Z3582,Z3582⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5064 u86 86) u107 107),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1945,(R Z5656 u103 103),Z1945,Z1945⟩,⟨(R u117 Z2785 117),Z6306,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3805,Z7076,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4224,Z7298,(R u68 Z166 68)⟩,⟨Z1185,(R Z5191 u86 86),Z1185,Z1185⟩,⟨(R u106 Z2188 106),(R (R Z5814 u107 107) u126 126),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3014 57),Z6601,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4470 u103 103),(R (R Z7482 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1418,Z5307,Z1418,Z1418⟩,⟨(R (R Z2450 u79 79) u107 107),Z5958,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3385,Z6823,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z693 78),(R Z4642 u126 126),(R Z7715 u47 47),(R u78 Z693 78)⟩,⟨Z1782,Z5448,Z1782,Z1782⟩,⟨(R u116 Z2706 116),Z6169,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3642,Z6955,Z3642,Z3642⟩⟩,⟨⟨Z961,(R (R Z5085 u86 86) u90 90),Z961,Z961⟩,⟨Z1990,Z5683,Z1990,Z1990⟩,⟨(R u117 Z2843 117),Z6365,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3858,(R (R Z7144 u64 64) u128 128),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,Z7190,(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R Z5134 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2054,Z5706,Z2054,Z2054⟩,⟨(R u57 Z2917 57),Z6422,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4266 u90 90),(R (R Z7387 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u121 Z1276 121),Z5219,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2279 106),Z5834,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u116 Z3098 116),(R (R Z6688 u64 64) u128 128),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4510,Z7542,(R (R Z541 u79 79) u107 107)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5360 u90 90),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R Z2501 u128 128),Z6013,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3495,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4692,(R (R Z7807 u64 64) u128 128),(R (R u15 Z731 15) u47 47)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5481,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u117 Z2737 117),(R (R Z6229 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3727,Z7016,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4148 u86 86) u103 103),(R Z7235 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,(R (R Z5162 u86 86) u107 107),Z1129,Z1129⟩,⟨Z2083,(R Z5738 u103 103),Z2083,Z2083⟩,⟨(R u121 Z2937 121),Z6473,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z304,(R (R Z4308 u90 90) u126 126),Z7423,Z304⟩,⟨Z1364,(R Z5264 u103 103),Z1364,Z1364⟩,⟨Z2325,(R Z5852 u126 126),Z2325,Z2325⟩,⟨Z3256,Z6740,Z3256,Z3256⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4546 u103 103) u126 126),(R (R Z7617 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R u96 Z1640 96),(R Z5394 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2582 u52 52),Z6053,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3550,Z6910,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z849 65),Z4720,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z849 65)⟩,⟨(R Z1919 u103 103),Z5498,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2754 53),Z6270,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3776,Z7046,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4184 u86 86) u126 126),(R Z7275 u47 47),(R u4 Z151 4)⟩,⟨Z1167,(R Z5179 u86 86),Z1167,Z1167⟩,⟨(R u106 Z2174 106),(R Z5792 u107 107),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2974 121),(R (R Z6530 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4350,(R (R Z7460 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1390,Z5293,Z1390,Z1390⟩,⟨Z2376,(R Z5871 u126 126),Z2376,Z2376⟩,⟨Z3352,Z6787,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4614 u107 107) u126 126),(R (R Z7672 u64 64) u128 128),(R u78 Z679 78)⟩,⟨Z1744,(R (R Z5410 u90 90) u126 126),Z1744,Z1744⟩,⟨(R u116 Z2693 116),(R (R Z6098 u64 64) u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3589,Z6935,Z3589,Z3589⟩⟩,⟨⟨Z930,(R Z5069 u86 86),Z930,Z930⟩,⟨Z1962,(R (R Z5661 u103 103) u126 126),Z1962,Z1962⟩,⟨(R u53 Z2808 53),Z6329,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3823,Z7087,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4232,Z7303,(R u68 Z170 68)⟩,⟨(R Z1203 u32 32),(R (R Z5199 u90 90) u107 107),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,Z5818,Z2198,Z2198⟩,⟨(R u121 Z3029 121),(R (R Z6626 u64 64) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4478 u107 107),Z7490,(R u65 Z428 65)⟩,⟨(R u96 Z1426 96),Z5311,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2454,Z5969,Z2454,Z2454⟩,⟨Z3415,Z6831,Z3415,Z3415⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z4650,(R Z7724 u47 47),(R u94 (R u78 Z697 78) 94)⟩,⟨(R Z1815 u107 107),Z5453,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u116 Z2713 116),Z6177,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3675,Z6973,Z3675,Z3675⟩⟩,⟨⟨Z968,(R (R Z5091 u86 86) u103 103),Z968,Z968⟩,⟨(R Z2002 u47 47),Z5687,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2859,Z6373,Z2859,Z2859⟩,⟨Z3862,Z7159,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3874,Z7173,(R u1 Z10 1)⟩,⟨(R u4 Z978 4),(R Z5097 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2033,Z5692,Z2033,Z2033⟩,⟨(R Z2883 u64 64),Z6386,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z175,Z4239,(R Z7340 u47 47),Z175⟩,⟨(R u96 Z1216 96),(R Z5205 u90 90),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2212 u47 47),Z5823,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3068,Z6638,Z3068,Z3068⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4487,Z7506,(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1439 96),(R Z5320 u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2475 u47 47) u64 64),Z5978,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3462,(R Z6853 u47 47),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z708 15),(R Z4668 u126 126),(R (R Z7781 u64 64) u128 128),(R u15 Z708 15)⟩,⟨(R u4 Z1825 4),(R Z5461 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2718 116),Z6186,(R u116 Z2718 116),(R u116 Z2718 116)⟩,⟨Z3686,(R (R Z6991 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4122 u86 86),Z7196,(R u65 Z29 65)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R (R Z5140 u86 86) u103 103),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨Z2070,(R (R Z5722 u103 103) u107 107),Z2070,Z2070⟩,⟨(R u57 Z2926 57),(R Z6440 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z225,(R Z4282 u90 90),Z7399,Z225⟩,⟨Z1303,Z5250,Z1303,Z1303⟩,⟨Z2285,Z5839,Z2285,Z2285⟩,⟨(R (R Z3179 u61 61) u64 64),Z6714,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4524 u103 103),(R (R Z7551 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u15 Z1573 15),(R (R Z5370 u90 90) u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2507,(R (R Z6028 u64 64) u128 128),Z2507,Z2507⟩,⟨Z3530,Z6890,Z3530,Z3530⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4702 u126 126),(R (R Z7822 u64 64) u128 128),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u53 Z1874 53),Z5487,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),Z6237,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3738,Z7023,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4164 u86 86),Z7259,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1141,(R Z5168 u86 86),Z1141,Z1141⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5744 u103 103),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2942 121),(R (R Z6489 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z334,Z4322,(R (R Z7433 u64 64) u128 128),Z334⟩,⟨Z1373,(R Z5281 u107 107),Z1373,Z1373⟩,⟨Z2345,(R Z5858 u126 126),Z2345,Z2345⟩,⟨(R Z3261 u128 128),Z6756,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4592 u107 107),Z7635,(R u68 Z589 68)⟩,⟨(R u1 Z1663 1),(R Z5399 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2602 116),Z6069,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3570,Z6920,Z3570,Z3570⟩⟩,⟨⟨Z882,(R Z4729 u126 126),Z882,Z882⟩,⟨Z1931,(R Z5504 u126 126),Z1931,Z1931⟩,⟨(R u53 Z2759 53),(R (R Z6292 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3786,Z7062,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4206,(R (R Z7282 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1176,(R Z5184 u86 86),Z1176,Z1176⟩,⟨(R u106 Z2180 106),(R (R Z5800 u107 107) u126 126),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3001 57),Z6577,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4362 u126 126),(R Z7471 u47 47),(R u68 Z373 68)⟩,⟨Z1396,Z5300,Z1396,Z1396⟩,⟨(R u106 Z2385 106),Z5890,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3372,Z6800,Z3372,Z3372⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4624,(R (R Z7684 u64 64) u128 128),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u106 Z1755 106),(R (R Z5415 u90 90) u126 126),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u116 Z2698 116),Z6110,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3596,(R Z6943 u47 47),Z3596,Z3596⟩⟩,⟨⟨Z941,(R (R Z5076 u86 86) u90 90),Z941,Z941⟩,⟨Z1971,(R Z5676 u107 107),Z1971,Z1971⟩,⟨(R u53 Z2819 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3830,(R (R Z7106 u64 64) u128 128),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,Z7180,(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R Z5101 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2040,Z5699,Z2040,Z2040⟩,⟨(R u116 Z2897 116),Z6401,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4246 u126 126),Z7365,(R u1 Z182 1)⟩,⟨(R u96 Z1228 96),(R Z5211 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2247,Z5827,Z2247,Z2247⟩,⟨(R Z3076 u52 52),Z6654,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4496,Z7515,(R u106 (R u78 Z479 78) 106)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R Z5325 u90 90) u126 126),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2481,Z5986,Z2481,Z2481⟩,⟨Z3470,Z6865,Z3470,Z3470⟩⟩,⟨⟨(R u15 Z716 15),Z4676,(R (R Z7786 u64 64) u128 128),(R u15 Z716 15)⟩,⟨(R u4 Z1836 4),(R Z5474 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),Z6206,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3691,Z7004,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4130 u86 86),(R (R Z7201 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R (R Z5144 u86 86) u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2076,(R (R Z5730 u103 103) u126 126),Z2076,Z2076⟩,⟨(R u121 Z2930 121),Z6450,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4290 u90 90),Z7404,(R Z253 u14 14)⟩,⟨(R Z1313 u30 30),Z5254,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2302,Z5844,Z2302,Z2302⟩,⟨(R (R Z3183 u30 30) u61 61),Z6722,(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4532 u103 103),(R Z7561 u47 47),(R u4 Z560 4)⟩,⟨Z1597,(R (R Z5386 u90 90) u107 107),Z1597,Z1597⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6034,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3539,Z6901,Z3539,Z3539⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4709,(R Z7834 u47 47),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u53 Z1887 53),Z5491,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2747 117),Z6245,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3756,(R (R Z7030 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4170 u86 86),(R (R Z7264 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1153,(R Z5172 u86 86),Z1153,Z1153⟩,⟨(R u121 Z2128 121),(R (R Z5748 u103 103) u126 126),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2946,Z6505,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z341 4),(R Z4334 u107 107),Z7440,(R u4 Z341 4)⟩,⟨Z1379,Z5285,Z1379,Z1379⟩,⟨Z2350,Z5863,Z2350,Z2350⟩,⟨Z3325,(R (R Z6763 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z599,(R Z4600 u107 107),(R (R Z7642 u64 64) u128 128),Z599⟩,⟨(R u65 Z1698 65),(R Z5403 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),Z6077,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3577,Z6925,Z3577,Z3577⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z5057 u86 86) u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1939,(R Z5508 u126 126),Z1939,Z1939⟩,⟨(R u53 Z2763 53),Z6301,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3792,Z7071,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4218 u107 107),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1180,(R (R Z5188 u86 86) u126 126),Z1180,Z1180⟩,⟨(R u106 Z2185 106),(R Z5811 u107 107),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3011 57),(R (R Z6597 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4367,(R Z7476 u47 47),(R u1 Z389 1)⟩,⟨Z1410,Z5304,Z1410,Z1410⟩,⟨Z2430,Z5922,Z2430,Z2430⟩,⟨Z3378,Z6812,Z3378,Z3378⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z4632,Z7706,(R u94 (R u78 Z690 78) 94)⟩,⟨Z1771,(R Z5445 u107 107),Z1771,Z1771⟩,⟨(R u116 Z2703 116),(R (R Z6165 u64 64) u128 128),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3635,Z6950,Z3635,Z3635⟩⟩,⟨⟨Z954,(R (R Z5082 u86 86) u90 90),Z954,Z954⟩,⟨Z1975,Z5680,Z1975,Z1975⟩,⟨(R u117 Z2833 117),Z6354,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3839,(R (R Z7117 u64 64) u128 128),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R Z7185 u47 47),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R Z5131 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2051,(R Z5703 u126 126),Z2051,Z2051⟩,⟨(R Z2909 u128 128),Z6414,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4253 u90 90),(R (R Z7382 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5216,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R Z2264 u42 42),Z5831,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u116 Z3087 116),(R (R Z6672 u64 64) u128 128),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u15 Z512 15),Z4504,(R Z7536 u47 47),(R u15 Z512 15)⟩,⟨(R u29 Z1564 29),(R Z5355 u90 90),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2489,Z6006,Z2489,Z2489⟩,⟨Z3488,(R Z6875 u47 47),Z3488,Z3488⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4686 u126 126),(R (R (R Z7795 u47 47) u64 64) u128 128),(R (R u15 Z728 15) u47 47)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5478 u107 107),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2732 53),Z6217,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3719,Z7009,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4143 u86 86),(R Z7224 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1098 u30 30),(R (R Z5158 u86 86) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2080 u103 103),(R Z5734 u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2934 121),Z6466,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4302 u90 90),(R (R Z7410 u64 64) u128 128),(R Z277 u86 86)⟩,⟨Z1349,(R Z5261 u103 103),Z1349,Z1349⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z5848 u126 126),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z6730 u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4540 u103 103),Z7582,(R u4 Z566 4)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5390 u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6042,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3546,Z6906,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z840 65),(R Z4715 u126 126),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R u117 Z1907 117),Z5495,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),Z6258,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3762,Z7038,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4178 u86 86),(R (R Z7271 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1161,(R (R Z5176 u86 86) u126 126),Z1161,Z1161⟩,⟨(R u106 Z2169 106),(R (R Z5752 u103 103) u126 126),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2951 57),Z6514,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4342,Z7456,(R u4 Z351 4)⟩,⟨Z1387,(R Z5290 u126 126),Z1387,Z1387⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z5868 u126 126),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3339,Z6782,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z632 78),(R Z4608 u107 107),Z7663,(R u78 Z632 78)⟩,⟨Z1724,(R Z5407 u90 90),Z1724,Z1724⟩,⟨(R u116 Z2649 116),Z6085,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3583,(R (R Z6931 u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z5066 u86 86),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1951,(R Z5657 u103 103),Z1951,Z1951⟩,⟨(R (R Z2805 u86 86) u126 126),Z6317,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3806,Z7078,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4226,Z7299,(R u68 Z167 68)⟩,⟨Z1186,(R (R Z5192 u86 86) u126 126),Z1186,Z1186⟩,⟨Z2191,(R Z5815 u107 107),Z2191,Z2191⟩,⟨(R u57 Z3015 57),Z6609,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4471 u103 103),(R Z7483 u47 47),(R u65 Z418 65)⟩,⟨(R Z1419 u32 32),(R Z5308 u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2451 u79 79) u103 103),Z5961,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3388,Z6825,Z3388,Z3388⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R Z4644 u126 126),(R (R Z7717 u64 64) u128 128),(R u94 (R u78 Z694 78) 94)⟩,⟨Z1789,Z5450,Z1789,Z1789⟩,⟨(R u116 Z2707 116),Z6170,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3644,(R (R Z6958 u64 64) u128 128),Z3644,Z3644⟩⟩,⟨⟨Z964,(R (R (R Z5086 u86 86) u90 90) u126 126),Z964,Z964⟩,⟨Z1996,Z5684,Z1996,Z1996⟩,⟨(R u117 Z2845 117),Z6368,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3859,Z7154,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,Z7191,(R u65 Z25 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R Z5135 u86 86),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z2055,(R Z5707 u126 126),Z2055,Z2055⟩,⟨(R u57 Z2918 57),Z6426,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4270 u90 90) u103 103),(R Z7389 u47 47),(R u65 Z213 65)⟩,⟨(R u121 Z1277 121),(R Z5220 u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2280 106),(R Z5835 u126 126),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3101 u128 128),(R (R Z6698 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),Z4512,(R Z7543 u47 47),(R (R Z544 u79 79) u107 107)⟩,⟨(R u29 Z1568 29),(R (R Z5361 u90 90) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2502,Z6014,Z2502,Z2502⟩,⟨Z3498,Z6884,Z3498,Z3498⟩⟩,⟨⟨Z758,Z4694,Z7808,Z758⟩,⟨(R u68 Z1862 68),Z5482,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3729,Z7018,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4154 u86 86) u107 107),(R (R Z7237 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1132,(R (R (R Z5163 u86 86) u107 107) u126 126),Z1132,Z1132⟩,⟨(R u57 Z2095 57),(R Z5740 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),Z6474,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4309 u90 90),Z7425,(R Z328 u79 79)⟩,⟨Z1366,(R Z5265 u103 103),Z1366,Z1366⟩,⟨Z2334,Z5854,Z2334,Z2334⟩,⟨Z3257,Z6742,Z3257,Z3257⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4548 u103 103) u126 126),(R (R Z7622 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5395 u90 90) u126 126),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2585,Z6054,Z2585,Z2585⟩,⟨Z3563,Z6913,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z851 65),(R Z4722 u126 126),(R (R (R Z7850 u47 47) u64 64) u128 128),(R u65 Z851 65)⟩,⟨Z1924,Z5499,Z1924,Z1924⟩,⟨(R u53 Z2755 53),Z6273,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3778,Z7047,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4186 u86 86),(R (R Z7277 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1169,(R Z5180 u86 86),Z1169,Z1169⟩,⟨(R u106 Z2175 106),(R (R Z5794 u107 107) u126 126),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z6532 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4352,Z7461,(R u68 Z365 68)⟩,⟨Z1391,Z5294,Z1391,Z1391⟩,⟨(R u78 Z2378 78),(R Z5872 u126 126),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3353,Z6789,Z3353,Z3353⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R Z4616 u107 107) u126 126),Z7674,(R u94 (R u78 Z681 78) 94)⟩,⟨(R u106 Z1746 106),(R Z5411 u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u116 Z2694 116),(R (R Z6100 u64 64) u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3591,Z6937,Z3591,Z3591⟩⟩,⟨⟨Z932,(R Z5070 u86 86),Z932,Z932⟩,⟨Z1963,(R Z5662 u103 103),Z1963,Z1963⟩,⟨(R u53 Z2809 53),Z6330,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3826,Z7088,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4234,(R Z7304 u47 47),(R u68 Z171 68)⟩,⟨(R Z1207 u32 32),(R Z5201 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2199,Z5819,Z2199,Z2199⟩,⟨(R u121 Z3036 121),(R (R Z6628 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4479 u107 107),Z7497,(R u65 Z430 65)⟩,⟨(R u96 Z1427 96),(R Z5312 u126 126),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2465,Z5970,Z2465,Z2465⟩,⟨Z3417,Z6833,Z3417,Z3417⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z4652,(R (R Z7729 u64 64) u128 128),(R u94 (R u78 Z698 78) 94)⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5457 u103 103),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u116 Z2714 116),Z6178,(R u116 Z2714 116),(R u116 Z2714 116)⟩,⟨Z3680,Z6976,Z3680,Z3680⟩⟩,⟨⟨Z969,(R (R Z5093 u86 86) u107 107),Z969,Z969⟩,⟨(R Z2003 u47 47),Z5688,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2875,Z6374,Z2875,Z2875⟩,⟨Z3864,(R (R Z7162 u64 64) u128 128),Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33140 ok33140)
