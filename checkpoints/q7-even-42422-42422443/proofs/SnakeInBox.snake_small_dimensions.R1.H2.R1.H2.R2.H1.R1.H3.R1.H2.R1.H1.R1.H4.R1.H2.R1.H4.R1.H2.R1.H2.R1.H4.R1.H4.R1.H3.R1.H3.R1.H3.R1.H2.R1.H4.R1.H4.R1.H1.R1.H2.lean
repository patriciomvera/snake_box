import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s29730 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1008919572671741980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 1022418280012775438) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 7969840197942238478356) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 33538124849165) (lf 7896044228741662457902) (lf 33538124849165) (lf 33538124849165)) (node (lf 8043708269824413548682) (lf 1022408385615937568) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735143) (lf 990879885126402080) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 1135002772535476270) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 9298122885732774887482) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419557713788950) (lf 1022424880169648188) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8121032793)) (node (node (lf 51129505521691) (lf 1026943869269082208) (lf 51129505521691) (lf 51129505521691)) (node (lf 1548349) (lf 9298185951520720978006) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 7010483400919983849484) (lf 16980353229) (lf 16980353229)) (lf 3211535))) (node (node (node (lf 1204363) (lf 3260753) (lf 1204363) (lf 1204363)) (node (lf 56628003266595) (lf 1035951066443415580) (lf 56628003266595) (lf 56628003266595)) (node (lf 13758963909) (lf 1130491477332590612) (lf 13758963909) (lf 13758963909)) (node (lf 136904835915977) (lf 7010483408616565243930) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 24740957921293) (lf 98965106622492) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486540) (lf 8265123225404600696878) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 990904631520952460) (lf 1022438072430329888) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15973843176) (lf 7010591507102250238000) (lf 15973843176) (lf 15973843176))) (node (node (lf 12147957909) (lf 1144013270459334708) (lf 12147957909) (lf 12147957909)) (node (lf 846776247694688404) (lf 9372062984415078187066) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12691792317210438467608) (lf 1130512371275055172) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1040507)) (node (node (lf 51131384569869) (lf 1144039658604183652) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107741) (lf 9372081016405773746266) (lf 8389107741) (lf 8389107741)) (node (lf 2089167) (lf 7969840193544191967244) (lf 2089167) (lf 2089167)) (lf 3244315))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 7046766629) (lf 9297969755648862617644) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489704943750) (lf 1022401787874983958) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958125) (lf 6493992592248802672672) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 125353386082332) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 9297996781644673400884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396576851988690042896) (lf 1130506871703568422) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023651) (lf 8117423177522647384120) (lf 2023651) (lf 2023651))) (node (node (lf 3825410069) (lf 1035940071326973957) (lf 3825410069) (lf 3825410069)) (node (lf 1107986675349635222) (lf 9371972922318135263308) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1794139) (lf 124809334456400) (lf 1794139) (lf 1794139)) (lf 2089087)) (node (node (lf 12819062935) (lf 1144052852877934716) (lf 12819062935) (lf 12819062935)) (node (lf 4228341807) (lf 9372063008604333998182) (lf 4228341807) (lf 4228341807)) (node (lf 123709890961569) (lf 7010483402019495477262) (lf 123709890961569) (lf 123709890961569)) (lf 3227943))) (node (node (node (lf 1106053) (lf 3457387) (lf 1106053) (lf 1106053)) (node (lf 3154468899) (lf 9371927868729675431980) (lf 3154468899) (lf 3154468899)) (node (lf 15638012101) (lf 1022407285701640218) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 8117396142730743578656) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288604689) (lf 1008900883591462956) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 9298185932829023305780) (lf 1466419) (lf 1466419)) (node (lf 14832787605) (lf 1022438073504071728) (lf 14832787605) (lf 14832787605)) (lf 8523817079)) (node (node (lf 1269787) (lf 981902372551442437) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 9150593980134220103758) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725718605901) (lf 666609716033650700) (lf 68725718605901) (lf 68725718605901)) (lf 3195139)) (node (node (lf 15100813457) (lf 1135006070465789980) (lf 15100813457) (lf 15100813457)) (node (lf 4228325425) (lf 1130512367516958732) (lf 4228325425) (lf 4228325425)) (node (lf 107598678058756990325784612) (lf 7010456383720266088468) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3309881)))) (node (node (node (node (lf 155659) (lf 3375437) (lf 155659) (lf 155659)) (node (lf 125906229436579) (lf 1135020364117164060) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 1022424877082640398) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 8117450179329202356244) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2885804043) (lf 3383707) (lf 2885804043) (lf 2885804043)) (node (lf 90673421238057828838834188) (lf 9297996778346138517550) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 42336231399437) (lf 1022420480244023328) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 6789194542823244169252) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013756563) (lf 1144009971924451374) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 9298140900131284402234) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577667287) (lf 138001326407740) (lf 16577667287) (lf 16577667287)) (lf 113643491687329514818043960)) (node (node (lf 33537051025421) (lf 1117015861950873696) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107771) (lf 9298276023513268551766) (lf 8389107771) (lf 8389107771)) (node (lf 1843419) (lf 6493992581253686394892) (lf 1843419) (lf 1843419)) (lf 3178773))) (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 15503532199) (lf 1135032458745249820) (lf 15503532199) (lf 15503532199)) (node (lf 56630151028807) (lf 1022420479438716948) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712016041) (lf 6936768489915630878746) (lf 16712016041) (lf 16712016041))) (node (node (lf 81000833945388945089052676) (lf 112159246352412) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941189316623) (lf 8486511175887282241582) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097415308) (lf 1022418281489170468) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15973810352) (lf 7305757426680649449520) (lf 15973810352) (lf 15973810352))) (node (node (lf 10256777027746147745798) (lf 1008908577555300359) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308711) (lf 9298086866831360507980) (lf 12819308711) (lf 12819308711)) (node (lf 15101272279) (lf 1130522266879852612) (lf 15101272279) (lf 15101272279)) (lf 2089211)) (node (node (lf 85837127663781805736230924) (lf 1135033558861054054) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570745373) (lf 9150621011627589025888) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510321753) (lf 7969849200743446724620) (lf 6510321753) (lf 6510321753)) (lf 3522845))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (node (lf 11879653543) (lf 9297996777246626889772) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 1022420479572934678) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 738678305187987488) (lf 1941675) (lf 1941675))) (node (node (lf 9961593105863934074886) (lf 136347495137287) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8781505959233624260750) (lf 9371873829932193398836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 137999850012710) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 7969849227131725791292) (lf 2056403) (lf 2056403))) (node (node (lf 5973155865) (lf 1144026463994478597) (lf 5973155865) (lf 5973155865)) (node (lf 3825639465) (lf 9372081008709192351820) (lf 3825639465) (lf 3825639465)) (node (lf 104576584816600607743361050) (lf 1044959922884509788) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 8523849849)) (node (node (lf 12819030159) (lf 963864884028997660) (lf 12819030159) (lf 12819030159)) (node (lf 12819325103) (lf 1130481581190922252) (lf 12819325103) (lf 12819325103)) (node (lf 843875) (lf 6936768483318561112078) (lf 843875) (lf 843875)) (lf 3375405))) (node (node (node (lf 1646727) (lf 3482023) (lf 1646727) (lf 1646727)) (node (lf 11611234467) (lf 9371954890327439704108) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 1022420479841370138) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 846764696245076000) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715087) (lf 1135001672419213317) (lf 10805715087) (lf 10805715087)) (node (lf 1482931) (lf 9372062981116543303732) (lf 1482931) (lf 1482931)) (node (lf 14832672917) (lf 1022421581366280248) (lf 14832672917) (lf 14832672917)) (lf 7986798679)) (node (node (lf 10404368996933625331722) (lf 1135024762163740677) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 94905178115550791936065562) (lf 9371981930616901648462) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555702301) (lf 6125012663782550487052) (lf 53332555702301) (lf 53332555702301)) (lf 3383707)) (node (node (lf 11208532131) (lf 1135009369000722460) (lf 11208532131) (lf 11208532131)) (node (lf 516145) (lf 1022438071088152588) (lf 516145) (lf 516145)) (node (lf 128108474179749) (lf 6493974571253223391252) (lf 128108474179749) (lf 128108474179749)) (lf 3473723)))) (node (node (node (node (lf 548899) (lf 3539277) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 1135024762163740700) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530505150531) (lf 1022435872199081998) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273498665) (lf 7969714098252183502870) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 9298077843139431333934) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140365) (lf 1022424878290599968) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958095) (lf 7231979450987862016036) (lf 1958095) (lf 1958095))) (node (node (lf 29139004465171) (lf 1008905281503756340) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 9150593969139103825978) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134471) (lf 1044959920737026108) (lf 14430134471) (lf 14430134471)) (lf 136904835801273)) (node (node (lf 33537319477269) (lf 1144037459580928096) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064438813) (lf 9298167939321234718810) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843407) (lf 6936768482219049484300) (lf 1843407) (lf 1843407)) (lf 3293461))) (node (node (node (lf 106501) (lf 3277145) (lf 106501) (lf 106501)) (node (lf 8486285992611741450374) (lf 1144040757645852700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 1022425976996937748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893003) (lf 7010609509406131847194) (lf 893003) (lf 893003))) (node (node (lf 112709673787531) (lf 117656804573212) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122169894) (lf 9298185929530488422446) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920480632667160590) (lf 1022424878559035428) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958515) (lf 8560136023695180660784) (lf 958515) (lf 958515))) (node (node (lf 14429642899) (lf 1135009369605242938) (lf 14429642899) (lf 14429642899)) (node (lf 16577405095) (lf 9371909871923351961676) (lf 16577405095) (lf 16577405095)) (node (lf 15101272265) (lf 138001997496390) (lf 15101272265) (lf 15101272265)) (lf 8389501021)) (node (node (lf 1319067) (lf 1144040758250029158) (lf 1319067) (lf 1319067)) (node (lf 139100905971885) (lf 9372063005305799114848) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321697) (lf 8560262104693537964044) (lf 6510321697) (lf 6510321697)) (lf 3326241))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (node (lf 12416524453) (lf 9298086849239174463532) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 124804636737558) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 6789194540624220913696) (lf 1958059) (lf 1958059))) (node (node (lf 7600842263877932630150) (lf 139646432673797) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524526761) (lf 8265123228703135580212) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728707) (lf 1130504673351368752) (lf 1728707) (lf 1728707)) (node (lf 1728691) (lf 8117540273311982485564) (lf 1728691) (lf 1728691))) (node (node (lf 14563877015) (lf 981897974504865797) (lf 14563877015) (lf 14563877015)) (node (lf 12416622745) (lf 9371909873022863589454) (lf 12416622745) (lf 12416622745)) (node (lf 14832853147) (lf 639588118269378572) (lf 14832853147) (lf 14832853147)) (lf 1040505)) (node (node (lf 855771900466610318) (lf 1144008871808172060) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 17114325179) (lf 1130491476795719692) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 7305793436785970806798) (lf 1859747) (lf 1859747)) (lf 3506477))) (node (node (node (lf 1646725) (lf 3252619) (lf 1646725) (lf 1646725)) (node (lf 12550791339) (lf 9371981911925203976236) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 1022425977399590938) (lf 13893214411) (lf 13893214411)) (node (lf 1941709) (lf 7305766425083811184672) (lf 1941709) (lf 1941709))) (node (node (lf 11879587985) (lf 810743599364210734) (lf 11879587985) (lf 11879587985)) (node (lf 1532083) (lf 9371864826031473524794) (lf 1532083) (lf 1532083)) (node (lf 120960373522580) (lf 124806918438968) (lf 120960373522580) (lf 120960373522580)) (lf 2040055)) (node (node (lf 14698111115) (lf 1008926172224684122) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648923) (lf 8265123247394833252438) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890977997) (lf 7010456379322219577356) (lf 123709890977997) (lf 123709890977997)) (lf 3260681)) (node (node (lf 8338730055520019054755) (lf 1008918473160097820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 499761) (lf 1130484879860072462) (lf 499761) (lf 499761)) (node (lf 1892455) (lf 7231844334202947633172) (lf 1892455) (lf 1892455)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1117012562409111580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940561512800755716) (lf 1044959917650018318) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638257893) (lf 6125039693076896153626) (lf 15638257893) (lf 15638257893))) (node (node (lf 11476885643) (lf 138547391594503) (lf 11476885643) (lf 11476885643)) (node (lf 130304812916909) (lf 9371873826633658515502) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793849485) (lf 124805307826208) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 7231916401692590342182) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836929063844724740) (lf 1135006070465789957) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 9371972912422530613306) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 1130522266477199422) (lf 1777753) (lf 1777753)) (lf 1121531562716496056)) (node (node (lf 51131384602653) (lf 1135032458745249797) (lf 51131384602653) (lf 51131384602653)) (node (lf 4094074909) (lf 9298194960918998990938) (lf 4094074909) (lf 4094074909)) (node (lf 1794255) (lf 7010591487311040937996) (lf 1794255) (lf 1794255)) (lf 3227927))) (node (node (node (lf 1155205) (lf 3440987) (lf 1155205) (lf 1155205)) (node (lf 3825541159) (lf 8264925065921484406828) (lf 3825541159) (lf 3825541159)) (node (lf 7896134315035445444742) (lf 1022435872601735188) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811083) (lf 7969849208440028119066) (lf 811083) (lf 811083))) (node (node (lf 918813498284261508) (lf 123154228576284) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015240155303) (lf 9298276001523035996206) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040714383) (lf 1022438072698765348) (lf 16040714383) (lf 16040714383)) (node (lf 811059) (lf 882802289357127728) (lf 811059) (lf 811059))) (node (node (lf 2214797335) (lf 981896874993221637) (lf 2214797335) (lf 2214797335)) (node (lf 16577257623) (lf 9150593979034708475980) (lf 16577257623) (lf 16577257623)) (node (lf 16711884953) (lf 1130524466037358662) (lf 16711884953) (lf 16711884953)) (lf 139105000063196)) (node (node (lf 12819112079) (lf 1144050653720461432) (lf 12819112079) (lf 12819112079)) (node (lf 138551150198956) (lf 9298276031209849946212) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510223393) (lf 5903633721598635327502) (lf 6510223393) (lf 6510223393)) (lf 3227941))) (node (node (node (lf 335897) (lf 3506535) (lf 335897) (lf 335897)) (node (lf 15637881001) (lf 9298122878036193493036) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 1022438071759241238) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 6936804522011184791584) (lf 2056363) (lf 2056363))) (node (node (lf 3288473615) (lf 810742499986800684) (lf 3288473615) (lf 3288473615)) (node (lf 11879702673) (lf 8486511179185817124916) (lf 11879702673) (lf 11879702673)) (node (lf 14832836819) (lf 1022424879364341808) (lf 14832836819) (lf 14832836819)) (node (lf 8121131061) (lf 990910671452045392) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416458905) (lf 1135020364721520718) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280873) (lf 9150566958536455831630) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810525) (lf 6493920523659648335884) (lf 1810525) (lf 1810525)) (lf 1024097)) (node (node (lf 6509830173) (lf 1144009971319816220) (lf 6509830173) (lf 6509830173)) (node (lf 17114325167) (lf 1022421578413490188) (lf 17114325167) (lf 17114325167)) (node (lf 64328208785445) (lf 6125012668180596998164) (lf 64328208785445) (lf 64328208785445)) (lf 3375413))) (node (node (node (lf 1384601) (lf 3219847) (lf 1384601) (lf 1384601)) (node (lf 6862972516324592599178) (lf 9297969756748374245422) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 1022438072027676698) (lf 13893198019) (lf 13893198019)) (node (lf 15906676909) (lf 8560145022098342395936) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 1008901983103090734) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 9298086856935755857978) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587159) (lf 1044959920468590648) (lf 48934106587159) (lf 48934106587159)) (lf 16577781975)) (node (node (lf 981886983751221386) (lf 1144034160575987717) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029082) (lf 8486511197877514797142) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766861) (lf 6125039685380314759180) (lf 139103053766861) (lf 139103053766861)) (lf 3244301)) (node (node (lf 55528357437477) (lf 1135019264605519900) (lf 55528357437477) (lf 55528357437477)) (node (lf 466977) (lf 1130491476929937422) (lf 466977) (lf 466977)) (node (lf 108203214782563297027211302) (lf 7010501419716539875348) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178821))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 88255274414894044227608580) (lf 1026933971449659420) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13356277955) (lf 1130504671069667342) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 8117414150532183326740) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 8043618181331607306286) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 1022413883174158368) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 8117540257918819696672) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 1135002771930857479) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 9371909862027747311674) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419007622332438) (lf 1022425979681292348) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8121032761)) (node (node (lf 15944730714125) (lf 1026943867054456839) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124085) (lf 9371972927815693402198) (lf 4094124085) (lf 4094124085)) (node (lf 1135030266232520908) (lf 720652911562194956) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3244303))) (node (node (node (lf 1335435) (lf 3293521) (lf 1335435) (lf 1335435)) (node (lf 10846892702916925472774) (lf 1117015860944044060) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15369609413) (lf 1022407285298987028) (lf 15369609413) (lf 15369609413)) (node (lf 16712016101) (lf 720660608143589402) (lf 16712016101) (lf 16712016101))) (node (node (lf 42333143965709) (lf 102263507337244) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 9298140893534214635566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062962225558880396) (lf 1130524463487221792) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 130857723297968) (lf 8117396151526836600880) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 810731505810817156) (lf 918836587491065914) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 846777897163456660) (lf 9372080998813587701818) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12691900403601495359512) (lf 124807723745348) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1007707)) (node (node (lf 85837127663781805736280084) (lf 1144039658738401380) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33538661785629) (lf 9150612004428334268512) (lf 33538661785629) (lf 33538661785629)) (node (lf 1144037465285902542) (lf 8117414146134136815628) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3375389))) (node (node (node (lf 122887) (lf 3514795) (lf 122887) (lf 122887)) (node (lf 7046897705) (lf 9371756731943835041836) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 1022405086409916438) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 6936714450018637217824) (lf 1941731) (lf 1941731))) (node (node (lf 43433863553039) (lf 126450682527749) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781442908838841073806) (lf 9371783757939645825076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396644407632502292496) (lf 1022424878693253158) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023635) (lf 972878680488017976) (lf 2023635) (lf 2023635))) (node (node (lf 5972893717) (lf 1135019264605519877) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974287171734) (lf 9371981929517390020684) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12765696388745191374922) (lf 127558583386192) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 14093884496544902529086)) (node (node (lf 1269911) (lf 810742494416699420) (lf 1269911) (lf 1269911)) (node (lf 8523341883) (lf 9372081023002843512934) (lf 8523341883) (lf 8523341883)) (node (lf 123709823844512) (lf 7231844330904412749838) (lf 123709823844512) (lf 123709823844512)) (lf 3309863))) (node (node (node (lf 1187975) (lf 3506539) (lf 1187975) (lf 1187975)) (node (lf 3959808043) (lf 8412724198492798189612) (lf 3959808043) (lf 3959808043)) (node (lf 15638143177) (lf 1022408385213284378) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 7010609512704666730528) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 1026915281966759980) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 9371972909123995729972) (lf 3959857203) (lf 3959857203)) (node (lf 14832836805) (lf 1044959919931719728) (lf 14832836805) (lf 14832836805)) (lf 8121147479)) (node (node (lf 50031738724379) (lf 1008923973201428566) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665770) (lf 9298167932724164952142) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398229021) (lf 8117234002149041668108) (lf 51133398229021) (lf 51133398229021)) (lf 3416479)) (node (node (lf 123156108083344) (lf 1144013269854748700) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228325409) (lf 124803965648908) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076771388835266596) (lf 693635711844433940) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359035)))) (node (node (node (node (lf 548875) (lf 3440973) (lf 548875) (lf 548875)) (node (lf 99517413531813) (lf 1144027563506122780) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161633475) (lf 1130511268139532302) (lf 14161633475) (lf 14161633475)) (node (lf 1908841) (lf 5903651740395191353366) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 9371783754641110941742) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132458688525) (lf 1130506871300915232) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449731119) (lf 6936768495413189017636) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 837768495663366196) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593222676) (lf 9371927876426256826426) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415303) (lf 1022435875286089788) (lf 135804250415303) (lf 135804250415303)) (lf 136905775456473)) (node (node (lf 51129237069837) (lf 1135030260326170720) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504365) (lf 9372062999808240975958) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114603735) (lf 6936714439023520940044) (lf 17114603735) (lf 17114603735)) (lf 3195157))) (node (node (node (lf 1597603) (lf 3178841) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 1144039658134208540) (lf 11745419427) (lf 11745419427)) (node (lf 56630687899719) (lf 1130506870495608852) (lf 56630687899719) (lf 56630687899719)) (node (lf 9150634525732254580904) (lf 7010555466210603302938) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81000834017446539126980612) (lf 113254932381701) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 9150593962542034059310) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695823) (lf 1022420480512458788) (lf 1695823) (lf 1695823)) (node (lf 15839592624) (lf 846773492338098224) (lf 15839592624) (lf 15839592624))) (node (node (lf 1252047977019793414) (lf 1008908580172857402) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12819308695) (lf 9371873843126332932172) (lf 12819308695) (lf 12819308695)) (node (lf 16711885015) (lf 1022438074846249028) (lf 16711885015) (lf 16711885015)) (lf 2056411)) (node (node (lf 10805797015) (lf 1135033558995271782) (lf 10805797015) (lf 10805797015)) (node (lf 103916399665325) (lf 9298194964217533874272) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555800609) (lf 8117423153333391573004) (lf 53332555800609) (lf 53332555800609)) (lf 3178785))) (node (node (node (lf 1171591) (lf 3457381) (lf 1171591) (lf 1171591)) (node (lf 12416524455) (lf 9371783753541599313964) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 1130506870629826582) (lf 7047028807) (lf 7047028807)) (node (lf 1958115) (lf 7969732118148251156512) (lf 1958115) (lf 1958115))) (node (node (lf 11745239183) (lf 136348502523932) (lf 11745239183) (lf 11745239183)) (node (lf 1450033) (lf 8265105214304626065460) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1022438072832983078) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 8117423179721670639676) (lf 2056371) (lf 2056371))) (node (node (lf 10268893333) (lf 1144026464464650316) (lf 10268893333) (lf 10268893333)) (node (lf 8120639541) (lf 8412679181188222074958) (lf 8120639541) (lf 8120639541)) (node (lf 12765696388194831515674) (lf 5903597691702104670220) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 8523849825)) (node (node (lf 1237135) (lf 981879282806915100) (lf 1237135) (lf 1237135)) (node (lf 1564859) (lf 1022398488668962828) (lf 1564859) (lf 1564859)) (node (lf 1876195) (lf 7231916388498450808846) (lf 1876195) (lf 1876195)) (lf 3391789))) (node (node (node (lf 1187973) (lf 3359091) (lf 1187973) (lf 1187973)) (node (lf 12550774955) (lf 9298185928430976794668) (lf 12550774955) (lf 12550774955)) (node (lf 5167996995) (lf 1130506870898262042) (lf 5167996995) (lf 5167996995)) (node (lf 7315497005) (lf 7969840204539308245024) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456911) (lf 1135001673023848492) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 9372080995515052818484) (lf 12550840499) (lf 12550840499)) (node (lf 120960776290500) (lf 1022424879901212728) (lf 120960776290500) (lf 120960776290500)) (lf 17114800375)) (node (node (lf 12550627475) (lf 1135024762902249558) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 9298276019115222040654) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057693) (lf 6493947545257412608012) (lf 68725987057693) (lf 68725987057693)) (lf 3178761)) (node (node (lf 12013838499) (lf 1144016568389681180) (lf 12013838499) (lf 12013838499)) (node (lf 516129) (lf 1130524462145044492) (lf 516129) (lf 516129)) (node (lf 1062977070778040516) (lf 6789122476433113088020) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3506491)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 1144031961552699420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953832472922519257092) (lf 1130522263255973902) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755017) (lf 6936768487716607623190) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511141) (lf 9371864819434403758126) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132458639373) (lf 882793496149786656) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958063) (lf 855774094523088932) (lf 1958063) (lf 1958063))) (node (node (lf 29139004497941) (lf 1026919680013271092) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 9298167921729048674362) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577650887) (lf 1022424880303865918) (lf 16577650887) (lf 16577650887)) (lf 136905708339416)) (node (node (lf 51129505521685) (lf 1144037459110920199) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570860077) (lf 9371954915616207143002) (lf 68723570860077) (lf 68723570860077)) (node (lf 2089185) (lf 7010555458514021908492) (lf 2089185) (lf 2089185)) (lf 3326229))) (node (node (node (lf 172037) (lf 3342681) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 1135043453861691420) (lf 1384489) (lf 1384489)) (node (lf 113812943986883) (lf 1130512368053829652) (lf 113812943986883) (lf 113812943986883)) (node (lf 892971) (lf 846761397710192666) (lf 892971) (lf 892971))) (node (node (lf 112711552835723) (lf 119852807454725) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122169870) (lf 9371972905825460846638) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 1022425978070679588) (lf 113813078204559) (lf 113813078204559)) (node (lf 974947) (lf 7305766433879904206896) (lf 974947) (lf 974947))) (node (node (lf 1761431) (lf 1135009369739460666) (lf 1761431) (lf 1761431)) (node (lf 16577405079) (lf 8265123241897275113548) (lf 16577405079) (lf 16577405079)) (node (lf 16711950553) (lf 1022435875957178438) (lf 16711950553) (lf 16711950553)) (lf 8389369917)) (node (node (lf 10805764239) (lf 1135043453861691397) (lf 10805764239) (lf 10805764239)) (node (lf 103916332548268) (lf 9372081019704308629600) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510288977) (lf 5903624714399380570126) (lf 6510288977) (lf 6510288977)) (lf 3522851))) (node (node (node (lf 204817) (lf 3408231) (lf 204817) (lf 204817)) (node (lf 15637749925) (lf 9371873825534146887724) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 137998776270870) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 6936768493214165762080) (lf 1859787) (lf 1859787))) (node (node (lf 1187857) (lf 139646903238684) (lf 1187857) (lf 1187857)) (node (lf 97318524526737) (lf 9298140896832749518900) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728659) (lf 1022420481317765168) (lf 1728659) (lf 1728659)) (node (lf 1126035161941164210) (lf 882809985938522174) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10805780629) (lf 1008919575289135182) (lf 10805780629) (lf 10805780629)) (node (lf 16711622837) (lf 8265123242996786741326) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 5682263784414951669772) (lf 14698569883) (lf 14698569883)) (lf 1040481)) (node (node (lf 1318945) (lf 927837185984806940) (lf 1318945) (lf 1318945)) (node (lf 1564847) (lf 1022407284762116108) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 5903633724897170210836) (lf 1876069) (lf 1876069)) (lf 3522861))) (node (node (node (lf 1253521) (lf 3424633) (lf 1253521) (lf 1253521)) (node (lf 11745452171) (lf 9298276000423524368428) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 124804905173018) (lf 13758980291) (lf 13758980291)) (node (lf 1941677) (lf 855771895499833376) (lf 1941677) (lf 1941677))) (node (node (lf 1204243) (lf 837765197128482862) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 7896134307331279798330) (lf 1466531) (lf 1466531)) (node (lf 120960776175764) (lf 138001057972280) (lf 120960776175764) (lf 120960776175764)) (lf 17114783975)) (node (node (lf 14698373275) (lf 1008926172358901850) (lf 14698373275) (lf 14698373275)) (node (lf 103916399583387) (lf 9298140915524447191126) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218715) (lf 693631313797922828) (lf 139103322218715) (lf 139103322218715)) (lf 3293449)) (node (node (lf 1351717) (lf 1026932871938015260) (lf 1351717) (lf 1351717)) (node (lf 499745) (lf 1022399588314824718) (lf 499745) (lf 499745)) (node (lf 57731273252903) (lf 720657309608706068) (lf 57731273252903) (lf 57731273252903)) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 1135026961187029020) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13758931139) (lf 1022399588717477908) (lf 13758931139) (lf 13758931139)) (node (lf 136904835916005) (lf 6493974574551758274586) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624369291) (lf 95666437472284) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 8265105211006091182126) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 137999447359520) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 8117414160427787976742) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182836931263069331460) (lf 1135006071070359604) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 846777897163571364) (lf 9298194943326812946490) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 66526963769431) (lf 1130524465500487742) (lf 66526963769431) (lf 66526963769431)) (lf 136904768684216)) (node (node (lf 33537050976269) (lf 1135032459349426276) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107765) (lf 9371981937213971415130) (lf 8389107765) (lf 8389107765)) (node (lf 2089179) (lf 8117396131735627300876) (lf 2089179) (lf 2089179)) (lf 3277079))) (node (node (node (lf 1220741) (lf 3473755) (lf 1220741) (lf 1220741)) (node (lf 7046766631) (lf 9297942734051098345516) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 1022438071625023508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811051) (lf 8117450182627737239578) (lf 811051) (lf 811051))) (node (node (lf 7527046280383705464964) (lf 123154362794012) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524477583) (lf 9372062977818008420398) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071970524325265550) (lf 1044959919126413348) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 679987) (lf 7969876242132420296752) (lf 679987) (lf 679987))) (node (node (lf 3825410071) (lf 1008918475643289676) (lf 3825410071) (lf 3825410071)) (node (lf 855785096216887446) (lf 9298167931624653324364) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 136904298930377) (lf 1044959921408114758) (lf 136904298930377) (lf 136904298930377)) (lf 139105000063164)) (node (node (lf 1319055) (lf 1144052852273938437) (lf 1319055) (lf 1319055)) (node (lf 1135011022429913260) (lf 9372063007504822370404) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101305049) (lf 5903651735997144842254) (lf 15101305049) (lf 15101305049)) (lf 3260709))) (node (node (node (lf 598041) (lf 3309929) (lf 598041) (lf 598041)) (node (lf 1400875) (lf 9371909854331165917228) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 1044959918186889238) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 7010591498306157215776) (lf 1663147) (lf 1663147))) (node (node (lf 5435957263) (lf 837764097616855084) (lf 5435957263) (lf 5435957263)) (node (lf 11879686313) (lf 9150593965840568942644) (lf 11879686313) (lf 11879686313)) (node (lf 14564352197) (lf 1022425978875985968) (lf 14564352197) (lf 14564352197)) (lf 8389566565)) (node (node (lf 14563942553) (lf 1135020364855738446) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280857) (lf 9298140911126400680014) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332555817037) (lf 6789068428839538032652) (lf 53332555817037) (lf 53332555817037)) (lf 991329)) (node (node (lf 6509830161) (lf 918833285130780700) (lf 6509830161) (lf 6509830161)) (node (lf 4228358193) (lf 1130507969470382092) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280644) (lf 6493947549655459119124) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424565))) (node (node (node (lf 1646745) (lf 3375485) (lf 1646745) (lf 1646745)) (node (lf 1417261) (lf 9371756733043346669614) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 1130524463084568602) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 882793493264105504) (lf 16980484301) (lf 16980484301))) (node (node (lf 10134659219) (lf 1026916381478387758) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 9371873833230728282170) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 855787289937690684) (lf 48934106488855) (lf 48934106488855)) (lf 2023655)) (node (node (lf 18143888236565) (lf 1144034161046044762) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150619963546) (lf 9150593984532266614870) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305037) (lf 6493974566855176880140) (lf 15101305037) (lf 15101305037)) (lf 3260685)) (node (node (lf 55528894308389) (lf 1144026463994478620) (lf 55528894308389) (lf 55528894308389)) (node (lf 401441) (lf 1022407284896333838) (lf 401441) (lf 401441)) (node (lf 131407277777063) (lf 6936768486617095995412) (lf 131407277777063) (lf 131407277777063)) (lf 3195205))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 90119) (lf 90119)) (node (lf 99517413499043) (lf 1035941170838618140) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 1022420479036063758) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 7231979442191768993812) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812045835) (lf 3539325) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 8264979110216524578862) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921925) (lf 1022418281220735008) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 7010510435711887654948) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 1135002772669693998) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 8265123232001670463546) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384979) (lf 1130512370738184252) (lf 14564384979) (lf 14564384979)) (lf 8120901689)) (node (node (lf 33537051025429) (lf 1035951066443415557) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124077) (lf 9298194958719975735382) (lf 4094124077) (lf 4094124077)) (node (lf 15101288663) (lf 7969714092754625363980) (lf 15101288663) (lf 15101288663)) (lf 3260687))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 10847144904496058220550) (lf 1135030259721961500) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 1022408384810631188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899561) (lf 7969714100451206758426) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42334217805837) (lf 102263641554972) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 9371927869829187059758) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097464460) (lf 1044959918857977888) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130857723297968) (lf 7010609521500759752752) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1237015) (lf 1008908577555300357) (lf 1237015) (lf 1237015)) (node (lf 12819308723) (lf 8043708269816829296716) (lf 12819308723) (lf 12819308723)) (node (lf 103972048137830297584074776) (lf 138001863278660) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1007675)) (node (node (lf 85837127663781805736280076) (lf 1117019159478976517) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570810925) (lf 9298185957018279116896) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 7231979437793722482700) (lf 1843297) (lf 1843297)) (lf 3473693))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582308) (lf 8264979109117012951084) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 4899528773) (lf 1130491477466808342) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 7010501426313609642016) (lf 2056429) (lf 2056429))) (node (node (lf 9961448974183116652550) (lf 126452763508764) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715651726) (lf 9371864822732938641460) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396644407632502259728) (lf 1022425978204897318) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023603) (lf 7231979464182001549372) (lf 2023603) (lf 2023603))) (node (node (lf 3825475609) (lf 1135019265209892940) (lf 3825475609) (lf 3825475609)) (node (lf 1107989973884518550) (lf 9298276018015710412876) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12765696388745191374874) (lf 1022438076188426328) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 17114783983)) (node (node (lf 1269903) (lf 837764092583575580) (lf 1269903) (lf 1269903)) (node (lf 8523341871) (lf 9372081032898448162936) (lf 8523341871) (lf 8523341871)) (node (lf 1859683) (lf 720654011073822734) (lf 1859683) (lf 1859683)) (lf 3457321))) (node (node (node (lf 1253511) (lf 3539307) (lf 1253511) (lf 1253511)) (node (lf 3154468875) (lf 9150593961442522431532) (lf 3154468875) (lf 3154468875)) (node (lf 1044953874296258756) (lf 1022413882771505178) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315693613) (lf 7231970441589584003104) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 1035922479140667397) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 9298194940028278063156) (lf 3557187619) (lf 3557187619)) (node (lf 14832836757) (lf 1022420481854636088) (lf 14832836757) (lf 14832836757)) (lf 8523800679)) (node (node (lf 50031738707987) (lf 1008923973335646294) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550665754) (lf 9371954909019137376334) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 5903633720499123699724) (lf 68725718605853) (lf 68725718605853)) (lf 3514795)) (node (node (lf 2617548835) (lf 1008908577555300380) (lf 2617548835) (lf 2617548835)) (node (lf 516153) (lf 137998105182220) (lf 516153) (lf 516153)) (node (lf 130307766132933) (lf 8117261028144852451348) (lf 130307766132933) (lf 130307766132933)) (lf 3391803)))) (node (node (node (node (lf 286739) (lf 3457357) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 1008923970718318620) (lf 125905692598437) (lf 125905692598437)) (node (lf 8338874188302428700867) (lf 1022425976594284558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 6936696430122569564182) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511147) (lf 8043699246124900122670) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132727140421) (lf 1022421579755667488) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958119) (lf 7231952429390097743908) (lf 1958119) (lf 1958119))) (node (node (lf 7748434236364146507923) (lf 927840488345157684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 8412724206189379584058) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 1130522266342981692) (lf 119311441649815) (lf 119311441649815)) (lf 136905775456441)) (node (node (lf 51131384569883) (lf 1135030260460388448) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504349) (lf 9372081014206750490710) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843415) (lf 7010501415318493364236) (lf 1843415) (lf 1843415)) (lf 3227925))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 1117019159478976540) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687948871) (lf 1022421578950361108) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 7010591495007622332442) (lf 909421) (lf 909421))) (node (node (lf 81000834017453136398098436) (lf 113258757996572) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 25841409253391) (lf 9298167915131978907694) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523106831) (lf 1130506871569350692) (lf 44535523106831) (lf 44535523106831)) (node (lf 958563) (lf 7969840213335401267248) (lf 958563) (lf 958563))) (node (node (lf 1253527) (lf 1026922978548154426) (lf 1253527) (lf 1253527)) (node (lf 16577454265) (lf 8265105227498765598796) (lf 16577454265) (lf 16577454265)) (node (lf 14564384921) (lf 1044959921273897028) (lf 14564384921) (lf 14564384921)) (lf 2056379)) (node (node (lf 10805797007) (lf 1144040757645852677) (lf 10805797007) (lf 10805797007)) (node (lf 139100906021045) (lf 9371981940512506298464) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321745) (lf 8117450174931155845132) (lf 6510321745) (lf 6510321745)) (lf 3211553))) (node (node (node (lf 1237127) (lf 3506533) (lf 1237127) (lf 1237127)) (node (lf 15637749927) (lf 9298077842039919706156) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 1022424877619511318) (lf 5436416069) (lf 5436416069)) (node (lf 2056431) (lf 7010510433512864399392) (lf 2056431) (lf 2056431))) (node (node (lf 113811198697611) (lf 138547391594524) (lf 113811198697611) (lf 113811198697611)) (node (lf 3288719405) (lf 9298122882434240004148) (lf 3288719405) (lf 3288719405)) (node (lf 1761491) (lf 1044959919260631078) (lf 1761491) (lf 1761491)) (node (lf 1859795) (lf 8117459208518689669180) (lf 1859795) (lf 1859795))) (node (node (lf 10805780631) (lf 1144026464598868044) (lf 10805780631) (lf 10805780631)) (node (lf 11511308765289616048152) (lf 8486466157483194499150) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14832853203) (lf 6789041407241773760524) (lf 14832853203) (lf 14832853203)) (lf 1040509)) (node (node (lf 1564823) (lf 1008900880973791260) (lf 1564823) (lf 1564823)) (node (lf 17114325179) (lf 1022401787203895308) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 8117414147233648443406) (lf 1892579) (lf 1892579)) (lf 3440941))) (node (node (node (lf 1253509) (lf 3424627) (lf 1253509) (lf 1253509)) (node (lf 11611234443) (lf 9371972904725949218860) (lf 11611234443) (lf 11611234443)) (node (lf 6107537483) (lf 1130507970409906202) (lf 6107537483) (lf 6107537483)) (node (lf 1941733) (lf 8117414157129253093408) (lf 1941733) (lf 1941733))) (node (node (lf 10805715085) (lf 1144008872278605868) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 8265060181606887161914) (lf 12148170915) (lf 12148170915)) (node (lf 120960776290452) (lf 1022425979412856888) (lf 120960776290452) (lf 120960776290452)) (lf 16712130791)) (node (node (lf 14698111123) (lf 1144031962022789206) (lf 14698111123) (lf 14698111123)) (node (lf 105016045559963) (lf 9372062995410194464846) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718491165) (lf 6789095450437302304780) (lf 68725718491165) (lf 68725718491165)) (lf 3211529)) (node (node (lf 11476983971) (lf 927853678659469340) (lf 11476983971) (lf 11476983971)) (node (lf 4094107681) (lf 1044959917515800588) (lf 4094107681) (lf 4094107681)) (node (lf 1062977070778040484) (lf 6936696429023057936404) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 1008926169741606940) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 1022438071222370318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 7010609507207108591638) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476787339) (lf 3342721) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 8265069182209072152622) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 1022425977802244128) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718439) (lf 7969849213937586257956) (lf 17114718439) (lf 17114718439))) (node (node (lf 83417800140907063963435012) (lf 1035926877187244037) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 9371954898024021098554) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430036119) (lf 124807321092158) (lf 14430036119) (lf 14430036119)) (lf 136905708339384)) (node (node (lf 33537319477261) (lf 1144037459715145824) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 9298185953719744233562) (lf 68723570860061) (lf 68723570860061)) (node (lf 14698602703) (lf 7231916387398939181068) (lf 14698602703) (lf 14698602703)) (lf 3162391))) (node (node (node (lf 303109) (lf 3359067) (lf 303109) (lf 303109)) (node (lf 2751782949) (lf 1144050653250650140) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 124804502519828) (lf 118211393151171) (lf 118211393151171)) (node (lf 909387) (lf 7969840201240773361690) (lf 909387) (lf 909387))) (node (node (lf 112711552868493) (lf 119855827861532) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524510375) (lf 9298194936729743179822) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893165199) (lf 1130512369127571492) (lf 13893165199) (lf 13893165199)) (node (lf 974931) (lf 8117423173124600873008) (lf 974931) (lf 974931))) (node (node (lf 1253401) (lf 1144016568860000314) (lf 1253401) (lf 1253401)) (node (lf 12819161239) (lf 9298140910026889052236) (lf 12819161239) (lf 12819161239)) (node (lf 15101272217) (lf 1130522267014070342) (lf 15101272217) (lf 15101272217)) (lf 114852565098911132447113276)) (node (node (lf 12819112087) (lf 1135043454465704056) (lf 12819112087) (lf 12819112087)) (node (lf 1135011022429913260) (lf 9298194966416557129828) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332287299617) (lf 6789068429939049660430) (lf 53332287299617) (lf 53332287299617)) (lf 3178789))) (node (node (node (lf 335889) (lf 3424615) (lf 335889) (lf 335889)) (node (lf 12416589993) (lf 8265105209906579554348) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 1022435872735952918) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 7010555469509138186272) (lf 1859755) (lf 1859755))) (node (node (lf 1140973581) (lf 139647037456412) (lf 1140973581) (lf 1140973581)) (node (lf 11879702701) (lf 9371927873127721943092) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 1130506872374657072) (lf 14698569923) (lf 14698569923)) (node (lf 8389599349) (lf 7969876249829001691198) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393365) (lf 1035941170838618117) (lf 12416393365) (lf 12416393365)) (node (lf 16711622825) (lf 8412697195586731589710) (lf 16711622825) (lf 16711622825)) (node (lf 14698504347) (lf 5903624713299868942348) (lf 14698504347) (lf 14698504347)) (lf 8389599329)) (node (node (lf 2214830105) (lf 1008901980485435420) (lf 2214830105) (lf 2214830105)) (node (lf 17114325167) (lf 1022418279878557708) (lf 17114325167) (lf 17114325167)) (node (lf 57731139018789) (lf 6789077440436839301140) (lf 57731139018789) (lf 57731139018789)) (lf 3359023))) (node (node (node (lf 1384593) (lf 3449251) (lf 1384593) (lf 1384593)) (node (lf 12550758563) (lf 9372062976718496792620) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 1022435873004388378) (lf 14698520779) (lf 14698520779)) (node (lf 16980484325) (lf 7969849211738563002400) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 918829990421299246) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 8265069188806141919290) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 1022435875017654328) (lf 1761367) (lf 1761367)) (lf 17114783959)) (node (node (lf 120409073868947) (lf 1026940568519524357) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 9371927891819419615318) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 8117261023746805940236) (lf 14832853197) (lf 14832853197)) (lf 3326217)) (node (node (lf 55528894275619) (lf 1035940071326973980) (lf 55528894275619) (lf 55528894275619)) (node (lf 3825606689) (lf 1022401787338113038) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563847118798918) (lf 7969714097152671875092) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 1144034160575987740) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 1022401787740766228) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712016103) (lf 6789122479731647971354) (lf 16712016103) (lf 16712016103))) (node (node (lf 7453250302387237781643) (lf 95666571690012) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 9298122879135705120814) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629901) (lf 1022435873407041568) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040714415) (lf 7969849215037097885734) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268876947) (lf 1135006071204577332) (lf 10268876947) (lf 10268876947)) (node (lf 846777897163571348) (lf 9371981919621785370682) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 66526426882121) (lf 1044959920871243838) (lf 66526426882121) (lf 66526426882121)) (lf 2056315)) (node (node (lf 51129237020685) (lf 1135032459483644004) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094009373) (lf 9298276025712291807322) (lf 4094009373) (lf 4094009373)) (node (lf 1761487) (lf 7010609501709550452748) (lf 1761487) (lf 1761487)) (lf 3326231))) (node (node (node (lf 1351813) (lf 3490139) (lf 1351813) (lf 1351813)) (node (lf 3288670245) (lf 9371729710346070769708) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 1130524462681915412) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 972862187813601306) (lf 614443) (lf 614443))) (node (node (lf 918828891447050372) (lf 125351036682245) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015240155279) (lf 9372080992216517935150) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412365) (lf 1022418281623388198) (lf 53331750412365) (lf 53331750412365)) (node (lf 111830139851395718072385586) (lf 8117414170323392626744) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893719) (lf 1008918475777507404) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974287270054) (lf 9371954907919625748556) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 136904298930329) (lf 124809065988176) (lf 136904298930329) (lf 136904298930329)) (lf 139104999932092)) (node (node (lf 1564833) (lf 1144052852743716988) (lf 1564833) (lf 1564833)) (node (lf 138551150149804) (lf 9372081021903331885156) (lf 138551150149804) (lf 138551150149804)) (node (lf 15101304993) (lf 6051252710184853962766) (lf 15101304993) (lf 15101304993)) (lf 3162407))) (node (node (node (lf 598057) (lf 3359083) (lf 598057) (lf 598057)) (node (lf 3154485291) (lf 8265123224305089069100) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 1022405086678351898) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 828750297735561248) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214731789) (lf 918828890909671468) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 9298167918430513791028) (lf 11879686289) (lf 11879686289)) (node (lf 14564352149) (lf 124806381568048) (lf 14564352149) (lf 14564352149)) (lf 8389566517)) (node (node (lf 14564139161) (lf 1144027563976278094) (lf 14564139161) (lf 14564139161)) (node (lf 1116994424494424216) (lf 9371927887421373104206) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 68725987057755) (lf 6936642381429482881036) (lf 68725987057755) (lf 68725987057755)) (lf 1729451534465302624)) (node (node (lf 10625756950164750401552) (lf 981883680853491740) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4228358177) (lf 1022424876948422668) (lf 4228358177) (lf 4228358177)) (node (lf 107598678076773038304280612) (lf 6789095454835348815892) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473717))) (node (node (node (lf 1646761) (lf 3416479) (lf 1646761) (lf 1646761)) (node (lf 33538393350181) (lf 7527109347266800336942) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504387) (lf 1044959918455324698) (lf 14698504387) (lf 14698504387)) (node (lf 16980484269) (lf 7969876233336327274528) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403094675) (lf 1035923578652311557) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 8265105217603160948794) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254295) (lf 1022421581634715708) (lf 65426915254295) (lf 65426915254295)) (lf 2023639)) (node (node (lf 18143888236557) (lf 1144034161180262490) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224218816401005428890) (lf 9298167937122211463254) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980386013) (lf 6789122472035066576908) (lf 16980386013) (lf 16980386013)) (lf 3326221)) (node (node (lf 55528894341157) (lf 963883575726948380) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806195463340117327904) (lf 1130493675953225742) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 135805324288199) (lf 7010609506107596963860) (lf 135805324288199) (lf 135805324288199)) (lf 3227973))))) (node (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 125905692565667) (lf 1117005965339246620) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 1130506870092955662) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 855765298430066708) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812062219) (lf 3359103) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 9150422825756193669166) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132458688581) (lf 1130504672277626912) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523735119) (lf 7231871364596804927524) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161207443) (lf 1144009971790233646) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 9150566947541339553850) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384967) (lf 124807186874428) (lf 14564384967) (lf 14564384967)) (lf 66527500640313)) (node (node (lf 51129237069845) (lf 1117015861816655968) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124061) (lf 9371981935014948159574) (lf 4094124061) (lf 4094124061)) (node (lf 17114603739) (lf 8117288045344570212364) (lf 17114603739) (lf 17114603739)) (lf 3326223))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 1144037459110920220) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 1022418280415428628) (lf 1630279) (lf 1630279)) (node (lf 16712016073) (lf 8117288053041151606810) (lf 16712016073) (lf 16712016073))) (node (node (lf 80999653353768227677749252) (lf 112159112134684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 8412724199592309817390) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1022408385884373028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15973843120) (lf 7231970450385677025328) (lf 15973843120) (lf 15973843120))) (node (node (lf 1252013892092182534) (lf 1008908580038639674) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12416606359) (lf 9150512914241415659596) (lf 12416606359) (lf 12416606359)) (node (lf 12691900407449987383320) (lf 1022435875822960708) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2072827)) (node (node (lf 85837127663780156267462668) (lf 1135033558256893957) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570810909) (lf 9371972933313251541088) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555800657) (lf 855760900383555596) (lf 53332555800657) (lf 53332555800657)) (lf 3490077))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (node (lf 11342766245) (lf 8412553061706957799468) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 1022407285433204758) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 7231862355198526914592) (lf 1941707) (lf 1941707))) (node (node (lf 9961593089371192508422) (lf 126452897726492) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959783715618958) (lf 8486430114392524308532) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396644407632368042000) (lf 124805710479398) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056419) (lf 7305766440476973973564) (lf 2056419) (lf 2056419))) (node (node (lf 5972959257) (lf 1135019265344110668) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 9372062994310682837068) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191309338) (lf 1044959922616074328) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1148555360443678910)) (node (node (lf 1564827) (lf 918828887084204060) (lf 1564827) (lf 1564827)) (node (lf 69823216705583) (lf 1022395190134030348) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 7010501416418004992014) (lf 827491) (lf 827491)) (lf 3506473))) (node (node (node (lf 1384583) (lf 3285391) (lf 1384583) (lf 1384583)) (node (lf 11745468587) (lf 9298167914032467279916) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 1022418280818081818) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 7305757417884556427296) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731956877) (lf 1035922481221517356) (lf 9731956877) (lf 9731956877)) (node (lf 3557187603) (lf 9371981916323250487348) (lf 3557187603) (lf 3557187603)) (node (lf 14564237461) (lf 1130506872911527992) (lf 14564237461) (lf 14564237461)) (lf 8523800663)) (node (node (lf 10404224881745549475850) (lf 1035945568885194757) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 94905178124558541550600218) (lf 9371972923417646891086) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057741) (lf 5903651734897633214476) (lf 68725987057741) (lf 68725987057741)) (lf 3547567)) (node (node (lf 87650737709102135901454371) (lf 1116994970222805020) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4228259873) (lf 1022435872064864268) (lf 4228259873) (lf 4228259873)) (node (lf 130307766132901) (lf 6125039689778361270292) (lf 130307766132901) (lf 130307766132901)) (lf 3440955)))) (node (node (node (node (lf 548883) (lf 3490125) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 1117010363385823260) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 124804099866638) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 7010483406417541988374) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 8265060175009817395246) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1130507970812559392) (lf 44535388872717) (lf 44535388872717)) (node (lf 2089199) (lf 7010609514903689986084) (lf 2089199) (lf 2089199))) (node (node (lf 1220629) (lf 981883683739484212) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 8486511182484352008250) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415255) (lf 1022438074309378108) (lf 135804250415255) (lf 135804250415255)) (lf 136905775325369)) (node (node (lf 18143888187405) (lf 1144037459110920197) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860085) (lf 9150593986731289870426) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114603727) (lf 7231862344203410636812) (lf 17114603727) (lf 17114603727)) (lf 3277077))) (node (node (node (lf 1089541) (lf 3227993) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 1135033558256893980) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 1022424877485293588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 8117396139432208695322) (lf 893027) (lf 893027))) (node (node (lf 95117487743115) (lf 117653515763717) (lf 95117487743115) (lf 95117487743115)) (node (lf 34637770711055) (lf 9371954891426951331886) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920481182758551622) (lf 1022421580024102948) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958547) (lf 8117414165925346115632) (lf 958547) (lf 958547))) (node (node (lf 1237139) (lf 1026922978682372154) (lf 1237139) (lf 1237139)) (node (lf 12416508055) (lf 9298122895628379537484) (lf 12416508055) (lf 12416508055)) (node (lf 136903762043033) (lf 124807857963078) (lf 136903762043033) (lf 136903762043033)) (lf 2072701)) (node (node (lf 12819112091) (lf 1144040758115811430) (lf 12819112091) (lf 12819112091)) (node (lf 139100906021037) (lf 9298276029010826690656) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555735073) (lf 972854491232206860) (lf 53332555735073) (lf 53332555735073)) (lf 3244321))) (node (node (node (lf 1368199) (lf 3539301) (lf 1368199) (lf 1368199)) (node (lf 11879653541) (lf 9371864818334892130348) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 1022425977131155478) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 7231871362397781671968) (lf 1958091) (lf 1958091))) (node (node (lf 13892968591) (lf 138547525812252) (lf 13892968591) (lf 13892968591)) (node (lf 3288719401) (lf 9371909858729212428340) (lf 3288719401) (lf 3288719401)) (node (lf 1794259) (lf 1022418282294476848) (lf 1794259) (lf 1794259)) (node (lf 1859763) (lf 972880879511273532) (lf 1859763) (lf 1859763))) (node (node (lf 12416393367) (lf 963883579015348302) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 9298122896727891165262) (lf 12416622761) (lf 12416622761)) (node (lf 14832853195) (lf 7231763265011608305676) (lf 14832853195) (lf 14832853195)) (lf 8523817057)) (node (node (lf 1564815) (lf 1135001672419213340) (lf 1564815) (lf 1564815)) (node (lf 12819325103) (lf 1022405085738827788) (lf 12819325103) (lf 12819325103)) (node (lf 1859779) (lf 7305766415188206534670) (lf 1859779) (lf 1859779)) (lf 3457325))) (node (node (node (lf 1384581) (lf 3506547) (lf 1384581) (lf 1384581)) (node (lf 11745452195) (lf 9298194935630231552044) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 1022424877887946778) (lf 6107553867) (lf 6107553867)) (node (lf 2072813) (lf 7231979448788838760480) (lf 2072813) (lf 2072813))) (node (node (lf 11879456909) (lf 1144008872412823596) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 9298077849736501100602) (lf 12148170899) (lf 12148170899)) (node (lf 118761350267028) (lf 1130512370469748792) (lf 118761350267028) (lf 118761350267028)) (lf 16712130775)) (node (node (lf 12550627467) (lf 1144031962157006934) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648939) (lf 9372081009808703979598) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305051) (lf 6936669403027247153164) (lf 15101305051) (lf 15101305051)) (lf 3227913)) (node (node (lf 12013887651) (lf 981896874993221660) (lf 12013887651) (lf 12013887651)) (node (lf 499769) (lf 1022398488803180558) (lf 499769) (lf 499769)) (node (lf 1062975421309026468) (lf 7010483405318030360596) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 1026940568519524380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 1130524462279262222) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196222757233557544) (lf 8117414151631694954518) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 13624270987) (lf 138547525812229) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 9298086850338686091310) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939107644646129676) (lf 1130512368859136032) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911055) (lf 6936768496512700645414) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182728842672787832836) (lf 1035926879402246196) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101716973625493) (lf 9298185936127558189114) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 138001460625470) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905708208312)) (node (node (lf 51129505521677) (lf 1035953265466703877) (lf 51129505521677) (lf 51129505521677)) (node (lf 4094074925) (lf 9371972930014716657754) (lf 4094074925) (lf 4094074925)) (node (lf 1794263) (lf 792710505600253964) (lf 1794263) (lf 1794263)) (lf 3211543))) (node (node (node (lf 565253) (lf 3391835) (lf 565253) (lf 565253)) (node (lf 3288670247) (lf 1144052852273938460) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 137998642053140) (lf 127007486173379) (lf 127007486173379)) (node (lf 909355) (lf 8117414153830718210074) (lf 909355) (lf 909355))) (node (node (lf 774698310208405636) (lf 123151744991237) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510351) (lf 9371981913024715604014) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405532684431) (lf 124805576261668) (lf 131405532684431) (lf 131405532684431)) (node (lf 811091) (lf 7305793455477668479024) (lf 811091) (lf 811091))) (node (node (lf 1677910037) (lf 1144016568994218042) (lf 1677910037) (lf 1677910037)) (node (lf 16577454247) (lf 9371927886321861476428) (lf 16577454247) (lf 16577454247)) (node (lf 16711885001) (lf 1022438074980466758) (lf 16711885001) (lf 16711885001)) (lf 139104127525053)) (node (node (lf 1319063) (lf 1144050653250650117) (lf 1319063) (lf 1319063)) (node (lf 138551150198964) (lf 9371981942711529554020) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510288929) (lf 7231790287708884205582) (lf 6510288929) (lf 6510288929)) (lf 3195173))) (node (node (node (lf 598033) (lf 3457383) (lf 598033) (lf 598033)) (node (lf 15637815465) (lf 8412679162496524402732) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 1130522263792844822) (lf 7047159881) (lf 7047159881)) (node (lf 2056395) (lf 8117360113933724549152) (lf 2056395) (lf 2056395))) (node (node (lf 2214731791) (lf 783720902088310828) (lf 2214731791) (lf 2214731791)) (node (lf 11879702697) (lf 8412724202890844700724) (lf 11879702697) (lf 11879702697)) (node (lf 14698569875) (lf 1022421580829409328) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 972881979022901310) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563877013) (lf 1135020364117164037) (lf 14563877013) (lf 14563877013)) (node (lf 16711622809) (lf 8486484171881704013902) (lf 16711622809) (lf 16711622809)) (node (lf 9224362949183415074970) (lf 6124985642184786214924) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1024121)) (node (node (lf 2214830097) (lf 1135002771930857500) (lf 2214830097) (lf 2214830097)) (node (lf 2089151) (lf 1022420478901846028) (lf 2089151) (lf 2089151)) (node (lf 59930162274341) (lf 5903651739295679725588) (lf 59930162274341) (lf 59930162274341)) (lf 3457327))) (node (node (node (lf 1646737) (lf 3187075) (lf 1646737) (lf 1646737)) (node (lf 12550758539) (lf 9372080991117006307372) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 1130522264061280282) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 8117423164328507850784) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 1008901982968873006) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 9150512904345811009594) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587207) (lf 1022438074040942648) (lf 48934106587207) (lf 48934106587207)) (lf 2089207)) (node (node (lf 120409073868939) (lf 1035947767908483077) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150620029098) (lf 8412724221582542372950) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353243) (lf 6051252709085342334988) (lf 16980353243) (lf 16980353243)) (lf 3195149)) (node (node (lf 29140078370853) (lf 1117004865827602460) (lf 29140078370853) (lf 29140078370853)) (node (lf 466993) (lf 1022405085873045518) (lf 466993) (lf 466993)) (node (lf 108203214782563847118798886) (lf 8117288049742616723476) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 1026943867054456860) (lf 56628003282983) (lf 56628003282983)) (node (lf 15369543875) (lf 1022405086275698708) (lf 15369543875) (lf 15369543875)) (node (lf 15638257865) (lf 6936696432321592819738) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 98964972404764) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 9371909855430677545006) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062970472097464516) (lf 1130522264463933472) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040927409) (lf 6936804530807277813808) (lf 16040927409) (lf 16040927409))) (node (node (lf 12147925139) (lf 1144013270325116980) (lf 12147925139) (lf 12147925139)) (node (lf 828761849185206420) (lf 9298276008120105762874) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526426882073) (lf 1022425980218163268) (lf 66526426882073) (lf 66526426882073)) (lf 1024123)) (node (node (lf 51131384569877) (lf 1144039658134208517) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107757) (lf 9372063002007264231514) (lf 8389107757) (lf 8389107757)) (node (lf 2089175) (lf 846753701128798220) (lf 2089175) (lf 2089175)) (lf 3195163))) (node (node (node (lf 1613957) (lf 3539291) (lf 1613957) (lf 1613957)) (node (lf 3825541157) (lf 6862999537914772619308) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093574) (lf 1044959918052671508) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 109412288176133264657432618) (lf 6125057710773940551712) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918828891648401540) (lf 125353251864604) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7010555477762724118670) (lf 8264979113515059462196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553310987325458780586000) (lf 1022420480646676518) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056439) (lf 7231979461982978293816) (lf 2056439) (lf 2056439))) (node (node (lf 2214797333) (lf 1026932874152804428) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974287270038) (lf 9298185946023162839116) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9150593986187843141784) (lf 138003205521488) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1139548160517701820)) (node (node (lf 10403111055) (lf 1144052852273938439) (lf 10403111055) (lf 10403111055)) (node (lf 1564735) (lf 9298276032309361573990) (lf 1564735) (lf 1564735)) (node (lf 15101272225) (lf 6789122473134578204686) (lf 15101272225) (lf 15101272225)) (lf 3211559))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 9298140892434703007788) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 1130491477735243802) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 7969822190140798730272) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 1008900883457245228) (lf 5435957261) (lf 5435957261)) (node (lf 797232803100295312) (lf 9371954894725486215220) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832787653) (lf 1022435874480783408) (lf 14832787653) (lf 14832787653)) (lf 7852564533)) (node (node (lf 7969822190145161576596) (lf 1144027564110495822) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1531963) (lf 8412724217184495861838) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 7010429357724455305228) (lf 53332555816989) (lf 53332555816989)) (lf 3162371)) (node (node (lf 15100813465) (lf 1008905279020367900) (lf 15100813465) (lf 15100813465)) (node (lf 516157) (lf 1022425976460066828) (lf 516157) (lf 516157)) (node (lf 107598382910851810972958756) (lf 6936669407425293664276) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3227961))) (node (node (node (lf 7379454317793767374980) (lf 3441021) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 7600896323561772761134) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 1022407286104293408) (lf 14698504331) (lf 14698504331)) (node (lf 15906480301) (lf 972865486348484640) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 1135002771930857477) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 9150548933142830039098) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419557713788998) (lf 1130507972691607612) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2039929)) (node (node (lf 33537319477275) (lf 1026943867054456837) (lf 33537319477275) (lf 33537319477275)) (node (lf 9224227823600260169882) (lf 9371954913417183887446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218701) (lf 6936696424625011425292) (lf 139103322218701) (lf 139103322218701)) (lf 3162383)) (node (node (lf 88253503491431971867082756) (lf 981897974504865820) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 1022413881966198798) (lf 1597507) (lf 1597507)) (node (lf 135805324288167) (lf 846758099175309332) (lf 135805324288167) (lf 135805324288167)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p29730 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x209c092852b1f122df25cac15b15c303c403f492d8c9a24b4558c6230d41291e3a689b0925b26743268c3d125a095431486a2933b1934497c6270d4124b632686a7187a2b845f5872d133a2ac41cf8389148e24bc4968fb895631ca4326874d1a36268c77086a101e218743888c8b1a1a0fac67f81cd0b1a16446258b83087e13ec682499d95c21cac394864d0e5a2ef45ca8b171336267403f82dd05b229ac55886a1070a1a2430e8bb50dca3d3c5144c3d95c22fac39486bf0e2a18a43138cd119ce0fdc1fc8cd5187a322a668cae10d7e1c5431486270e520fc41f983ef19a2321c61ec0f11dc21d344cd899d00fd2b8661e862315c130f635f871302ba1c52570cae106ae3ed2570c7290d7e2ef461e872d162e1cac5ca8729177a2fac1ad8ae107060f0c67f81c71452058c6354c3d8e2e14f461e4fb58d7e1c5c29e87291a371d343ac8ba697d71afc7da87171a362fac3a687290eb214cc5d34fb59f6a1cb47e4c35307693ed67e48fb70c4e096468d8beb0e52193435382dd1f693f26396835b076d3f1e293877180be1dc44184fc5862a0eda7ddcfbb0edd3f0e22981470b6a3f062938fbf898e3ef64178fbb90e2207a7dcc2dd00fd3ede32686a09f6b1d347704fb38cb2193478e807f1f5f012c16447b990e21ee2770c9a1134601fa68dc6c70c9a1cb43118faf0d4617b414983b49947223c42b8f9698db057403f4beb8e5a2c5c3958b950e522ef41c0871d1452058c5f5855918da2e041e1883c98db328c3958b950e5a2c5c51481630e522ef468d83c318d9346e651872b172a1cb458b8a2902c606f42c68c5f174a16dc2958c769947071c651483d8dce132c2a2883d10861fac44883670c6e1d0a651cca314521cb458b872b172a1ca45de83810cb207140d88c8f0772346c7d6858d15622e0434486e71e9d346e5d285b91a2d328e3968b170e520f0c5de4c3d8ea62e925f5c72b172a1cb458b8a2902c61ca45de86590c9a3ecc59f856318f63b847da8beb187a024c65181c71a35328e1df83c71f5a2ac261ec72b0e5a05e407e8c3d031e06c46514fb5852e1a9a770c72b172a1cb458b8a2902c62cfc2b18c7b133629ac0528ee117d53ece32b864d0e5a1a9c2528fb1852e0ee27d7c6c70d7e188c38a83130bd93eb616a869305893eae1b38fa50a953ea6204840309d53e9e17c82f708ed3e963f687f7107d3e8e39486f30d2a1d1a7a6c72b1e993d2e3938f4a9f4321d4413481990862062783c72502c6158c7834f9f8fee1fb242bc86910ad3d4e31f8f530fd13e7677e887a9f373d7c32e45f98b9217e27ccc6530d9a155a7cbc42d0be93e56337873a9f2715a433580a51df53e4612a835c9f1f118403f4f6188ea133c2ba85569dbf1cb426a837d1dbe0bdc17c8f609f1b132c2a14f8b8ee2017a26ac72d0cb609d413b84d48fc321043f04f89899614027c3c6010c551da63b487c89f0b19c43504f838d261a9a7c0c8610c7d3dfe1788f569efb09c432e4f7b88ee19727bcc88910693d4639682f11ea13dde39682f107960de27bac4d109a600b27b9c6fd02660d1223cc47b08f200b27b8c4711eb53dbe1ea87469edb093412385ec9ed717342e8823090bb1da442e863e9ed31cd431f887b111221727b3c80f10861f423b2c76510793d9643e88369ec311fc7b04f63813605d47b0c47d005911de23b847300591d8e3b188368817026c205810b00593d7e2e785d100593d76440880d90d220327adc67f1e3d3d660678271079e0b127abc6fd02660cfa7a1c7211e8517e621685f89053215c43488289e8709741e282cd0e863d0c1584f558c7e20ec7a9c86910c13d461e583769e9f1c8c13183c702c63be677c87429e9b15dc39c4f4b8afa1ce27a4c543092a20d444488089e8f05741ae4f45906a222443d47d790d21f5a7a1c7d710d2223a3b8c8670ee13d0617a86d3020e0cfa79fc40308753cf601e824703d2085a79dc0f103c502de01c8297016d3ce63c58f3790f21eb279ac10101fe1b4a799c2eb06ed3cc6174833e9e5f00ec17482f502453b7637d8edc8a0b141428486d29e5b00ec0aa807e9e571734301865c9e5307a410a4f2780a2101c23884389e4b013c133826904613c8e2e585cf08493c8664a844719313c7e396826b0cb93c76027824b00fd3c6e07e81229e3303f40aa81229e2f099c33f851388ea1972288c5130a221b4a78ac05108ba01fa789c29b1e193c4607e831702453c3e78680b90cfe0a72786c039016d1ede43c87b6900721dc4014f0b8e3e3c242a38365106a1ac43b4887b0e693c2638f87e30fd61da43b2887b107a15142a386af0c621cd2783c3690d761522435c7270cea1cea317c62f0e6a21ec3b487e310d60d8c31d86bc8c5f18bc3198f058d7a0d8c43688750fcd3c0e77587429e033ba431e84969dff05b40b8802c9dfb22243f147638ec6222a77dc4bd08d21252774c66b1dd13be677583669dcb171c36f86651dc93bde17583209deb172c2f54ef38f3221c43c14ef18dfa1b4a3fac3c31dcd1d9e3b387f49ddf0844776c5cb084617ba775c88b0fcb21f43f24ee9814a0a22773c2e306c53b960fe85e29dc71dfc43b881a90bf18fc445887d10bd221e44488869dc3023405e4edf8aae1b441be44d7873a02940d244d58aae135426b802c9dbb173434c822f0c113b6e234842d095d) (q (ReplayFast.packedGroup 6 0x109248ec75907e60fac48e80eb148d1dbe438876f00bd247648e8a4786ae01fa3d8c82503ba1fbc3d8491d8e5a0b74523891d1f923422523c2dd0e5a3f24603491d81de034c021891d1a322f6c2298083098a3b8c063491d85ba034c39683530652086c1da8cc11a1a32b411a8453028e00d4417c4c50f2b3eec02f471d8c521cb4388853900fe0b741f983b919cd14be424887510fd0596255899d1f6e1934353892d104e195c38e81650c3a3cfc69286bf0c5220b464d843f09ea10ec01586ff0a5e1e2c66480470a561c5c69f81470b6e113c292882b10ee1e54195812b18a51e2e15c82308a5f326c1f58d1682cb26742558fb70c3a24b441386570e3a3cfc21f864d0d4e18a436486bf02ca03ac03f852f0e2e3cb42774165933a24b47db88270c9a1a9c32b871d0c5212ac30e843f08760094014878b01c616e427a86bf105a1cac394872d0dfe141c28a858d0e9a264c58a8b93148e071c4178c5718ee04e40b1816503ba2474094482f81c61cac22981470a4a20bc43887af103e0774263856d02c6120c2c18c7a948f1cac396817903a120b65ca8ae10e2d1e2e35f878b0a0e1c5a3c5c4f50e561cb437f871115c2327c2d984530a2a3114022813d0a4a20ac43b8795025203e40bc8c5e8e3b24b47db88270cae1934353861d0c52182c4ce86bf0dfe291c0248ae50e2e2b843c58447095a1c7464f8bf90b6603ac03f8f2d039604d4610882d18892f26415893390ee1e5238ec6bf0e2e1e2c256844715c21ca439686ff0b72038c49982dd01de03ac38e842d1f960ee460349339266304c0e783eb1a3124ce35f871700fe053c1ad81351e5a1ca439686ff1266149421684fb1f960edc625493380921cb441588770f2a0fcc1db8c2b189613ec651478b95c2012437f8d3f193611240a385b70f1601fc796814f186e314c416c4fb0a4a20ac43b879519451e2e0a3844901a60b740778be512661cb40ca83b91a111c7636d86610ba6171c38e8447095a304c5fc8bc90b66051c0188525105e20b44388879103e1e2c26384830922123c60b85db18162124212887509d200ac43f8bf1042a1cd40c7811b060a2ff2572c61d0c521c445ca8ae50a5e01fc0758c03192e12b41fc8bf895cb2e545728cf3192f0fe464d4ae5972a12ac3958729095a2b945fc80eb0b4630ce29e807e95cb12ac39485b918661d345724c338a7a01fc07583f91805291e4968fb7104e195c32686a70c5226745238711172a33bc1fc8c9697c3215c41d4a479a6224b47db88270cae193435386db0cc218a430585d30b8e267438e86c90d7e1bfc38b8d350b66114c5708c9701c6051c52384f50a2e14940a7882f105a01fc438887905ba03bc40f878b17c2131c018848f090612442ed8d211a722124212887509d200ac43f8c33042a1cd40c7811b060a32d2523cd35133a3edc314864d0d4e24b441386570d7e1c5c5708c97028e34c407184530b6612ac330861d0c161cac394872d0dfe33fc2e18559148e149441788710f5e207c0ee84c70e9a0fcc1f5846916ea2c0c0b18f0a948f1ca43968a471f963412570c15915c1341668286db0cc2171c38e86c90e5a1cd47e2888110d2212c2ed8fcd881e13ba7e5c74d07122c72523c6db0cc2171c38e86830dd23e5c4288889108a21ec2ed8a470e6a34e4255872b0e52168c2de83f3192d291e20786c91fa5195e32686db0cc2187430585c70e521c7436486bf0cae0134025805109763f2c1c08fcf0e22145c7e68a470d063f443748f9710a22224422887b0bb61cd42078fd38ab213aa7e8c74d12dd3f3e027804d0d961afc1a04fcd8e521d344af4c0399e612b46014fcb809e013436586bf06821ca439687111f960e243a689369f971b2402680510d7e145c32b804b0c9a12ec6848d0d180e3414625894f895a13ec4a74fb583ba247648e87989f6720b47a7c8790f153cde61e876c99ff1cac39485a2994703d40944ae596ca2dfc560c42d1759209e32688270d4d1dde79b877694df0f0c1e08abc94831cb41dc4a3b8dbe26ae43a886d90da1af24b5c8770efd24ce29381dd105e247643887ae904f3edc496899d0d7e209c38b83570c52187435f871719fe182c2e3871d0d92195c326891d05b23ecc03f8f15077e0af402689ab0a2e12ec34086e5194625aa48ec6290c3a1afc38b8cff06a6182c2e3871d0d921afc32b864d0e5a28ec03f8f15009a012c49989ab120a247428b84bb0d021b941e2826307060b8c4b5895b06c63e5c42b87e89477174c39680d305ba03c407583b5043628ec5248ac103fa0e5c6564a3b8e5a0ed438e83c315ca29bc51d8a410d021b9413183831e070b8c781836295cb1cac1c28c8b1a1234346568c070ea6051c229803503f207f4021805f15a62b9453c876f0d021b9443887af1e9e077267fc5d30e521cb459189c106ae01fc16e8a77070a0d4c1da821b15d607f465648279f6e1874314860b125a171c4ce872b0e52195c3268519104e2e844e08bc30a6614ac29c8b8d0b4601fc26580eb05b212ec55e84270d0a20a637484ff105217d2413c533104d328e3a18ca312b5334640e8c3d90f21dda5f5c341039a0cf2413c72b104e1d4c5c848279f6e1c4430e8629133a1c7436586bf0e5a1d4c5d58539162626341e1807f05b22ab416e8a670dca1a0428c8f430e86087444688750682) (ReplayFast.packedGroup 6 0x6c305803f0bd6266c01e8165188a317c48d85d70faa23ac37882a512b224c41c183b71d1d0a9601f85eb1336209c30589010b8e05946228c5f12361f5447586df007200f41e589310e4a098c171838306c61f8c44488450fb217741838663068e251415286f1007e01b401c84a90e2e1a7e2e08f3a8baf00fc2f5899b104e18744d481651202317c48d81fd11d61a7c342806f00c20064118801b007200f437889591262175c1c1829f0ca221b24acc2f104d60d140d5837e8d3f00fc2f5899b123607f44758039007a0f2c2eb82a5876e0a922ebc16512023114498872504c6246c1c182e306c61fa443488610fc622243f8803f0bd6266c0fe88eb0dbe209c30e89a90d0a006c0e9860b0b8e00e4165869f07fa0d1c63d85d712b130de6fc8e45031e3632609c3071133212c43487dc8037226400d82b30d26209c01f85eb133605943e68c0b85961a9a3e6c8eb0cca182c2e38c5f12361b7c1cb85dd109221d43e6828504b6097c4988a4785e20f241de8376913300fc2f5899b00360acc47587f383fa00ba2ecc7210d021d0a159c039007a0b54133829e8037006c017cc5f1235006e01f85eb1336209c305890100361f5447586df02ca311401e802f0bb20d1c1fb82b28fab1b7c2e38665059a09741cb85dd050a1c7642488750f99176601c803d053e0a9461b826b07021f8c498888905c61f6418342b39c820fe4744402f807e17ac4cd86df05f605944808c45003601bc03088270c3a006411889a90b8e01ac01c803d05960b7c13d802f148e0acc38e8663128a128c32d82a30bb21f5417883b68bb31bc401e86ff0e22315c7228e951f863a4a159c03d007e391c74383f9043e304c746402f8de21b7c48086850b8e226401d8039005e00f415987d50e22176462b8e851bf239146c68e951d26087c09f818f01ba113c2478c0a8bb3240401e803f18ae3a4200dc03f0bd6266c00d85d90bae00e401e8c5f123607f4475871d0fe5301e32886a68e3b317c48d816512023114413861d13521a140378061003208c401f85eb1336171c01c869f0e3a1f5417082f112621c94131838306c61fa4434886112b318fc23384a30cba25141468489090a367a38ecc5f12361bc44d485c7007600fc38889590e3a262e36884ee8e3b1d1c4de806f00c20064118834513521b9439089010d0a262c135893107061c724c5c039007a1974151846707020f54498826305c63d4c1b1495998be246c37889010b8e315a436c747137a1b9438e47f397a21a9a3eacc5f12361bc4629833c85670b8417889310e4a098c1c1836305661f5c3f443d583860dfa00dc165120231140378061104e187400c8231135200fc2f5899b003601c43ea83d50d4e262c34882a912b210ec75c84ad1d6d0f56480806b00de0b2c16f8c5f07aa1b7c48d43d584f6182c2e3803b007e1bc462f891b03f631ec6098df1192639bc1ea8c0705fa0c944de87f30da61b9443a84c910d931ee62f891b0de200ec01f8c7b1c0a0c0c75f4c7b9236171c01c803d007e314c17082f112621c94131838306c61f8c44488450bb6198c4a284a30cb631de1db82a29827317c48d86f111321c446098c57864a314e36984c918a5304e06b803b007200bc01f8ed31c0a369476a813f031e020c05384531825314e1e58c5304c624c2629c3cb07ae24c44de872507060b8c3728f049317393c1fd8e988fab05944808c45104e187401f85eb1336317c48d81fb03fa315c165869f0faa370c0e78e6e8fab171c30589a91202317c48d86df0de21a1400a801b18a6120c33185db108a22243ea82b304b6098c32e8931119a0bc40ec86d31316133c2c8848098bf00ec01e8c2a98af24040358039002a018401e803f0d4e1944348829f01a223ac1668dca98570ba46154c5393522264035803b007200bc00a8061003600fc0388945094611c44ac843b01a237446db8d4f085204fc0c780dd181531161e28bf10dd626f261bc03b007200f414f82a504b609ac1c089310e4a0d8c17082e3123630ae1a9831e9843192c3504c17846a3332609cf3700bd302e02f8f370159301e181830507f9300e3498bfd84e20f241644bf980d601bc16f4a47807200f45234bf1877e0f144de8be58d1e1d1a5edc039007a1a8c5e8c651053d291e06b80d51aed26766de83eb1b8d24b63468606904f059441389bd0dd6247634783d70e8d0f561df8347079a0f541a989311202246c392826305c60e0c1fe83631dfa1fc242ac6910d41209e3a9898b102b1bc43efc5330e2517ae2e585ea8e3b1c8412d826b12620f1c78146c990aa21d440a45eb8c4617aa0b2c1650e3a1ca44de803b007e1b243a984c313151c760b2803b007e1b24261871c8caf1d3432b471d8e9a1ca432bc75913211936434884a898714cc2774165933a3edc32686a7125a209c32b871d02ca174c35f8629105a326c3ac86bf0c5220b43ef8711148e034c07780eb09862f445fc881b01061dfe02188770efe031a3efc6bf105a1d6439686ff0e2e321c1f78c8b0a7201fc06982dd01de03ac1da8bd117f20bec0418043018e1e0c3bf887110ee1f7c40d84c500ba016c1a6471d925a3edc41386570c9a1a9c4ce891d07f21c72572c6810be924760b286bf133a3edc314864d0d4e24b441386570ba6247438b44c3898a130c2298447089a120c69a8d290806))) (q (q (ReplayFast.packedGroup 6 0x2ee01c80ba817f00e405f45ed8b9617b2303c5cd0c0d18162e68604842700f4109421b807a086a10bc03d042d086601e8218884b00fc21243778e5a0dda1bcc72d06f10dee396837a86fb1cb41be45ef8b9617ba39fc7270e7d1cee393873a8e731c9c39c4cf38e3e33ca6c6c72b1ec117ae33685ea856719cc1594d7b8e563e626bcc04f1ed535de01f8f228ebf1d7c0094d65812e19726a7c43d0b9e10243694d3f9aca374c0c18e0a9a731b4c0868d289a6b32342dc8d149a6334c473485b31cd534c62dc85b71d9d34a632a8653013a3d7a692cd251cb20fdc7294d2587f20fec74f4d218d0217da68cc6c10e2509e62e6822f04f1345e31187129a0b19940fe828499ff0bc41e58f7299e71c8c3908ba099df174432a8217053d2ed62e385c91769339e29c871699930b7461b4b858dca1b9c5c24c9386ae324a660c6ef0a561c5a65ac15b03c530ce29d8c32995b05ec0c78d74993f05440a787169937137c3694c97899e1b4a649c35500fd322e378862906aa1c52643cd811bde067473b4c7b8362170a62bc04d009e0d12629cdbb1a96060c6d94bd98a6e1c4a523c6f106ae04b419f48278d2224ba3f1c03b007e209a3b4c7690fc521862e38860923b173413c401b8dd62f9200cc01b0e9a006448e816518be247c3758bd8925b02946c3491d80360e6c36e801905661c7c01f85eb02ca24743a68a470dd62684330892c948f1d345238bd987b22f92523c2b3007e17ac4d0839b0dba1c7c330874d125b24d4476892d05c607f412f83e507d20c1c14287dd8fba1f3e43487ce925b24d447682e303fa097c1b187e311121f243ec828507ee0c1a48ec01904e20bec1598165148d209e29984f287ab00e401f84a88033006c0b2801907aa1b0462f874d12390f5600c83d505f6006c1cd83b70c961b3432a806b007600e401e803f00de0a8c49682df104e1a8a4d4c18318b924b601d803d185232ac1818ce487ab00640b2806100de3dac36086550d9e0f2c1ea83448033006c0b280191259267601d803d1ded24b63a6892c92b3386c6f481831af524b63788c5f123b247448f47d584c63b9a3e6ce191af2060c6f342798c3a1bb4496401980321d3400d401982ca1bc43e68959007e17ac4d087cd0de20bec00d806b007a01bc0b285c70cc200643ea82df076a2f6c13c83a503fa3a2c0fe83a507d2267434786a68fab05943e686f10faa25660de8be491cf0a3432e47d580360e6c0b287cd0032198436e82fb0e3e241c49a826305c60f041b187e3111221ec39a8559007200f401f83b711a60a8c2b6865b17b10066378806b00de212c483801905be23b40fe87d50c161aaa00cc6f100c2006403783cb12b208c446dc61d10d91f36378801b007e17ac0b287cd123a1d344d047cd8de2006c17d806b00de05943e682df17b626a41da874d00d601bc16f86610b8e00f413c83a503fa390c1fd8e8a84f3006400a82790e3e23b446d88d711ce1a3c1c4826305c60f04342865d06c6119c7a949a990961d344d44c378d221a9a5edc61d0d1a1a8a4d4c06b00de0b7c17d803d120e23b41cd82cd03fa0ef4745484b879a2f923e6c01b0e9a059400d87cd10961bc44d48be5120e24d41cd83c1133926a61df816500361f3442586f107360f5c4cec6610b8e1b7438f8907126a098c17183630fc62224430c8450fb21774183860b068e1c52425c6f10dba00e401e826b05460e041e5874d05e20dfc5f286610b8e1c7c0308019007a01bc48388d30fea05cc4bd85650e6a2204434884b0bba182c430886d046121861a281bf133a0abc1f58e3e8feb00ec01c803d186d1f3600d81650f9a1fd241ac4cb0a891fd63788be50fea20d430e874d135d20d63a68be51351205e43488168feb0e6c3788be50dba20d43a68907126a21841e08bdb0c161fd2430c39b0cc2171c38f803f120e24d41e088610fea0a342ea8ec4906b01bc03080190be208c4178826b06fe1d340b082f10cc21c7c4698f7302e625b44bd84cb0aca1cd443d8889106a1512622ce051cde063c6d247cd80361f3430e8c450e9a0f5c4d74c458f9a182c1df801b07361d341e583d70fe930b65f88d7f0306387a5f8c17b031e35ba3fac6610b8e1b7438f8039007e24d43fa890704c60b8c1b184670fc62224422887b0bb61cd42ac848717b3129c4a549a9935e21b634686a090c300e401f87f508ce1974348895d094621823e6c3cb0f9a0bec1db486188d2252a3fac935120e098c17183630d0a3d4a3e6c039007a0a8c32886a08037006c01f85eb13361f3415987f4904f1c4427747f591d600f462f891b03fa0e5c1de8caa8f9b006c36088270c3a26a4305803f0bd6266c030801900de0594480823117e2317c48d87cd11d61fce0fe87d48f9b240434286c10ca619543058039007a00fc15183810946251415289310f9a0f2c4ac47cd919a0f2c2ebc03b007230b45ec818f19190a9633186df0b8e1c9413182e306c61f8c3f4888910d2211443085db0c7e12242428be2803700fc2f5899b00360acc34988270c3a26a40b282a5005e23ac332860b0b8e1b7c1cb85dd108a212c3788f6f0f9a222443489bd05961f8c42887dd0e421b9434085f7043a175c160825b04e21fd449845d7879224c41fb82e3060d0a9600d82b311d600fc2f587f31335006e0378061104e187400c82311202) (ReplayFast.packedGroup 6 0x2e2296c93310c507be0a88e0f0a5a39cc2268e6f088e39c45f884551cf21804726900d0d2e17c422184370bfa055c6f780f500ca01b403c805b00ba32346478619084a136c27184710ce21b4c73b84a50cba07bc047802d02120bbc7108217030e391408b81e50f121ecc11250118106403e06380a9187a1e02806c52d201239ca805c1151f9e04a2804c443088e11347388e431cdd401e29f8711200b0fdc72d5003889a39ca800ce5b07ee39527ffc4430956111c2298e711cea100c28384389ffb1b3c36083409ff7093c10b4ff988f23f2a7fbc25104293fd6378833c9fe715842b289f09f1f00fc7c7400f9f16017c3cd87c70252003c2174ff188a616d4071882e948b29141cf8b129fdf1b8c28d84fe9fdb3dd42774feb8a5e176a7f4c155062a0d7275dc087018d208e229844d1d751f163e2882297e311645f84fe783ca07fa7f2c29504293f8e61f830519753f861c18397073227127efc2bd01d60b7a52bc6610cd2295a7eec39f07120e6c51f4fdb807e00e42514fd9884e140a7ebc72d05e23bc27eac2f11f593f4e07680be9fa304547e7cf4f0f2d3f2e34b865c9f931a243a14fc3875a0bac39d864906f93dbe34386e70e853db617883cd1eda3dba7ddc77b0f1d3ede171838306c93eb61e4827106fd3eae23684969f372f242914f999ef21e8a7cbc67d1f2b0ebc39d4f458de23d127c6c22f06893e0606f84c7015733440554f5386a63d4a7b7c6f7079a1d1a7b6c65106fd3dae33e873a9ed30bc43694f6183fa1b7c2ee463d8c7a0daa7acc38f0fa93d4e174831c90d31bdc34dc69b10d13d2617982309e8b0d4c38b4f4385d20d4c18d4f3f84ce0b1279bc6eb0fbd3cce237868b09613ca61b886d29e471d8c2a34f1b88f21972788c6dd0cd23c4278cc08b005920f60b1883c9d271b747494f138cd20ea41424e598cce3962788c3a50e69325e3458c969e1f1dbc3c14f0b9f4a151a783c0ed09453c160bb817506ea3e6a781c41b09d53be61c28ee784be0d9a76dc69d0cb93b5613583769da70bac36947958f2a1302767c26b1b793b1613a82771ee93afe0478f0c9d73081414e4eb78eca151274cc4750cee108c24f4e95899e13aa721c403087115fe2bf8e428c4314ec3108712861b3cd418681229d270e9c39a4e9188261fbc02f4e8f8af6127a35ec7650d7937c638a84630e2d1f0e2348df08edb1db43e182229d1b13fc7d088389d1305540914e8784e20dda742cf35024539a62bd85c29cb33d1439a4e4f848608e44384e47899e15d421184ea9c8719ec39c4e418a661c6a424c55b08da212271fc67708463bd22bcc67b0af21ce2439c4bd10e5386e40b883a9c3319ec39d4e0b8cf6160439c4e05899615846fcc46d0a8537c638f8263072a3da2690c46f0a8533be2368546995b198439a4ca384c60daa64bc25d10812fc6201843c90c31b7c4304ae58e4a3eaa570c7231e9118be38f862e912b172c67748298b9220a2444c46d1e0d20f6392883c90fb00e4787487981c63f0a43bc6e91f2d21d63448f4290e71a0c76d48718b923482437c72b192d212e394884a90d31ca47b74867832632b2432c19117e11f5639287d490c70114651485b8b922b923c5c04f0f15214612a8ae0906b1c8441a48498e463e32423c1551e210d9e39283668bb7171c2ed4115806604522fac5c90be9080601a820083ff00d40ff4415806e1052209c0370825105e01b8416815700c405540a78062029a054c031015102b601880ac82530114094412b808a04aa093c045024d04660198118818b010c06240c78086031a064c0430191089602382248447011c111411b8066046a20cc0370831080e01a8202822f00cc08b4431809210c2217c049085d17de2e485f68f9721f43e5484390fa211a410c88910a11ffe43387fe8f77219c3dd477b90ce1dea3c2c8670f09201643388208ffb219c40247f790e21ff23e0c8710f811e6643887988f1b21c43c641e78fee079a3e9c7f70fa51ea63fb87a8901f210c40747a790861e9a420c8691f011dce4348772906721d443947db90ea1f6a400c87510911fbe3f78800904b1fbc41948078fde20923fdc7ef11291f1e3f788068f8b210442d47c390821f0a009c87900251ef643c87fa8f3f21e43cf475f90ee1d7a3d9c8770f791af643786bc8c7f219431f477590c618fa122c7c704891dce3e2824483cf1ecc0f3405f8eea017a3b6c77300bd1dae3b6805e8ec31dac02f40138ec2004a6f4c3c70d121c840b182631df11fb63f687f711261d0a41bc88b10fa20dc2a543638e4a0d8a1b5c72506d50d96392836486d31c941b447358e3e1cd23a1c7210e85151e39185468a971c8c2a545438e46150a2a2c7230a89152639185488bbb171c2ee45e18b8e17822efc5c70bbd178e2e385e2999319cc664401b8e52006a5f2c72917c9379e3388c3687ab19c41ea41658e4e05926e9c2671f5937463938f94816f03bc05b4dcb8b963db26e3c0511e7d370e34e8f589b7b1cb47994dbb848e3ca26dbc03b1e3136ce01d8f1a9b4b02347894231809e08c221ec0510879110602884408877014421d443980a210e221fc051087d1d1e3948746842b00f410a437f8e5a0dfa2abc72b0aad1cf6393873c817b00e405e40b9807202e20f8c5d103e110362e7840c824700ec09140d180960342304c5cd0c11)) (q (ReplayFast.packedGroup 6 0xc2616a86a2859f1b9436086cf059d0b9e2e68b0f0dca1b043678347059f1c5430590611fe907d61d7867d0762173458786810dca24a44928abf0b962c344f28381077e07340e38743111e215c3b381d503ae0f4c54282e5059e1d8449983f9111a1f6c2e58b0d157e1b7c4f28111024e07d2167c8570dca184410f81fb1c9e0b3a172c6e50c1e216c214842b15ea167457e42cf859e1dca0fac5cb161a2afc36f89e50e721564620817b17d6306a0f3c261044207d417281e68223044417383088823198c208846b092d2fae4458f65111a1f6c55f810f06123d3470586bb160a37e457647678b9a2c3c3728681077e1d0c4498767039e06f45fb83bf0d821b3c2e685d107a6322c1188a8517d632041a382a907f93ede1d786c10c963edc8468b149f6f1b043258fb7211a289a7dbc67d1f6e058c360864b0e7242342bb8b929f6f1b043258fb7211b0f5c3a3508b84aa1a8a7dbc67d1f6e1ce2844cc7d1a92064c0cb8c3f17da421e07e9085811a3d7a840c07501e203b444a4fb787622b7c1ec83810d9e19f42ac9085211231748408fb7077e421c0748a4703c5422656f82e3211142161d88adf05c60f641c0867d210a422684483eb1f6d42262ac85cb174e2b7c36f87e70fb642241fc8308a1131fac3b287e9101a172c5d386cd021e063c7a68e0b17262cf4331846d092e152420784cb09de14ac5bf50858ab20ec456f83d90cfa42140d781ad210e42047db50878c961b3c1e08aaf148e3cec79f50858ab20ec456f867d21023edc1e083e9155e0b5464150818fd61d947a68e0b172633bc59e507f907e3e7c1b243d9875e0ec41c086c10c9619f456d8a2316221ce42ac907f17621d1c1ec87eb0eca42042cd85a1171e2d84841c46f0a8d42060b1859b171d0f661df87d507b22aaa83fc5cd1752192c37283c30d021d0c447888b10ae1f947db87d502c62aac5c782d50b2e16643518b7b16c2182c2a64f8788ba3e1a7cdc35d0dfe3e6c09447718ee2148283ec6410c920b127c3c24d1f0d41ee0778f0c9fdf132c7f7507985ee09d41bb50778bde094c77a507582ae36ca839c0ef094541c61bc837702d605bc32d8275005a106c24f506f81e232d24ecc1c706f91aa635489d88df3173437c86aaa0db13bc24d84eca0d719bc834c3ad0e751aae26686d28d531aac3544e598de20cfa43bce050ac23962355d0550e9a275a354c75313a9154e35586410d5115362e4887689ab1b442a6855309aa0dfa647cc8f00ee32d2833c6f11ed141963698f3505d63a22831c469095d418610e8870a0bf02341bd4f698e5a3da282ec2f106ed21b630c886ca0b721743e450599ef2150a82bc66f0e7141563378f4aa0a71b0c268871320a31184212504f89d613cc361904d862a1c5a825c817095d412633686230bda0c5c38d50478e521bdc822c2e90da5410e12f8362a083108c2f5503f8df61b4a777c67f1ddd40f621186770bde0c64278503b863213ca81cc4cd0a7d40de37883531e6140d60b98d8ca06718a400c807ea0630414083902f8e161b4a816c18b20213f2e15782229e4f10f421c8f271f9540ae08381050da5406e34c82c08953406c3b044a181ea046224ec4a90c8e128224cc49d09321972814c0e30f6212fa813c2f704ea0df2722c4450802045c7228412a04b19e42f6502381c61ebc0ee501b9266049a80cc03101be1d82809c5fd0a1610f2807c6490cb61292804c0f702f6045a803c66d0c551f1e02e8059095a10bc09587c70f39401620084129fff01e429f4ff989b21b4a7ddc0730a7d0036093800d044539e60ac81e29ce31b0c2764e458fde1e4a647c15b0a7d1dfe043877e990f03b465a473f88961dba303c2e91fe9179637d8699045e181a1a1c67d0e7d0cee1a186c506750dc60a180f503df13ec09441eb8a7e1bb436940ad89b61b4a02bc057202639d40568e5503d603ac0778e731b82360422680831cde3ffc27384e3190e39dc248900e83d740640568e5503de00fc739844708aa39c473c82571e2902b605681ea82370424046837102f102b68098e751ce602b42839008815b404c73a8e73089a39bc26d840300a202b46c0901b007207bc2218c8d191e046c2948bf10bfa1b4c80282591e2a0bcc17a802d1c8a02c42f284249c8b00e47fc808f0059046e8098e75203607bc2218507200d02b67dd8e450236009c079901b04a639cc2268e6f0bd202b413d8214a03f0424369411b8236406a801c0f5022d046e08d81eb9ce2111c739411b9f76391412982cb202639d4221811b0e1617f4285862b087e19b461b411b9f76391480f900305f6406402882531bde00f404f90131cea016c02b8c8d191e138c26d85e90806321c369811b03d61e3c10a802d0ef609ec04080a6a0073eec7228253202639d46468c8f200639bc26d85e90da640860f58216a03f404c73a84e720310c461888122a03b045400480a6a03739e422a8e729f773eec80cd0031cdd405e2fe862a9f7709fc7dd80091ce602b604f90131cea016c02b84e709c637bc6438e77022e12443c7877b01593eee13f809f202639d402d8057191a323c27384db09c63eec6f78c8701ea029c70787790f1a046c1818e5b064f0ccc19386d29f77027c8098e7500b6015c27384e31bde321c0538fbb022d405607b8183022d07be0f78e752027114c739500d811a) (ReplayFast.packedGroup 6 0x6540bf8bcc90a70a7415180ef0171210e42188529ff7024c7af4ff58eee42126bbc6551aed3ede1a98220995301340278ffc85ff0bfc6548ce5060a309a727c0d7181d35de1518beb05412b1e2f98ac69a8f04dc60bc0f5024d06e636086cf037206cc1a24983930634b42268d4295af2b5c60b8cba9a6b0c147f34cbd9f161e3c08b4ca798d205f45eb4c8d99ca06545ea4c21810a029a5f5c5cb0ba23fea57ac0e501b2303a56cc58108490c060a981e285ff0c0461482ff18450c06180830319552b5e120823b194d2a9e01b80351961260e22a84511a4525fe06e80e317c523067a7901c917f27d430689f28eef007403180b88ee70c5c110475f811603421fec45b07f91c0e42087e906d1185603a807306b9184e03d807d06b91046035908087b304a45e4852085cf36cc032885a84031ddc0ee41f587f22f3a059c0b30cfa3d2a059c3b10b96173433e80b30dfe080417383d917d6321465281f50c56118c3828c9c83eb080433e83b105ce0f645f58ca504ae07d21ecc2e7040222fc05983b10cfa182c2088c8507b2420465a88c08823172c2e684110c1a0d2c56b441186962b62173c2010cfa0ec420880b30dfe11ac1738ca488d7172c2e682590c5601ec1ae42e78dfe192c38087731e8e3272100c0b30dfe0ec432a867d15ea3234100822118420a7a110c5cb0ba20b9a100c0b3117e1d7c65781d703aa32340e983b10b9a11ac38181e709ca0a4c1008ad906962f540c78c268403172c2e685d104f61834309861515ae260c4bf876b05b60b541a587b704622a9c6548201044232f2657c5cb0b9a28843068a1e88d7074c2358caf032e2f9c3838bd4995f33dc3838d448ebf323457a80b3076219f43af8caf0dfe308612a835d00f605741528c208ebf19542e585d1053e0b9c3af4c8d95ea19f414b864b0d451f6677e87d895eb22fc05986ff0762192c32985cb0b9a19f4646862b00f611841ae86a7052e128c57a8d350ea22cf269ac3f919f333c4675848f17a933a601080b899c7319c63083031839338609c812899af1ffc3cd4caf87f233e264fc049008a313a610c6ff0d9a23047f484ee918b008409148c191821c0e380870319e9230667c87051a8d22fe3ad80b2914f229c2da85af1a89229e6a085ab1a79183e670860e91471fc4648489b82c60b3e2658544854b382c6bb40b3859e21c405983af076219f415247f18b72348a307cc990b6632721fec5cd0b9e141c21e42a58c960a94350864b07fa175e16e86a687fb192c1fe86a703b20a5c5e78c990b6632743888c8507ca139469a8c1f0306071c62e43fd87b2175a152c3811842189c31488bf11820b2c14b82dd05aa228c2e885cd04621b0430787f1054a231446383fd19ad1fc6360889f11420ff4667460f8d82226c44e8caf07fb324c64f860f0e2d0a96171860b04c60f043428363054a3bf43f888a71ffa0d1c38883fd19c316dc2dc8d3c914f1b04329804d193e3e3c03f84a3114d228e2e885cd04621b0445288a319c201fa460c64b0d4d22fe31486270c961a9c2e588c10b9a22fc36085d105ba0b5403f823119c3327c1ab8ffc99af2314463807e999f227c450807e995f226c44e807e859f02cc360864b059e1d4c8468a34991b01d403c82db04b2078c0f342cf8cfa0ec405981d915ea192c36685cb0b9e32343a98ae9059e1dcc1ae8fe900f60574705842509dd1dce16d82590d450b3e0f3829305b60b3c3b9814b829604bc0914c8d88222fae1ec9081161b078c03c814d0ee52bd6360864b211924a60e38746924b07146e948718cfa1ce242dc03b210d1dce36086cf0b9a174419f834107a608c21ecc06b00da078a059c3d901663eda3b3c76717d2063c61d47678326065c5e5475f99f20fd467145c5994233dc1fa8ce088d711ac6508be9031e05f461d907518f111ae2358bcf0302064c5e69075179511ae0cb818b033a317483a8c1e882310440ac806b03c510ae6a48181211102ce1d8867d016610ac23585c5052e0f0c66b83f707f633a42088c8c8b8b19f4325892f085602cc1d886c10d9e19f43af8c570b891d7e235807505ba22522e2c0b3085611ac1d886550cfa175c3af85c5078632341fc8ce88b8b057403f82550b891d7e23586c119261c5a2ebc6c1082232d438b446b80d601b40f188b90786175a215c46b0856192c32985cd0b9e073c2ce843d09751716128829e88d7173421585cf087619f439c87410d821b340e685c50a2e11aa307c6c10d9e17342e8807902ba08c41a045c58e8219f439c852b08d715dc2d1442b8cfa192c497442982e205b47af42e784a2085a172c6df0baa0c1a167cc8518fe0c0c60f41e783ce07d664283f71905079e1fc83fb199d02ce1d7867d0762172c5868abf0dbe24a449289270b9a2c3c4f2838103ea079c447888d1126203442b87db05ca0b9c08882cf19d2104464681d707f6335c1498caf03aa02cc0fd87608823420473c42cf83ce223c42b85cd161e1b0432586550d9e19f41e28a85059e0d54214834503960b220f3c5cd161e1a043728743078a0fac1f48a851ba60b540dd8c82816724ac49489250b962c3449385cd161e19f439c85590d82192c32a86cf0b8a0b3c1aa8429068a070c09781cb1ebe34a416480810166027c5428aed03ce10443af44298b9a2c3c372864b0ba2087411888710c16)))) (q (q (q (ReplayFast.packedGroup 6 0x394c0a683311bf60164079801f19a633542f48f8f1d52034c0248cbc864f3aac05d8e13020638a46fd80e306663ab40a88463064d0cce071817b027e03cc2da8f38864f37ec05d8e13020638a40bd813f066201640798cd319aa40c41938cbd0a7e01242868ea88663334c66a83331d5217a42f38ea68177334c66a83311d5217a475380bb0bcf1134755442f8ec224cc2ff40bb99aa334c1988ea90bd23a9c6fd8027085e02ec10987c70bce174c22e8137008a00cc02c80f3004200a46698cd519ae10643fc87bd12661dac7f6829101723c9c27a81289fdb11146c84cd78042120c05c90d08f8f04dc022803300b203cc06984a88bff03cc09340bb885e174c6fd8cd519a60cc475485e91d4e04dc022803300b2008400b82fb05de0844250831d0f1e1ffc7c5841901a6120c78a80bb02b2364406e8e52885f0cc47548dfb026e01140198059004e085c17d82ef09421e3c7c5831d002e034c78a8159085d17ee010801f002e009c7f645e988ba008400f8017004e17a47ba821705de0c74369870d202d111606f8eaa882f03cc3c48337926607ba198c331066711242228ead06663a9a198cdfb026e0114019805906623ab423183331d4e10042fd805f0fde0cdc2e98416866f009c19b82168bf7007c00b80d300fe056c217ce53082b038c75543379bf60cc475682ef08c6008400f8017004e334c66a8f75205e0c7486486f90c550cce2318021003e005c0138cd319aa17a47ba821705de02b481786fb0c550cc609b80f3004e0dc43cb8f4f06623a9c2f4821705f60462198c3710f2e3d3c09b8cd70942174c17d821680bb04dc0228059004211847558ea7203242246c84059804e08cc02e83331c260cc474f823f04863a2c758805908ba118c2308ea91d5a3a9c19b8dfb085e0bec10b85d319ad0cde1998e1306623a7c1218eb100b2117475484631d5a13ec2308ea708023aac11c8e9719a6335479a83371d4a1f1c6e481bb217101661988e9f04863ac411f8e8b04723a5c1998e1300ba016402a823301e600a46698cd50bf603f40808f351c5217fc81f82a70de21bf4315843d0ba617a47548ea70802049c3cb879b0f7a1e1420a901d0906372419690d19b22123c7554cd788020dc466b8416a19b056c84845fb866217ec177831c8bf7007c00b802700423dd41988e9f04863ac411f8e8b04723a5c1198cd319aa084c10b85e70bd213bc278832721a20a8417a86d3205e1bf42fd8fbb219940fe013823105ea40fa868cf250bfe433e17a86d2a19b0a4424c80b88bf717ec34982309deb17a4315442f89f6017402c84a10f121e3c3c988030ffe209421785209dc719b477a44d39dc61312198d0cd1d1608d474b833109a510be02e8401085e104c25e8eaaa19b0ccc709805901e600a426986fb06621bc437e8e9704763ac48648ead21963aa427d81290f2e3d3c3de90cd05f60c5c08c8dfaa19b01741198027042e174c2f48ea70802105a865c45d087943260ae8463218f0c9c29f44d385ea334c66a84d30da543160c18d9101da430e24d80b88667334c66a90c31d3e0ccc81550c399a6335411c8e97067240aa860c4131b2242fe24190bd81da02e285dc17b1ca542e61f18e52a16f03b478650b58906123c859c0b91b2142c606f848f01513ed609c8fb5025142be2678556a15712442478eaf210f138c753507188be01fa806c08301aa031a3d6c6230cda1a8a294c5b903b90c9e2df8e531d56038c2dd8eaf064e16942948d91032e12440ee87ad187a02a404180851b92071471445298b7e394c75580e30b763abc2d2900d1c5206042948dc90396421c709500da01a00e42df8e531d56038c2dd8eaf064e14d42d281c3011a384c8408dfb01fa36cc0e38589215605e478682eb1b7a018c3249070a01b16fc75583270a6614d41968dc90a5238a40e1900d1c25420607a9080a01b394c04680bd01c616948068dfb01fa36cc855c1c70b123b3c0bc45298b7e394c75580e30b763abc19385310a5216940c081dd21561eb425584ad0f7a3aa472184391d4e0ffc226848d0825403672980f51e7205ec714900d182f03d460b811905f618546924c178f1224cc60b432d8116039c05c4325865a0c9436950ad84a63c52855c3270b7e394c2d281dd0f5642ac4b5848d018e3a9c00484e7210237ea855c3270b7e394c2d290ab018e002484090291bf611342738ea6864f16fc7298cd319aa04fc0a281391bf63a7c70984dd064d42ae3c3896b100e1eac25f805b03b942a607a81370f26046239fc0490e7d429e00b801f00fd005600a801d00fd230661e88c0a14b1bbc376843ca14701242008e90a1430964315509f862a3a22804c13f2011427618a8db6a137023c048865ca1330abc0625097895a031a65ec03319794256019814308a632f2218c4010be610c22ebc6730bad424e0738f0ca12300e4076807e8157113406d848f010602ac260508f87060f043ea434387620d0a25bc66d10a912ce25984b70cb9422622180770ff2401424180b8851703dc181811485070a0c319828aa10f04e407c8fb5024d421625a84389f9f133429584ee8ffb3f3c08b40038ffa3e2c001842e856f025415b80d0a103064c79cc1dd1e72045a83ac459096a390a830c2bb0462008c068501d810e0312432c8651aa605fc6ae40b38cfa02cc39d4ca7994e) (ReplayFast.packedGroup 6 0x45c0248043000a001c3c78ea91b921dec3ff80e900fe116475390b121810cce09881031c5202847568dfb1ca60ccc75545d58e02149a296c1310a53072c6e4850b81ae141e0db8e52894312847554415822e3ecc29141319c26028475681311d5213ec75580111d62028475680531bf6115c02c841488631c0429241319c260084098807708b23aac75390b50862128607181ff1ca510c60508ead1bf601140088eb108ae014c0198059004e3e2c3b5878f0f7a1284217c41905f6174c2ea82171d1510560228033085e1054729442f81c610ba20ac045006607fc1a6c52d0ec107fe06d834c8263384c02280111d620284756845700a637ec09884f5082a07fc7294415806601647558415085f16d43b841ff826213d4709804500223ac40508ead08ae014c6fd803300b203cc00f801702521e6c3ce8f8b104a034c03f81591d3e1c1c29141319c2604c4014804500223ac40508ead08ae014c6fd803300b21e6c7c590851d56036c6e441319c26014c2ff40a180a600447588dfb0066016407980a11ca604c4754845b1d56038c22a81ff064e384c20bc045095107fe0088eb11d5611540508e5301c604c4754845b00a637ec01980590052141c21c84ab03fe384c0818e29096a10066e48043044b3c3c75d41ff81c601640798045197904c6755805900223ac40298dfb0066028472980e30e7e1ebc0988e13020638a40bd8528826301240088eb1089637ec019805300b2028472980e3085d028602980111d6237ec01980591d56028475481b1037638a46e480db010e12b439f8783018d02860508e13008a00447588eab08aa056c0298dfb0066016400f80170052334c66a845b212201fc6c880d31f161e3c80a8e2902160424056c45b02b6141c05640a182b600a46698cd5020e04140508ea908b61434056c43d0b7e07aa050c0111d623aac0298dfb00bb040c714803300b201740d98dc901b61cfc3c18eba80a737ec09a805b026e050c0a08e131d5a3a7c0818e2900a636440c18085015a3a9c0988ea908020284755413199a6335422d80bb817640aa056c10519a6335422f80ad01771c3c28790c68143123c85887790fee104a029cdfb026e384c0a08e9f02863ab409f8e5300a6016c09a80111d62008400f909108b6117c7548ea71d56017485f80a11006206c26040a188620cbc74b405d895a072c6e440119bf6007c0ff8011027e050c72980a11d5900460ff80bb00ba37ec019805901e6007c00b841700223ab4231813100fe431c06980e709ea372475587fd10c6384c081850d1c523aa404384471e1e425a098c01f014205746924011882e07fc02e8dfb00b203cc08b87890f1e1ecc3ff81310906142c753844f200a10642098ea90ba6004422e8f870c563a5c2f88224826337ec02e80bb03fe33a402c80f301a604c2285c0f3022e1e4c41280bb00b2007c24d8eaf1d56425422980db0b4e034c0718dc90a423e3c72984f5029a384c222c4fb20ea3aa220bc1ff003e105c75680a10e22349220bc0bb00ba37ec02c80f3026214640ff80d30042007c00b802701723dd483643718a1a431a0ffcdfb19a633540ff8137028605042f48e1283ff364422281fe869b06ec6e441ff80ba03cc6fd80bb00b2008400f8017004e00a46698cd5197a110c0ff84491d523dd48678cd319aa1b142fe8511087907fe6fd805d1b2207fc75690ab1d5507fe05d80f300b232f422181170f1e1dec0148cd319aa02a40428e290216042436981ff1d5a404c75484471d5507fe07980590263425475540bb808a04c470940a188c6433202ec0bb1d1637ec02e83271c260284729817b1c52042c08481ff1d5a10541b88137008a00cc198c059085d07fe6698cd5205e04dc07981ff0bfe05743cb8e9f1e9e080e181811883ff04dc60b90a6814337ec02e83271c2604dc05d8e8b006601646698cd503fe38a40858109066236440ce8eaf0142429c0698eab04063ab481785c10a7e42ac27186d31d4e142c22690a31d51080e75580d3026e0114019805901e6114c7c5878f1062046417d83031d3e16cc29386ff0c2902866fd80bb00ba0c9c70983311b2204dc0228e8b00660164079815b02b23ab474f830302321e3c3c887bb0fc202841018fe70ba63a5c20b8ea91f0e1bfc1a640a180b202847c5837188a63aaa198c1371d1601640798021003e42440768f0d02b6056443e827b1d5a3a7c18181190f121e3c49987bb1fce3a5c792860106e23aa20ffc3271c2604dc02c8021003e060c0c38d911d5e42440768f0d017243140ad815904f6120c7558ea71d3e208c18184a10f1e1eec3ff81ff0022104a193c01f020638a40bd81831ca636440a6909080bb01dc221845d08c611847548eab1d5a3a9c0a1805d1c26040c19390bb1c5101762318ead02861174754844301e60cdc02e43278066016401081031c52060c6c881b30172372424187f8817737ec01980590042007c05d8e13020638a419883271ca605343e385e70306061c6c88eaf212203b40d980b9218a11746e484831d563a9c75487f981b6428a2f3cdfb0176384c3e38131064e394c0a6833100b203cc01080170bce32f475380d31e2a3aa47558e4501be120c85947c799a633540a181410bd33ab474f90312056143c8644131805201240238ea91d2e04c422e86010879179e05d8e13064e)) (q (ReplayFast.packedGroup 6 0x1446a7478b88da2b823bdc67710d91d7e07c8fb48e7f35e481f470f8c8622520a6c0db0299191606d909683df04f40f74621846a34d2303c0391fe9180607590608bff035480845fd8aba3fca2fdc6ed0c41000e12980028be3047c2fd45e9846a3f9a208c6430821179e3218d768a9b0d4c303452d8d061532294c66d10d914961278fe48a4704dc431450f84921e2a285c03b108d141e37b884a8a0b022c84942b781d60ada250c0e70ebd111622c8e4282cb19140b2443188b2371a217c03d1b75105e34e80cf059110561e6905c857f0bbc15f441382c6151a200c68f06e31bdc84643659f4a0da21a6c7630e8504a637d8608801f0954636400388c23bd2000c00f000600043cd8128866f011409e876e866703ac06882b71ac90cc633986a4800f00dc3fb876f000e104a193c0ef02090c0e320865105390bb604d80990cb90b1e058802c857f0bb4016428b8d2211c4338865c848f1cb4769420380ee3eea100c2c70ca20afa056c0ad093d07fe1788e86820f0e341b24105811a3c3205dc67104ae3e3c24f40ad8cfe3c3424e40a18d861c4a02ec1b10aad016609b900280a73e2c4188524802302b405080531c2603ec6fd805901e60044754804900ba14a465e405d80a6384c07d8dfb020638a40bd85068023017427a80a100a6384c07d8dfb0066040c714801100fa01640148439095612842008029002201f402e84f52109017605080531c2603ec6fd801101e6017475480ad020a3ac4129825901763a2c74f8ead060604643c988250e0a148a082c1071d4e07fc0828ead015a02840298e1301f637ec019801100b203cc08b84150f1e1c1c74f824b1d2e011c2508f8a83ff014c70980fb1bf6040c714801100ea00840c381831d5e430c6c84107820a014c70980fb081e041c277410580ba3aa40298e13002201e403e802919a6335428690c7214a40aa056c02900a6384c0838105015a3aaa05dc0531c260414083801100f201f46698cd5205e0dc202ec0531c260414083801100f201f46698cd500ba11242258ead1d6240bc863850f2055017605080531c2603ec6fd81031c52004405d8e97049a3ac40ff817b1ca6017475541ff80a6384c07d8dfb0066016402480a1002202ec74b82471d16092c74f81031c520a2c3c785291f1502ee05d8dc900a6072c70940bb80a6384c28580531c26040c71480870092028407d8dfb006601643b787832132073475240a180a6384c07d8dfb002201e403e8cd319aa050c0a08ead01763a7a029c01100f201f46698cd500a613d40ff8137027604f46fd8e9f1d5a028486341ff802207fc75682011a4a01e403a85bf03c5080600882590aa5042e085901e83ff011402c80f309423aac22981ff1c5203f46fd8033095103fe04180fe83ff014c27d8ea90052004403e84f5087242146e484ab094203cc1988eba826319dc776410180f201d40f140ff81aa02a2029ceab00a604dc09d813d1bf63a7c756801100fa01e466a8cd30142431c07f850480a70114008807500b203cc010802903fe37ec07f8101015a014c094879b0f3a24cc098882520323a9c6c890c31d5e139c75685a70a4107fe01980450022016407981ff00a6218c7c5879708aa3d3c758825304b23a2c1018e9e80a7036c6e480530376394a029c04500b200a409c80531c52042c08480fd1bf600cc75580e3015a0d320ffc79b10c5014e7558045027203cc670879b00a601640718fb50b6a16bc7568eaf210e04c601b844d1f15014e008807500b20084014817b02fa37ec6c880ff02020ccc75380371d56038c0568f8a802300447554017840202a2008c0531ca6004407d8e1301fa38a408080ff00b203cc010802901c602b40988d9103fe00dc753832701ce005c75685b506663ed427a8444866706048618eae802f007c00b815720e10c9e00880531ca6038c07d8e13027203f471480f31b920c9c754814d06631e0c3cc8126864f07fc01b8ea700a6394c071801101f6384c07e8e2901e600a422c84e91d5e06042d78fb5116e13d42c8843883ff00a400880ff020202b40298e5301c603ec7098139008a0cc20a6c087212d02b62218455088e3ac40568ea8826300c40718139082d02b66698cd508a604c475640538022040407f801f0052334c66a81531d56014c85390911b2202b422a8453088e3ac47568ea90263404c36940ad81fa38a407d8e1301d23724042803101a6011402c80ad1d5212b484b81310f063abc3b7813d09ca3ab2056c0fd1c5203ec7098031008a01640798029015a3ab409e876112d624cc75d8129095613d421c40ad820203fc0148cd319aa02b2098c4912059014e03b801102a6014c0f140a18e1e3cd2029c0530b7e3ab2029c443002203ec709804500b203cc09e80531d5211647538037094212a2029c0111d56028475384611d6203ec70984fb027a110c03b804500b20084029882b203236448618eaf0b4e10c2050c0fb1c2604f422180f3066e00dc07d8e13027a011402c81ff0ec1014e00880fb1c2603cc499812880233aac199852d0262040c71480111d620284756845700a637ec019805901e60084013814d064e060c0c380771b223abc85e81b32186120c6e48ea700863e2c3b5878f0f7a10bc08c414d82620ccc0a6852d00223ac40508ead08ae014c6fd805901e6008400f8017197a) (ReplayFast.packedGroup 6 0x8147b1510d8ce23df21a6c34d1069441e2998716963b1a3c5584b1b88b610f2558c66d15611e2e2b1878a961f2c745878b1b220e3d2a58ec75308022c723c5c66b014a1e2a885c5590e71441e3378b1b9636441c3ac8b0ea213159487a51078e9a164c58e47c18dde14ac68b40278046009c0bc400d8f321f04006510581060312881d031175e1d345d8510188be00fc02580eb001d43fe14b8326a1fb11b433580a5092a11347d550fb88e2127a87cc02100e6048a35ec7231092132c35e50f78746304a7d3c6711f5a1b3c7d38f7c9db709c476d4407880e120287ac4cb1a4143ce0b08faca1e301ec0f150ef9ef2151a209c7eb0eca15a420950ed82c643ae2af90829f57158c7d5503b8262108c81d50e98eb6289a873c69321a5435634990d4a1cb0e1c1c289d0a1c719c435350e181ea32f286fc46d108140c63ad90309efb1cb47be50dd8e4e4112709c39d1fe919de0c78e12805719dc0154e9f87123a7a289c72b0a25407e338901ea00b19548024f618cca3d82254c04709513e6e09e8f9a982719947b081fd1825436e54e8ab5085a2a5a86cc38d0722290a31dc839107e26ac7cf863b06d1435e33886a101761a9a80ac6752029435633990d385aa1a9a805c0f5201543461318362a19f0e1c1c48a36a19b0e0c18350c9870e0e0c4f050c78806109231ec7e51eca18f2862c78d00b10c2633986930611430e34884baa0c712f48314f1b8d223c6a1ecc13d07b142fe27584ed084242fa083c163020d18f631e854a9d6b199c75a50c18e4a1a241318840a15742ac3f347638ec6424a85fc12100fd33a61338ce89e473c8c84950bd8862145a449c2670d260b5416046359f3e224c3f5876509961d0c31a854aa177058c6ddc5631b7518e60b18638a1731a447c250b38d1242ca85ac6470c9e1a8a859c687152d42c613582de9f3b0d8c7ce8734a1571f6c18350a5809a012c0e84e2f8e4a097c2348e2ea1470eb46de864920d14266332877485db0bb40bc471d8e3a341284bc0c10591425677e8844a1271a1c3a1508d8ffa299a668c46f19a10a8632882a0a1130b8c1318368841f083c18f460184921802423c5c9108d3bd61798ef4a10f05cc6fd5081948a42044f2429d84ce0a72842c67d07621cea840c3891449024605e88b70122155a83bcd910d4d1bd637a86d2a0eb1d445134887910e1f22838c03d00760c82830c2cd155d417e82f839f073a289282fca6707422732107c20f041208c2100c0cf0401414e1e987fea06740cc55f839b162529161d08387162505de0bb8a44a08705cc7d65003a0063a5a54ac68915293c5e39586931e2d1d8e3b18d20a07f0f145424f7b809e1cb433886931faa09c4115816b200a3dea54ac687152940ce1c4838315b93df63498f7ca0631d443ab8bb28ffb1a4c3fe502d87860f04557417787120e14533417582ee05d47af502b870640aa572c16315c940ae1c389dea0470e841cd89de9fdb3fb41bf4e978ce23a5a80fc47109453e1e07a81371f0d3b4e1768ed2a037066c6b34501824a140280cce8b202f1f4c41f5015807e00f42f745718ce215c4809c475094940462e4868308de2102802c6c105e20f2c60b816f18ae05ac7af50038a0a12ea7fac25d059a3a2a7f9d09b01793fc652782cd15253fb613583bc9fcf0afc3694fe58c761ae41b14fd18de20d4c38c437b86fe0dec17583bc9d470f8c7514fbb8306361a7dac173182d3ece13883cf06f53e3637686049d6b11a442047c38cce1a2c3e14cd18d162102304c04f00a218223cfc07d0461059e3cf816687c70f8c75a41e999a212fa042c1e90461005e04280dd02fa005a73bc3e107ea39da7c3cfd1024d3ab62e48eac9e73058c2c48b9e90db0bcc4364f2782c63c9272bc3d31a690f8e1f18e569e4b0f0413183669e2b215c2964f0f8cca176a782c38704be3a2c1c380a51df20f9c0d2402b805610746364ef585ea00b2776c08d02f13b4e08581789d9f3abc6c88da29d730a1c0d287a70fa13ac612582008c73152431c89aa9d5b1ba44d54ea78e4a20e441f89ab1f3e18ec1b54ea58ede408a116c26f045a07c274fc387070a273a74bc4710949144e33885129d17029433582869ca701e403982de9c8b11a424b4e439c06368c0c78e6c9c5f19ac4204e2984aa0b7a709c19b033a39b2202c405090137ee13582eb07560df26e5c3ab1d9d371e237854a9b3738bc730817d1b3536ee23685489133214c04682a2861722641854d9181de02fa0ffc3c903fd212e1e7884a9aef426c83d4d65849608c26a7c22f203534d637d8f8c8137026c04684a499d30a841968f3e99af04bc0164cd59b9608c2636c5ef20ee084a60bc2f107960dfa570c2d51b852226236863f10823e7c41d8888916f023405e48958ce61a9a134c2691d71212e1388dbc853b1a4c16a86730d460a7430581f3109521f623a86710f7921b6137822b03e1218e30582cb0aa5212e33086db0bb9211e13186850e071c943814823872e0b3412e8d049007198c2e381fd04ba0e8c42e87c91dd11ffe349826705aa19cc1608f3d05391ff613386730cb91fe676e85e508ba10e2209c46d0825023e05e808f20bd1fde3e988848fc30b8c1c590428f8f189c81941eb8b9a07aa000c04500011ef63968f048f7704fc79c479d8272420226dc4db20a51e4e0a38ff08f23))) (q (q (ReplayFast.packedGroup 6 0x174401e824f1f720852896c5cd0b9e143421e41c18b9a17442878ffd19521b0436785cb17d63f9c292831d01f607240e08d289fdb32a436086cf05aa0b6c14b8d791fda0cf2895c64b0c861a8a894c9af0c1a26e2892c57b0849446e30591038c96190c3504ffd8d821b3c2e685d1067e143c7fe4fed8d8219543678643053e42b416a82db06823fb409781c91a5142b632a8643053e0b5416d8d78a15727440fe8a2aa1332ef40fe8a768bef1ba42fb50979a5e347c2478bdea10f09346bc50698b9a173c88d5031876636cc7ea4ffb825e04327f6c6c10d9e17342e8823103810af636086cf057a0aec19e4fe78b96174414987dd849e0852183c2e30dbe097c0fe8d050fba0c1a7ebc1031ff5306660c8d1d055e33327e1c75100553b664dc89bd0eaa2642741c57508ea19c424f4e819d0216e42db8ed89d033a0c2d98e809f3b440c3a990310eb22f127c6c27702de305a7bfc0f11c5133fe67f90051b253d667f683789e471d5c4dc4ef185660ef2773c75311bd3a2e48f87531221396e4d089818ea6260272ac8d3075226f26c9c4cd1fad33fe1e58f7f19fe092c2cf8d9305e201b41ae9071075a371c715c9b90eae26f26e3c7510e9a26d26c9c03b007e3f3a66bc52b0e2510d629586ef099a05540a78fcf0a2e2b6421a843099473bd477846c990e61b242964c6d8c4e18a403f46f38d220144025847109751a5634a86f30c11302e34886470d41216630e8f8c905310b4296882910b216cc40c84ae976300f4856486f8de221ba5d7c0b9017e19cc84d410785c6041a5d1c3911dcd2e3e10e909696f7185473c4b3991161f94588c3c30fc11da68478769104518d637386348c6f18dc7454adb8cd20ea439a4aab891a12ba0e0c33d03820d02532c46f21ea386c258463d831e36721b5c4cb0c6a18f41b5888b144718dc3a149898996371a4c3c66f1e9900ae4c38baf0cde00ac7a68b8e930f00ac5c7859b1e4521a617186dd1f3917e637485f8882f1cac329847f1fcd00ae4348baf0cde1ce40158b111446058c4348baf082e1d9465145d98dca1762434d1291e46167c4348b7a90fb1adc35686b30d7218ba434c4170eca21f2358c5cd0b9618aa20bc02b1622288c1a18baf082e19cc3f5908515b60b8c7a68b8f020e0f0c8928bb087270e4c334825f0fd6220c2b281630e6a1ac41b447d78cc61b6c2b087348eeb171c392825f213115e62e3866308d21dd220bc7eb14ca00ac58883850fa2097c20b8aab0d2621a45d89103078619bc77c8a2302c62e3c2bc8b3918163a2a20bc7eb00562c441c287d11e4a10048818a2302c6384c5c7857916710ac61718f59071e1b74855425384a60852102c2f704ea0dfa015cc6d1faa0f2c834820514ca2aac1668c6d082e396c5d783ad144600ac30a8c171c5239e413b8e2b1caa3c340be8d92805700ac44782b11efe2dea158d08717622aac37391268057421c5d890691cb62ebc1d68adb14462aac3448fc3040a2994166825d18da105c4c489870f9e1f5c4118e8b05622e8c59c821d0056305c19d827704ea335a72dd0871e4536666cc817d1cb5421e6368f6ca0d331b47bb4fc3840a29946368397073e2b6c7e18bae9ee711b47cc4c6d98da421a239c473221931b66368bb107a231b45d88be58dee2f92636cc6d1445107e20f84f098db1d040b0910318da11b47b94c6d8e82440c8358adb0cde08145328c6d1ee7382c59c4c6d873a19ac2b180a51f32151c1fd883b101a1f3c24b8283081e07cc0fe85ef1745105e1028a650e5a26244c383bf18da2aac138906905e23f540b08a232256410c802816b171e44b41de83eb0cde3df423384171f322ce47bd8f730b453e662b185471f32135a20bc41704563c6a896d12b20d20eb4881512b98da21a455545f98d0617e2834cc6d03fe2aaa636c3c50a0e2ec25d4c6ad0e691be620f8c6c840b08145d18343175e0ebc43544158ada199c74943438e5e1004881420586860ebc5d78661040a2b6c5118415171e1594749887b1ef21be42cf8b7b10fb43d42d08b608df30d0c1d79102882b0d0c1d7859b22050d0e1a18f6b22050d0e1358414853b023401642059b9621f4175872d1752262433983ab130e0d0c1028b8f1672288c2b18dfb04d622641088ba302c21be42368dcb077e151c41d87650c9a22443a18689155641a414e8bae9753288c6fd8ba9210f05cc5c74ba98d1e2ec43468ba90dca1a445b08dcb077e37ec0b0846f2126222c7b285470ac6421c59c43439b960d0c43ec3d117610d0e175872d0df244ac5d780b30686156443e512b8e823c8e397910290fb372c6fd8989130e21f45c783bf02c209ac396828b1eb62d842338f22a10f0eac70c8baf210e2e3c6e583bf1bf60584175872d0d1e1a445d88b610df211bc849888b1eca151c894c5651445449e34483c50e851be637286e717521be45bd4ca38ab2151c236858116711fb635d86b5078e1fb4651512590d20f0455550cfa19e27ac1d08b22a24700f401d831ea2431a3c7c2511f8c1a14b2102c2051bf5447604f8e96a237117421d45f58d0a17d2889c5c7222544666fd81c71b9508161028dcaa22f196c24f51158c1642e2889c665192d4446349910f85aa438a7b1c26319a11f0e1f98734860719cc18186a68f7b15b43e145139e2a20ea1bac6930a2508161ba87bd1132) (ReplayFast.packedGroup 6 0x21a43678fac983300ec2e885cf012603f401648619dfa218234fc15b0d3d0e3e1c783a7071a2c8a1c7ca37071e27aa586cce5190a0644646885b184d2b9e42d8063020926c63218f4a91df23bc64a49a9895610c24afc2550ca61b3432184a509da03bc79648ef990217cc652445188a2115c69345958b9a173c21e8595087521a60b5816f1ebd20b61fd8c908f2303c473c435584b21b044169132860f1f4c14440539ec242543f040038ba2172c00180b300a6322c10a86430e721b0432586530d9e44cc1aa8ca91ffa37c438a871702a244b4152879118da41cc07780eb05b212ec18384e5063d0c1e00186c11be20a9438b912d0ba2172c0598c8b042a17341838bb716ce2d0484b842d02662e0a183c6c10e2a182c2e6830710d22b9c5628ac9212e10b46608ace860f330418348698fe607f41118a928f23194c36785cb0c8600e489189a111da247c7ed81fd0446252a1aac6430c961a8402987112266182c1ab83530006190c39d80b30b961e4481883551efe183a3c8c00300a6189c15287110f210d56818905514d22e9c56f87f3155d014e029835521d228d23dac46303e91ece3ad8a3480a70d540294793935211ae0c7817d18390c1e2e68a71149e296c529842d212d014e899864b0c86014c35081f584ae1ac2029c053060e11ac00180b30c961b34321807d0e761a84231860f14d2382c2778d91167a3fa405281f519f111ae001864b0c860a941dac4610d410d5682a8002869f172c2e887dc860f39e45864223996e2f4c2478cb083572f742488d2280a701dc2e685cb00ea18ac8814003a206088c029800303561b3c2e585cd0ba20964235862b062e01dc23191330a4a0d3c1838320869f270442d8fe90d9e19541be8b230d9a13ac51b90cf18d23e740b1856f1741088e02989c1000606ac325864304463fb407786a68447014c0d5835315d63edc001911b0c96190c1a78fe3044634421a7c05303560d4c57589c10006446c325864310b6088c32a86cf1a220df41c18b2280a7440c0d5911b0006014c1a7835306aa189c0aa8e89214e0e160779132869f195436785cb0b9a0e1412c862b1fd201a442d834f06fa31a47ce875716423ce451a43858c96190c8458fe91a220e8446a834f8caa1b3c42d837d219d0c5e2e585cd04b21eca158d06d0849088e35180ef052e43fc11183b480a7014c1588003035644ac0778307852e43fc7148fd507710ac6001911b0c961b3c2e586430ba234441cd83a113c60c8429286a280a7000c01c900500a5088e7ea8e2880a7000c325864300a63ec43534053835609640018039068e172c029835306ae189c89982cb01de1e4c6498ee105aa2484477893712be0c1a029c64b0d9e172c32185d108d60c8429286a6800706ac2e6905d00a60ac41a78223062e1ed400183848f6b06ac82e80530562088c189831705f6446c5f68c3f1a22066c1ef87b4870b1b342e585cd070a18aa3dacc3f1a3a0cac7c38c5a870b118c27742238356417402982b1069e446c32985cb0c86173411187b51fd221a43158461094626c453b8b2316920e14525cbd71a02123c68349b18ca6190c251895f17ae3404683848f0eae2d1a4afc389073e292a434cbed197634441408a770712292a3dac22320ba014c15886cf064241741dc47b388c218aa111c1ab20ba014c158834f0caa172c32185cd05460c54111862b08c2118c3c8c6cd09dd088e32a864320ba014c15882a303560c54856827b05f6446c5f68cbb199a2b5c61f85e903ca1ed449987b304461e441958c191a3a0f044f581b9031e32923c8cd4718b50ac60d5911b0caa190c110846b18ee0ed4158909880a741740d5911b0b96190c7db835506a60d5c029879104f60ed484c839f1a2232ac3138fed1dc207f44904791a23606ac82e8fb706aa0d4c02986550c861e4414f82d522061e4e0d5835322361b0432586530d9a190c2e687111fda01340258051124226c448489370976145c847895f12de3c543f4479183560d4c88d864311de0ed453b8fed05633f746884053868e192c32180530d4e172c07882d905ba0ed451e8a6d14ee290c52583c104c619847ee886905622f5c64481972155014e06980770dfe1b0436786c70b9a09ec1da9099073e34446558bd70e2200d413f8d0b19a61d6407880eb05b232246028d071af2051c0218453197e08d4029879309ea12b43c88d02a0bb41740359004a0bb41740d5913704f638a489951398eae2aea89bc1ab0caa190c802803d00da23b4151829f075600647c8505da0ba401489ac2b311d9417613d81ff03560ef41a98e2b20093fb61ab87c6867b1d5c51a41c18eae29d20d5c1ab0382079a19acc6518ce0fd462e41c1835607047fe8335067933f61f99134867b1b3c18d814b05fe278c57583a1226a322219ac1c10d821b3c19a8297215a0cf41e58cfc935326a460f4cfd8d9e0cd40e08fed22460eda19ac3b90d9e0ef48919004835717342e891331ffa44dc124823105aa0cd41dc81ab1fa90cd689991370b9a1744124823105aa3ff419a81c10caa1b3c18d905d21323f7467283e519f942662e58a7715d62c8c1c29099195544de8998ffd0d821b3c0da833c838300f436086cf0b961744899824f042a0b546bc81c1067944d61fc8ce4a267192c32186a6a2631b0438b512f9a6e16bc6974fb98b96)) (q (ReplayFast.packedGroup 6 0x6d62d7819713e1036602a8c2f0c96190c22881b5098a160c2728d2701b21a8c13f802b0b6e32440a98f3a81b3015461784e51a4e03641fb802a81b3015461784e51a4e190c39d84f50b9617343148627198210d418a8e89029603cc62680d91f3513160da845100aa30bc360864b0ca61b34321859d220641a4262802b0c52189c353907309ca145c38b804d1e5913160da859d08a241a402a8c2f0d821b3445181b709ca145a0dac4510c96194c2e685cf0b4606d46f390b9203e432c25d8c77037610f668083f3192106d602a8c2f0d82172c32185d10b0602cc39d84e51a4e06d41fb802b143e273413f871704a60c5465881fd13bd06d669386430e7602cc1fb86430c9641dc5ee8d2700aa30bc36085cd0b9e00ac0da88270e2e10f418a8d1f029613ec62644518432190c6958739095217f422884b58abe158c59d44a98ca6190c24f4451944a16b469143db8bfa28942ad89f886c3070c694427f8d821c4c110c64309ca1ce210cc055185e088469584e51a4e09fc64885b704322e4413f8c9100aa30bc1108d2b09ca349c2c1848306c2000c3a488791a450d8613f8c910432015461786c10c961d1c1f983f91a0233ac1e88fc484ff015461782211a5608641ed858284971d6450d42198c86092c13f8c910e7602cc10c8055185e0c54063427f8166092c4e582211a560154617815306c22f740f185cb0ba201d4078821519b209fc658424b844234ac02a8c2f0496139469383f78b66348a125c0b3044234ac52e824b17ba02942c08b3287b7194c32181531e0e078a1b0c5811fa5092e05982211a56192c321858120ed0886110824b142a15643298643172215b424f8b328653286c2b389ee853b15a42b58b348497156411086530c86092c2b4856b093e2cd2125c5590442194c3218a1b0ace127c4f742378c861ce210cc9cb0b96285c2e889dd043207f465842218c86442a0dcc04b183106d652a80a5165906ce07681e2835b051c0a7c4e51a4d045602380430229045e2e885cf00720a7208acc09198603a612482bb1af1015602a80e91921015602a8115036e3ff208accd900aa0fdc67540e980aa031e1fc8cea80ab031c66c80551059029e80e8c0880ab01540ac810f0d9a078c2de84f080ab031c66c814f198601543db81b9187a03b40748bdd1812045404180a7030606c463741158b96174413d827f1fee32c2063c0550f6e053c66181b901b230f40198117181204545ee8083018e32440ac81ad036603fc05381ab04f634ac1a78f7f19620a9c11a8f3b036a17048828c4d1a4e079619b87828367060c0d78c6e835b031c64880f102b2045c604811517ba020c02a87b7029e330c0dc8c3d0c9619541648f7f04f6029c0ce81e30b7a34aa063c117181204545ee808300aa1edc0a78cc30372011c06c8d23187a00cc09f8c5b031e32c407f82350ede1ebc3c180c7097a077208ac1171812095402a87b7029e330c0dc804701b200cc32586550b96174429280ef196208d408a829721fe0b7c63782a70592021c0d68c91027e1dbc3c180c4835b05640f18fd3079e15fc1dc41158ba2172c2928cb1022e053c66180550f6e3d3c32586551a020c14310827b20f6023463780f7030a045409f8137192231347bf832b0591045e02a87b7029e330c0dc8f4f009606cc65881ad192204fc08b803901163d7c0798c771a020c140c88114822f053c66180550f6e06e40d980d9035a324409f8f4f187a2f740c781e504f6029c004811683cb32c411a80eb04aa0b7c153876c8367012c12a8055187a172c2e8803d04420854292831305f609ec5ee8d0103362304610813718de3f5c62641ad80aa1edc0a78cc3037203646588235006606b40d98c6f189a03dc09b84a88373348c2e585d101ca036c06f8cd918122f7463b852519023404658827b0c41053e06c8d23049635e40a780e501b6336415d8c08829f053c1978c4d026e0a040198f8b0f3620720a7c24b1af20a9c2e585d1103a1e6c3c2814f19b20aec604910501922f7425584ad0a4a347c6589069048234b20a7c3291a26172c11e8cb11e7a0c4c1ed8d0080ab1e5c40e805481b3110c2e585cd1a46114c4c18d270e22428202accc30bce015409f81b7192101561958d130f7e00cc2e585d100aa053c6968451098a32340f28cb1007a088412882150626372c68082371812036406a81b8846f01342e685cf1fae31bc1b08b0f0be6347c25a85150881053e5d8832b1a26053c02680470f7e08dc65881e5191b3f2c0e58c08846f09642e585d1007a01fc2218d230ed6037c07281b997ba149466c40558b96174402a8235046e08ec6588cd91a5a3f9c29281b917b92ec60a7804d00ee2ec411a823719623ee466c4bb181a601dc02385cb0b9a1dac2288d2d21421c4469388d988a6348a2f3c7970bcd207619785e79a8e3132262c04704761daa140c047008a330c1978c4c8373043c680881d013e190c39d83f31922056407881b904423e442f38cb105020c1446c87c6837303c40ac8d230d9e172c2e6835306424284646834f1762118c16a8d1f1a4e421c2d984c5095a06e4604476d808e32c455381e50ed911462218451089644b468f4ca98d9e3f9c18e8bea991b110c0fa89829903022c83d4c77811602da62dcfe7069e340413d8195014d30fe61f804f0c9619541e78faf187f) (ReplayFast.packedGroup 6 0x5c32580c10976045c07686c10b96173c00484e309d216f424d812b084a02fc05985830b36000c0a18b630e922f645b041438e961d3c68c8b6a8013194c32580c10976045c36685cb0c86173c2ab800909ce117c2df8425036e050c0de80db056213d40d6873903df0a045a9856516c506b663c8c3b18b23aec779852280131b3432985570c96030425d81170d8206b4241814301b6111c0db8517058a169425f881f10361e644b5814d0c8a31d4620800903dd0b160de82b18d82192c155c7470b4508f685f823c850315ac2af8b5a847b1b3421084ed02a6429c09141ad8d9a194c2ab80ed0b96173c21280bf017213b403d8461016600840918dfb035631e436086cd035a08860db8516835706ac5948565164906b66a281ad02c62bcc27d81b718b106b66a485cb0b9a2d545ab860d1fa22d620d5c5630ada2d6a08bc0ed0b96173c0d68c730286109405f8461022e341c0c2818d186a13a46a041178c96190c08b414398e603b4360849b1a8206340c38d07186a139c0a981431a8611840d58717036506b62e684ab0862036c2568c7101b2126c69b818d030e340c61884e71a66169c21081ad0dfe06cc3808d3a8367192c32181f50d4d06b6699845302a6120c07681431a7606ac67681491f8106ae12c90a7213d050e305864b1f090366076864b0b96190c2e78425017e01ec230845f01b213a469b818d1a06045e14b86a481b303b436684ed013716f40f1405f809a040c08b40018362017c02180170ca6172c32185cf183e326406d800108be138c1fe81c3084a32847908c951886120c252809b033e12b409b80f5191202dc64180d9103e16b425f40d98066172c2e8878d0ede0464119823d05f6085c63f40018182005c32586530b9a000425d80558b3a2fc2000cc99193a114c02f8c1f0286015406d80170d821b342e585cd0862325425680d9022e040c28b8c4309f62d2c5a6812b194a1844000412b8d9a172c2e784610561036664c85cd002e10c464a84ad00be307c2e585cf179e066c0ce8ca1014e2b64212857b0c1e440c5af8b630c16198436d8feb0e69029e230910280bf030400b803f0d82192c32985cb0c86173c27380fd09d206c464e8ca1193201547af885b01362f3c21281a10922118422c8c89194a12ec64a909d095a321438c8707164d015664c8c9d0182192c329804d00a205a462184bb129e325200bc055185e005c63780fd014e017c69580d90ca6190c2df8c91093e0fdc303812a802f005c60480a701b216942df83fd1922348c68f80d7088e053425684d282572f7400b8c09014e017c69583fd1a4606ac68f84ad0bfd005e053805f1a5603642d28055185e012c60c8c6f039631342df8c91027204ac5ee81ab002d04ae321805f0ca6127c19640c789f61d7a053c11500bf036402f85bd1921017e02a8c2f09ca349c46c8055185e017c63784e5035a349c32586430386313405380c71a4e03642d28520818f20ac499812a80bf06b406c8055185e16ec6918d2708a6038c02f80c719d606cc626814b062a179a0d9c05f01b2169429385210e020aac69640c79a4e348c22980d90b4a1c1429340a785561a8202fc0c7105625ac4128055185e0a043b98cb1154e017c1198235047a330c66c8d7905760a9c05341ad80aa06b461741698d821b3402680510a2d053e0258f1881b3015461785cd0b9e03642a081b3087a1544637822119220b142cc81bb036e11046048c4d1a3e021c07c81690f421e640f7814e858b165c06c422180aa30bc1628c4d029611447a28220858b114469380d90366165c16285951a3e13ec50685b51a450b1622184511a4e036421e855118de17342e78d230b6a0b142cc844108c9114621e805509ca30ba21ecd2b087a32442d88055185e036436686530aae06cc01d85d10b9e22ec77f43f780aa30bc0cc81971a022f7487f909d19b20fd467541b380aa30bc1fb8c9102a606cc06c84510aa231bc02a8c2f07ee32441108bdd0312340427281531e76195432184c50aee44c43b9829f07791316360904c88a30fdc648843d81b2194c366805c87ef036402a8c2f0ca61b3432183f71a56155c24f819701fa181c5ee43f79a46036402a8c2f0aa231bc0bf8d010fe2053c1108055185e1b0428c84530e2e346418a82c502963132162c14701f20aac2908bc919c10aae2e685cf09ea13ec8658d1e84430aac64882210fe200aa110c22108a10aae11080d907ee06f468981bb1812015461781530006192c32a8f3b19b20b143a787490556261c55643f78442000c06c86550d9e17342e78599036206f42cb844106fe344c68f83c3161e2bfc2168af68443166c06c421987a20eca08ac6cd09d5036602a8c2f01b2349c1fb84e520ad036669184530a32088406c87410432015461786c10c96190c2e685d10e8e1a9c2d981150a1e00ac66187170ee606f46588aa7192208d40a380e300be201c3fd84c70eba120c39785fd0b0634aa1fbc21900aa30bc329864309ca34ac24f83da8443036410c8055185e1d6c21e8d2d0e0232bc693822109ca0fdc695443d8d82192c3a386ff00aa30bc2628d270e0a33ac12c81bd1fd210f22f3c3f31a01131602a8c2f02ae118c25ac59f0a7d036606c84518ea2000a21ac0fb1ebd0fde2e585cd0abe15945d5860d17490f6e2fe84b507b509fe2e585cd117d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174435280e7016e149483d842110a5039e010801f0c96190c352907b01de0b6c03f405f802e1b04230812b00be01e40aa8ce70d61017e2e585cf002e118421284830256000445385cd01ce051c02f805108622fc442d84ab09ea0b146a08c7303021d7c28a8c50858b114c25f8fbd0a41017e00080e70b96173c00b8461084a120c02f8d2f058e096412b8ced07ea336a02fc0e70b96173c00b8461084a120c0958001114e074c36086cd058a0c5c1638c7300be216c28b8c5109f6170c4b2431783a6019c12c825710b60cd2162c0e70002172c2e7801708c21094241812b114e074c16281811a820b1c12c82570b890b1e35886ff10f10b160b080010b96173c00b8461084a120c01f85d1058a0cdc35886ff062e013407d82c71f1d0cde12c825719e20fd466e42c5889200040a385cb0b9e005c230842509061ec426340e78b96173c00b8461084a04ac00088a703a60cdc42d8c75058a039c69942c5800235140c080170b9a2fc427a875f0a2a3152073c017025600040e988a708c2172c2e78425066e216c63a8d3d0906194c22384c7103625ac0a68c1101ce3e3c05d8259058a337a19bcd3d009601443798c111a6612b42e18952862f21e46398d2f018f031c62842c587ea33d2161c27d17da2f9c5f48bd3028e16ac1208770856301240238cc48557350c2488bec84fb00d40188bd2847b038c727422197de30c461a81ad895a40a20a0c033006a308a06cc0f907b1002603281e28003000400b800917ee440c02586530b96190c2e784610366109415280d909c614e425280e70f8d03662e585cf08c2109424181b30dfe0a9464c804b0d82192c3218c9d0c1e1c5c22986a701d6257c3e3849b026a2f3c29380df1f7d029e2e585cf08c24492004c017028200fc3608009014e440c0d9871702b20d5403181e28013192c32183b50b96173c212857b01b20882000c0170002002400b80a7035a13a40a982218c86194c2e585cf084a129407686c10c961b3c86b804d009e06f41a241ad8d9e06c40de86cd0d8206dc060803f0d8e06b462b8d38835b08840a0c5bf09c6194c32185cb0b9e117c2128c87094904de3a888ca80b30bfc45040558e9a2842004c5cd095610c464a84ad1931000600080170012015464a85cb0b9e116421284830b9a2fc402886cd19320ff428a8c9d1886114c02c849b20da328442d85a70286317202cc4830ca6190c5e784a501fe13a43bc90c5183d015600b85cd00aa194c32580c10976172c00b910308c200fc36085cd115a0164315835519ce005c456864b0c863e3c07886a680b30304325865504ae093466d8cc505860aa44e940098002005c32586430012326402c86a0822f04dc87040598b96173c23084250906109c060864b0ca617fc25d8be309360364456909104ae093402c8cdd0552331a02cc5cb0b9e1184212864b0ca6195425d8be3093622b406c89d3035a4242004c0010ca6109c32580c10976002402c80171942138c21385cb0b9e050408b8461084a15ec3078a008283327421386c10d9a310c28b84fb13f9045e2e68a050b96280c3608ca511de1834503832f0e31016632984270c96030425d8001002e016411e8141022e194c366805d037a164c15841418ca6192c06084bb0b3e045e00186430e721d345044059800200240d88017084e194c32580c1097622b401f8d2900b2109c36086cd09ce03ec28b89fd09d2351427d8c5880b31b0436686cf0d8e06dc69c4009884e111c0008017022e002402c40838d9a172c2e7842508be13b2004c5590ca6192c00b85cb0c86173c00484a5076a1092004c0170ab2194c213864b018212ec22380db00861b3407681b10aae27fc13e80830ab21574004408381b222b421090910466120c45585cd140a172c50186cd140212fc40f876f0106307427681410a66319c50383170c1a31f2041c4e7010631d213ec9ed017e15840598a08810703b401f8483084212fc848881f04661ee43b7833702923104633814b0ee6214478e82fb062a31846328c6318d209f42f440598ca6192c06084bb01b6172c2e78c5d0106017c62188ad10b6307c155845f084a120c02c878f100a1302155c5590d9a13b2041c55901b6194c2e586430b9e12945e7842501061244054845f0efa327440385a7097d045e2d68116835b093416141178ca6109c32580c10976045c2ac86cd0ca605842ab81ad141226c450041ad8ac227fa08bc44701b60aaa004c6430e722822000c0170ca61b34000800918ba045c64c80db047a32842ab8187183e139c64e85a708a606b42418143192a12b4155c4bf10360a064b5814c8287036c2e684310956050a0d6cc990182192c32985cb0b9e109403b8459017e12ec64a80b3035908f627184e9044304ac881411798ba2f3c3c9818b09d23282004c001002e002408b84e9002e030408b823d0442194c32584bb007e1b0436686cf0d8e172c2e785bd036e34e40348425037a36341554221847a138c36086cd044108f601f86cd0d9e17340288bf11a5213a428a810c822f029c08b41ad895a06aa08bc6530b96190c2e784a50849036601f86cd0b96173c03d807900ca01cc0ad823d0849002600b85cd0012015602a84308013005c0008117001234bc63880d901b6120c24d8d37030e30c42738d3308a6169c0a1c4bf0efe206a004c0010ca6) (ReplayFast.packedGroup 6 0x164c09f811700da00ec01f8071096a13ba0a0c57709e104fe361869a827337d46c281831c4904ae1c490c8823b41fc2a241178dd61a6a08acdf71f76389a086c3ad133903fe0b188d281f735746f6817d1bbd03de2e3885d0f92341207acf6107161c72073cc5f1c550396027804d0da21b0c1a240e1809e012c32d864f0591031e07f84ad03d1025e22c90c6812b03440128023012a025c795879f0875029e0b582f91f59022e15d84b30c02180c199407980ea01e44628f0c81071374369405f85ea043202dc28f1d7d011e3ad89e6802f011c00b80418082000200bc047002e034c000840f0d9a13bc0ad85c103c5011e00b804700be190c3298001081e034c02d80210172127c0a9857b03c5016e0a980d30002103c32986cf0b96190c2e8805b0246020c292831b052e364474781e280bf005c0a9804701a6000420786cd00be016c04182551cf2022c2de84ea8117000420786530c861394298849f002a02e2041caf517fe036c66e405f802e011c0698001081e194c32180210172127c2de8e788083103c36684f0802f005c36086cf1932036c0728bf7190603a4020405b807217442e7814e808f011c06a80df002e32640dd8c0e809300042078114808f2f8c06d8bc7002e06ec5e7401792fe005c071823d18ee341c02381c907ba3452023c017047a03a436086cf0083073c1a2401781c2038c66e4001a266005c02f84e309ce020c3298643094a005c02f84e309ce00040238041187616bc61a4041808e010487f801700be138c000804900b616bc60a8c7920120ff43c48281225d016e0008017008e04ac02f4049800204fc023804121fe03bc00b80a700be138c22f84e7007e1b34367804b011603a47af80f3021a0544896807f056244bc1198257009232f4223844b1a85012608e8047808243fc00b805f09ce000401f86cd0d9e011c11e804b01163d7c0e5810c808f010487f8017014e017c27184e70106120c0008049186a30740238bef018e1e1c4b588070f56077402d84bf028612b461840c7802e017c27385cd029a3aec4d48c30808f17442e58525002e017c2738049184630d402090ff0282029c22f8001007e1b34367804b011603a48808f5f184a309c0868047046a05148968c31088e3a92024c017014e000401f80490096022c7af80f30f75012602090ff01de17442e58525002e029c02f845f000200fc073800f027201240638c410ba2172c292801700be139c077803f08be003c02090ff19c631cc367831f0c96194c2e68151225a01fc25d82570492318c6388c7d095a2b1a063c0f70f750126000813f002e017c22f8c0117ea303c5fd8bf3047e44b46068049088e031a073c001027e0134028811701ea005c02f84e309ce020c2418001189e2fcc22381ac808303bc2e885cb0a4a005c053805f08be139c000803f0c96194c367832101ce03ec880800f047a013402884bb0082045c09c8c4f17e6311c62484ad060a243209cc00101eb03d43dd4117800208f400b805f09c635043ce8c508083194c32580510976013c020804d000208f409f801700be139c367832109c617348978117196e341c62883052016245c216890c822f005c02f84e3000216bc2238cb918b2332c11a81168257138c2d88d40823b076c00040fb99fa0002073c01700be139c077845f000200fc61480e7009a003c07d40e78002005c02f84e71852306c07380fb87da309a073c0010272005c02f84e7186a138c61d85af01de029c041848308be00fc880800f00a230c42238220814f005c02f84e309ce00043b380a721fe039c61d81991851039e00b805f09c600040c981911a1d029e00b805f09c6139c19a800080bf000400b85cb0b9e017c8818461084a13a4241849b2266095c05380e7058e30e40c78be6814f005c02f910308c2172c00081d30c1e173c56c80a70c16156450f8a250cc21b6c2ed880110fe1f0a073cbe3031e30d2063c17b01ee32f202fc05f0002074c3298643094a031c0738d4517ce12442e181b481cf000406380170b96173c321805f0ca61294212845908c2110c03e8083114e051c07385211062201407d880501c6131c08e8031092234dc0248f8b0486090467b8773197104762e585d117be012408e82c281f7000407180170b96173c3218653094a109423084431a920aac26340e78002051c06380170b96173c321805f0ca61294212845908c2110c03e80690106229c01f85cd01ce10ac6a48d3b055627d4216902881cf190c32984a50d82039c121824101f604ac38c8cf7032e124413f89f682571dcc56b8cb309f60cbc62340fb97a61dcc5ea40e78c86194c25280e70b96174407d803104fa04763b9821706322f541f68bd681cf012464f8d3717be039c0a581971fa2232207dc14701c6229c7c588310ba9039e69b8bdf032e124413f40c7802e172c2e7864300be194c252842508b21184221806901060004453803f1a8234f45f18d431a5e051c018819701ba012406380fb0ee213ec073836118a103ee121824119e21dcc65b40e789f6072c62840c781fa03ec0638c7280bf000400b803f0d9a017c06980e301c208f466e804b01163d7c09584ed009600fc0458f5f023a039a095c12b04ae04747c7405f80be440a19ac33518f205ec61d43358302064c60e4317809a10d2073c021007e192c32a85cb0c86)) (q (ReplayFast.packedGroup 6 0x3e00c800e88530064214443180321352215c0191d89109600c870e8817006469c43f7803234a21fac01908150fb600c8c9287c7006461943e180323b7a1eec01908f10f6600c847687ab00647ba402d803200b203fc01900fd0f263448336876b1b1438b43a59d563aa42568dc886d71b6c65643618e521bd2162c0190d960be417b826b1e3503a609e84fb095a0b12045c0e90115077638f81dc869b1b9c1b543378dce0d3219ac7231ec50cce36f90f6858f1a44163432f8e5a3b6a14ec55f05390c1e34487ec860b158c87e407188f601c2177c0ed1cf10b962e78472858f11c480140a98e3e3ad2017c72319a1002e73b83e2800f006423182571729001624780070ef202a4002800b005d0a5614a832685870ea41d289e284fb0e8413e4175803205d46bd42b39e5e020a158c4cd0a5613b2155c8491c3621ca147d0b91bce095c338869108e23a5c24f80ef081e00047b88f7d05bd09fe174827e850319c446d427f8dfa1aaa13ec39b073e270a121c03101aa1d82120c6fb0dfa1b0c5f8843f08b613aa11ec6fd046b04cc28b423386763d2419f4221819e1a745fe41c98d0a17da0dac8430a5906b60d68bb30ad228da0d6c5670ada289a07fc6ef19ad03d636f838b04be03d460983e100a5039e012802902f10336177832080e309cc066809c80df006403f800f04ae1c52036c66d0c4617b201dc6710d1a187c350402f806e123c2268e908033100401780190076039a035c65b0945006601d802f0032247c48d87590b26244200cc03b005e00642008e2a80c3132c2a4403f85c6423c3ec90cc803300ec01780ff007e17ac03089bd1202266c00d80190ce623ac3b483cd1261018601f85eb007603fc030806b0036006433881c9127e23d43b483cd124501ae01d802f036a252a030c667007e17ac01d802f01fe1bc4030890711f6006c1cd80190a0e0efc33988f311ae0b8c3f081fd10c1018620086f1007e17ac01d802f00da01ac030806f00e23b8432b87df0c161f1c3f9867311d9056e3fb8ee88283063c0bd8d6a8077100401d410d8e7219f41d9403d87a2006a01dc02f20aa264401d875b137100ee0179055132203fc483803b007e05047058fcf12f6252c4b6884910761f3c01e891f210a0434476893511a643947fa403d805e05044bd8e0b129641544c8803f00763f3c4b68849107e3e7c41d87cf202a268407f8907211e208c49a8f9711d900e63918888805f056c0d68039005e40543a987410e4203fc01d803f1ba20e0401e8e5b11ee22e434481411f9e25c44b1846d0dce37a440189271f2e237a07bc66501ed06b601787510ea606b201cc02f0ea21d4c01c81ada0aa00aa01cc15b007200bc11081ad1dcd08860178dd1070219bc39c80390442198c2e387410e4203fc8428f9711e23a2c44f890b0d1215cc1318889121d08860179015122642144714039805e40540ad803918be244a0adc02f0ea600f4705893a807b41540174039807203fc0178753059a415447b403981fe00e462f88f0807301b4035806f00e200e462f8cce8073097434486650b8e03fc13d8bf90e4200e401f8e13014a1f246ca885d090a365a017c7510e9a03fc01c803d1202371c00c815b0ce219cc4a288eb17f20b3446680a51b1207f401741e9878e098c572402f805e26d20eec3a50cce171c0fe81e91dca088478888810f9e07744204221890e124c183863e83d30e943338845109e200442e87d310fe0a242458f1083bb122414441db8d1a21620e4c6710ce623720dac67100310536099833a822f1b6c43b40ff81fe045c3a6814c822f045c0d681411c16317c036806b01fe1d040da8e8b056619bc773873b03c60ecc0fe8fd5079205843a9893b12e222e423687f507d63e620dac117035a40544c080fe829b045c0ad8117056623ac62f891b03fa045c00c8671128a0acc47581b518be00e401e814d1de2362a0dac11718be246c1c081ff070624c20d6c57d0fc5056e01f85eb1335053e376861d0e25053605288cc822f045c82a8dc701fd04fe1728ee4822f03fc08b87530055045e3a880ff822e04fc07f894b029a0f542bd8ed8829b01b401d803f00e241542c084f3207213c207fc117029e26840a6897b02b626f482a89910ab611b489a82b3027e26e4036803900de01c407f8839107e3e847cf81ad099a25b429f851b1fde109c76e88d30c5644a40528db0835b1c9c001806d007600fc03884ef0a7e364c37e88d3126a1b4c86e90d904be058c170836881ff045c2a381611faa03fc49a415b822e04fc791414f807a00fc33685ee829b045c0a089bd099e00ec01f814d0ade13c20a0c4cf007600fc0a0414d822e264409f8755137104fe08b803b007e04fc26784c309e226442ac85770aea26f4469894b0cce44d42f580a51caa268436d87351102203477d859912b904fe08b897b007e00ec7e7896d027e26440a6894b10921d94441883b0c9a20e42ad8c5f123e1bc42658723000644d42f582791e2226844d789bd0dbe3d8475687270cde182c17087391ff21c4a0a6c11712f600fc01d8fcf027e00e40a2d01f0b45050e2e38a3a827f045c01f803b1f9e25b426587e3098615642bd857d0da2234c4a589bd0cce050c3b288831d26247c8388381027d050e08b90bb1b7643cc49a413f80da01ac01f806f00e21f5c2f58ee0822f) (ReplayFast.packedGroup 6 0xa7614e83170ada15945994185830a389a2abc3e71d810a6614c88e68a63219c6f2817d1ac503ee2ab80fb0a62406c6eb45d58282376a2e2cd6d031e377203ec07d1ffd11ae3c98bcf08d62f2c0bd8bcc8b83065c0c08d6e8b7f020c187859481c7095c07145b5832a35d22d7cd870312389a25dc15d0c2614fa188c3fd09750a8e3218655054502e60ab8f350622020a056c0ad01710a8632082a0883f0f5420f45ab8b6a16ac2d78d55034237da2dac5b5032a06440cc8d628b6b390c0c981971ab916be0cf86771b0d16ae6bf86771bd9116e22d843e8b4f060c6c1459582ae3a12252c67f094912de12f8702883f107c01641a9835200b2191ce5d047e3922127c649222d011602280431b71038e02584b681bb093c12a832281af035c06e80df01b6352a06ecd8301aa371206bc0dd01c6035c6a844b38de212ca2c7c4630a7d162e2308403012e186c21d43f187e234922b9c6990c11159e33890fa8a1b116c28681510a7d158632186530945155e07d819510c914c60c281891aa903ee61680fa800b1134002452f8ea62872293c59313d5148e20d802c8a43132c74690f4865f11cc19745158b9a1bec82240d988a6036225dc6530c9612ea288cde11c42063c6b8450f8aee3d3432390ae89d7074406785a289ab38f42dc8e2489a736bc2dc8d84897f060c0be8dee896f03ac03f449b8936397c2d98e5c893716e42db8ec2872314ac26686ef02963a1428b859d20d10e2e026804f06750936027824d00fd066e3448802827f132c3c5405380a63604731819b1bdd014e25b8191093500de1c58052806b0e4425f4031806e00d40188d8e80a70b8c02987e10c161fa43f3871b0c9a1f6c1a3813e898b13142db85b91dad131673a85b31ce5130674e85b71c99005600a90a702f112fe12f866b007112de31e8dfc896b15342178c2a895b1004536874d0ea612b453544b386a61c521b3c263078e0d9a256d05514c5105e23e8416893f1b4c275840f000103d617180f486f30be40b58378893737bc0ca8d5e89230b8c0a1448b884e076a117c6191dc504a61178128886f0df481386cf05f21122139c00f1d6104a634b8129086e033c1e982c904e609bc221802d025e395a244c3c71f91121e23685630a8512160b18ba288f71bb40ed861d084e1c4c28c84fe854b0ebc396869108e242e46f3825705be01dc075907308f212ec152828b06de14420b3c1670f0106d61d581b486cb21240b183648827058c209836888f311c483980eb17e212ea23bc75b17150c2e3ac8b8c842319ac3e7880d014a3c020e9c72321bd06a61ea840c80670c2c24381a9006506d61088eef04d619e444c8dfa835306a42c9874d006a00dc468899f0742159433086db0bc614bc1b541a98c4606a479b8e3f0e9a25220d4c66708f6202c400847910123de40d483a11c0a22bc3e088bc8353199c23d880d110220247bc846d0ac21cd435785428067121c185858911660e8401985590af606a449c4033916600cc49c88b30ada0e840d4c4890b1e2c744a889750db61212019c3a10a6611dc0188033208225d42e186610db611e40e9884d036a1e9c0d444898e9a25e20dac035006e1d3439889790b16163c58e912112c225444ba860b036a178a242c667090a3d7439a448786161d342c989b6861741544d9853306150e5e16e8552861726cc245849111d200d40198489133219943788f45220e24641a386df090e0e5c1854491891611dc2c789bb0d021b9401a80370ce6122442a8c371332182c16a88ff078a1d0c447864d0bc21b7c7a289188917205431189990c16255c23b848b108a2084296858d12d1122e3058897006a00dc2ef8663128618a4313857b0b86077e0ef81e100fd122631184b688f700c401b846d0ac2125a23bc47b12ee11dc4c389a688f711dc4d3847b1186158c705894088f711ec4614487806a00dc36f85e288f711ec243839d11c9121e23b89a708f642141cc891488f700c4019847b0c6618c42438b0f02c6069c3d18f791dfa152435d8368890f11ec24488e50cd6121c4a0448988f6197c23b8f95134d11ee23d86af08ee269c01880370066121c4a0846d092e20244088f790f521f4c2a490bb035205845878489122a1b7c4cb86751e9607644c2448988ee269c01a83ad1bf60bac472837d04b63ba2243c4771c16269a23dc477134e00c401a8037006611ec0d387a50c9a20342f18fab132e250470c8581084604c46d68e091c760c646d980731b4911ee23d8955090e16844d6448782c2058c5878477134e00c401a8fd51eee305c67f88fd075e096c4b38689078a239414486e7110e1d0a23dc16102c62c3c23d89ad1faa33fc47e896709070f1426586e70ec511ee23d90f50b3e259a23dc477134e00c401b8033107620fc40687a91f5606a44a081d90afe261223bc48308f611da242c031006e391223bc485090e1d344d6858708ed12163308484890f121c440864d08f212164cb84850eae2692243c73506d61b544cb89a5090b2c743a689ac89071d644c2447b8742230a23cc035006e1b6c2f1447792ee1594461431787b60a745c8401980320c5a239c019187d119600c886886ab00641aa4459803231b220bc019082d114600c8ca2889700647d3444980323c6a221c0191de9110600c8efe887b00647bd44358032401215fc019057d))) (q (q (ReplayFast.packedGroup 6 0x3672358d06f0aa50d6e65a820300ea41bc0dd81b70aa618741ad86aba0fa3e0a20bc4cf0e56139420b8e848d4b2abc1e08b1487bb0f740d446979816430a33fd037076519e65c98163162919de4b9899511f237a449546758622168a32bd0670bdf0bc424f45d58d9a3f3400045618002103c2b0449f88560dfa128c6cf0d9a127a109c251042513ee2db84fa8b6303941f645ad99aa3cf22d4d0571f39156e37890448aaf1c3436944fd8b66371227dc5b31c4513e62dc8e3c811b02342f742bb85760cea248c4cb090d0f8633c8bb2873f35fc0c58e1e871f1b8c5bf41ad835a2cf21bac6bf0d960cfa048c4cf1b1a02421adc6f104650d661c789e286571d445a243218aae28ca008c049002103e6392849080231cf400840d3838e3632017c02f1d01004600880f901a50b863a68a268303408c512839915b9034e0698699002216640c080d305c23e74190874d16fe2d9419584451d290cae76681db1581081e103806c86432df45d983c31d963b442cc8e95088a073476684fb1c2d0b861c486748303034c34c81810642034c00882e10e9a2dfc0d68b3d0b32363474181c702da05c40e18445083600b41378aaf07823b2470a84fb1d8d09be137837485c32df45d982e10b322d8a170ca6707861a1c7b7888f11161f947f28ef91c5e05846c68b3a8303034c34c80110642034c392818106562dfc0d68b3d1e2e36347238aaf02c2071c0e18ba707823c9467d8ec91c2a1b6c3f384f909fa1d5c4d5802b05c221ba195c74d030300442cc832101a62df45d98b6307861a1c7b7888f1116205c3f28a2506b20cac0c08e6b1cc6073470684fb1cce11147328d8d215e2cec2338aaa86b305840e381c51e4a374c556432b9c623c941e98aac8643034c840429185aa33a2147c35b06b107be1cf8e9f0ba9059e22c871281a7004406980f982e60f82069c6570d4a1a5a043c6330d4500be2d685b10b5239fa008c011065607bc01785a3095639b41af83eb07f20fec7658ebd1d5e07340e781c7079e38a470b8dcd1c6e034c07780f91d76021c2d7816683df07bc82f832b005f00bc2d14043a01a25ac02141ef80223a02017c72d04d619cc06f8437038e3b52008c28f03de0cac33f832916fa2e445d986e70522096c135827104ea09dc1278a67155a108c20d82cd224e2e94016888f0b8e1994008802f20f63a5c5b1429186521cb4134c28b0b4507be195828f0e660ca43968b7d17222ecc51284cb0dce0e741cc818d14ce2b741348dcb03de0efc237883721250a3e34b87330d56156c195875316920a3c2d1426d88ce152a134c6730ace0a2c74b841b08420a4413682bf04d20c82195c32b0cee195e35286568d571d4c5d046a58ea6433a33bc67706561a943a98b228d4b0cac34b832b0cee0e1c3a98a3684d3047c090802d0c6609a234bc5a90b6239aa33bc7590655195e76885b71cd90cae195862f9e8a3e72195c6970d3219dc7688e6d07f20fac75e8ecb0656385c3178b7d17222ecc41e8a248c5f1d3432b8b7f15be132c27e82e30dba18ba34bc6970d3318fc58a46978cfe2df456e8b9117660b8c1e1834d02c6289233fc74d0cf3195c2b28a268cef3e747a290328ceb0e1c51246578e9a2e4a322c58309c6407a01fcadf162a2abc1a586d9007d155e3a88a3689272cf42b18b9286132cf40528a688017002c1848e60891b0004249848d17c51276325864303661a82184c00b0aae3a8a126c26706121a4c126445f88be1272320cd410b72328231fc74d16250dbe31983bc85ef0bdc17c836f0891129625288ce85af0b5c16c807e8c7b0ee4319c2db05ba01fa318c4691005189632386218c9e1a9a30fc40f0bd5182634980cb1e7d181e1e090d08c030dac330833511010d661ac807e8a633bac24444a58e9622ea223c04b0a61110e23884a483330fec0cc42c588860cfa06fc6cf0589001606f8004818f111c06345f78e464042121c66f11b5010e0218242841b189410644038d0620a2063c0df018d0b4e0c0817d17d10b461688a8f0ac62a82168c5690abe2a32126c24d0581067e3968f28833b196c0f883dc83271b2c36785be8323014401683d5080613c20c2c2d305a201fa0bfc19d030a06446fb817f1bc906460c9818d1bad06160ce819f032206120cec19d1bda064c701419d833e39b40bd8e36830f0c9c2d54115822a17dc0c38d67033a375a0c3c18b030e35522ffcebb201a359a2fecf690856305a106c20d204917be07e81788bbf1c441f8c3f10bbd043608683b68bbf17bc69245c58b8a05f40bd8d5a8b4f169c6f185df1c45169e2d385df02fa35822d3c5a71be5107e8128207083d17062e08e72833f067c0c981871c3d0e7e74f89c5073e27a20a0c14112b117de43381150302065c6a944a58cfe129427184a2825704ac2f9cfe1073a28fa2f7c3f307de39422f6c1570b1d16be2da85af1cd901be077806e86530a7419445e980d2019429f45e78dba21da2f1c2971b2114c6075806e822b14c408a45e186f60ee20ccc3eb07f23a820c9c193033206046ef4247848e16522e0cda7031e381a035c64900d516d62da85c11b4605f471b41a1831a06846b345b582fe06642da45d587420e7452441418baa05040be8d588bbf05ec0c78d728a470f6429181a8882f105c857432987b60ca450a45db82e2110a18bc5510b05) (ReplayFast.packedGroup 6 0x168c5c98e970511024629c90af0552105a012c02301d629a4043800316fe002c04885a3016a1a4439680250ce235dc6f340eb810e14dc29c802317662654005863301d6446456f81810dba051415d8b7e81d7021c0118bb300062dfc4ca800b06b62c541ca80eb022a139c2f58ba70db6094c15dc5a317260b44144c8771679094e29b85390c6642bc15d841681d714dc29c8023132a18cc043800b028a03ac2d141458ce6188485740b597662e4c1f084cb0169021e29b853900462ecc005835b0ab2138c272808714d20ea414480fb0bd62e9c1b5888104a60afc6c68144857f138c2f58ba70b8e2ecc53486690e3e2cf42c1859916ca0ef423482eb192e410c5574253976629a41d48995162a18f412983091bce36342d1428980462ecc0438a690752139427184d90ab2000c04f85eb04a6419c58a4253974e0dac44087cf14d219a412f828903e607f46158ade816b2e4c58a86791d6e0e4a043c4d90046000c83384e300462ecc001800b162a021c05a8d8d0886168a123c88306d62e9a043c02317662c5427185590a6e14e40018b7f0016021c05acb3d0b061cac2cc854f0bd62d943fe86b1174d021e58a8395132a363405a8679172601fc265820d0a8a2e9c3b2888306d5008e0119057010e13947cb866f00160d6c287858109b2168c348907704a502ee22a86170f8a131a011c0bb010e1cb40058023048e19c46c685a30d22379c74b82c720f60ff484d4247804602ec043800b06b6009408a8247065216bc1de83151b361d341fc8b3b125a299a123c4dd1af642bc12382a98c8e193c3814025812214146c880bd004a168a123c72d048d008e29b85390176021c00580231b1a168c15486448047138c2f584e509b20d6c011825388d6419a011c35b1b2202f42a980230e22094c15f82eb063d0afe1de83f081d7332434886730e0a1c1c3e383308177002c04380af84d6305a043c0871ba202bc2d186910486034405d83b30cde415c393800b06b6160426c84e520ee03aa05dc66f104e37441c0853901760b5433b863281771a4444a4087815e168c15f8539010e379c3798e9708e242e407780ba810f0d6c00580af0b460afc0438329077216bc6c88505017a009631290c30aa6009430e8b1a810f02bc04342d18a6e14e42888de6857f160c32285390a6e0aa63838de6832740b481f40d18dce1b945bc40af8e56002c1ad85391b1a133c28780af1af642bc323864f08fa1a84385862320a240bc2788193082e263449e87770ada16ba057c00b0a1e36341ad84e5015e0ee407d8d910bbe154a057c4e30bd613942a7800b0a1e133c6c685370a721664395835b01a202bc075c46b0ab502be33980ae81a30edc07d87770c6622542a983030c960342057c7770c66236c2a9845b08b2103416e8063015e22542a982bf01d509be8158abe837f0f1c29887d483372cb47098a9a830f2bf45768491160906165428aa105a220f454d40cf819e0612005c1610016289c45d8a0d030e27940b984650b46285426586910dce146429c85370d3a27541e29127079222342ac8fa120ae13fc19484271ee20b1a0c3c1c70386002c0cd8a27141a05841e18187069a28520cdc2e3206e277a0c3c55120ae085a005c1610a7214dc0cd8b7f030e168c5c984cb0016415c705855909b2138c59e85450bd620ec41f81bf0f9e1ea47cf8a691c263c14557869d1629002e0cd8b7f030e2e4c26581c3038e05845d983e10a8a1d94441800b14d23c4481b8ade8017066c5bf81871726132c0b083e10a8a1d94441883f1f3e2ecc2d189950a6e14e40e281c706b6374c2aa8633155e0dac6f38f25174e160c58a806d0c46002c0b5816f0a16107a0c3c19b000626540e2835b0aa216640b9905716ca2c545d98395055229a41dc83671d06139c20d8445030e1104137906107490d9e0d68309116e368a154c19b02e62c542a8905717660e542cc8b6516fe265429b8539038a071c0b086731ba618cc5578f2507821fa442b8bdb08b62eb421685f91b9e0aa4759419b8a6e14e40e181c702c21c841b38dd120ae382c2ac857709b2138c2d185eb048606fc33f906b0d3a18fc5b88b2d14aa2a6c5bb8acb08da066a34ecdc30442013c16b463f8dce18fc41a87651122449c51c8a8f15523dcc1f585d88c7f2ccc52e8aa10c6f449c4438e12837f3e5c66481bf05b600522aac181223229121b3c3670b4614dc29c81c706b6155431b863f064e3a5c194874d131a299c59d82d7014a2ab41e28daa8c7f379c194800b0e22154a147c28f077918de18b8645064e379a2aac367010f168c29b85390ce61a443a68cc9131a1164043436782e629140b9863f0aaa166439581610e9a0f0c5be898d16c63dbc214888b0fca0d9c5d1908d15590fee1fd83eb10760cdc3e78636830b1a740c28f3e8e3b2e4c249854520322cf238cc3c507911c3e70585e28e0f03bc38284590c6642e46c847058de61dda288c6f30c6512fe28884bf1b0205ec6af47038e161a82358c5c70db61ef455742e19bd635f40c18e1c85771c2c85a421785c228920dfc66f1ba21c9c7cb80b3210a06fc01385530e1618a4769821717a106fe0b2811b0aa62254075c64b205d034681786292041024e04980eb037e0aec068435b991e0d6c38886b086b706f41ad46f585e23962362c42d0a411afe7188dfd0306)) (q (ReplayFast.packedGroup 6 0x2c5d981ad0cce06bc5348309075209a45c985830996084c17582bf1f5a2abc1668e131d9e1f444078fab081e413c7ce42bf976629a41d48309035a2cf40b088b706ce36ec1b6883f1b561ea41f584d6842709a42c18bb314d20ea459e83bd06ce084a134cbb314d20ea459e86670e3e06b40b9859916ca11a410982eb20862abc12e8e130d161f243e7885d11022ea2109ca6917662b7c1de84151f66220455787cf1c2506be0688995006e002c1998583042637ec6e583ab035e0042109c0d116fe00dc59e833317262ecc1d085e715bd066e82c87c881a300dc0cd826901a211cc1e7910d01c2112a068c21301a2066c15f803684d300dc10980d1033637443968373057e11cc13442bf8ea200ac15285a283373f0c0cd8129006d066e15f803701a2084c0058fc302c219bc82b8dd111b615641b68335033611cc7be80e10661066e31f819b202e0bda19ad0570ab205844708a5508ca18fc198c66f1efa41ac83386f119160fd468b821b10d90afe01b8f9701a300dc0058f9d066203447a2828d877a3dda068cf9d00163d140b0833104263e7401b800b077a0a3433882e111b603443a68b7d131a2e4455684650996449c38c888b0ab23d9415f428d877a160c3a6898d05190cc6109803704d6305c0b0826b0e5a0d143a68b7d131a1b9c232828b06621d9444891270669081e10385eb083a00b21a2c3290e9a2df45c88719066b435455642a988de3d5487a4213806e05cc287803702e63634005862f006e05cc2cc872100163e7419983bd1f66409c54a82130e9a0aa2199c26b1f69084e311806d04261c6a198cb7d172226245b143038796153217bcb7119de2cb2152c66f1ba2236c15242c788e6029c1e782c71ef90b8623980a7079e443483c80e107b10b760b9872d08e6029c1e787fd058f081408142bf97222634396800b02c2152c2378b6305160dcc146c1b1002104960928fd884db35941a2418788e20cba094c3cb020f0bc421a86570de2315a081c47f08fa040a072c3cb086a419c072843082070384016403988ae3f1a01bc0371c1600dc337803900162c5416e8afd0dce061c3b28891224e2a143a8873b00563d1486a83b2807f07cc0984039806e002c01c802b05c22dfc16e86791726132c17b8e190b0200fc53483b320762e9c2e38665020604a45d6860d051a159c5f882c68207097c1c380cf155e121416687e90f9e0cd4143911d16c900fe70c838716fe2e4c26586790006040c39383b115be0b8c36c82bf007e09b43fe403f95be033c01f810703e61f9c09880f9174d0bde1c38b93167a124c6dd883b107e1f3c3d48f9f1e0a3c9453490d5155d0b8601c8fc285bb261c01b42d185c61b6415fc7250c7509360b1898882531bec76e85e50ae604a422e8fa90871061626590ba80730e1c01b866f20ae3d34705855900722dfc59e86791726132c6dd883b107e1f3c3d48f9f1e0a3c9453490e7155d00e60058037029e034482b85591ba21bc47a287170e26345c1d983570c4e093406781850d12098c15f883d16f22cb45bb85c90cc600e215fc1bf15a109361e982d50c120932086c10d0e790a365bf8b9309962d94237852d17c2152a01bca450d3200dc7ce42538e56133c6c685751e06176c36940378016094c1468f451766002c56e86f11a2e0edc5d29053078600dc533428d9e8a2ecc556814f17561b940df8adc84a7002c7a2800b029e05941db82530e9a2b7c1718adf0de2345c3898717174e414c3058347066629a2129c725019e1d345bf800315be2eb455782e30dba1ba430387e90fce1bc442b8ead0e261c5c264860b064a17d427b8ec884a31b041284193843a17e205ad041174d024621a85fc810f1714170400b8802002c0159075016a094c043800b040617a403e81931f3a1c9c33785a301220ebc16f847305ee3eb2048c35b0016021c12981931f3a080c03e828d05be168c348866f012205441e984ea851b168c393802b05aa02cc1d8828d019e0a2c3a8810316fe2c545c98b3d15be19e426590bb0db20b8c753419384a6064a15dc4490b45094e043800b04a50aa65338b3b16c62b7455686311749094e2878f9c830321f43de41038dc20e3a043c087016b374405a40eb84e242c2043c00b016a021c075866f0bd2119403e8203075e0b7c1b9816b0e4e040c08ac44904560882081c1730b4503ae05a808702e60602043c1c7016a19bc39c80eb016a002c12982cb0cde0e040b0802b09b216042d1869102060b543a8808682071c9c101807d05be02cc1d882ed0976040c08a42898d261282129c0eb032702d40c0c66f028b30dc2d141158e7e0cea075c9870169033e0c986a4816b002c7ce40918b1e1a82043cb7f162a2e4c53484cb04be1c72012c45f02ae14fa005c4010015008e21a90668017008c0128a27141a1b9c005835b0a32415c2878e0b0ab228544f884cb08da090c2a18a2110721d943408fa111223e248938743024a27541df84ea804b085c011c023004a002c0438a6920ae2dfc2ac85770b022e4c59e84cb090e20ec41f87cf0f523e7c7098aaf1faa2c5433c8f04810f008c012867d0e7214dc29c8b7f0aee16042d18b93167a132c243883f1f3e3e5c4ca8b150cf20e1c7928aaf07a6033a012c0231766000c5bf899500160d6c04380eb14d20ea4012811509ce17ac5d386db0122) (ReplayFast.packedGroup 6 0xf3c053827108e6443421e83d903e20c4c049424d938229dc57583cb1f1a3d440ff837920f200b412d8649157a1a2c16680f70df22ef2123c68d0df61974203860483ef0f5483341e995d60e8c53b41ad8b22002a0c9d0171c25057e82d8e12825b3d1481b85190a0100d600590550069049676e87f90812145207aca531c262caa051c0a30ed500d60058591006902a65a38b9f15763c9c26580a881a304b4090835102bd02a67d290ba813f0f8c38940358016164c005858919e602a404f80d1171a2dbc5d08b23049a20fc7cf88391f4220ec42b816309961a4c1e990cf01ea2f1437182d115d60ba40b58a7704be0da435c812517861a0c29680350c163e145a441259dba049469a416b84ce0b544498d4f043a17e45e140f58d2609e405a8bc315622bac37480f91779034606880f515f22c0434381f707a61a4c13c80b5161e2ac41db8b1720a6292433281ad018310b42e484cb1a422994154883b0182096c42b8193059103d6068869301ea2d3c1e18751171209e405a8b8515622b341db909320a62ce452c40f5848e058c3498387078620f431a8ef90356443c52840d196e62d6c1158b0907863dbc44587e516121a4c05a8ab115a60edc8298b1114bd027e349858901a21d345858b0315f6159488487651106433c1b5809f16322ac459040d181ea058c3a6839501a22d44237819b0d2609e405a8b8715622b3c1db85c90d06414c52b82e3096e296a068c565072a0344884876511060e4c1b5816b0eae435453a416b8de202d41db816b03bb188c3ef416ba0a612b2068c1810aca0e543498279016a2da45588ac90dd22d9c36e82e301a20daa07ac74d0b122d740b583d30d2609e405a8b9b15622b541db8683172e1ffc530825f01ea07743058f85166d02d61a986f1220d02a60058589015202d45918af9151207dc5848b0109961b9c1e28763035b158c1038aee816b02a40058589016a2af45c68b6f1742093441f8f9f219e3c9a05ac0b502c606b45a78a9d08de0c1c1c381e8835b1b9c0d68247849a1d9444883c31edd06b654b83871bd102d65b98aa30dce02d40d6822b8ea22e72113c5351cd106b65ad83870dce122444587e5111a3e844478857078e434435d84b308f6182c2968b988153002c2c480a9044e06b45858b0315f62c84867809f8aca43d43b2888306d62c64294809f161d06b611581ad0aca1b9c265874915ee2a1c1e28762848b17e41578f3284571d2458342278e9a089c0b18565072a3c243ab8f271575089e3a6858902d71d5c5cf40a98016162437f816b0e9a2a2c5858b0315f61a2c2b2846f221220ec3b2881710ae220c867836b163217ac22281db161e1724216852d0bf23ccc257823b055a030c05480ba82d716241ca874d02d62a7c5a88b7504c61a2c2b28f2707821fa443e86010152085e5c19041166105ae10b83950de205ac2b28163049a3c243b2888307260dac7938909147a2acc10686231a2e0e5c1f1416b954a0f0429982071e8a2cdc0b58ad4842f0e545ae8a9909963c9c2b283950fd63e7c3b288852176084e1b58b2b20822d9a0b5c6dd02d5081e378910706ae1f7c31385331e8a05942bd8e6904a207840de8e850b6213b20fbc751163d07563a88ab8836b1d445c441af8ea22daa065c91d044e17ec0a7853d07c60b5c06586aa835b1d2457f419b8eae2e2a0c0c75716d905ae1ca856d0301024e11582c101260b22087c6f11e8a0acc7a940b595a602d455140d190f63de443f871f0996159431c40b5871a06fa048c2f118ae0242005c4010015027e2b2803789961b8c2168d210a4220ec42b87010a59002e04f866f016a00dc5138a0d0dce1c8445d800b1e9a382c7cb8739142a27c44e685590ea2132c236866b0056150c0a7883b0eca288444885c90d02449c42089d504b610d41988c16816b00dc513800b016a1d447a2802a816b00dc4f2809f144e283437387210016277c17183c320561d440158dd1029e0ecc5108987142a06fc2ec84cb13aa223434982d502861eb450f409f842e00de0878e0b021e03445bf803702d629a40cd82eb206a06b47d68aaf04ba0b347ce83e117660ea404f836b0169027e1f08b9317660ea4334888110f619343e78f79050e3c4c87a809f03e62d9480f806d081e2e9c36d91151e1d06b60688b7f006e043c0b590351726132c1f08bb314d20ea40b083430a8a1d948208246833703440b5810f16fe00dc56f903503360f845c98bb314d219a4749887b1ef2132c0b0854483370bc41e58f5882d703445d9810f00062dfc01b816b15be37ec0da816102e62e9c5c983e10cc21b6c1d0873510f63de403090f508ce2d943488f5a82d7043c01b826b01a240d41f08c1716fe2e4c2658bb3074e26540b0816b02de15143b2888306d63e741038d1a821f00dc0d6906b01a20754005803716fe06b40d78a6906122b7c087866f0006265439681f7167a2e4c2368b7f0996124c5348aaf0336384a0fbc271014e0f3c0ebc20505750756005803701a22dfc0d681af14d20c2456f850f021f0e7459e866b0cde000c4c9898f02c205bc0b98b930926132c2368dbb107620fc3b2880d0f9e1ea41828495092e384c26b81a7081e2abc0eb81d5021e1a4c7be84ef09a2120425582211b861a84417821d0596182c1a481f7048906be01b8f97035b034459e8b7f006e)))) (q (q (q (ReplayFast.packedGroup 6 0x9dc807907b21c50186065853306f639a413b90b7201d00ee2ac8a4d22262cfc133832a806f42cc01b8b4f153a0f1401d8a5900c2197c335866502262cbc5c084c90af6108c81e81f080770f142378dfb0ce6058408985470d6a02ba01bd0b309961b9c01b803921ea1d8c41c83bf078a3e843a8812d157100e63738a9714a221d43a8821d06062daa01bcdcb1bf60efc0b08336802700fc1158723006a002c01c8b8d15d62dbc55e846f002615642b18b49073200dc1de824c806f2e3423789c104d600ec5e186e9085a305c265816118f6152c28c8e8c80272dbc345846f09961c8c87a883b102e215c0098a770326444c5de8529178600dc05d401380262dbc4e080c300762f1401b8bc280272dbc57580c3178a0d2c339826b07322dbc87a883f0f5220ec42b864d0eca20e426580030e4615043968f8d182e05840098bbd006e2f0c30c824680271f6c36c81110dc62d24339826b10662dbc34589bf1376000c39686630af2447c0a1826504c22f0c34682471e3e182c24087090bba0ffc28e851f03f60bf400980a3034d030e87a88391f4220ec42b8817099626fc4dd86ff0a66053c5e186e9085a14b42fc85211e66140c22b821f018604f47e34039807e08ac01a800b216600e45a78a9d0302158c5978207036906062378acd0e460e641e2818114b209743a882cd00c22e2407b866b170241045974181878a09ac33981130d6a424c4458f6504b6420a089c763170a1b8446d8b8880c30974237872300c21ad435b885f2125018623787231a421d8c41d86b3192d00e601f822b006a002c01c856300c2027e548820703a901862a0809f00c103563a88bbe80771a3401d90e305b618cc0ef8226819714cc0de8e68815f1d944489126813f11bc37384cb224e222c7b2854b02c20a34265846f0dce449c4458f650a96058405740618356081c0d740398dce08ac265803f006a00e41de80610ec60efc83c83c5120a1d4455c84351f1a07da030ca970e3205847bb40398dce132c859826b0ce6018487a8763107620fc42b87a9090629e447f890307320fac3a88ab9182e236c0b08ab521b6068c0d2852d0bf21484532811301aa08ec01c406184d62a5c12d8718807f08ac2a080350016159401f8473013e0bac4258fad070205bc3a6806101960dac3ab8b8303022e2a065c56505d63eb45a8816108de0a12030c2eb1f5a05bc0b0884b07020f3c6e584730aca150403091090eca220c1b58693019607043348adb040a1b545dd8bc10cda08bc3bd82be81971a4c1e784730a82060425689a30cd2032c1028bb680c315942a080610eca220c10b836b16ce060633685eb20820afa030c4cb00c236ec233910d1655027e01a803f013e0ef40ff409fa1aa00fa041cf11082a293a01fc22b006a002c04f874d03020b04041819b14b619a454f825d0d160e8423785650e4600fc4408adb06d61ab45c1885d20821f24143403f953e11bc391803e810706042b291090eca220c04181c1041a084a041c18122121d94441883b0aca020c51e824f074201b482085eb03e62a4c20782108107060488487651106000c2b2820d07420dac25682eb0e5a0f2c25983531e8a1bc42a6861b0106083a160d11900690a16877887a849f2acc1d0836a830302d40c0421384262aea10bca5316da084e36a8ada841b11bc2b287230cd22b6c12786af1076348204fc22b0aca1c8c01a874d013e2b3c5a88a9f074211bc345820d14b619a478882cd04ba22042fb80f7170e14a45c1420d833609ac1d08565041a10541b58216841b11bc43d8f79041a096c2a4420d80061324833409f8aca00d4005820d14f62b2488483a110761d943e7888306d62b8c3ab8ae900da027c0f98a430cd20b3412e8284813f248404f420d8aca0e9c36e8213221221dc3b288831e220b041068207149d0b062b291090eca220c749862d074e0dac41d8857102e1b7443b8757177614a45e080bb157508362b291090eca220c36e83a710ee0dac103820c817711bc216852d0bf23ccc257823b018602ea106c94d1682027e311820d072e1bc404f4213874e159454c821314a619a478882cd04ba22043e78285104607cc5b3806d0301084e0c083a70aca0b0420a8212858309ac103887b1ef2132c5958dbb04b7058460b4245885a0912127cadb0d5a325a115c0350016096c2c4824f174202d4115424f849e0aee0ff83bd05533f541e78924849f16245d08b7315462d6c1e582f11eb2093c115857b0a6631ea127cba10dce449c4478857166a18dc52f86730ea22e7437888db0fbe2e64305824e84b700d4005825b0e9a16245ba82a90eae081c5cf42a987422d741758b370ada0aa413883cf1f5a05bc15d80030eae0dac5cf8b970cda17ac15fc4051ef90aee234897d11021a4c3ab8b9f01962e6c156c68304d10aa65ae8b3708d2199c2b6871f154a1a2c88c8a611c2609743e487cf10ba22043568ada850f2a7c5988e1314b509a6216881710ae12c45c785f884cf14cc68b90491ce1096e005874d0b122d745ba8757173e081c56a8b37082a220442b8533029e2e6c296860b1029093e21685f4848344441de82e0840b1c8c060c6830181024617583cb1f1a02441208205093e148c08f8ffa8327064c24341f1849e3d4201fc7cf04ba0b3470991131e262cc401f8b8281271a4c1758fad1096) (ReplayFast.packedGroup 6 0x4c3ac80a70076004c01f8b49015216645b780b5157a0ccc53b808f1c2502d60b98124815300ec00985a5007e3e742cc80a700762c8c5a4801316de02a455e908f0d161fa440b887320c6122c5e140a9814e00ec5b78b23076e2d24009869308d20f4c13c8bc3156221cc3418bbd0ffe20643ba8a76807f00ec00985a51f3a40d41cc80a70076004c0ec83b7007e270439580030ab2056a053c03b0ea6004a01fc475099e15d402e8e6c8077024c3a9803b031a1d4c01d80b515aa2b3c26589210152000c7cb8a431c162b140c9817914f500ee3a9803b007e11da047cf671f2500fe3a9803b015219bc0ec85a50e4e415c1218f97170e296c0728b750e461604598846d007e2a7c13883cf014e296c5ba896f00063dcc0b081d6807702a43a9803b011e02d482b85811f2e1d6c5cf8b47157629d42658192816b15dc0548173215e196c7da400980c60022047c03b01521d4c001866f0e4e029c1e782711efa05c4070808f030204543ad8b9f168e2db409e8a74811f19bc05481710b4a05ac2d1403b873202a43a9866f03b21c9c82b8dd104863e5c2ac8987016a02ec047869101ea00ec424883b107e215c3d486910ab2000c1e582f10de204a48338c8b18ae042c558816106e6136410d84d70cba1c4c0ce8a3d14e2182c10e81c880772a94530803b0cd60b3412e812902c23ae207ac003166e2d0c5278a931fe21c8c342825d02522ac41b98b410cba119c07b408f8ab203d407c8849107620343e78817025e023a07ccaa516ba2e6c53088731c261f2c40940f5966e2cac5a18a930d1604b205dc7530152000c33783cf1efa03840bc40b58152261c7cb85a501aa168a054c7531c16057c0548acf15862b545628387030a058c41f8f9f1e4a05bc53d40a98ea602a423b87530152382c0af811114b62c0c5ba8163166211b417183991ba2090c0b78b87153e423c42387eb0cc61d945c190eb00da1a445a840a98ea602d40cd80b50732057c705875301761d6c05440bb816a1d4c0af83990eb6435405d40b58ea6382c0af866f1ba2090c0b783b301ea2bc449b8b0b161e0aac57d8827199202d2036c06d05261eb207ac39901ea0b8c0c8813f03461a444138cc901f2098c1b2897d016903e65528ab709960614374883901f22ac4559413f85c60e640d2908f04c61fa41b28817027d069655282ab156d064607a8b3703222a4a0d1cb5d1532064626581630321066e3ad8b2083230f0408e418d8eb62ba20c3cb2107822aea0c0c6930cde0ebc14841799f2e415c7ea906709b20cc20b8c173058d05be349866f1ba2434c1d9416d80ce01941ae838a82d719ec0c3415f8aee04320adcd8d02e205b4378886f04a60bcc2ca81910a45050e7d290ec827f21cc5cd413d897a04fa098c43f035104b6374842d025904be4398f9314e104b623790f50a4220ec2d9904a824b09c41e782dd06f5044e0ed861d0dda05945ec8715029e10e40ae840905e207aa05dcb9f0abe02ea088c3a316622c0c5ba82e304be104a05dcb9f164202ec53a40f58ad2157c59b40d5a17218a433888db0d22379c23c8471065e0b7a065c69108e21c9c6e880b30532379a061c6710de61a44396826b1ee211942b08437052e379a05ac6f1015f0fb46458ce700fd020e05a81ad013e02bc5c68acf16ea296c59880830cd211b405288810c9a20343e78497081e17ac06a8b82815f02d40d6809f01ea032c06180af017a3c4436e887b10ee3de444d8af081872c2c5d08a61166e097c04180c302b503d605a8aeb15aa290c562866b014a212443b883b0db62034571861f1f55032e0658a7717422d2433580a5109220ec326880d0f9e3eac20785eb177a03560fe8f6110c60a0a065c09f0106220443d87cf1ef2032c16781610251032e5308b370076030c774828304ba0b2c6e18aa4818707cc0fe806d172d02f65918a7701770b8c12f816306d23e94167403b8076298205ac1e905860e9c52140af94ee179c52740a381ce0e2c0bc812f0589027e2b5855f1741024e0058091a0aa004a047c0f51531018605e90f9017d00fe33585c904ba1a140af403b814a2cda01bc5c90d0a074a009c00b0b22002c2c980350e5a08ac01f8013014e0f3c01b8b8d16de2704265846f00c20bac6e58fad14ee05840b7854b1076193442b8693011e2d241728f85005a182c2968bc3050218641168bc500762ef2047c693171a2dbc2b1866b040a04945e1406196de2e341e7824100732bac1cc84cb04e22d242b18487107620fc42b87a902d629dc1de837b014a023c0b08d9d07d6069201bc03f001600dc01c8751016a2e2201cc013001600d4115803f006e1a4c1758fad02c20f3c138872d099600e423786870a9620ec13480b5024a035201dc1f30cca1b5c2ee403985d63eb40b0884b07020f3c6e5895b14a2024c2a081ab165220d41fd8f72806f00d415d8013807e08ac01a800b002600dc5c68b6f1382132c237803921ea121c2a5855916920584048403996de2af423784cb0e4620ec42b911914ee064c8898b49177a14a45e1852d0c1638fa01bc0370ab2158c01c8b2f00764464051837b019606d201dcc7b0a6606d201cc563013e15642b19119007211bc37384cb0e46449c447888b0f9e3d942a581610316063401d8061015e0b3488982830ea207cc0988bb8815f1d4453940a38ca2)) (q (ReplayFast.packedGroup 6 0x8e4006402787720f447ce400f8042003c18a830f004e071c7ab4027801e03f4010830f004e166c01d83ad20ae138439b86d30e8a0bb201dc0270b42166c0e3800b0042003c18a80a3007613940294099847e1e5201dc00b01ee009601d8025005d00ee3ac875b00762e22013c021001e03f47ce83ad0b52154439b85a30d220bb2007c40101463e740078e0b116d003e06f855100423e741d680270e6e070c0e3800f05d203e408886fd0d2601ca007c0df1f3a1cdc01083ad0aa2168c34882ed01e6007c76986c30132002c01381c3038a071c051800f09de1a8435384c508c2034416b80a58ea61d6c0c3400f8d2212ac005802105f6138c03e820301ae1a84353858f08c6394c0078135054e0c7c10a85d301920f940ec8d8101b239bc2e08dc1014a02aa064c0e101921e0c3c687990232049c6ea40df814616a482b80de81ef02f408240df8a0e0ee205ec0bd0015036662285c1089a10642dc87ef1bde42a470740d5884641ca05fc65904920ad40f68515046102f6101802e816b138482340a3880200841d88f9c81331b2c08482ec812f1a9c44a8671116d025673a8e3902fa36a2047cdd11f39020e09d81491c2101e66cc8e2c80e709b419f405389360f94262403f89f6135201cc553200e1a9a015c671202500a62a9868d0c55008601c8cff005201cc0104029804207140e381b1007e36dc01580390b3a16342cb859f005205b430986151e8e0ecc082827301ee014a014c02b007e00e40108db70b1a167c1d98f9d10d613342778e0b012e08f2010c03919fe008401c852b00f200ac01c858d0b3e00fc01483b3016a03ec06f81bb037a1e4435f80bd0b661aac06740298072008401f81550131008601c858d007e2dec01c8cff00f2008407d802b0765008601c8cff007e3a24010801f005200e4266802b012a0ecc393873b0c86114203cc0390b1a00fc1778039011e14ac01c8cff0072023c03c859d021a01e401580390b1a165c1dd817f0106160a047c02b007e0254047815d06ba01d470580be811f00e40998039007e00ac03c80950a0a074439384cd0baa0c9203cc02b007200fc27a814b1d1205540308079004242dc1ae852b01fe0e4439683bb025634c406c4083899a41b2015c02b010601ce0e1803f1b6e00e42ce808e8057020c0e281c702c200e42ce858d0b2e167c67f8f9d01460e046e9807300561d447058b3d162a2d945c98aaf092611a47858f26814700e42cf858d1ed63e72041c0390b3a163401f8cff0146035473c87910822020c07683b70542175a041c52b0dfa1c9c041810c81ab028c01f80390b1a2dea051c0390266028c06a810b0b3a14ac086c6fd0e2613347058fcf0b1608f2085c039026633fc05180d501661c9c2ce858d0b2e167c01f84cd1c160c940e8832d097e435407bc073019d035601c859d0b1a167c0478f9c814700e437e803f02aa028c39380b31d09028e01f81550072025404cc0ff02ca0e4204ac0390b1a0352047c0ff0c3a1bbc2668fcf0a5642f201fc12f0072167c2cb858d0b3a330401f81b1037606f43378cff0e760ecc6e980730056033c3a8867915be0d2c716408b8cde022a01fc039025e19bc67f803f01170ecc39d403f807e00e40998ffd19fe1bf4097859f0b1a19bc2ce85970e4e0b6c16a807301ee0434266873b02163d0438781110116023a039c75b0ea6061c5748399027d00fe01c8597025e1c9c1f88381023619bc37e8cff021a0ecc7ab814d0da20bcc17a90d5007e044405185ad01320a7a01fc0390266074401f866f0b3a1c9c08a8123047a01cc86a8094823700e467f803907e20e042cb812f076619f409c8133021a074408d8f56821b00e42ce858d0b2e167c09783bf07a604fc0158751021a19e45578b1516ca2b7c5c98559211211bc785413f8eb61d4c5b68abb15d22c845cf81430fa904f64ec8376825f00e42c68039198204ba09cc32d1bce0a24353412f807203562cf8f9c811704cc1ba8ffd0dfa16742cb81230b7e01ec04580d503a104b62dc85b71b5e05f427c41158e4e139411b8114824b169c2d985b9027104763248c0680c3382c03040d998d6312c68680d91a11045628485948227075455e41118b9a1a3407c410b8dfa08ca07cc6fd19fe3b4a07bc39904dd039e07387cc81eb16bc2da81a1073d039e0738d5702fa3762073c18f02f635a2072c0e51cfe113c73d40e588a6113473e40e19a9a36d40c78dbe81bf38d46d081831c0103560e181c70b3a1bf467f833b1ffa08f476980e70c0610ea061cca71911022e15b833b011608f205ece331bfe060c6cf40bb9d363b2c1578dcc816b0e1c2f940a9a0f2009a053c07721e1016e077805b0931027e0a98f3b0d4d023e04383e5097d020e0a98e84807f12fc1f481408073100401c403b80363e8c5ce8b6b168a0aac5df40398076004c05380390eb22baa01cc0a70076004c185808f0076004c053803f013e16947ce875913822e8405a8039157a02a404186731992037c41383cb148e322c03f4039814e00ec5d083cf00722dbc5708082816b00fc053803b00261d645d085a51f3a023c04f8241157a02a406180d4815316947ce8b6f0d16044c0968bc2811f00ec1db8013014e00fc04f83990b4a3e743ac8ba11646132c05e82e302c604741df8a6f0ffe1a4c558403f814e00ec009830b0076) (ReplayFast.packedGroup 6 0x1c44231803f091a0ca445481750c7900fe01f8ca080af14cc00240418072010201fc3f919ed00e600284e5008a1b0438a80450d82192c02b803f1252001402284630d9e015c18f805f007214ac360800300d614e42bb84470ce901ae035800480af192c3218056807f0114367831f0d82192c01f874700e202cc10c40718d82192c3a383d1076d00fe00280390a56017c12b80450d9e0c7c32a800300e202cc1d9837f1fbe0c4401f407188c601ae0138539094a0dba02fc1e7008b00143889102807316ec002d1310baa00e4013800500be183c02286550d9e0df4321873b0baa1dcc1518001081e194c32184a313e205dc52540458c1e000420786530c86017c25185d50ee6001401385cb062a277c4f88a1f044607f44e680b30089017e2ea80050c1e1b041c28155004e22ec0b340058d82001438b405b8002103c5258d0717ae30140638d0280770a8c32a86cf1b6601841be81ee800b00ec002803986a636da002c64300721cec01d877300b60a8c000840f0ca6128c01386550d9e172c1be81ef1496341c5eb8cab00be27cc4e381f9000901861518001081e194c32184a30b96292c65589f313b607f44e3405f9912051c685405b807605542e186c10e260e1432180390e7615ec3bb87c680a70004226844f1a7900e636087170b8600ec2be8044804f009c029803920de44ca013d10300a600e4000840f0d82192c329864300b60184005805f09ca128c01387390372071c18887470b4610a4320848d0ad6251a030c0530e22330202fc05300b6055c23187110002103c36084e509521ddc03781e680b7014c388864b0d9e190c010831f00af32a435340538d821c5c02986c10e2e175402b805b0d8e427402f82508087010c64e405f8072190c39d8561062d016e36382e715ce09442a891190119015e36087170baa015c0188315004101163608713062a3a2400f81550c860ef402287c680af1b1c12885d500ae1b0438981550072190c2e885cf0c1e002c01081690b2e047c2c1802d01621f1a02bc6430166018418a873a80a7014c03b806306aa3462029c0391cf1011632585d6807300e4012c5bb004900e601786c10caa1b3c38b803b0072427409e404397ce065468540398d821c5c01d81550e26096401c802f0c961954367864306fa0c547a583bd1d12109400f892f0c6500ee000840f0d9a130a01cc001081e1b043258643007216ec29e853b09521ddc03786a68073192c32180390afe02cc83b40398072195401786cf06fa1b0438b864b0c861a9c3258643016e03bc14b801d125e0a3a01cc02f0caa1b3c09e864b0c8643fc3534031994e030c5e7818918b9009e0138bcf1942062c62e402f8b4a163401a40258d8e14cc128400f801e009401c800d1ba21a3c394859b0b3e002c01d8043006205fc89085ed005d010e012800f0d1e00346e8859b0b3e438c01dc68f0e522ebc2c180bc8073008400685070d1e166c0468eed019a0a5404b403181de016c5d7400f801a003c07a80fb004202d4012400f801a00840e3800f0aa20094394868f1ba20c5c3388031007203f427482ed00d636f201cc0a901ba00e46e58dbd1dee03ac3ee865b01a900e639486f71da500c6012800f001a374434790e3062d0096006808e801f071c006800f0b3616842cf800b001a003c82b80250b55003e39e8f9c801b003c0db800f001a008401880ed06020bbc36785cb0ba20c7c14d8101042900c6006800f0362192c321809f0d821b3436786c7001206ec205400f80720034018800f0e1e194c32a81c308d6006601d8018806300e40068655001e00c414b90ff008500c600680390ca619540188019038600ee0e5809c806300ec0184043839a1782018c1c3006100ee000840f0ca6190c251831708d500e600686c10c961b34321800f0d4212743da845d0a2e183c00540318002103c3218653094e35ec013829d1941009e1698c79032e2f32007d133001b028c0188027080200340078791037a06c4051811d0bc219bc61b803e801f00340de81b70042003c79886fb007600340a98f3b037a040405381b1014600e408e86910bc200fe28785a2807700340de81b700423cc437d86c30676003c1748101001206c4051805f063e021421782090d2619b401d80bf0cba112408185a2807700340de81bb0d550036051800d00631c9c520400d801a009e13f8020801f1bdc798400d8146003400784010016072c0e780211f3a0eb4287866f0b4613ac25c80a50d421a9c26284631ca6038a006c00d0266003c05180271c160ee47b68f9c804f1004005800d039a013400780a300423e742d483ad0e6e143c2d184ab0d223fcc0138031062a0c3c18c811f024213a427086d3067200ec052807110da08041ee802d08660b5a01dc09500f213042db8149047236046e08057008500c67ce850f0b46009c3488ff3024a002a013c1510a1a163c34b400d801a003c0e880a31c16009a006c00f03a20f5c010827f0146003c0e880270a1e008433787390016168c25586911fe600340928315063213a401880d7007e04b4072849b008a020c01d85b309fa0c8c112403b81ca00c42698e7d1cfe392c2478098801b028c00781d1004e19bc28785a30d223fcc255800b0e72139403e820301ae169c35386a10b720b7c2c78d3f18a60a9c15c813502ba17fc07380870f06))) (q (q (ReplayFast.packedGroup 6 0x1d4c82a8a0c8053081c01490e280ef37441d6802100ee01be82a806e80ef0f2c030802320aa141c1d680210f66002a037c753001501a627684db09e500d601a8a850eb601a201ac06f0b4a00d2037c06f0b3e2a2a037c75100d301bc5428a8700d21d4c545406f8b4a163401ac03500b101a603485a114fd01a60348593150901a6034859b1506382c1218a7d161e0aac2cf8a8080d31d645444067a10a0082002c6ef01fe133466080070561000e001800480cb000c037400f8006003a031c00303bd018600185ee80a3000c0b3401180060042027c0030c6501360018458802b000c215400980fe000e001804d00120054000404d8026000a00ac0210de20052025c88f1edd0056027804d0029000e00180611ba2233a001c00307ae235409b800307a601641eb88d5009622941c0806500c60144027804d00ce01a437881db118e1b9403c834105d201da03cc00307ae235402881db118e1b941e98059009622941c0806500c6019c034835300ef06fc667404b8796000a00ac3530029000e03c804b00ca018c03380690006026c852404b80c2233c0328063009641540f1404ba14a05840b988b500f2156403b88cb0096006c46a404b80fa22b484187651122012c3738cff1161012e027804b224e300c44e407780f601da03ec04f0442167402c8719116101ee34a85930b3e168446388bb116222b4374851b0d8901e60309057119d01de3a888d480c301842c98759117501c63a98fc280770ba401d400b8016167c5138fc31c16133439386ef0a56330407f80071f9e16742c5823480df1bc441380ae800b00142e1406b878a0f044f540618e9a235201dc4cd0075017e2cf800a80b70bec01040258dde1334012405988021aa2009c021005e41ac00940578332015c1f283e91ca1015e0cc900080a71d344f1400f8afa0012000c001001d012600082b2808b000408740438002156a020c001033d00fe00080b8807700041b04039800221ba019c0011ef900c6000828a805b00047b440278002326a012c0010da500162bd8004802f274478889e2800b164c0028013003100162c680170ade004c2ac8005004a27e450d8a1113d2132c6fc883f0eca3e7c44886e71e8a27841c182e30786288c1b14025802615bc00b874d000b3d14002401780260064000801709be419a00bc593002d007e3ab8a18803b144c87a40178b12004c2ac801700330c8400e833c802f059400b84cd0dde3f3c660800701fd005e00c814f0bd6005c51b8bb513f2286c5148a2f142227a4265846d0cc61a042a1883b0eca43043ba89d721aa273a00bc0190bd6005c3a690ce803300040b28019099a1bbc7e790651981006637f814f006617ac6798019146e2e145da89f9143628a45178a1108da198c34084cb0a8620ec41c8765102e215c4208fa1112217642c88a09085a12c429682450a4212bc28180db01120314308845703c900662f58591002e0e0400c827d04d604f436883b505f23a242614019829e0ba42f8813d0c92194432d827504ee24bc09840178e9a27ec50e8a2b022e284a00ac2e90681004e2d2858d0025001e0008155061a155a002ca3713f6284c50e83590bce278a000c0012206001432586430f6a1a9a000c0010091000e2a880148003001400080690939000688180010006190c39d800508023e72000d133000a07d403d807704ae172c3da80030002103c0068f3b1fce183c50f85d5004a001c059870f0b0227344f8822303fa277c08f82df1ffa0af40e183f6800f44cc001800503ea01ec79d87b5001a183c51280050685000e2dd857d0b7a000c01385d503860062001c027000e169432586430006175400f86a1002e44cc1a781b9000a1b3c0d9845d00ee01ec02d8db3005a0c6a00bd133069e06e400286cf0086440c0d9807b1b660c6c00281b308ba01dc00b802d84aa07bc0ff82de802f005c000840f1a0e292c6028d0301d2312200fc1b901fa192c32182a30ee6007c35080050366117402d83ef07e6321200fcb0d04f617442e7802d0102014c1f78001081e341c5eb8a4b1f01000e01380070062164c00f8002804f001c2ea885b000a00e432a86cf06fa00ba003c5a5000e071c0e186c10c961d1c00180050d9a190c350849d08ba145c009801c800f001400385d50b4a1b0432586cd0c860064350849d08ba145c2c98013004d00e62c98027803a000a00cc6530caa0062012c2551fd1007e002801d8ea21d3451940078af6192c32185e30d4d00160028001081e12a4003804b003e0c44031801d004e194c01280ad117622b445484bd091a3502002c01f000a192c321869f0d4d007e00286c7003e16f4128401f800e00240024007a206007c002864b0c86001c353401f8d821c5c002913301e21b040ac8166800b011402f8039000a009c36086cf0b9617342e887150c1600ec0258311003e0c6c292856100ae14ac45488bb1162231c36488ac803f00ec032801f0246017c5f58045007600e401380588077017c36080450e2a0014231803900761b3c18e831b02ae3ee201dc0050a72017c5f586c1008a1c5400284630072190c39d80270c6601bc01d82ff13c209f403040398002103c01c84a900ae00e402f8041000a055c29586c10c9600fc38a909d1af614dc223831106e2168a01fc00500ae00e4321873900be01042f18157004e) (ReplayFast.packedGroup 6 0x3c0008013020e009a016c00f000200b434980331562059401380210012017a019c271055201aa016c001001e006c0948032801f003c012c4010049003e2c980130031000601c81610002100401b8043009216340018207008a00b40238a1313f6132c23685490eca14cc441800f06d60152022c3c500b20bc47438693008a435401540438002009a019c0330eb2033a01bc4010032000601b8507003606c400040378042010c3968dcb002600dc01240459b961cb4558805e8087008402190d500d2004c012816505d2291c022404380661d64049858d019d00e60b980270042166c02180390049016e2838024806b1d4c049403380ea00d41e280328087169402140518de20772021c585012500561d080150032164c02d4015874201441cd805307021cb47a880150085016e1d0807a80a30e84013404b80a2002a013c04b004d00e617480388097164c025402780321bc401340558c4628aa025c00b00a21bac01340298016100401440278802009c024c00b00531d64014400980120d4c66040298ea6011a013c59103ba163402a82070006016c01389f3009227b433086db07121cd443d8f7921ea27bc2c38028804f07742c6805500b601c402b8469004e171c331804b00b2018c2c9804680c71a1c1e18f6f111e38bc86a806280971c94131868b0782164c420804b008d01c63a6859303ba28ac2c9874d00b60e242c680550db621dc2c48a1c80b701c400585270e9a016a038c75900b50046008807080a31d643ad8066805b28740168759172616340494011801615740084007800e014200cc007003101de003811280eb001c5374071800e0ca2037c0071eb101b600383da80d7001c1bd4069800e0ee2033c007146501960038a1a80c7001c4e7405d800e284202dc00713d1015e0038a088093001c4fc4047800e28da020c007155900ee0038abc8067001c591402d800e2e82015c0070779009e0038a2880133d14013820b05d200e40048cc90802168a013cf4506a60ba418f86f102ca0122012cf9d000f4154012866f000e003439d4025804a415c393805c804b0084003c02d004a001c01389c8804b00ac012805300b6009c0168069141d00b62cf802b80de009c509802d13d60094029805b005628d2016c025000e0d7c0454025805a01bc39380271426415400582e9004a01c2016c02700760152015c6ef099a37440208076804f00ac01384f50cde261c82a8144805700ac01980270b420efc7d190550016261c3ad8a19145a281c337868f0d46132c237860b080500ae01983bf0035009e01983bf20aa002c0338033077e1c9c82b801b0de2015c02c806b008e0bc4016802b004e17aa015c053000e00ac30584d90e25015e82a800b0ea600cc1df89870036287439182431462001c4e890570ab219bc34982d9156228ac33280c100ca282a015c3c500562742019d0550016261c019852f130e00cc03190550016006c02b403380664154005806300cf2f94038403380660d7c03180071ba20ecc023c0070e4e00de259862300bd00ce82a80330016011c01990550016018c00d807e8067019c82b805300b6374403b85590996415400581610a8a20ec3a983730cde018c27a81b1006e1a4c019846700da006c7d18a2d0b420ab4503406d8cde41540058987146a168c413869d0a72131201bc007130e415402c850713a228d42d1825d04860a94518803713f5019e851806387ae018c1e590571ba2001c39383b300bb3d1426c8042800f4154033800b0ea6019c4c3840120aa001c2d180750802261c50e800714264154005805d1f2e3dac4f5824301960b8c51889fb0dd2172435e82ab0dbe282c515869100d901d6033905500e90176200905500b901d68428078800f415484280210016167c038852b10e2160403a86d1047a167403a86d10e4e001c660407f8ea627aa03ac59f00e90176033805c80eb421439380250042018a034c2fb007a09ec04540378cd600da031d05500bb01c4005405ba0aa1d6c02d800a80af1d6c50c402f8b4a00ba028c07f0b0500ae3f98a2a800f1bbc07f80250a56162c003898a801f003c38d401f8b4a0242007c02b040e003c00f862300d100ae0078057003f007c015815500ba0784028405d8e1a154a015c15501e20172001c55920ae00ac0014057814213b2015c02b00ae14cc078815900bb1bc4028405780ae154c313862900c5015e29985590b8500ae72085590c4e18a482b8063000500a63a689fa803f003c2e140038a66000a008c01f1b1a11d4267807f0b3600a4705802b0b2e01740b983b9002100ae6c6807f099e11d402e80d30b2e00ac19381050aa6080c38880568053007c741842100fe3a646c68571064e041403a8028803f01fc00f800b20ae092a00fc6711e96081c00f8a1a80ff16042ba807f0102286a03fc57b00161604040807f0eb628ca03fc07f0b02020451b86eb010601544e787230ab21684504846f21ea20ec8208a290d36444c02c40838b02020403f859f146d02062bd807a80ff15ec03e407980f2002a029c0790016014c82a89e080f3100403c407d8ea6002a029c40100a501ee3ac800a80f31d4c4f1405f8de23d1425a804982ae0122017c59300bd002629b85390011000601780008017017c513874d001501c603887b28017002c512405580aa1004509405580aa)) (q (ReplayFast.packedGroup 4 0x1a40048024800700840018f5300260092001c013000605940124003804a00843788f43007e3d12000c027000e0014023807d000a000c39683cb003200040054003800e00140238001005600a42c48065001e017400d8f770ea2058403380030e31003e2c68028800b00bc013803d0095000601380070002166c023807d0b120006003801f000200f402340018002164403e4001800e01943a0800500ae01f42c6805d0dce132c3b183bf07be0002002c26b003e1cb42ac800300da00c400285a2800f1d3403d802f0032009c00391190e5a0f2c005c05100bd001e003800b0b1a01ea003c015004e00ac007802f0b361bdc1e8803d0022001c83c8ecb002e0bc400d81ff036207140e18e6d01760cfc03983e70452185416f8eae801f00ac02989d100f60064016800f003a0144515401d91021f3c01388230035002e013801f007a284c33982f106661bc41e58a1d148e236c5188033009e154c305804d1992282c00e8003001500ce3138bd8805b000c00c401fa2320084025802f0031006e0ff802d007a006c3ac874d155e163400f8058805b016c00d859322721d3400dc02d006600dc00d8034806f00b41e88035807600d402c40338a0e01da016c59f007616343a98040802f0f34178806e801f005c023400b8aba15940054001805a) (ReplayFast.packedGroup 0 0x8013000a0f2c0108003001a0d4c37a802303860182002c0030042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29730 : (runProg 6 (evenMask 217) (s29730,get4 s29730 0) p29730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h91 h96 h104 h106 h111 h120 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29730 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z887,(R Z4852 u78 78),Z887,Z887⟩,⟨(R u1 Z1663 1),Z6058,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,Z7132,Z2649,Z2649⟩⟩,⟨⟨Z175,Z3877,Z175,Z175⟩,⟨Z1093,Z5226,Z1093,Z1093⟩,⟨Z1919,Z6298,Z1919,Z1919⟩,⟨(R u53 Z2817 53),(R Z7475 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4246,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1300,Z5557,Z1300,Z1300⟩,⟨(R Z2212 u47 47),Z6538,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u64 Z3069 64)⟩,⟨⟨Z656,Z4650,Z656,Z656⟩,⟨Z1500,Z5805,Z1500,Z1500⟩,⟨(R u106 Z2391 106),Z6784,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,(R Z4884 u78 78),Z930,Z930⟩,⟨(R u106 Z1749 106),Z6112,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2700,Z7298,Z2700,Z2700⟩⟩,⟨⟨Z242,(R Z3988 u78 78),Z242,Z242⟩,⟨Z1126,Z5285,Z1126,Z1126⟩,⟨(R Z1972 u104 104),Z6334,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z7634,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u106 Z482 106),Z4312,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1339 u122 122),Z5585,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2264 u42 42),Z6604,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z672,Z4690,Z672,Z672⟩,⟨(R u32 Z1516 32),Z5837,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6843,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3445⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u4 Z986 4),Z5086,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1817,Z6170,Z1817,Z1817⟩,⟨(R u117 Z2737 117),Z7399,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,(R Z4028 u78 78),Z281,Z281⟩,⟨Z1177,Z5338,Z1177,Z1177⟩,⟨(R Z2053 u56 56),Z6412,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2936 121),Z7701,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4493,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1391 91),Z5697,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2295,(R Z6658 u104 104),Z2295,Z2295⟩,Z3211⟩,⟨⟨(R u79 Z743 79),Z4732,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1555 32),Z5867,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2493,Z6937,Z2493,Z2493⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3806,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 Z1036 53),Z5171,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1860 68),Z6238,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),Z7440,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4164,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,Z5406,Z1235,Z1235⟩,⟨(R u106 Z2169 106),Z6478,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u57 Z3000 57)⟩,⟨⟨Z599,Z4589,Z599,Z599⟩,⟨Z1450,Z5735,Z1450,Z1450⟩,⟨Z2356,(R Z6742 u104 104),Z2356,Z2356⟩,Z3319⟩,⟨⟨(R u79 Z793 79),(R Z4797 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u32 Z1611 32),Z6004,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2584,Z7059,Z2584,Z2584⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z899,(R Z4857 u78 78),Z899,Z899⟩,⟨(R u65 Z1700 65),Z6070,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z7148,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z187 1),Z3881,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1101,Z5233,Z1101,Z1101⟩,⟨Z1931,Z6310,Z1931,Z1931⟩,⟨(R u53 Z2821 53),Z7501,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4252,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1311,Z5564,Z1311,Z1311⟩,⟨(R u111 Z2221 111),(R Z6548 u104 104),(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3076⟩,⟨⟨Z660,Z4664,Z660,Z660⟩,⟨(R u32 Z1504 32),Z5814,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6794,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z952 91),(R Z4892 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1771,Z6130,Z1771,Z1771⟩,⟨(R u120 Z2710 120),Z7333,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z250,(R Z4004 u78 78),Z250,Z250⟩,⟨Z1135,Z5293,Z1135,Z1135⟩,⟨(R Z1976 u104 104),Z6358,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),Z7645,(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z515 u15 15),Z4395,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1372 91),Z5661,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2269 106),Z6612,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z678,Z4702,Z678,Z678⟩,⟨Z1520,Z5844,Z1520,Z1520⟩,⟨(R u64 Z2466 64),Z6851,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3458⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3778,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),Z5113,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z6194,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),(R Z7405 u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4039 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1181,Z5372,Z1181,Z1181⟩,⟨Z2083,(R Z6428 u104 104),Z2083,Z2083⟩,⟨(R u121 Z2940 121),Z7736,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4509,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1405 32),Z5707,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2320,Z6694,Z2320,Z2320⟩,(R u64 Z3265 64)⟩,⟨⟨(R u79 Z748 79),(R Z4759 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u91 Z1590 91),Z5956,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6972,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3830,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),Z5177,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),Z6254,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),(R Z7447 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4181,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5416,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2180 106),Z6498,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z621 u15 15),Z4613,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1472,Z5746,Z1472,Z1472⟩,⟨Z2363,Z6766,Z2363,Z2363⟩,Z3341⟩,⟨⟨(R u65 Z840 65),(R Z4824 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6014,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2602,Z7070,Z2602,Z2602⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3679,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,(R Z4874 u78 78),Z908,Z908⟩,⟨Z1718,Z6082,Z1718,Z1718⟩,⟨Z2670,Z7197,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z208 65),Z3885,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1108,Z5256,Z1108,Z1108⟩,⟨Z1939,Z6318,Z1939,Z1939⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7531,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z446,Z4286,Z446,Z446⟩,⟨Z1322,Z5569,Z1322,Z1322⟩,⟨(R u111 Z2226 111),Z6562,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3098⟩,⟨⟨Z664,Z4670,Z664,Z664⟩,⟨Z1508,Z5821,Z1508,Z1508⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6819,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3729,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,(R Z4897 u78 78),Z966,Z966⟩,⟨Z1788,Z6142,Z1788,Z1788⟩,⟨(R u53 Z2724 53),Z7353,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z258,(R Z4016 u78 78),Z258,Z258⟩,⟨Z1151,Z5301,Z1151,Z1151⟩,⟨(R Z2003 u47 47),Z6370,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2918 57),Z7650,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4414,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1376 91),Z5679,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2279 106),(R Z6632 u104 104),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u64 Z3172 64)⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4708,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1544,Z5851,Z1544,Z1544⟩,⟨(R u64 Z2470 64),Z6876,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3784,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),Z5146,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),(R Z6210 u104 104),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),Z7423,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z330,(R Z4045 u78 78),Z330,Z330⟩,⟨Z1209,Z5390,Z1209,Z1209⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6452,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2944 121),Z7759,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4521,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1423 91),Z5724,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u111 Z2325 111),(R Z6725 u104 104),(R u111 Z2325 111),(R u111 Z2325 111)⟩,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨(R u79 Z752 79),(R Z4767 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u79 Z1595 79),Z5972,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7009,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3533⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3854,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),Z5186,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),Z6266,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7454,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4190,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5531,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6510 u104 104),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u79 Z640 79),Z4622,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1479,Z5789,Z1479,Z1479⟩,⟨Z2376,Z6770,Z2376,Z2376⟩,Z3355⟩,⟨⟨Z859,(R Z4842 u78 78),Z859,Z859⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6032,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2613,Z7074,Z2613,Z2613⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z915,(R Z4880 u78 78),Z915,Z915⟩,⟨(R Z1738 u42 42),Z6094,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u120 Z2693 120),Z7294,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3967,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1117,Z5267,Z1117,Z1117⟩,⟨Z1959,(R Z6326 u104 104),Z1959,Z1959⟩,⟨(R u117 Z2845 117),Z7570,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4305,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1331,Z5576,Z1331,Z1331⟩,⟨Z2242,Z6584,Z2242,Z2242⟩,(R Z3102 u122 122)⟩,⟨⟨Z668,Z4685,Z668,Z668⟩,⟨(R u32 Z1512 32),Z5830,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6830,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3737,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),Z5066,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1813,Z6150,Z1813,Z1813⟩,⟨(R u53 Z2731 53),Z7365,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4022 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1160,Z5310,Z1160,Z1160⟩,⟨(R u111 Z2023 111),Z6386,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2927 57),(R Z7661 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4481,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1387 91),Z5690,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2284 106),Z6640,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u79 Z739 79),Z4726,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5860,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u64 Z2474 64),Z6902,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3791,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1016 68),Z5163,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),Z6218,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),Z7434,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4128,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1218 120),Z5398,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 Z2163 106),Z6462,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2950 57),(R Z7833 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4546,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1435,Z5729,Z1435,Z1435⟩,⟨Z2348,Z6736,Z2348,Z2348⟩,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R u32 Z774 32),(R Z4783 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u79 Z1599 79),Z5994,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2580,Z7055,Z2580,Z2580⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3868,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1070,Z5206,Z1070,Z1070⟩,⟨(R u117 Z1909 117),Z6278,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2786 117),Z7459,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4228,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5540,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2193,Z6526,Z2193,Z2193⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z650 u78 78),Z4645,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1496,Z5797,Z1496,Z1496⟩,⟨Z2382,Z6780,Z2382,Z2382⟩,Z3375⟩,⟨⟨Z877,(R Z4847 u78 78),Z877,Z877⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6044,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2639,Z7086,Z2639,Z2639⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z890,(R Z4853 u78 78),Z890,Z890⟩,⟨(R u65 Z1689 65),Z6060,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,Z7133,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z176 1),Z3878,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1097,Z5227,Z1097,Z1097⟩,⟨Z1924,Z6302,Z1924,Z1924⟩,⟨(R u53 Z2818 53),Z7479,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4247,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,Z5558,Z1302,Z1302⟩,⟨(R Z2215 u47 47),Z6542,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u64 Z3070 64)⟩,⟨⟨Z657,Z4651,Z657,Z657⟩,⟨(R u32 Z1501 32),Z5806,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2398 u78 78),(R Z6787 u104 104),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u27 27),(R Z4886 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u106 Z1755 106),Z6114,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u120 Z2703 120),(R Z7301 u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z243,(R Z3994 u78 78),Z243,Z243⟩,⟨Z1127,Z5290,Z1127,Z1127⟩,⟨(R Z1973 u104 104),Z6336,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R u120 Z2907 120) u128 128),Z7639,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R Z487 u78 78),Z4374,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1340 u122 122),Z5586,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2266 u42 42),(R Z6606 u104 104),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z675,Z4692,Z675,Z675⟩,⟨Z1517,Z5840,Z1517,Z1517⟩,⟨(R u111 Z2448 111),Z6844,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3451⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3763,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),Z5087,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,Z6174,Z1818,Z1818⟩,⟨(R u117 Z2738 117),Z7401,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z291,(R Z4029 u78 78),Z291,Z291⟩,⟨Z1178,Z5339,Z1178,Z1178⟩,⟨(R Z2054 u56 56),Z6418,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2937 121),(R Z7718 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4505,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1392 91),Z5701,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2316 u47 47),(R Z6666 u104 104),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4752 u78 78),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u32 Z1557 32),Z5868,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6938,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3808,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),Z5172,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),Z6242,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),Z7444,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4166,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),Z5407,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2173 106),Z6486,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 Z3002 57)⟩,⟨⟨Z609,Z4594,Z609,Z609⟩,⟨Z1469,Z5736,Z1469,Z1469⟩,⟨Z2357,Z6744,Z2357,Z2357⟩,Z3331⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4798 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1612 32),(R Z6006 u104 104),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2585,(R Z7062 u104 104),Z2585,Z2585⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3674,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z901,(R Z4858 u78 78),Z901,Z901⟩,⟨(R u65 Z1703 65),Z6072,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2666,Z7173,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),Z3882,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1102,Z5234,Z1102,Z1102⟩,⟨Z1933,Z6312,Z1933,Z1933⟩,⟨(R u53 Z2822 53),Z7502,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4258,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1314,Z5565,Z1314,Z1314⟩,⟨Z2223,Z6550,Z2223,Z2223⟩,Z3086⟩,⟨⟨Z661,Z4666,Z661,Z661⟩,⟨Z1505,Z5815,Z1505,Z1505⟩,⟨(R u111 Z2433 111),Z6796,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z954 91),(R Z4893 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1773,Z6132,Z1773,Z1773⟩,⟨Z2716,Z7334,Z2716,Z2716⟩⟩,⟨⟨Z251,(R Z4005 u78 78),Z251,Z251⟩,⟨Z1137,Z5295,Z1137,Z1137⟩,⟨Z1977,Z6362,Z1977,Z1977⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),(R Z7646 u104 104),(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4396,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1373 91),Z5662,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2271 106),Z6614,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u79 Z732 79),Z4704,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1531,Z5845,Z1531,Z1531⟩,⟨Z2467,Z6852,Z2467,Z2467⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3780,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),Z5114,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z6196,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2742 117),Z7406,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4040 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1182,Z5383,Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6434,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2941 121),Z7737,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4510,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1407 32),Z5719,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2321 u47 47),Z6716,(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4760 u78 78),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5958,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6974,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3528⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3833,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),Z5181,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1877 53),Z6256,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2763 53),Z7448,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4182,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),Z5417,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6502,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u79 Z637 79),Z4616,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1473,Z5750,Z1473,Z1473⟩,⟨Z2364,Z6767,Z2364,Z2364⟩,Z3351⟩,⟨⟨(R u65 Z845 65),(R Z4825 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6016,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R Z2607 u122 122),Z7071,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z911,(R Z4875 u78 78),Z911,Z911⟩,⟨(R Z1734 u42 42),Z6084,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2674,Z7228,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z212 65),Z3886,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1113,Z5257,Z1113,Z1113⟩,⟨Z1942,Z6319,Z1942,Z1942⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7533 u104 104),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z452,Z4290,Z452,Z452⟩,⟨Z1325,Z5570,Z1325,Z1325⟩,⟨(R u111 Z2232 111),Z6570,(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z665,Z4671,Z665,Z665⟩,⟨Z1509,Z5822,Z1509,Z1509⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6820,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3732,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,(R Z4901 u78 78),Z970,Z970⟩,⟨Z1792,Z6144,Z1792,Z1792⟩,⟨(R u53 Z2725 53),(R Z7356 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z264,(R Z4017 u78 78),Z264,Z264⟩,⟨Z1153,Z5302,Z1153,Z1153⟩,⟨Z2016,Z6374,Z2016,Z2016⟩,⟨(R u57 Z2920 57),Z7653,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4416,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1377 91),Z5680,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2280 106),Z6634,(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u64 Z3174 64)⟩,⟨⟨(R u79 Z736 79),Z4721,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5852,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u64 Z2471 64),Z6886,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3486⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3786,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),Z5147,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),(R Z6212 u104 104),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),Z7424,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z334,(R Z4046 u78 78),Z334,Z334⟩,⟨Z1211,Z5395,Z1211,Z1211⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6454,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7770 u104 104),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u68 Z583 68),Z4528,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1424 91),Z5725,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u111 Z2334 111),Z6732,(R u111 Z2334 111),(R u111 Z2334 111)⟩,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨Z758,(R Z4773 u78 78),Z758,Z758⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5974,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2560,Z7038,Z2560,Z2560⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3860,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),Z5190,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),(R Z6270 u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7455 u104 104),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z387,Z4198,Z387,Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5533,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6512 u104 104),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u79 Z641 79),Z4624,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1481,Z5794,Z1481,Z1481⟩,⟨Z2377,(R Z6773 u104 104),Z2377,Z2377⟩,Z3357⟩,⟨⟨Z864,(R Z4843 u78 78),Z864,Z864⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6034,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2623,(R Z7076 u104 104),Z2623,Z2623⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,(R Z4881 u78 78),Z916,Z916⟩,⟨(R u106 Z1743 106),Z6102,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2694,Z7295,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z219 65),(R Z3982 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1119,Z5278,Z1119,Z1119⟩,⟨Z1968,(R Z6328 u104 104),Z1968,Z1968⟩,⟨(R u117 Z2847 117),Z7593,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z466 u42 42),Z4306,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1336 u122 122),Z5579,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2248,Z6588,Z2248,Z2248⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z669,Z4686,Z669,Z669⟩,⟨(R u32 Z1513 32),Z5831,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6835,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3738,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),Z5071,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,Z6154,Z1814,Z1814⟩,⟨(R u53 Z2732 53),Z7373,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z277,(R Z4024 u78 78),Z277,Z277⟩,⟨Z1161,Z5311,Z1161,Z1161⟩,⟨(R Z2026 u104 104),Z6394,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2928 57),Z7662,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4486,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1388 91),Z5691,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2285,Z6646,Z2285,Z2285⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4729,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R Z1551 u78 78),Z5861,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 Z2481 111),Z6917,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3799,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1023,Z5164,Z1023,Z1023⟩,⟨(R u68 Z1853 68),Z6226,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),Z7435,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4134,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u120 Z1221 120),Z5400,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u106 Z2164 106),Z6466,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z590 68),Z4548,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1436,Z5730,Z1436,Z1436⟩,⟨Z2350,Z6737,Z2350,Z2350⟩,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨(R u32 Z778 32),(R Z4787 u78 78),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1608 32),Z5996,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2581,Z7056,Z2581,Z2581⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3873,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1076,Z5207,Z1076,Z1076⟩,⟨(R u117 Z1913 117),Z6280,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),(R Z7462 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4230,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,Z5541,Z1288,Z1288⟩,⟨Z2198,Z6533,Z2198,Z2198⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z653,Z4646,Z653,Z653⟩,⟨Z1497,Z5799,Z1497,Z1497⟩,⟨(R u106 Z2385 106),Z6781,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3376⟩,⟨⟨Z879,(R Z4848 u78 78),Z879,Z879⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6046,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2646,Z7108,Z2646,Z2646⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z895,(R Z4854 u78 78),Z895,Z895⟩,⟨(R u65 Z1692 65),Z6062,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,Z7137,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z180 1),Z3879,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1098,Z5228,Z1098,Z1098⟩,⟨Z1925,Z6306,Z1925,Z1925⟩,⟨(R u53 Z2819 53),Z7492,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4248,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,Z5559,Z1305,Z1305⟩,⟨(R u111 Z2216 111),Z6544,(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u64 Z3071 64)⟩,⟨⟨Z658,Z4653,Z658,Z658⟩,⟨(R u32 Z1502 32),Z5809,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 Z2428 111),Z6788,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z941 u27 27),(R Z4887 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1761,Z6118,Z1761,Z1761⟩,⟨Z2707,Z7302,Z2707,Z2707⟩⟩,⟨⟨Z248,(R Z3996 u78 78),Z248,Z248⟩,⟨Z1128,Z5291,Z1128,Z1128⟩,⟨(R Z1974 u104 104),Z6342,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z7643,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z493,Z4393,Z493,Z493⟩,⟨(R u91 Z1368 91),Z5655,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2267,(R Z6608 u104 104),Z2267,Z2267⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z676,Z4697,Z676,Z676⟩,⟨Z1518,Z5841,Z1518,Z1518⟩,⟨Z2454,Z6848,Z2454,Z2454⟩,Z3455⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3775,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z992,Z5108,Z992,Z992⟩,⟨(R u4 Z1822 4),Z6176,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),Z7402,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4030 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1179,Z5362,Z1179,Z1179⟩,⟨(R Z2055 u56 56),Z6422,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2938 121),Z7733,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4506,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1393 91),Z5705,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2318 u47 47),Z6674,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u111 Z3254 111)⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4754 u78 78),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u32 Z1562 32),Z5872,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2507,(R Z6940 u104 104),Z2507,Z2507⟩,Z3512⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3809,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1039 53),Z5175,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1865 u104 104),Z6246,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2760 53),Z7445,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4169,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1244 57),Z5410,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2175 106),Z6494,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u57 Z3010 57)⟩,⟨⟨Z618,Z4596,Z618,Z618⟩,⟨Z1470,Z5737,Z1470,Z1470⟩,⟨Z2358,Z6749,Z2358,Z2358⟩,Z3337⟩,⟨⟨(R u1 Z814 1),(R Z4819 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z6008 u104 104),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2598,Z7064,Z2598,Z2598⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z903,(R Z4869 u78 78),Z903,Z903⟩,⟨Z1706,Z6074,Z1706,Z1706⟩,⟨Z2668,Z7192,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z206 65),Z3883,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1104,Z5250,Z1104,Z1104⟩,⟨Z1935,Z6314,Z1935,Z1935⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7514,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z436,Z4272,Z436,Z436⟩,⟨Z1317,Z5566,Z1317,Z1317⟩,⟨Z2224,Z6552,Z2224,Z2224⟩,Z3087⟩,⟨⟨Z662,Z4668,Z662,Z662⟩,⟨Z1506,Z5816,Z1506,Z1506⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6797,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z956,(R Z4895 u78 78),Z956,Z956⟩,⟨Z1782,Z6134,Z1782,Z1782⟩,⟨(R u53 Z2721 53),Z7344,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z254,(R Z4008 u78 78),Z254,Z254⟩,⟨Z1141,Z5296,Z1141,Z1141⟩,⟨Z1984,Z6364,Z1984,Z1984⟩,⟨(R u57 Z2916 57),Z7647,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4398,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1374 91),Z5673,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2272 106),Z6622,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u79 Z733 79),Z4705,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1533,Z5846,Z1533,Z1533⟩,⟨(R u64 Z2468 64),Z6859,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3782,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),Z5136,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),Z6202,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2743 117),Z7414,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z323,(R Z4042 u78 78),Z323,Z323⟩,⟨(R u32 Z1184 32),Z5388,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6442,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2942 121),Z7750,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4512,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1418 u27 27),Z5720,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u111 Z2322 111),Z6720,(R u111 Z2322 111),(R u111 Z2322 111)⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z4761 u78 78),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u91 Z1592 91),Z5966,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6997,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3837,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),Z5182,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1879 53),Z6260,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7449,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z371 68),Z4186,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),Z5525,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6506,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u79 Z638 79),Z4618,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1476,Z5751,Z1476,Z1476⟩,⟨Z2368,Z6768,Z2368,Z2368⟩,Z3352⟩,⟨⟨(R u65 Z849 65),(R Z4838 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1618 32),Z6022,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2608 u122 122),Z7072,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z913,(R Z4876 u78 78),Z913,Z913⟩,⟨Z1735,Z6086,Z1735,Z1735⟩,⟨Z2675,Z7248,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z213 65),Z3892,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1114,Z5261,Z1114,Z1114⟩,⟨Z1948,Z6322,Z1948,Z1948⟩,⟨(R u117 Z2843 117),Z7534,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z461,Z4293,Z461,Z461⟩,⟨Z1326,Z5571,Z1326,Z1326⟩,⟨(R u111 Z2233 111),(R Z6578 u104 104),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z666,Z4672,Z666,Z666⟩,⟨Z1510,Z5826,Z1510,Z1510⟩,⟨(R u111 Z2438 111),Z6821,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3733,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R Z4902 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,(R Z6146 u104 104),Z1802,Z1802⟩,⟨(R u53 Z2728 53),Z7357,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z270,(R Z4020 u78 78),Z270,Z270⟩,⟨Z1156,Z5305,Z1156,Z1156⟩,⟨(R u111 Z2021 111),Z6376,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2921 57),Z7656,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z546,Z4418,Z546,Z546⟩,⟨(R u91 Z1384 91),Z5685,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2281 106),Z6636,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3183⟩,⟨⟨(R u79 Z737 79),Z4722,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1548 u96 96),Z5855,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2472,Z6890,Z2472,Z2472⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3787,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),Z5158,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),Z6214,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),Z7425,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4048 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1212 120),Z5396,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2126 121),Z6456,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),Z7771,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4533,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1429 91),Z5726,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u111 Z2336 111),Z6733,(R u111 Z2336 111),(R u111 Z2336 111)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u32 Z770 32),(R Z4777 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u91 Z1597 91),Z5986,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2576,Z7042,Z2576,Z2576⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3861,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),Z5191,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),Z6274,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2784 117),Z7456,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4206,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5535,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2189,Z6514,Z2189,Z2189⟩,(R u121 Z3037 121)⟩,⟨⟨Z644,Z4625,Z644,Z644⟩,⟨Z1487,Z5795,Z1487,Z1487⟩,⟨(R u106 Z2379 106),Z6775,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3359⟩,⟨⟨Z873,(R Z4844 u78 78),Z873,Z873⟩,⟨(R u32 Z1623 32),Z6038,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2634,Z7077,Z2634,Z2634⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R Z4882 u78 78),Z917,Z917⟩,⟨Z1744,Z6106,Z1744,Z1744⟩,⟨(R u120 Z2697 120),Z7296,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z225,(R Z3984 u78 78),Z225,Z225⟩,⟨Z1124,Z5283,Z1124,Z1124⟩,⟨Z1970,Z6330,Z1970,Z1970⟩,⟨(R u117 Z2848 117),Z7600,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u106 Z470 106),Z4308,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1337 u122 122),Z5580,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2250,Z6594,Z2250,Z2250⟩,Z3105⟩,⟨⟨Z670,Z4688,Z670,Z670⟩,⟨(R u32 Z1514 32),Z5835,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6839,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3739,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),Z5072,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,Z6156,Z1815,Z1815⟩,⟨(R u53 Z2735 53),(R Z7383 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4025 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1163,Z5312,Z1163,Z1163⟩,⟨Z2032,Z6406,Z2032,Z2032⟩,⟨(R u57 Z2929 57),Z7693,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4488,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1389 91),Z5692,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2287,(R Z6654 u104 104),Z2287,Z2287⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4730,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5862,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2484 111),Z6932,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3801,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),Z5165,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),Z6234,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),(R Z7438 u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4142,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u120 Z1224 120),Z5401,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z2166 106),(R Z6470 u104 104),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z592 68),Z4550,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1446 u96 96),Z5731,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2351,Z6738,Z2351,Z2351⟩,(R u64 (R Z3285 u56 56) 64)⟩,⟨⟨(R Z780 u15 15),(R Z4791 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u32 Z1609 32),Z5998,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2582,Z7057,Z2582,Z2582⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3875,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1087,Z5223,Z1087,Z1087⟩,⟨(R u117 Z1914 117),Z6286,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2788 117),Z7463,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4233,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,Z5552,Z1296,Z1296⟩,⟨Z2199,Z6534,Z2199,Z2199⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z654,Z4648,Z654,Z654⟩,⟨Z1498,Z5800,Z1498,Z1498⟩,⟨(R u106 Z2386 106),Z6782,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3380⟩,⟨⟨Z882,(R Z4850 u78 78),Z882,Z882⟩,⟨(R u32 Z1627 32),Z6048,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2647,Z7128,Z2647,Z2647⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z897,(R Z4856 u78 78),Z897,Z897⟩,⟨(R u65 Z1698 65),Z6064,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,(R Z7139 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z186 1),Z3880,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1100,Z5232,Z1100,Z1100⟩,⟨Z1929,Z6308,Z1929,Z1929⟩,⟨(R u53 Z2820 53),Z7493,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4250,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1310,Z5563,Z1310,Z1310⟩,⟨(R u111 Z2220 111),(R Z6546 u104 104),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3072⟩,⟨⟨Z659,Z4662,Z659,Z659⟩,⟨(R u32 Z1503 32),Z5810,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u111 Z2430 111),Z6789,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z950,(R Z4888 u78 78),Z950,Z950⟩,⟨Z1765,Z6126,Z1765,Z1765⟩,⟨(R u120 Z2709 120),Z7303,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z249,(R Z4002 u78 78),Z249,Z249⟩,⟨Z1129,Z5292,Z1129,Z1129⟩,⟨Z1975,Z6350,Z1975,Z1975⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z7644,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4394,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1370 91),Z5660,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2268 u42 42),Z6610,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z677,Z4701,Z677,Z677⟩,⟨Z1519,Z5842,Z1519,Z1519⟩,⟨Z2465,(R Z6850 u104 104),Z2465,Z2465⟩,Z3456⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3776,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),Z5109,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z6178,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),Z7403,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4032 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1180,Z5368,Z1180,Z1180⟩,⟨(R Z2056 u56 56),(R Z6426 u104 104),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2939 121),Z7734,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4508,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,Z5706,Z1394,Z1394⟩,⟨(R Z2319 u47 47),Z6682,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4756 u78 78),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1568,Z5954,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6950,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3514⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),Z5176,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,Z6250,Z1871,Z1871⟩,⟨(R u53 Z2761 53),Z7446,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4170,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1245 57),Z5411,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2177 106),Z6496,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z620 u15 15),Z4601,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1471,Z5742,Z1471,Z1471⟩,⟨Z2362,Z6764,Z2362,Z2362⟩,Z3339⟩,⟨⟨Z833,(R Z4823 u78 78),Z833,Z833⟩,⟨(R u32 Z1614 32),Z6010,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2599,Z7069,Z2599,Z2599⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,(R Z4873 u78 78),Z905,Z905⟩,⟨Z1712,(R Z6078 u104 104),Z1712,Z1712⟩,⟨Z2669,Z7193,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z207 65),Z3884,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1105,Z5251,Z1105,Z1105⟩,⟨Z1937,Z6316,Z1937,Z1937⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7522,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z440,Z4282,Z440,Z440⟩,⟨Z1320,Z5567,Z1320,Z1320⟩,⟨Z2225,Z6554,Z2225,Z2225⟩,Z3088⟩,⟨⟨Z663,Z4669,Z663,Z663⟩,⟨Z1507,Z5820,Z1507,Z1507⟩,⟨(R u111 Z2435 111),Z6798,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3417⟩⟩,⟨⟨⟨Z35,Z3727,Z35,Z35⟩,⟨(R u91 Z961 91),(R Z4896 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1787,Z6138,Z1787,Z1787⟩,⟨(R u53 Z2722 53),Z7349,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z257,(R Z4013 u78 78),Z257,Z257⟩,⟨Z1146,Z5297,Z1146,Z1146⟩,⟨(R Z1998 u47 47),Z6366,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2917 57),Z7648,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4400,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1375 91),Z5678,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2278,(R Z6630 u104 104),Z2278,Z2278⟩,Z3158⟩,⟨⟨(R u79 Z734 79),Z4706,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1535,Z5850,Z1535,Z1535⟩,⟨Z2469,(R Z6869 u104 104),Z2469,Z2469⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3783,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),Z5137,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z6206,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),Z7415,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4044 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u32 Z1187 32),Z5389,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6450,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2943 121),(R Z7754 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4520,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1422 91),Z5723,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u111 Z2323 111),Z6723,(R u111 Z2323 111),(R u111 Z2323 111)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z4766 u78 78),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u79 Z1593 79),Z5970,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7002,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3840,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),Z5185,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),Z6262,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7453,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z372 68),Z4188,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),Z5530,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6508,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u79 Z639 79),Z4620,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1478,Z5752,Z1478,Z1478⟩,⟨(R u106 Z2375 106),Z6769,(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3353⟩,⟨⟨(R u65 Z854 65),(R Z4841 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6030,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R Z2611 u122 122),Z7073,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z914,(R Z4877 u78 78),Z914,Z914⟩,⟨(R Z1736 u42 42),Z6088,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2692 u56 56),Z7253,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u65 Z214 65),Z3966,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1116,Z5266,Z1116,Z1116⟩,⟨Z1949,Z6324,Z1949,Z1949⟩,⟨(R u117 Z2844 117),Z7568,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z462 u42 42),Z4296,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1328,Z5575,Z1328,Z1328⟩,⟨Z2239,(R Z6580 u104 104),Z2239,Z2239⟩,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z667,Z4673,Z667,Z667⟩,⟨(R u32 Z1511 32),Z5827,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z6823 u104 104),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3735,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R Z4903 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,(R Z6148 u104 104),Z1803,Z1803⟩,⟨(R u53 Z2729 53),Z7358,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4021 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1158,Z5306,Z1158,Z1158⟩,⟨Z2022,(R Z6378 u104 104),Z2022,Z2022⟩,⟨(R u57 Z2926 57),Z7660,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4420,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1385 91),Z5686,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u106 Z2282 106),Z6638,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3204⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4725,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5856,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u64 Z2473 64),Z6893,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3789,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),Z5159,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),Z6216,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2749 117),Z7430,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4122,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u120 Z1215 120),Z5397,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 Z2128 121),Z6458,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),(R Z7782 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4545,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1430 91),Z5727,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2346,Z6735,Z2346,Z2346⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨(R u32 Z772 32),(R Z4782 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5990,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2579,Z7053,Z2579,Z2579⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3866,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),Z5192,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),Z6276,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2785 117),Z7457,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4226,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5539,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2191,Z6518,Z2191,Z2191⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z645,Z4629,Z645,Z645⟩,⟨Z1495,Z5796,Z1495,Z1495⟩,⟨(R u106 Z2380 106),Z6779,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3373⟩,⟨⟨Z875,(R Z4846 u78 78),Z875,Z875⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6042,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2635,Z7078,Z2635,Z2635⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R Z4883 u78 78),Z924,Z924⟩,⟨(R u106 Z1746 106),Z6110,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u120 Z2698 120),Z7297,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z228,(R Z3986 u78 78),Z228,Z228⟩,⟨Z1125,Z5284,Z1125,Z1125⟩,⟨(R Z1971 u104 104),Z6332,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 Z2892 120),Z7633,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u106 Z476 106),Z4310,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1338 u122 122),Z5584,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2252,Z6602,Z2252,Z2252⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z671,Z4689,Z671,Z671⟩,⟨(R u32 Z1515 32),Z5836,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z6842 u104 104),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3443⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3741,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),Z5074,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1816,Z6162,Z1816,Z1816⟩,⟨(R u53 Z2736 53),Z7398,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4026 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1176,Z5333,Z1176,Z1176⟩,⟨Z2052,Z6410,Z2052,Z2052⟩,⟨(R u121 Z2935 121),Z7697,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4490,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1390 91),Z5696,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2293,(R Z6656 u104 104),Z2293,Z2293⟩,(R Z3208 u128 128)⟩,⟨⟨(R u79 Z742 79),Z4731,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1553,Z5866,Z1553,Z1553⟩,⟨(R u111 Z2487 111),Z6935,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),Z5170,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),Z6236,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,Z7439,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z347 4),Z4162,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1229 u96 96),Z5402,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2167 106),Z6474,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u57 Z2955 57)⟩,⟨⟨Z595,Z4552,Z595,Z595⟩,⟨Z1447,Z5732,Z1447,Z1447⟩,⟨Z2352,Z6739,Z2352,Z2352⟩,Z3317⟩,⟨⟨(R u79 Z791 79),(R Z4792 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z6002,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2583,Z7058,Z2583,Z2583⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3876,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1088,Z5224,Z1088,Z1088⟩,⟨(R u117 Z1917 117),Z6294,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2789 117),(R Z7474 u104 104),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4245,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1299,Z5556,Z1299,Z1299⟩,⟨(R Z2210 u47 47),Z6536,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3052⟩,⟨⟨Z655,Z4649,Z655,Z655⟩,⟨Z1499,Z5801,Z1499,Z1499⟩,⟨Z2388,Z6783,Z2388,Z2388⟩,Z3382⟩,⟨⟨Z885,(R Z4851 u78 78),Z885,Z885⟩,⟨Z1659,Z6054,Z1659,Z1659⟩,⟨Z2648,(R Z7131 u104 104),Z2648,Z2648⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29730 ok29730)
