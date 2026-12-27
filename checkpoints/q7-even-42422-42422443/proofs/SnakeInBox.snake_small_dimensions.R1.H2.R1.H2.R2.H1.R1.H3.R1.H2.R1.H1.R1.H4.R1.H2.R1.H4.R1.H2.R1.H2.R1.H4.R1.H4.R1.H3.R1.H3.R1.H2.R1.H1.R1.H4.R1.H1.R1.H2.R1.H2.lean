import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s26156 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98961684070407) (lf 90117) (lf 90117)) (node (lf 7046832169) (lf 138555109113976) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 8559964867118130970636) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852433461) (lf 1153040265016705092) (lf 7852433461) (lf 7852433461))) (node (node (lf 1171471) (lf 1080950779504394270) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 1144040757645852768) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1126020317460381850) (lf 6936768483318561112078) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 16980484285)) (node (node (lf 50031738740763) (lf 102266661453876) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819259559) (lf 1044959918186889238) (lf 12819259559) (lf 12819259559)) (node (lf 66527500755045) (lf 8560009908611962896406) (lf 66527500755045) (lf 66527500755045)) (lf 3244321)) (node (node (lf 105014166282391) (lf 9298185936127558189114) (lf 105014166282391) (lf 105014166282391)) (node (lf 17114325167) (lf 1044959919931719728) (lf 17114325167) (lf 17114325167)) (node (lf 8523735119) (lf 6936768495413189017636) (lf 8523735119) (lf 8523735119)) (lf 3211609))) (node (node (node (lf 1335443) (lf 16107044869) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 9150621000632472748108) (lf 12550758539) (lf 12550758539)) (node (lf 5839167571) (lf 7674593209172499939340) (lf 5839167571) (lf 5839167571)) (lf 16712130775)) (node (node (lf 3288473613) (lf 112161729380396) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1022421578413490188) (lf 1466419) (lf 1466419)) (node (lf 8523571287) (lf 8560226076996030562318) (lf 8523571287) (lf 8523571287)) (lf 141304291885304)) (node (node (lf 120409073901723) (lf 1035926877187457076) (lf 120409073901723) (lf 120409073901723)) (node (lf 11511308765289616048152) (lf 140754333941786) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117024664621465828) (lf 7674566195271317061658) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3408175)) (node (node (lf 1297089471455674384) (lf 14630469710) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 125907840311491) (lf 936852083230507068) (lf 125907840311491) (lf 125907840311491)) (node (lf 13577312604388730732592) (lf 8560081975002093977638) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3457383))) (node (node (node (lf 335877) (lf 7895990176750040891422) (lf 335877) (lf 335877)) (node (lf 103915728511117) (lf 138546787385422) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973401623) (lf 5682263785514463297550) (lf 5973401623) (lf 5973401623)) (lf 136905775325369)) (node (node (lf 12013756563) (lf 9371909854331165917228) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286613) (lf 1022420479036063758) (lf 33538930286613) (lf 33538930286613)) (node (lf 843875) (lf 7969714097152671875092) (lf 843875) (lf 843875)) (lf 3293449)) (node (node (lf 1319053) (lf 8486529193584326639668) (lf 1319053) (lf 1319053)) (node (lf 9224227824150620029082) (lf 1022408385884373028) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056395) (lf 6936714450018637217824) (lf 2056395) (lf 2056395)) (lf 3522875)) (node (node (lf 55528894308389) (lf 17046683732) (lf 55528894308389) (lf 55528894308389)) (node (lf 1777861) (lf 1044959921273897028) (lf 1777861) (lf 1777861)) (node (lf 974965) (lf 8560136023695180660784) (lf 974965) (lf 974965)) (lf 3359091))) (node (node (node (lf 10403045515) (lf 138549069316126) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 1144040757645852756) (lf 34637770711055) (lf 34637770711055)) (node (lf 66526426882133) (lf 7674539167076483022862) (lf 66526426882133) (lf 66526426882133)) (lf 1007707)) (node (node (lf 118208171532435) (lf 131953073193006) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702322458773) (lf 1022425976996937748) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003074085041039229124) (lf 5903651740395191353366) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227925)) (node (node (lf 2214846479) (lf 138550948364346) (lf 2214846479) (lf 2214846479)) (node (lf 139100905971885) (lf 1022421580158320678) (lf 139100905971885) (lf 139100905971885)) (node (lf 16175177933) (lf 7674692299359418548256) (lf 16175177933) (lf 16175177933)) (lf 3293511)) (node (node (lf 10846892702916925472774) (lf 16107044960) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1679437) (lf 140753059471464) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 8560172059089269456956) (lf 2023603) (lf 2023603)) (lf 3473789)))) (node (node (node (node (lf 286727) (lf 1116991671687872519) (lf 286727) (lf 286727)) (node (lf 3959791659) (lf 963882476215320652) (lf 3959791659) (lf 3959791659)) (node (lf 1712209) (lf 6789095450437302304780) (lf 1712209) (lf 1712209)) (lf 16980549861)) (node (node (lf 81605370723237347941498886) (lf 9371909846634584522782) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695672361) (lf 138001326563388) (lf 62125695672361) (lf 62125695672361)) (node (lf 16913219788) (lf 7674674275065304383502) (lf 16913219788) (lf 16913219788)) (lf 141304358953151)) (node (node (lf 10671579275) (lf 117659824472116) (lf 10671579275) (lf 10671579275)) (node (lf 16577454231) (lf 1022407285701640218) (lf 16577454231) (lf 16577454231)) (node (lf 66528037642341) (lf 1153018271696814102) (lf 66528037642341) (lf 66528037642341)) (lf 3178789)) (node (node (lf 105014032031887) (lf 13690896460) (lf 105014032031887) (lf 105014032031887)) (node (lf 4765294659) (lf 846777891659677752) (lf 4765294659) (lf 4765294659)) (node (lf 17114734831) (lf 6936804524210208047140) (lf 17114734831) (lf 17114734831)) (lf 3359067))) (node (node (node (lf 106501) (lf 17046683653) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 9372026965513663807564) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 1153018271025725452) (lf 14430134419) (lf 14430134419)) (lf 2089207)) (node (node (lf 5436219409) (lf 119858310889516) (lf 5436219409) (lf 5436219409)) (node (lf 3959840787) (lf 1022435872064864268) (lf 3959840787) (lf 3959840787)) (node (lf 8523571231) (lf 5682272796012252938260) (lf 8523571231) (lf 8523571231)) (lf 3162371)) (node (node (lf 10805797005) (lf 8043744285419708792884) (lf 10805797005) (lf 10805797005)) (node (lf 34638710399019) (lf 1022418281220735008) (lf 34638710399019) (lf 34638710399019)) (node (lf 909355) (lf 1153018271965249562) (lf 909355) (lf 909355)) (lf 3309873)) (node (node (lf 1335331) (lf 16107044942) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 1044938474623098940) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507191877809) (lf 7969840207837843128358) (lf 132507191877809) (lf 132507191877809)) (lf 3309929))) (node (node (node (lf 9740061028098951397380) (lf 102265185058846) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 130304812884133) (lf 1135033558256894030) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311441649815) (lf 5903633721598635327502) (lf 119311441649815) (lf 119311441649815)) (lf 136905641238713)) (node (node (lf 10182836929063844724740) (lf 8855473077860397006892) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 1022431474152505358) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1892579) (lf 8560027921910960783380) (lf 1892579) (lf 1892579)) (lf 3244301)) (node (node (lf 1548437) (lf 9150620987438333214772) (lf 1548437) (lf 1548437)) (node (lf 1548349) (lf 1022420480512458788) (lf 1548349) (lf 1548349)) (node (lf 7584194661) (lf 7674593220167616217120) (lf 7584194661) (lf 7584194661)) (lf 3350935)) (node (node (lf 88255274414891845003001860) (lf 131955757547606) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1908953) (lf 1022435875957178438) (lf 1908953) (lf 1908953)) (node (lf 974931) (lf 7674737344151785357360) (lf 974931) (lf 974931)) (lf 3252619))) (node (node (node (lf 13624369291) (lf 8486421095098641645598) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155307) (lf 9371927891819419615318) (lf 105015240155307) (lf 105015240155307)) (node (lf 12691792317210438565912) (lf 6493974567954688507918) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 2056411)) (node (node (lf 1677910037) (lf 918829986730311726) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 140752723279892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003074083391570215076) (lf 7010456384819777716246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162391)) (node (node (lf 2080595991) (lf 8855355991966666555450) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 1022435873809694758) (lf 1564735) (lf 1564735)) (node (lf 15906676909) (lf 7674701306558673305632) (lf 15906676909) (lf 15906676909)) (lf 3457357)) (node (node (lf 10847144907794593103878) (lf 126459138850916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12248998395249496195084) (lf 6936615359831718608908) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1728691) (lf 1153030368875036732) (lf 1728691) (lf 1728691)) (lf 3383707)))) (node (node (node (node (lf 548875) (lf 638983) (lf 548875) (lf 548875)) (node (lf 11745468587) (lf 1035940071327039564) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192781) (lf 6125039685380314759180) (lf 62128917192781) (lf 62128917192781)) (lf 8523817079)) (node (node (lf 11678113930) (lf 1080950779504492574) (lf 11678113930) (lf 11678113930)) (node (lf 11216124826914795094032) (lf 1022401787203895308) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6510305311) (lf 7969840194643703595022) (lf 6510305311) (lf 6510305311)) (lf 1153061709118619838)) (node (node (lf 14698111123) (lf 126455917625396) (lf 14698111123) (lf 14698111123)) (node (lf 1107989974287270038) (lf 1022420479841370138) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 13282196226605860044840) (lf 7674692293861860409366) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3309861)) (node (node (lf 855771900802187414) (lf 125358016593996) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14161633475) (lf 1022431476971077688) (lf 14161633475) (lf 14161633475)) (node (lf 17114718383) (lf 7674692301558441803812) (lf 17114718383) (lf 17114718383)) (lf 3514795))) (node (node (node (lf 122887) (lf 125351037239303) (lf 122887) (lf 122887)) (node (lf 97318390292645) (lf 1035945568885194830) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734814781461) (lf 7010609501709550452748) (lf 46734814781461) (lf 46734814781461)) (lf 2039929)) (node (node (lf 1812127763) (lf 138550008840236) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 1022399588314824718) (lf 12148170899) (lf 12148170899)) (node (lf 8523472927) (lf 7969669061156398088212) (lf 8523472927) (lf 8523472927)) (lf 3326211)) (node (node (lf 1269909) (lf 981883681256456244) (lf 1269909) (lf 1269909)) (node (lf 34638576050203) (lf 1130507970812559392) (lf 34638576050203) (lf 34638576050203)) (node (lf 2056429) (lf 7969840201240773361690) (lf 2056429) (lf 2056429)) (lf 3211577)) (node (node (lf 11208532131) (lf 14362001492) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854511622) (lf 140754334220348) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 132507057660081) (lf 6936804530807277813808) (lf 132507057660081) (lf 132507057660081)) (lf 3457387))) (node (node (node (lf 2885787659) (lf 10603888670) (lf 2885787659) (lf 2885787659)) (node (lf 8707655931444491223180) (lf 119853210615892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1108004270019068102) (lf 6936651389728249266190) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 141303956054201)) (node (node (lf 12147925139) (lf 112161863598126) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995749) (lf 1022405086275698708) (lf 103915996995749) (lf 103915996995749)) (node (lf 57731139018789) (lf 8560117993903508357140) (lf 57731139018789) (lf 57731139018789)) (lf 3162383)) (node (node (lf 18144022454295) (lf 12482936890) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570810925) (lf 1022431475628900388) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389501029) (lf 7674638256163890004000) (lf 8389501029) (lf 8389501029)) (lf 3227973)) (node (node (lf 125906229502117) (lf 125358956118106) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107537483) (lf 1044959922079203408) (lf 6107537483) (lf 6107537483)) (node (lf 111830139851395718072385586) (lf 1153040263674527792) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3449251))) (node (node (node (lf 9887652990688889487364) (lf 981871586225799198) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403519221927) (lf 1144031961552781398) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711885015) (lf 7674566188674247294990) (lf 16711885015) (lf 16711885015)) (lf 14020088513050675347516)) (node (node (lf 2214797333) (lf 963865983540903982) (lf 2214797333) (lf 2214797333)) (node (lf 12416606375) (lf 1022408384944848918) (lf 12416606375) (lf 12416606375)) (node (lf 108203214782563297027211302) (lf 1153006177068728342) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3293463)) (node (node (lf 34636696838159) (lf 102261024522298) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216607263) (lf 846773493613166640) (lf 69823216607263) (lf 69823216607263)) (node (lf 1957999) (lf 8560172043696106668064) (lf 1957999) (lf 1957999)) (lf 3244369)) (node (node (lf 2751782949) (lf 139653278580836) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 6936642381429482881036) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121131109) (lf 8560262131081817030716) (lf 8121131109) (lf 8121131109)) (lf 10603446277)))) (node (node (node (node (lf 77978150488493595035746308) (lf 786437) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 8855464088253328293964) (lf 11745452195) (lf 11745452195)) (node (lf 12396716473473078771728) (lf 6789140486433576091660) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 8523800663)) (node (node (lf 2214731791) (lf 9150611968144450551838) (lf 2214731791) (lf 2214731791)) (node (lf 131953275027628) (lf 1022413881831981068) (lf 131953275027628) (lf 131953275027628)) (node (lf 8523620431) (lf 1153025967741452302) (lf 8523620431) (lf 8523620431)) (lf 141304359002353)) (node (node (lf 102815008776339) (lf 918833285265195060) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 1022431474957811738) (lf 1515577) (lf 1515577)) (node (lf 136905372803303) (lf 1153049058022850582) (lf 136905372803303) (lf 136905372803303)) (lf 3309863)) (node (node (lf 1318945) (lf 138552156323916) (lf 1318945) (lf 1318945)) (node (lf 11953868503918561476612) (lf 855787289937690684) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13577312605488510992464) (lf 1153035864822644772) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3457381))) (node (node (node (lf 57349) (lf 94568603549726) (lf 57349) (lf 57349)) (node (lf 95119232770189) (lf 119853210615886) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308434414017740820) (lf 1153024868095590412) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 13872496543863466033208)) (node (node (lf 14161191059) (lf 94564443078700) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 1022408384407977998) (lf 12550824099) (lf 12550824099)) (node (lf 53332287299617) (lf 6493974571253223391252) (lf 53332287299617) (lf 53332287299617)) (lf 3178761)) (node (node (lf 10805747853) (lf 1035926877187604532) (lf 10805747853) (lf 10805747853)) (node (lf 94905178115550791936065562) (lf 1022435873407041568) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1958091) (lf 1153040262198132762) (lf 1958091) (lf 1958091)) (lf 3326265)) (node (node (lf 8338730055520019054755) (lf 15435874388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712327) (lf 1044959920871243838) (lf 1712327) (lf 1712327)) (node (lf 9445818464107210014928) (lf 7231970450385677025328) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3408241))) (node (node (node (lf 9597722763) (lf 125354929586206) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 1080989262411497556) (lf 1433647) (lf 1433647)) (node (lf 1108004270018969750) (lf 6051225688587089690638) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 9445854497302812229816)) (node (node (lf 84023517438318590189256710) (lf 119858445107246) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 1022418280415428628) (lf 101716973625493) (lf 101716973625493)) (node (lf 107598678076771388835266596) (lf 1153024868632461332) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293455)) (node (node (lf 18144022421519) (lf 125356808634426) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685107381) (lf 1022413883576811558) (lf 12685107381) (lf 12685107381)) (node (lf 8389500973) (lf 6936804522011184791584) (lf 8389500973) (lf 8389500973)) (lf 3162439)) (node (node (lf 1026919682631049378) (lf 138553095848026) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13758980235) (lf 140754334384208) (lf 13758980235) (lf 13758980235)) (node (lf 2007251) (lf 7969930289725995352120) (lf 2007251) (lf 2007251)) (lf 3375485))) (node (node (node (lf 9887797121270329483268) (lf 1080950779504345118) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015105872015) (lf 1035953265466703968) (lf 105015105872015) (lf 105015105872015)) (node (lf 12765696388194831515674) (lf 1153011674090078222) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1711436585663037500)) (node (node (lf 5972959257) (lf 95663954755630) (lf 5972959257) (lf 5972959257)) (node (lf 16577454265) (lf 1022424877619511318) (lf 16577454265) (lf 16577454265)) (node (lf 9076843046387410583718) (lf 6936696430122569564182) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244315)) (node (node (lf 88521357615255) (lf 981886979791339578) (lf 88521357615255) (lf 88521357615255)) (node (lf 105015911243935) (lf 1022425978875985968) (lf 105015911243935) (lf 105015911243935)) (node (lf 7584210991) (lf 1153040262600785952) (lf 7584210991) (lf 7584210991)) (lf 3424597)) (node (node (lf 3288670245) (lf 139653412798566) (lf 3288670245) (lf 3288670245)) (node (lf 15906480325) (lf 5903633720499123699724) (lf 15906480325) (lf 15906480325)) (node (lf 8389566549) (lf 7969930293024530235454) (lf 8389566549) (lf 8389566549)) (lf 94564442800135))))) (node (node (node (node (node (lf 548869) (lf 98962489376775) (lf 548869) (lf 548869)) (node (lf 7046897705) (lf 139654620758136) (lf 7046897705) (lf 7046897705)) (node (lf 5436465167) (lf 5903651734897633214476) (lf 5436465167) (lf 5436465167)) (node (lf 16980582645) (lf 1153035867104346182) (lf 16980582645) (lf 16980582645))) (node (node (lf 43433863667727) (lf 8043744273325080887326) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 1144052852273938528) (lf 1450033) (lf 1450033)) (node (lf 1794253) (lf 7305703364793423233038) (lf 1794253) (lf 1794253)) (lf 9445872513900345131196)) (node (node (lf 10404224882845061103626) (lf 112162266251316) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12819259543) (lf 140752723296278) (lf 12819259543) (lf 12819259543)) (node (lf 57731273498665) (lf 1153009475603660822) (lf 57731273498665) (lf 57731273498665)) (lf 3277089)) (node (node (lf 105014166282383) (lf 9372026955618059157562) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325151) (lf 140749300326448) (lf 17114325151) (lf 17114325151)) (node (lf 8523735087) (lf 7969786163542802956324) (lf 8523735087) (lf 8523735087)) (lf 3227993))) (node (node (node (lf 1597587) (lf 16643981317) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 9371981929517390020684) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 6936768482219049484300) (lf 6107603027) (lf 6107603027)) (lf 2040055)) (node (node (lf 5435957261) (lf 11543363628) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 1022424876948422668) (lf 3959857203) (lf 3959857203)) (node (lf 6107619359) (lf 1153035863346249742) (lf 6107619359) (lf 6107619359)) (lf 141304291885296)) (node (node (lf 120409073868947) (lf 1116991671688085556) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622837) (lf 1022407286104293408) (lf 16711622837) (lf 16711622837)) (node (lf 909421) (lf 8560009910810986151962) (lf 909421) (lf 909421)) (lf 3457327)) (node (node (lf 10625756950164884619280) (lf 786510) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15369609413) (lf 1022431477239513148) (lf 15369609413) (lf 15369609413)) (node (lf 141303419363561) (lf 1153018272770555942) (lf 141303419363561) (lf 141303419363561)) (lf 3178857))) (node (node (node (lf 204817) (lf 9297942726354516951070) (lf 204817) (lf 204817)) (node (lf 130304812916909) (lf 139646433230926) (lf 130304812916909) (lf 130304812916909)) (node (lf 48934106488855) (lf 7674512145478718750734) (lf 48934106488855) (lf 48934106488855)) (lf 141303956283609)) (node (node (lf 14161240211) (lf 981879283209945132) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 1022421578547707918) (lf 31339638464533) (lf 31339638464533)) (node (lf 811075) (lf 8560009907512451268628) (lf 811075) (lf 811075)) (lf 3326217)) (node (node (lf 1548449) (lf 8855464075059188760628) (lf 1548449) (lf 1548449)) (node (lf 9224227824150619963546) (lf 1022413883442593828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1663147) (lf 7231862355198526914592) (lf 1663147) (lf 1663147)) (lf 3244349)) (node (node (lf 55528894341157) (lf 119861129461846) (lf 55528894341157) (lf 55528894341157)) (node (lf 1908933) (lf 140752723673156) (lf 1908933) (lf 1908933)) (node (lf 958563) (lf 1153024870511509552) (lf 958563) (lf 958563)) (lf 3391859))) (node (node (node (lf 11476787339) (lf 139648580960286) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 1117024657037197396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 66526963769431) (lf 8559982882616152113166) (lf 66526963769431) (lf 66526963769431)) (lf 1007675)) (node (node (lf 14429642899) (lf 136351119769646) (lf 14429642899) (lf 14429642899)) (node (lf 6936804533563976614036) (lf 1022431474555158548) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003074085041039229092) (lf 6125012669280108625942) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277077)) (node (node (lf 4228128799) (lf 139650460008506) (lf 4228128799) (lf 4228128799)) (node (lf 16980091061) (lf 1022424878693253158) (lf 16980091061) (lf 16980091061)) (node (lf 16175177901) (lf 7969840204539308245024) (lf 16175177901) (lf 16175177901)) (lf 3342663)) (node (node (lf 88859811084653856798556166) (lf 16643981408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 5682236762817187397644) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056419) (lf 1153029269363392572) (lf 2056419) (lf 2056419)) (lf 3506557)))) (node (node (node (node (lf 548871) (lf 13690830853) (lf 548871) (lf 548871)) (node (lf 3154468899) (lf 1026932871938031692) (lf 3154468899) (lf 3154468899)) (node (lf 53331750412365) (lf 7305604284502109274124) (lf 53331750412365) (lf 53331750412365)) (lf 16980549813)) (node (node (lf 81605370723245044590043142) (lf 981871586628550686) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 62125695672337) (lf 1022395190134030348) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510305367) (lf 1153022669206519822) (lf 6510305367) (lf 6510305367)) (lf 141304358887615)) (node (node (lf 12550660251) (lf 119858847760436) (lf 12550660251) (lf 12550660251)) (node (lf 16577257623) (lf 1022408385213284378) (lf 16577257623) (lf 16577257623)) (node (lf 62129454227497) (lf 7674674279463350894614) (lf 62129454227497) (lf 62129454227497)) (lf 3195173)) (node (node (lf 105014031999119) (lf 117661435084876) (lf 105014031999119) (lf 105014031999119)) (node (lf 5570650179) (lf 1022420481854636088) (lf 5570650179) (lf 5570650179)) (node (lf 16175194287) (lf 7674674287159932289060) (lf 16175194287) (lf 16175194287)) (lf 3473755))) (node (node (node (lf 172037) (lf 17046683655) (lf 172037) (lf 172037)) (node (lf 33538393350157) (lf 6443139150) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698569923) (lf 7231952416195958210572) (lf 14698569923) (lf 14698569923)) (lf 16577781975)) (node (node (lf 1204243) (lf 11543511084) (lf 1204243) (lf 1204243)) (node (lf 1482931) (lf 1044959917515800588) (lf 1482931) (lf 1482931)) (node (lf 8523538511) (lf 5903633724897170210836) (lf 8523538511) (lf 8523538511)) (lf 3195139)) (node (node (lf 1319067) (lf 963869282746941492) (lf 1319067) (lf 1319067)) (node (lf 34638710399003) (lf 846764697520144416) (lf 34638710399003) (lf 34638710399003)) (node (lf 109412288176133264657432618) (lf 7674674281662374150170) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375413)) (node (node (lf 2617548835) (lf 16643981390) (lf 2617548835) (lf 2617548835)) (node (lf 12027664488512300269574) (lf 1044959920737026108) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 141303419347177) (lf 1153024869840420902) (lf 141303419347177) (lf 141303419347177)) (lf 3342697))) (node (node (node (lf 1138699) (lf 9297996769550045495326) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 1144040757645852750) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804250415255) (lf 6124994650483552600078) (lf 135804250415255) (lf 135804250415255)) (lf 136905641107641)) (node (node (lf 10182981044251920580612) (lf 9150620983040286703660) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93091568025198314593222676) (lf 1022435872199081998) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1859779) (lf 6936768486617095995412) (lf 1859779) (lf 1859779)) (lf 3260685)) (node (node (lf 1548429) (lf 9150666023434607001652) (lf 1548429) (lf 1548429)) (node (lf 33539064504365) (lf 1022421580024102948) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389533805) (lf 8560036935707285307424) (lf 8389533805) (lf 8389533805)) (lf 3547567)) (node (node (lf 88255274414894044227608580) (lf 138552827412566) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1044953874766020804) (lf 1044959921408114758) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 974899) (lf 1153030368069730352) (lf 974899) (lf 974899)) (lf 3375481))) (node (node (node (lf 7453250302387237781643) (lf 9298077834343338311710) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 1035945568885276758) (lf 97318524510351) (lf 97318524510351)) (node (lf 12691900403601495457816) (lf 6789122473134578204686) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 2056379)) (node (node (lf 2214797335) (lf 918829987132964910) (lf 2214797335) (lf 2214797335)) (node (lf 9002857884217955877012) (lf 1022401787874983958) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 57731273252903) (lf 7231817313704694988822) (lf 57731273252903) (lf 57731273252903)) (lf 3211543)) (node (node (lf 34636696870927) (lf 981886979388588090) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638576082975) (lf 1044959919260631078) (lf 34638576082975) (lf 34638576082975)) (node (lf 16980484301) (lf 7969849211738563002400) (lf 16980484301) (lf 16980484301)) (lf 3490125)) (node (node (lf 11745419427) (lf 131956697071716) (lf 11745419427) (lf 11745419427)) (node (lf 12249124497688531386380) (lf 7674485122781442850828) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9224480056518695862450) (lf 7969930291925018607676) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3408255)))) (node (node (node (node (lf 286739) (lf 688133) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 8855401037858544992332) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192721) (lf 6493974566855176880140) (lf 62128917192721) (lf 62128917192721)) (lf 8121147495)) (node (node (lf 11678236815) (lf 1134993975838244894) (lf 11678236815) (lf 11678236815)) (node (lf 11216124826914660876304) (lf 1022405085738827788) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6510272591) (lf 1153024868229808142) (lf 6510272591) (lf 6510272591)) (lf 1153061709118554302)) (node (node (lf 12550627467) (lf 131953475846196) (lf 12550627467) (lf 12550627467)) (node (lf 1107986675349635222) (lf 1130507970409906202) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 13282196226605860028456) (lf 7969840199041750106134) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3162407)) (node (node (lf 855771900802187406) (lf 126457528238156) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8338874188302428700867) (lf 1022435875017654328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974385) (lf 7969840206738331500580) (lf 1974385) (lf 1974385)) (lf 3375461))) (node (node (node (lf 188423) (lf 126450683084807) (lf 188423) (lf 188423)) (node (lf 103915728511147) (lf 1080981565829988430) (lf 103915728511147) (lf 103915728511147)) (node (lf 48933972254741) (lf 7674692288364302270476) (lf 48933972254741) (lf 48933972254741)) (lf 66527500640313)) (node (node (lf 10134659219) (lf 139649520484396) (lf 10134659219) (lf 10134659219)) (node (lf 1532083) (lf 1022401787338113038) (lf 1532083) (lf 1532083)) (node (lf 6510288977) (lf 5903651739295679725588) (lf 6510288977) (lf 6510288977)) (lf 3416479)) (node (node (lf 12684845197) (lf 8412697181293080428596) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124558541550665770) (lf 1022424878290599968) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1941707) (lf 1153024869035114522) (lf 1941707) (lf 1941707)) (lf 3227961)) (node (node (lf 11476967587) (lf 14630469716) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 1022424880303865918) (lf 127008023044291) (lf 127008023044291)) (node (lf 141303419314385) (lf 8560118009296671146032) (lf 141303419314385) (lf 141303419314385)) (lf 3506539))) (node (node (node (lf 5033271307) (lf 117658348077086) (lf 5033271307) (lf 5033271307)) (node (lf 8707709976289488486540) (lf 125351037239380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 972895731106496662) (lf 7674521152677973508110) (lf 972895731106496662) (lf 972895731106496662)) (lf 136904835801273)) (node (node (lf 12080816274) (lf 11677581358) (lf 12080816274) (lf 12080816274)) (node (lf 99517816152213) (lf 1022407285298987028) (lf 99517816152213) (lf 99517816152213)) (node (lf 107598678076773038304280644) (lf 7674692292762348781588) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211535)) (node (node (lf 18144022454287) (lf 117660227125306) (lf 18144022454287) (lf 18144022454287)) (node (lf 11658900734477227950124) (lf 1022435873675477028) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7315693645) (lf 7969786161343779700768) (lf 7315693645) (lf 7315693645)) (lf 3260741)) (node (node (lf 98967590576290) (lf 126458467762266) (lf 98967590576290) (lf 98967590576290)) (node (lf 6107553867) (lf 140751447810128) (lf 6107553867) (lf 6107553867)) (node (lf 2023669) (lf 7674692312553558081592) (lf 2023669) (lf 2023669)) (lf 3473785))) (node (node (node (lf 9887797105876965343236) (lf 86867861684254) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155279) (lf 9150611998930776129622) (lf 105015240155279) (lf 105015240155279)) (node (lf 16644776150) (lf 1153009475066789902) (lf 16644776150) (lf 16644776150)) (lf 1711436586065756220)) (node (node (lf 3825410069) (lf 95663954706478) (lf 3825410069) (lf 3825410069)) (node (lf 12416606359) (lf 1022413882503069718) (lf 12416606359) (lf 12416606359)) (node (lf 131407277777063) (lf 6125039690877872898070) (lf 131407277777063) (lf 131407277777063)) (lf 3326231)) (node (node (lf 2080563215) (lf 1026922976333430842) (lf 2080563215) (lf 2080563215)) (node (lf 12819325103) (lf 1022420481317765168) (lf 12819325103) (lf 12819325103)) (node (lf 7584211047) (lf 7674737335355692335136) (lf 7584211047) (lf 7584211047)) (lf 3260753)) (node (node (lf 3288670247) (lf 131956831289446) (lf 3288670247) (lf 3288670247)) (node (lf 15906513101) (lf 7231790286609372577804) (lf 15906513101) (lf 15906513101)) (node (lf 8121131093) (lf 1153040264479834172) (lf 8121131093) (lf 8121131093)) (lf 10603446279)))) (node (node (node (node (lf 1204363) (lf 15301640197) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 9150611993433217990732) (lf 12550791339) (lf 12550791339)) (node (lf 12396716473473078755344) (lf 7674584201973245181964) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 7986798679)) (node (node (lf 3288473615) (lf 98967589650476) (lf 3288473615) (lf 3288473615)) (node (lf 131953275027628) (lf 1022418279878557708) (lf 131953275027628) (lf 131953275027628)) (node (lf 6510207007) (lf 1153029266276384782) (lf 6510207007) (lf 6510207007)) (lf 141304358969585)) (node (node (lf 120407194820755) (lf 918833286473154612) (lf 120407194820755) (lf 120407194820755)) (node (lf 1405154423310975000) (lf 1022435873004388378) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136905372803301) (lf 6493974574551758274586) (lf 136905372803301) (lf 136905372803301)) (lf 3326247)) (node (node (lf 1297054836638023696) (lf 139651667968076) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 11953940561512599404548) (lf 882808887701962812) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13577312605488510992432) (lf 6789194543922755797030) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3506533))) (node (node (node (lf 139271) (lf 774706003769131038) (lf 139271) (lf 139271)) (node (lf 103915728511141) (lf 1144034160575987790) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308436063486509076) (lf 7674728317161321299980) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 141303956299993)) (node (node (lf 10403111059) (lf 963864884029325356) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 1022413881966198798) (lf 12550824083) (lf 12550824083)) (node (lf 1585320401054597152) (lf 6789122476433113088020) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211529)) (node (node (lf 12684894357) (lf 1080962874132398132) (lf 12684894357) (lf 12684894357)) (node (lf 94905178124557991190806554) (lf 1044959918857977888) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1958059) (lf 1153049058291286042) (lf 1958059) (lf 1958059)) (lf 3359035)) (node (node (lf 1351717) (lf 16107044948) (lf 1351717) (lf 1351717)) (node (lf 1777863) (lf 1022425980218163268) (lf 1777863) (lf 1777863)) (node (lf 9445818464107210014896) (lf 7305757426680649449520) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3441009))) (node (node (node (lf 10403029131) (lf 126454441230366) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 1117018059967332436) (lf 34637904994343) (lf 34637904994343)) (node (lf 1108003719927611542) (lf 6493947546356924235790) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9187586568371679461560)) (node (node (lf 10256777027746147745798) (lf 11677728814) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702591025317) (lf 846758100450377748) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705812644005) (lf 7674728321559367811092) (lf 134705812644005) (lf 134705812644005)) (lf 3326223)) (node (node (lf 34636831121431) (lf 126456320278586) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685107373) (lf 1022418281623388198) (lf 12685107373) (lf 12685107373)) (node (lf 7315497005) (lf 7674674284960909033504) (lf 7315497005) (lf 7315497005)) (lf 3211591)) (node (node (lf 125356406571173) (lf 139652607492186) (lf 125356406571173) (lf 125356406571173)) (node (lf 14698504387) (lf 1044959922616074328) (lf 14698504387) (lf 14698504387)) (node (lf 2007219) (lf 7231979464182001549372) (lf 2007219) (lf 2007219)) (lf 3391869))) (node (node (node (lf 11610988683) (lf 1134993975838097438) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959783715651750) (lf 1080989262411497568) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569931) (lf 6936723447322287325198) (lf 14698569931) (lf 14698569931)) (lf 17249050869)) (node (node (lf 5973155865) (lf 1080959575597514798) (lf 5973155865) (lf 5973155865)) (node (lf 12416508055) (lf 1022425977131155478) (lf 12416508055) (lf 12416508055)) (node (lf 9076870067985174806694) (lf 7010483406417541988374) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277083)) (node (node (lf 88521357615247) (lf 1080966172667281466) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551866543) (lf 1022431476434206768) (lf 140200551866543) (lf 140200551866543)) (node (lf 8523735143) (lf 1153049058693939232) (lf 8523735143) (lf 8523735143)) (lf 3473749)) (node (node (lf 3825541157) (lf 136355548954736) (lf 3825541157) (lf 3825541157)) (node (lf 13758931085) (lf 6493929530858903093260) (lf 13758931085) (lf 13758931085)) (node (lf 8389566517) (lf 1153035866567475262) (lf 8389566517) (lf 8389566517)) (lf 1080958476085460999))))) (node (node (node (node (node (lf 90119) (lf 1026919677798285319) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 139654889193596) (lf 1400875) (lf 1400875)) (node (lf 5302181903) (lf 6051225687487578062860) (lf 5302181903) (lf 5302181903)) (node (lf 16712114405) (lf 1153040265822011472) (lf 16712114405) (lf 16712114405))) (node (node (lf 81604190059559036492267526) (lf 963857188119035934) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62125695688749) (lf 9150621013826612281444) (lf 62125695688749) (lf 62125695688749)) (node (lf 2072795) (lf 7674638246268285353998) (lf 2072795) (lf 2072795)) (lf 2089087)) (node (node (lf 10404368998033136959498) (lf 12080234548) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12013854871) (lf 1022405086678351898) (lf 12013854871) (lf 12013854871)) (node (lf 66528037642343) (lf 7305658333195195957270) (lf 66528037642343) (lf 66528037642343)) (lf 3326241)) (node (node (lf 87421577519247) (lf 9372080998813587701818) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551768223) (lf 140752723509296) (lf 140200551768223) (lf 140200551768223)) (node (lf 7449731119) (lf 8560081973902582349860) (lf 7449731119) (lf 7449731119)) (lf 3277145))) (node (node (node (lf 1597603) (lf 16643981319) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 9150666036628746534988) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 7674638245168773726220) (lf 14698602707) (lf 14698602707)) (lf 17114783975)) (node (node (lf 3288604689) (lf 11543412780) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 1022425976460066828) (lf 3557187619) (lf 3557187619)) (node (lf 8523571279) (lf 1153040261392826382) (lf 8523571279) (lf 8523571279)) (lf 141304291852528)) (node (node (lf 8043618172539877081226) (lf 98962489638964) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16644513972) (lf 1022408385615937568) (lf 16644513972) (lf 16644513972)) (node (lf 893003) (lf 1153009475872096282) (lf 893003) (lf 893003)) (lf 3211569)) (node (node (lf 1297089471455625232) (lf 15301640270) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125358017388738) (lf 972880880249536572) (lf 125358017388738) (lf 125358017388738)) (node (lf 141303419363537) (lf 8560118003799113007142) (lf 141303419363537) (lf 141303419363537)) (lf 3211625))) (node (node (node (lf 335889) (lf 98966650126366) (lf 335889) (lf 335889)) (node (lf 130304007577741) (lf 1117018059967332430) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839052823) (lf 1153002877996924942) (lf 5839052823) (lf 5839052823)) (lf 141303956283577)) (node (node (lf 7748434236364146507923) (lf 9371927868729675431980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 1022424877082640398) (lf 33538661720085) (lf 33538661720085)) (node (lf 811043) (lf 7231862348601457147924) (lf 811043) (lf 811043)) (lf 3178765)) (node (node (lf 12684796045) (lf 9150611980239078457396) (lf 12684796045) (lf 12684796045)) (node (lf 9224218816401005428890) (lf 1022418281489170468) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224444023323630321834) (lf 7674584212968361459744) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3277117)) (node (node (lf 88253503491431971867082756) (lf 14362083414) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1777873) (lf 936857580788645958) (lf 1777873) (lf 1777873)) (node (lf 958515) (lf 1153025970023153712) (lf 958515) (lf 958515)) (lf 3424627))) (node (node (node (lf 13624270987) (lf 918821190637289502) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 1144046255204073556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 66526963769429) (lf 1153006176531857422) (lf 66526963769429) (lf 66526963769429)) (lf 2072827)) (node (node (lf 14429708439) (lf 138550143057966) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759972) (lf 1022435872601735188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8707908163813707907236) (lf 6493947550754970746902) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3293461)) (node (node (lf 17044242358287) (lf 918836583800078394) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091053) (lf 1022425978204897318) (lf 16980091053) (lf 16980091053)) (node (lf 16980484325) (lf 8560136014899087638560) (lf 16980484325) (lf 16980484325)) (lf 3375437)) (node (node (lf 10847144904496058220550) (lf 16912449632) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928551661581) (lf 5903597691702104670220) (lf 59928551661581) (lf 59928551661581)) (node (lf 1859795) (lf 7674737350748855124028) (lf 1859795) (lf 1859795)) (lf 3539325)))) (node (node (node (node (lf 155659) (lf 13690830855) (lf 155659) (lf 155659)) (node (lf 3959808043) (lf 1135019264605536332) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434573) (lf 7674539165976971395084) (lf 62127843434573) (lf 62127843434573)) (lf 16443547829)) (node (node (lf 95668115988618) (lf 9298140884738121613342) (lf 95668115988618) (lf 95668115988618)) (node (lf 11215841098488869093392) (lf 1022398488668962828) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510305359) (lf 7010609502809062080526) (lf 6510305359) (lf 6510305359)) (lf 1153061709118619886)) (node (node (lf 14698143899) (lf 12080382004) (lf 14698143899) (lf 14698143899)) (node (lf 855785096216887446) (lf 1022413882771505178) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66527500738601) (lf 7010609507207108591638) (lf 66527500738601) (lf 66527500738601)) (lf 3227941)) (node (node (lf 7010483411371519295630) (lf 119860458373196) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13624713411) (lf 1022424879901212728) (lf 13624713411) (lf 13624713411)) (node (lf 17114718439) (lf 8560118002699601379364) (lf 17114718439) (lf 17114718439)) (lf 3318163))) (node (node (node (lf 303109) (lf 112156629106695) (lf 303109) (lf 303109)) (node (lf 33538124849165) (lf 981902372551442510) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569875) (lf 7674674273965792755724) (lf 14698569875) (lf 14698569875)) (lf 2023655)) (node (node (lf 1543675923) (lf 125355869110316) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 140752723214348) (lf 12550840499) (lf 12550840499)) (node (lf 5839118367) (lf 6789077440436839301140) (lf 5839118367) (lf 5839118367)) (lf 3227907)) (node (node (lf 10403094669) (lf 8412679166894570913844) (lf 10403094669) (lf 10403094669)) (node (lf 33539064422427) (lf 1022420480244023328) (lf 33539064422427) (lf 33539064422427)) (node (lf 1958125) (lf 7010609509406131847194) (lf 1958125) (lf 1958125)) (lf 3424565)) (node (node (lf 2885984291) (lf 16912449614) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 140750105632828) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 141303419347153) (lf 7969930279830390702118) (lf 141303419347153) (lf 141303419347153)) (lf 3359083))) (node (node (node (lf 1006739467) (lf 112160789856286) (lf 1006739467) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 1144046255204073550) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 118211661586583) (lf 6493929531958414721038) (lf 118211661586583) (lf 118211661586583)) (lf 141303956185305)) (node (node (lf 83418980840614172431630340) (lf 98967723868206) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 1044959917650018318) (lf 101716973740197) (lf 101716973740197)) (node (lf 1859747) (lf 1153018271562596372) (lf 1859747) (lf 1859747)) (lf 3293453)) (node (node (lf 846764701211852940) (lf 112162668904506) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 68723570860085) (lf 1022424878559035428) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584194637) (lf 6789194540624220913696) (lf 7584194637) (lf 7584194637)) (lf 3178821)) (node (node (lf 99517413499043) (lf 139652339056726) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663051) (lf 972891875365814352) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 7969930285327948841008) (lf 811059) (lf 811059)) (lf 3408249))) (node (node (node (lf 1155085) (lf 86867056377886) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 1080981565830070358) (lf 105015240155303) (lf 105015240155303)) (node (lf 12691900407449987498008) (lf 6936696425724523053070) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 2072701)) (node (node (lf 3825410071) (lf 918829987938271278) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 1022405086409916438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 108203214782563847118798918) (lf 7674539171474529533974) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227927)) (node (node (lf 2080595983) (lf 102261024473146) (lf 2080595983) (lf 2080595983)) (node (lf 69823216705583) (lf 140752723427366) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980484269) (lf 1153025968949411872) (lf 16980484269) (lf 16980484269)) (lf 3457359)) (node (node (lf 15503581351) (lf 136354743648356) (lf 15503581351) (lf 15503581351)) (node (lf 12249124496039062568972) (lf 5682263784414951669772) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007157) (lf 8560226102284798001212) (lf 2007157) (lf 2007157)) (lf 3473791)))) (node (node (node (node (lf 548883) (lf 688135) (lf 548883) (lf 548883)) (node (lf 12550774955) (lf 1035940071327137868) (lf 12550774955) (lf 12550774955)) (node (lf 12396644407632502292496) (lf 6789122472035066576908) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8121147479)) (node (node (lf 95668115988618) (lf 1144001175227203614) (lf 95668115988618) (lf 95668115988618)) (node (lf 132503030849709) (lf 1022407284762116108) (lf 132503030849709) (lf 132503030849709)) (node (lf 8523620439) (lf 7305766415188206534670) (lf 8523620439) (lf 8523620439)) (lf 1148555360443678910)) (node (node (lf 14698111115) (lf 138550545711156) (lf 14698111115) (lf 14698111115)) (node (lf 1107989974287171734) (lf 1022424877887946778) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 132506789404901) (lf 1153024868766679062) (lf 132506789404901) (lf 132506789404901)) (lf 3211559)) (node (node (lf 855771900802154638) (lf 131955086458956) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1613893) (lf 1044959920468590648) (lf 1613893) (lf 1613893)) (node (lf 62129722499121) (lf 8560136017098110894116) (lf 62129722499121) (lf 62129722499121)) (lf 3391845))) (node (node (node (lf 319495) (lf 131948912312327) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1135024762163740750) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486623812) (lf 7969840193544191967244) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 13872496543863466164312)) (node (node (lf 10403094675) (lf 8412634126500250615852) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 1022405085873045518) (lf 1466531) (lf 1466531)) (node (lf 6510288929) (lf 7674539170375017906196) (lf 6510288929) (lf 6510288929)) (lf 3514795)) (node (node (lf 1269901) (lf 9371927873127721943092) (lf 1269901) (lf 1269901)) (node (lf 94905178124558541550665754) (lf 1022425977802244128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1941675) (lf 1153025968546758682) (lf 1941675) (lf 1941675)) (lf 3277113)) (node (node (lf 12013838499) (lf 786516) (lf 12013838499) (lf 12013838499)) (node (lf 126458200121538) (lf 1022431477373730878) (lf 126458200121538) (lf 126458200121538)) (node (lf 141303419314353) (lf 1153022671488221232) (lf 141303419314353) (lf 141303419314353)) (lf 3285391))) (node (node (node (lf 1812062219) (lf 119857371365406) (lf 1812062219) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 126450683084884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1108004270019068054) (lf 1153003977508569102) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 9445854497302812360920)) (node (node (lf 1237015) (lf 11677630510) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 1022408384810631188) (lf 103916265447589) (lf 103916265447589)) (node (lf 107598678076773038304280612) (lf 7969840197942238478356) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244303)) (node (node (lf 34636831121435) (lf 119859250413626) (lf 34636831121435) (lf 34636831121435)) (node (lf 1423205656064065580) (lf 1044959919126413348) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 7315693613) (lf 8560081971703559094304) (lf 7315693613) (lf 7315693613)) (lf 3293509)) (node (node (lf 125355869642914) (lf 131956025983066) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758980291) (lf 140752723771472) (lf 13758980291) (lf 13758980291)) (node (lf 2056437) (lf 8560136028093227171896) (lf 2056437) (lf 2056437)) (lf 3187075))) (node (node (node (lf 81000834017446539126980612) (lf 1026907583170592798) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458762415) (lf 1144034160576036954) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794139) (lf 7674584203072756809742) (lf 1794139) (lf 1794139)) (lf 1711436586065690684)) (node (node (lf 5972893717) (lf 1026916379263615022) (lf 5972893717) (lf 5972893717)) (node (lf 12819308711) (lf 846759199962005526) (lf 12819308711) (lf 12819308711)) (node (lf 9076870068535266394310) (lf 6493974572352735019030) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162395)) (node (node (lf 4228112407) (lf 8043744288718243676218) (lf 4228112407) (lf 4228112407)) (node (lf 12819325087) (lf 1130506872374657072) (lf 12819325087) (lf 12819325087)) (node (lf 8523751535) (lf 8560226086891635212320) (lf 8523751535) (lf 8523751535)) (lf 3342673)) (node (node (lf 3825541159) (lf 136354877866086) (lf 3825541159) (lf 3825541159)) (node (lf 14027432077) (lf 1153002877862707212) (lf 14027432077) (lf 14027432077)) (node (lf 8121131061) (lf 1153049060572987452) (lf 8121131061) (lf 8121131061)) (lf 86867861291015)))) (node (node (node (node (lf 1335435) (lf 15301640199) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 9298185946023162839116) (lf 11745452171) (lf 11745452171)) (node (lf 16174948557) (lf 7969732107153134878732) (lf 16174948557) (lf 16174948557)) (lf 17114800375)) (node (node (lf 5435957263) (lf 7527082324569524437036) (lf 5435957263) (lf 5435957263)) (node (lf 16107577518) (lf 846753702403866636) (lf 16107577518) (lf 16107577518)) (node (lf 8523620383) (lf 7674737325460087685134) (lf 8523620383) (lf 8523620383)) (lf 141304224751857)) (node (node (lf 102815008776331) (lf 98962489589812) (lf 102815008776331) (lf 102815008776331)) (node (lf 11511308765289616048152) (lf 1044959918455324698) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16712016101) (lf 6936696432321592819738) (lf 16712016101) (lf 16712016101)) (lf 3162411)) (node (node (lf 10625756950164884619280) (lf 688206) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11953940565910645915652) (lf 1022424880169648188) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 111225344864161882050265136) (lf 6936768496512700645414) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3359079))) (node (node (node (lf 204807) (lf 95668115193886) (lf 204807) (lf 204807)) (node (lf 97318390243469) (lf 126450683084878) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 8560226075896518934540) (lf 1761367) (lf 1761367)) (lf 141303956299961)) (node (node (lf 12013723795) (lf 8043744281021662281772) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 1022418280012775438) (lf 1482805) (lf 1482805)) (node (lf 1859683) (lf 6936696429023057936404) (lf 1859683) (lf 1859683)) (lf 3227913)) (node (node (lf 1319061) (lf 1135006070466150452) (lf 1319061) (lf 1319061)) (node (lf 105016045559987) (lf 140752723378208) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859787) (lf 6493992592248802672672) (lf 1859787) (lf 1859787)) (lf 3391803)) (node (node (lf 29140078338083) (lf 16643981396) (lf 29140078338083) (lf 29140078338083)) (node (lf 1908935) (lf 1022431477776384068) (lf 1908935) (lf 1908935)) (node (lf 8892402629997261095088) (lf 7674692308155511570480) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3457393))) (node (node (node (lf 11476770955) (lf 131951999451166) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 1080990361923141716) (lf 26941189316623) (lf 26941189316623)) (node (lf 1777753) (lf 7010456380421731205134) (lf 1777753) (lf 1777753)) (lf 1024123)) (node (node (lf 10256777031044749778950) (lf 125356003328046) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 134702591025301) (lf 1022420479438716948) (lf 134702591025301) (lf 134702591025301)) (node (lf 130307497435301) (lf 1153035863748902932) (lf 130307497435301) (lf 130307497435301)) (lf 3178773)) (node (node (lf 2214846487) (lf 131953878499386) (lf 2214846487) (lf 2214846487)) (node (lf 16980091067) (lf 846767996055027750) (lf 16980091067) (lf 16980091067)) (node (lf 16175177957) (lf 8560118000500578123808) (lf 16175177957) (lf 16175177957)) (lf 3227975)) (node (node (lf 1368103) (lf 15301640288) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 140751984681048) (lf 14698504331) (lf 14698504331)) (node (lf 2023651) (lf 8560145037491505184828) (lf 2023651) (lf 2023651)) (lf 3416479))) (node (node (node (lf 13758734477) (lf 1144001175227056158) (lf 13758734477) (lf 13758734477)) (node (lf 8781442908838841073806) (lf 1080990361923141728) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569883) (lf 7674593210272011567118) (lf 14698569883) (lf 14698569883)) (lf 141304224719037)) (node (node (lf 1269787) (lf 1135002771931267118) (lf 1269787) (lf 1269787)) (node (lf 16577405095) (lf 1022431474689376278) (lf 16577405095) (lf 16577405095)) (node (lf 1908841) (lf 7674566193072293806102) (lf 1908841) (lf 1908841)) (lf 3178785)) (node (node (lf 105014166282395) (lf 1135009369001033786) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551866527) (lf 936845487771353136) (lf 140200551866527) (lf 140200551866527)) (node (lf 7449927759) (lf 7674593222366639472676) (lf 7449927759) (lf 7449927759)) (lf 3490133)) (node (node (lf 7046766629) (lf 138554572243056) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 7674521151578461880332) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564565) (lf 1153040264614051902) (lf 7852564565) (lf 7852564565)) (lf 12080021509))))) (node (node (node (node (node (lf 155655) (lf 1035926877187244039) (lf 155655) (lf 155655)) (node (lf 3154485291) (lf 112155823816780) (lf 3154485291) (lf 3154485291)) (node (lf 100949364581849158054887438) (lf 6125012663782550487052) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16712114357) (lf 1153049061915164752) (lf 16712114357) (lf 16712114357))) (node (node (lf 81605370651179753903570950) (lf 8412679154799943008286) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 62125695688745) (lf 9150666049822886068324) (lf 62125695688745) (lf 62125695688745)) (node (lf 2072781) (lf 1153018271159943182) (lf 2072781) (lf 2072781)) (lf 14093884496544902529086)) (node (node (lf 10671579283) (lf 12080283700) (lf 10671579283) (lf 10671579283)) (node (lf 12819161239) (lf 1130491477735243802) (lf 12819161239) (lf 12819161239)) (node (lf 62129454243881) (lf 6936768487716607623190) (lf 62129454243881) (lf 62129454243881)) (lf 3522851)) (node (node (lf 105014032031895) (lf 13690847308) (lf 105014032031895) (lf 105014032031895)) (node (lf 1144019321196232862) (lf 140749300523056) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16175194343) (lf 1153018272636338212) (lf 16175194343) (lf 16175194343)) (lf 3342681))) (node (node (node (lf 106663500726410) (lf 16912449541) (lf 106663500726410) (lf 106663500726410)) (node (lf 33538393350181) (lf 9298239989218691383372) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134467) (lf 7969786150348663422988) (lf 14430134467) (lf 14430134467)) (lf 17114783959)) (node (node (lf 5436088337) (lf 117659287601196) (lf 5436088337) (lf 5436088337)) (node (lf 3557187603) (lf 1022431474018287628) (lf 3557187603) (lf 3557187603)) (node (lf 6107553823) (lf 1153049057485979662) (lf 6107553823) (lf 6107553823)) (lf 141304157634800)) (node (node (lf 10805797013) (lf 1026919677798547508) (lf 10805797013) (lf 10805797013)) (node (lf 1531963) (lf 1022413883174158368) (lf 1531963) (lf 1531963)) (node (lf 892971) (lf 6936768489915630878746) (lf 892971) (lf 892971)) (lf 3244337)) (node (node (lf 1319070) (lf 15435874382) (lf 1319070) (lf 1319070)) (node (lf 1630279) (lf 1022435875286089788) (lf 1630279) (lf 1630279)) (node (lf 141303419363505) (lf 7010609516003201613862) (lf 141303419363505) (lf 141303419363505)) (lf 3260777))) (node (node (node (lf 335897) (lf 8412526032412612132894) (lf 335897) (lf 335897)) (node (lf 103915460010125) (lf 1080990361923141710) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311441748119) (lf 5682272792713718054926) (lf 119311441748119) (lf 119311441748119)) (lf 136905641238745)) (node (node (lf 1220629) (lf 1144008871808598060) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 1022425976594284558) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1876195) (lf 7674584206371291693076) (lf 1876195) (lf 1876195)) (lf 3195149)) (node (node (lf 1220749) (lf 8855473082258443518004) (lf 1220749) (lf 1220749)) (node (lf 9224227823600260169882) (lf 846766896543399972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1941613) (lf 6789149504627947126816) (lf 1941613) (lf 1941613)) (lf 3309885)) (node (node (lf 88255274378863047984037892) (lf 126458199326806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1908945) (lf 1022431477910601798) (lf 1908945) (lf 1908945)) (node (lf 974947) (lf 1153029268558086192) (lf 974947) (lf 974947)) (lf 3473779))) (node (node (node (lf 11476885643) (lf 918821191039942686) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 981902372954128470) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332287332377) (lf 6125039686479826386958) (lf 53332287332377) (lf 53332287332377)) (lf 2089211)) (node (node (lf 117658348609682) (lf 139649654702126) (lf 117658348609682) (lf 117658348609682)) (node (lf 9002857885867424759956) (lf 1044959918052671508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003056068993060733092) (lf 6936669408524805292054) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326229)) (node (node (lf 34636696870935) (lf 918836585008037946) (lf 34636696870935) (lf 34636696870935)) (node (lf 1135011022429913260) (lf 1022431475763118118) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15906676941) (lf 1153024869437767712) (lf 15906676941) (lf 15906676941)) (lf 3391821)) (node (node (lf 10847144907794660253702) (lf 17046683744) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12249124497688531386436) (lf 6124958620587021942796) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859763) (lf 7969885255928744820796) (lf 1859763) (lf 1859763)) (lf 3359103)))) (node (node (node (node (lf 286731) (lf 638981) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 112156629172300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192783) (lf 6051252709085342334988) (lf 62128917192783) (lf 62128917192783)) (lf 1135043461982748852)) (node (node (lf 10604372106) (lf 9371927861033094037534) (lf 10604372106) (lf 10604372106)) (node (lf 11216124826914795126800) (lf 1022399588180606988) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8523620443) (lf 7674692289463813898254) (lf 8523620443) (lf 8523620443)) (lf 9445881521099734106302)) (node (node (lf 12550627475) (lf 125356405981236) (lf 12550627475) (lf 12550627475)) (node (lf 1107989974287270054) (lf 846761398985261082) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 13282196222757368004648) (lf 7305757412386998288406) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3260709)) (node (node (lf 720663361889681550) (lf 13690994764) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14161584323) (lf 1022425979412856888) (lf 14161584323) (lf 14161584323)) (node (lf 16040911023) (lf 7010609514903689986084) (lf 16040911023) (lf 16040911023)) (lf 3490145))) (node (node (node (lf 565253) (lf 136347495596039) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651620) (lf 117654187327566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 981902380672499858) (lf 8560117989505461846028) (lf 981902380672499858) (lf 981902380672499858)) (lf 2023639)) (node (node (lf 1812111379) (lf 126455380754476) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 1022398488803180558) (lf 12148170915) (lf 12148170915)) (node (lf 8523538463) (lf 7674521155976508391444) (lf 8523538463) (lf 8523538463)) (lf 3260675)) (node (node (lf 12684845205) (lf 9371909858729212428340) (lf 12684845205) (lf 12684845205)) (node (lf 34638576115739) (lf 1022421579755667488) (lf 34638576115739) (lf 34638576115739)) (node (lf 1941731) (lf 7674692296060883664922) (lf 1941731) (lf 1941731)) (lf 3473717)) (node (node (lf 87650737709102135901454371) (lf 17046683726) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12027736550504384708614) (lf 140752723607612) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 141303419347121) (lf 1153035864956862502) (lf 141303419347121) (lf 141303419347121)) (lf 3391851))) (node (node (node (lf 1812045835) (lf 10603839518) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486564) (lf 117654187327572) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 135804116066455) (lf 6789077437138304417806) (lf 135804116066455) (lf 135804116066455)) (lf 141303956185273)) (node (node (lf 10182981059645284720644) (lf 102266258800686) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101716973740181) (lf 140752723230734) (lf 101716973740181) (lf 101716973740181)) (node (lf 1876069) (lf 7674674278363839266836) (lf 1876069) (lf 1876069)) (lf 3326221)) (node (node (lf 1302559) (lf 12482887738) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 1022425978070679588) (lf 68723570860077) (lf 68723570860077)) (node (lf 7584194605) (lf 6936768493214165762080) (lf 7584194605) (lf 7584194605)) (lf 3195205)) (node (node (lf 125905692565667) (lf 14630518874) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302231115) (lf 1022435876628267088) (lf 5302231115) (lf 5302231115)) (node (lf 679987) (lf 1153035865627951152) (lf 679987) (lf 679987)) (lf 3424633))) (node (node (node (lf 42334217707533) (lf 963857187447881758) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524477583) (lf 1135024762163822678) (lf 97318524477583) (lf 97318524477583)) (node (lf 12691900407449987481624) (lf 7010483402019495477262) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 1711436586065756268)) (node (node (lf 5972893719) (lf 95663149400110) (lf 5972893719) (lf 5972893719)) (node (lf 12819308723) (lf 1022407285433204758) (lf 12819308723) (lf 12819308723)) (node (lf 108203214782563847118798886) (lf 8559982887014198624278) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277079)) (node (node (lf 4228112411) (lf 1080966172667134010) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705567) (lf 1022418282294476848) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906480301) (lf 7674728328156437577760) (lf 15906480301) (lf 15906480301)) (lf 3490127)) (node (node (lf 126455515504802) (lf 138553766936676) (lf 126455515504802) (lf 126455515504802)) (node (lf 12249124497688531337228) (lf 5903624713299868942348) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389599349) (lf 1153035866433257532) (lf 8389599349) (lf 8389599349)) (lf 3506559)))) (node (node (node (node (lf 548899) (lf 14630469637) (lf 548899) (lf 548899)) (node (lf 11611234443) (lf 8486529206778466173004) (lf 11611234443) (lf 11611234443)) (node (lf 12396716465226540220432) (lf 7674566187574735667212) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8523800679)) (node (node (lf 1140973581) (lf 8486529181489698734110) (lf 1140973581) (lf 1140973581)) (node (lf 11879694508) (lf 1022408384273760268) (lf 11879694508) (lf 11879694508)) (node (lf 6510272543) (lf 7674701296663068655630) (lf 6510272543) (lf 6510272543)) (lf 141304359002361)) (node (node (lf 14698373275) (lf 139650057355316) (lf 14698373275) (lf 14698373275)) (node (lf 1107989973884518550) (lf 1022425977399590938) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 136904835916005) (lf 1153035863883120662) (lf 136904835916005) (lf 136904835916005)) (lf 3260711)) (node (node (lf 855771350710796430) (lf 136353133035596) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 55531042086981) (lf 140752723574840) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454063665) (lf 1153024869706203172) (lf 62129454063665) (lf 62129454063665)) (lf 3424613))) (node (node (node (lf 581639) (lf 1117018059967332359) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 1144031961552699470) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544308436063486623764) (lf 8560136003903971360780) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 13872496543863466164280)) (node (node (lf 12013707411) (lf 9298077842039919706156) (lf 12013707411) (lf 12013707411)) (node (lf 1466515) (lf 1022407284896333838) (lf 1466515) (lf 1466515)) (node (lf 6510223393) (lf 6051252713483388846100) (lf 6510223393) (lf 6510223393)) (lf 3383707)) (node (node (lf 1548443) (lf 1026919677798645812) (lf 1548443) (lf 1548443)) (node (lf 94905178124558541550600218) (lf 1022431475360464928) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1958115) (lf 1153035864151556122) (lf 1958115) (lf 1958115)) (lf 3309881)) (node (node (lf 11476983971) (lf 15301640276) (lf 11476983971) (lf 11476983971)) (node (lf 1630405) (lf 1022435875420307518) (lf 1630405) (lf 1630405)) (node (lf 141303419117745) (lf 7010609521500759752752) (lf 141303419117745) (lf 141303419117745)) (lf 3375473))) (node (node (node (lf 5033385995) (lf 10603986974) (lf 5033385995) (lf 5033385995)) (node (lf 8707709976289488437388) (lf 1035953265466703956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076770979996205891734) (lf 5903651735997144842254) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445854497302812360888)) (node (node (lf 10256524826167014998022) (lf 117659421818926) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 103916265447573) (lf 1022413882368851988) (lf 103916265447573) (lf 103916265447573)) (node (lf 107598382910851810972958756) (lf 8560136008302017871892) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3260687)) (node (node (lf 2214846491) (lf 12483035194) (lf 2214846491) (lf 2214846491)) (node (lf 103916399665325) (lf 140752723410980) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389501005) (lf 1153018272367902752) (lf 8389501005) (lf 8389501005)) (lf 3342661)) (node (node (lf 125356406513826) (lf 136354072559706) (lf 125356406513826) (lf 125356406513826)) (node (lf 14698520779) (lf 140751448006736) (lf 14698520779) (lf 14698520779)) (node (lf 2007267) (lf 1153024871048380472) (lf 2007267) (lf 2007267)) (lf 3219847))) (node (node (node (lf 9887797121270128132100) (lf 1035914782559551518) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403519221903) (lf 9150612001129799385178) (lf 131403519221903) (lf 131403519221903)) (node (lf 50033349713947) (lf 8560027918612425900046) (lf 50033349713947) (lf 50033349713947)) (lf 14020088513050675347516)) (node (node (lf 3825475609) (lf 1035923578652573742) (lf 3825475609) (lf 3825475609)) (node (lf 12819308695) (lf 1022420479572934678) (lf 12819308695) (lf 12819308695)) (node (lf 9076870068535266394278) (lf 6789122477532624715798) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195163)) (node (node (lf 4228112399) (lf 963872581281824826) (lf 4228112399) (lf 4228112399)) (node (lf 17114325179) (lf 1022424879364341808) (lf 17114325179) (lf 17114325179)) (node (lf 7584211023) (lf 1153035864554209312) (lf 7584211023) (lf 7584211023)) (lf 3375445)) (node (node (lf 7046766631) (lf 138553901154406) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 5682272791614206427148) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389566565) (lf 7674737351848366751806) (lf 8389566565) (lf 8389566565)) (lf 810742494416699399)))) (node (node (node (node (lf 1597579) (lf 15435874309) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 8855473095452583051340) (lf 12550758563) (lf 12550758563)) (node (lf 16107839692) (lf 1153011673955860492) (lf 16107839692) (lf 16107839692)) (lf 16712130791)) (node (node (lf 2214731789) (lf 102266124582956) (lf 2214731789) (lf 2214731789)) (node (lf 16107577516) (lf 1022420478901846028) (lf 16107577516) (lf 16107577516)) (node (lf 6107619407) (lf 1153030365788028942) (lf 6107619407) (lf 6107619407)) (lf 1157564759124410608)) (node (node (lf 120407194820747) (lf 1026919677798498356) (lf 120407194820747) (lf 120407194820747)) (node (lf 1405189058262794264) (lf 140752723329050) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16712081641) (lf 7010483408616565243930) (lf 16712081641) (lf 16712081641)) (lf 3457325)) (node (node (lf 1297089471455674392) (lf 14362001486) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 11953940565911115702276) (lf 891816086956720188) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 13577312605488510795824) (lf 7969786164642314584102) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3408231))) (node (node (node (lf 204805) (lf 783713202218582046) (lf 204805) (lf 204805)) (node (lf 130304007577765) (lf 131948912312398) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973401671) (lf 1153035863212032012) (lf 5973401671) (lf 5973401671)) (lf 136905775456473)) (node (node (lf 14161207443) (lf 963864884700430380) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286629) (lf 846754801915494414) (lf 33538930286629) (lf 33538930286629)) (node (lf 827491) (lf 7674566191972782178324) (lf 827491) (lf 827491)) (lf 3260681)) (node (node (lf 12684894349) (lf 1144013269855109172) (lf 12684894349) (lf 12684894349)) (node (lf 9224227824150620029098) (lf 140754333990944) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859755) (lf 6789140497428692369440) (lf 1859755) (lf 1859755)) (lf 3473723)) (node (node (lf 55528894275619) (lf 16912449620) (lf 55528894275619) (lf 55528894275619)) (node (lf 1712325) (lf 1022435875822960708) (lf 1712325) (lf 1712325)) (node (lf 9445818464107209818288) (lf 7969840213335401267248) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3482023))) (node (node (node (lf 13624254603) (lf 136350046027806) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994319) (lf 1117019159478976596) (lf 34637904994319) (lf 34637904994319)) (node (lf 53332287348821) (lf 7231817309306648477710) (lf 53332287348821) (lf 53332287348821)) (lf 1040507)) (node (node (lf 10671546515) (lf 126455514972206) (lf 10671546515) (lf 10671546515)) (node (lf 103915996881045) (lf 1022424877485293588) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705543946405) (lf 1153049057888632852) (lf 134705543946405) (lf 134705543946405)) (lf 3195157)) (node (node (lf 34636831121423) (lf 136351925076026) (lf 34636831121423) (lf 34636831121423)) (node (lf 12685058221) (lf 1022420480646676518) (lf 12685058221) (lf 12685058221)) (node (lf 16980517101) (lf 7010609512704666730528) (lf 16980517101) (lf 16980517101)) (lf 3260743)) (node (node (lf 56628003266595) (lf 15435874400) (lf 56628003266595) (lf 56628003266595)) (node (lf 981896882577490058) (lf 140752723837016) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023635) (lf 1153025970828460092) (lf 2023635) (lf 2023635)) (lf 3441021))) (node (node (node (lf 112161729912970) (lf 86867861733406) (lf 112161729912970) (lf 112161729912970)) (node (lf 8781505959783715651726) (lf 1135033558256894048) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698504347) (lf 1153012773601722382) (lf 14698504347) (lf 14698504347)) (lf 17249050813)) (node (node (lf 32437673615379) (lf 1144009971320225838) (lf 32437673615379) (lf 32437673615379)) (node (lf 16577405079) (lf 1022435872735952918) (lf 16577405079) (lf 16577405079)) (node (lf 62129454243941) (lf 7969714098252183502870) (lf 62129454243941) (lf 62129454243941)) (lf 3211553)) (node (node (lf 88521357582479) (lf 1144016568389992506) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819226783) (lf 1022435874480783408) (lf 12819226783) (lf 12819226783)) (node (lf 7449927727) (lf 6789194542823244169252) (lf 7449927727) (lf 7449927727)) (lf 3178841)) (node (node (lf 3825606697) (lf 139654083887216) (lf 3825606697) (lf 3825606697)) (node (lf 5436465223) (lf 7969669056758351577100) (lf 5436465223) (lf 5436465223)) (node (lf 7852564533) (lf 1153035866970128452) (lf 7852564533) (lf 7852564533)) (lf 12080021511))))))
set_option maxRecDepth 524288 in
private def p26156 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f4439647798fa21de23abc7d10f2d1d263a487568eeb1d243d547638e921e1a3a7c7490ee91d1e3a487628e531e343d4471d8f1a1d1a38cc78d0e511c4e3c687188e231e3438846ab8fae1aaa383c7d70e9d1bde3eb86f6841f1f5410746a98faa1aa2361c7d50e2517463e385d08d831f042e8452b8f6614aa107c71d041d06be38381ae80931b0c02446bb8d82012235cc6bb00911ac635c804880331ac400c46af8d5e0062356c6ad00311aae35580188667198c199433b8cc60cea19ac66306690ce633183388cdf197433746758cba19d223cc66108f1135625f84d489af12fc26b44d9897e1362771c4cb1dc53b563338ed49da713247694e8d8ade3a32708c66b1c213a5e3338e969cef199c73b4e718cd239c2722c66b1c891a4633386908d1f199c34746938cce1a4a346c6670d191a5633386949c13199c70443478cd60d1a240c669090106e626681b88727132c1c944e3898e138a273c4c709cd13e626484f889ef132427b44f5899213d219fc66b067d0d063358340868719ac1a143458cd60d1270bc65d1c2d139626384e489d3131c27446838cca1a0a768c55d1da1307e1158227183d1aa635480188ee302a43b84ef5811a018c779c0650a893bc602480c90dbe1aea777c5eb018a3baa776c4270852009a775c53f1dd53afe07a802f1d7d3bae29e806b1ce53ba62eb85dd0ca93b9e032808e9bbb13240f68ddc9dcb181428d86549c3315540e1822e89c3181470c84e09dc70eec1e083928cef197433b46878cba1a1a3c9c5d9088e1962395c4bf0f261cac26a82c709fa0c6432b4ee18bee1544338c65d0ce11f9e30e87e69dbf0b1c1178e578e5e1c7e3df871e8ce719743394e15841a38526eec5190c3e3b4a119c2330a89376e0ee828304c51a1e3388e570d0d1cee39d8ddc8edb1efc3b6473b89a2376a33bc6770e753afe2198ebe8f330b1c3cc87bf0e5d3b76391873e9db7070c5a44ed983e22daa75cceb900913b5e0248eb900f13b562c4868e9da7161c27b4ed1898e181428d84e09d9f1efc3cc46bd8f921af4024477188321dc40244ecd907a0db44244ea380923a8c0e24ecb85da0c4a764c7970fa21f7a763c26d03dd3b163bf86e98faa1ba23e1c7dd0f861742761cec3113e0d3444d4ec3869e0d4448046bf8d7e0122760c19d1d5b3ab43764ebf88de032c75ec7810dbf1f5c36f4ebb809201c475cceab0d753ade38081a49d6b02b406c4e499c92122c246848f146d39267248a43093e29c2759ca390956299a51dca69092628ea516c495093228b2724c4a113891c9e39987268d8f392436347c58fa21f142e847838f921e0a758c6fd0da31f543684eaf833a1e0c756c7c90e013aae3eb86c69d530ff42444ea7878a1952752c049038e3a8e38586ba8d7f1afc06587b50dc51dc635e87c90ee11c363e4870c9d43052c1284e1182160d6c7084e8185760ae41ea47e78cce1644740476f8f221dba3a0c74b0e811e863df87a08d0f1f9c39d865f8cbe1a1c2e583329d3f389c3ec4e9d8a6214b41c18e0889e3130427846f58faa1bd274dc7031c9f393c0244e998e021cce3e487328e6f1e3439b47b18f6214aa74bc5890d193a562c5827a9cef189c34647db8cd617a415c82bb1cee1202359c6b30fb53a4e206859e9d230f542a24e8b82163a2a747c66b04360dec2c8833f0bc21a523c7c56f0f1d3a3610a835b0f1f01f412947898fd21e2235ac6b50f1d39460248e5106413a2e33582b306ea0d02744c66b06fa1a5235bc62f01ca0c5a22cc7890d6e1edc2cf445388b2177c2294e878cbe19bc7308e858cbe185c2bd86868cf3155c2fc86789d071a643474e8186f61a3a73fc3810d1d1ebe26484cd03dd1eb635b87ad0a551c8629582630f5e1f743904e7d8a561f643f487ac9cf7158c127829503dd39e61ee8e7787b6009a1eac3d907aa009a73ac0690722030c0134e73899613340134e71884a1202737c7e10ed31efc3b44e6d8b3639ae3ed87dd0f7139a632f86869ccf131c304856509c5399626385691c75398e31780e50621398672b87e69cbf17a422d4e0f9c1e14aa278c3a909e13976295878b0f7e1ec272dc07d04a93966212862f01ca116a72bc7e90fb11c8e3df87229cab02cc0694e53863e0124728c7351c9f1ed435f44f3856e17ac05f831084e313cc13881ee85db06c40eb42e385c6176c1764e4d81e202bc064819f1c971b7c724c7d70dfd391e04f819a816f02e405b85ea80830114020804f00e13916156833e9c8718bc0734e4185560c4227dc62d09f535567208d4d04063552720c1ff0402357271fc1b103a938f6108821303dd38ee33582150a890006008800108660e6271cc1ff063538de108856f1c6b0f5c2a24d7b9af6165c6bb4e3384820a7a385c7d70e1538c60088005000201241d586b90eb31f543ac46778d6e1f6433b4e2f842a095409a83449c5b19942b286090d0538ae3b5852b0d6a1eca714c11b023e009a713c7e90e75389620583cf07d5382e70584809c2712fc2ff85551c25388e07284549c430644139818e9c3f131c2704e1d8dda1f2436a4e1b8c5e17aa70cc3c10ca9385e2fd855906a219c239ec7eb0fba1cf270ac2a30665384e0e184d89c2308541a14e0f8fba1eba19bc66102020cda706c7e90fcd382e215842d004d13ee264858f03da13ea704c6290d29) (q (ReplayFast.packedGroup 6 0x3f060fe8fc08f771eec2cc50178fc21e342cc47db89020f743ed5015884a114275bc6bd1d6d3d4e3118f52a027142431a4f538cd63d4a808c6990d050a36050828d00e23aac392500f8f2a18d2806c2b1016e0baa805c6370f771e1c3dd500985660cfa803c5891ced17463cb85d08f173b3c3c550058ed61e6a801c5170cb5400633386291f753ffe10483329ffb142426a87950c6d134e28484d28f2b1e543e64ffb856203441734ff984ae094c0e68217004d3fde2ef865a9feb188c1918e409fe717ec1a686709e5715a47954ff18bf219ba7f7c38301cd3fb605e80bf0c7f191c31f85ea9fd70b0c0e24fe9817e02f42f54fe78e8e1b6a7f2cfd90d613f8e22480e69fc310cc05680cc9fbf14b429c83fc85730ae410f83449fbb032418d8fdb8e6e1b927e2c38901963f141cc41e389d6078a7ecc6e90d86035c0f0814f04b202327ebc02901461ac27eac64f06493f4e16c80d29fa31d1c3794fcf88660e241cc4fcd8b1a1a527e0c035005a06ac7e081e30d861ac27e5c3991f931d243674fc783ee1ef2349c591070a1a4a79ec56f1e793f163a486e69f8704f46664fc1805a13fc7524e6d8a9639b272fc4b71b9d18b61558f928b1f18bc0728e5f0d6d07b6316858f03da13da2f0c5330a86093a18ac1fb005a00cc0768e4e861b0c542f0830c9f7f03d4056844301b520ee142883a818303042f54fbd815a032a7ddc2ab0bd53ee60da81d69f6f008405b82e11f6b136c0eb4fb3819200340384fb185fe0bcc2f54faf8e221b327d6c6c900e13eae05780ca9f531ea43758fa78dbe032a7d2c1c91f47079436187089f431c443724f9f8dd2036a7cbc04d1f2d1b4e75586d29f3b03247b580d89f370adc0134f97810e3e5c3694f998162041406c86ed0df13e5e75580728deb013c03881050dea1b1232fc059011d17362f385dd0625171e33185c70f2e1cfc3f6865e8b8f171c2e68f959cd21cf639e83329cdb39b43374f938c460c3a7c8c15901d63dfc05886d50dda03627c7cec3122a3e36458834b12c13e2e02c807e9f13109422a4d639bd612dc6b14f878a4639a27c2c6c10f953e0e17c82f51da53e0605880d69eff01540434cc5805600bc0168cc48a271aec39485129efb3bb422a4f7b818a009a7bcc1ab03893dde11e81d49eeb0b145a88b5316462d3425c8ebe9ee72b9c1628b549ee309cc14b4e1b8cd60acc70d4f6185663d827b7c421086d3db60648f6b8dbe1baa7b4c48513a9284e2058a129ecf0b0c60a4f6585660c427b1c1fd1c9d3ce62a98f389ec30dcc10d83469ebf0f441f6446b9d8a11aa7aec6030ca93d163118f449e6b0acc1b98f349eb702ec0734f3584363cd477c4e7f864639fa4b4c96f081625a27acc62906ee1a3a7abc53b068d3d562b686829ea70acc2f54f458c0e3d127a8c1c30bfe13527a7c34d0f5539fe1558e7e9e9b17e43394f4b8c161a0a3d8c6290b221ec27a4c6030cb13d1e15a81ee9e8b0c8c32c4f4385560c8c1724f418422094a79fc60d0bd53cf610885449e77027c03c437b8b220dec34a4f39872e136279bc3591e513cd609b83469e67183470f4f318c3a1a42797c059004d3cb62ac866e9e5707442714f29855a0d02132c0830b0a0992793c7430dc20322792c6c10fb13c8e74d819a9e4317bc3ea4f1f8a86094a393c72705253c061ad8f00849309242a24f1d8dbe1ae278dc1d10ad213a278cc42108693c5e359866e9e2b15442fb866e9c8b08547224f13839a093a788c6250b1a1a32730ce610ce13c3e0da81d29e1b1df43f14f0b869a0cd63388e9f06691dee3b4877a9e13163431283bb079213d2783c5f90fa91e463c887ca89c3147427043a38ace0e8c70f4f058d661f32781c5f10a0218da780c21506893bfe1ac83449dfb1aec38981e09df707dc35e4ef984360cfa77bc06101293b5e2968e1e85231aec38c82909d6b14043e0c5530f813a0e1cb845f084217f421a4e7f8c0e0b9a72dc0db0dd21ac2717c061011d38562c88e0b8c3a1a323f4c5911ced1f7626987d7886a1df43cd47d58aae19ba3e8c1ff1ca51f3e2f984650c691f2635d871905251f1e2ab8e868f830e5c269446388c618d23dfc4610c691cae2ff872a8ee300dc3b847bd80523b5a3dac66b1c5d1ece3348e0a89c3131c27047938bbe1e4a3d8c6671cfd1eae3318e148f5300cc75a47a78ade396a3cec6671d05134e25f84d2819300ac06444ed898213b20e3c02d038d072601681c8838b00b40e2439b805e0e6a1ccc02f07310e76017839c80eb00a403a4077805201da038c02900e101ce014807280f300a403c40db8066036a06cc03301b1037601980dc81af00cc06b40cd80560332042c031010902260188088810f00c4043408b8062022a0f1c03503c5079601a81e483c300d40f041e9806a07a2067c02b019d0e7e017839e839700b40e541e7806a079a065c02b01950eb601b83ac875f00dc1d743ab806e0eaa1d8c037076113be26084ee8ecf1f743b347958fba1e52360c7e90d811e463f4879c8d5f1ed435747538f6a1d4a38bc7b50e2d1c3e3da870e8d971ed436547738f6a1e9a36bc7b50dad1d7e3da87728ebb1ed43af46ad8f921ab23a8c7c90ea11bb63e486ec8dc31f24370474b8f921d720d7c74b035d1df63c8877c8ed71e443b547978f7e1ec23c6c7bf0f791e1e3e887ce8e5b) (ReplayFast.packedGroup 6 0x297e4f689eb144314144f44a1f943e2882512c2f715f12886078809f00e20034793450395562f0404f8a1f00f20f8c20f8bd088b313242639081099a088c2db829503de11645558bc117a2027c1f18a2088b3417c83380a70a0611645b1906915bd1166053850307c61162281ca8d152e03c42814459814e11645468a2180f2287e84286cc88b313240788459152e140e01a81f72111116603c86c90dc21d440648007002a1ef41cd850d0a062882218c4c9098e420426583a5099a088c5d58add173a2a7c078809f086216dc14a8ba303de0f8c7e38b5e8863131c26583a5173a0a0c264880707ca116450b8a790862295a22cc4c709960e945ce88070a0a29ec50c8a59086311941f18ba7078a2e8a1f2c807098e132452f8a8514ee286c54384310ae60f4423c83e307ca1162403c4c9100e297c1cb8a25128313fc51048078a12140450f839714b91c4626484c70ada175c1b2868320aa420424384cb074a179c111866d00f6051c11e82eb0e22201c192894120e625145d58b9d101213445a44809898e13244044945a0fa250e0558e729283131c2648b8b172a2d1441982c5101325044a285051285201e26384cb074a2b7c2eb85e705d60c9456c9073208920160628e728e23175c2f3836520aa08f42b6814705d604d426484c70d064204243853f099a088c33685b71cf61c4407b80f1064a2b62388c4c709960e9476c905f0e222b4c5738adf15aa3a945714711898e132c1d28ed9210e175c2f382eb211e1c4401a8805058a2d02402c4c7099200d44048805100e14045b54ed9a0de3b645aa508f898e132c1d280a716a22ef416290448e23417c35d8e4f0e221b8c84782c50192004c0e2508f8bae179c1758b09015e41f41928b44a11b0b147bc5087a0be2eac5a48add173a2d7c5d1906f01e23a9626880350356029c75250818b6a148282ac4c70ada175c1b2848709960e9429f85370bca179c26482230cda094c127813500f6051c82f9083210214848188593057a0b9c1e48e730156031417b80df04f6023482a908b210e2dcc56e8b5f014a07cc82d508b81f203c45725087a10e2b5456b81f3206942068408af716b2422c29b80f901e22b941dd83c50b7a412a845d05f210e2b5456b9031006a029415e90898d7a1d0c1aa5087898e13340eb82bd1ce602ac79350858e3a0d52841c5e50bce131c2eb82ed1ce60b9c17d80c495ef417c5d58b7317162c4456e8201014a40c407880af057a03243718e4f006a00cc5af82fb15ed42062f384c7099a175c18c82e703ad41fe02c808ca0fb03c48398f279e4e0d5283dc735064141e65d585e7098e13342eb82bd05ca0d547bb874515561b2c83bc09f20eb013c038494b8152026c564494992962522839d07315ba0afc569507385820b0c5a45071974612e45d3506f83fa07dc5a0506d805e00b45a64ea383563a8a831d0630d7141ae04f80a7154d3f1e01a8fc6a0cf417c5718aa716ce03c404f9066a0d303c4833c03503ee419635e86b90d923ece36f8fb2a0c71b7c067506187f60e9282fc02b005e2b7a82ec2730539416e0158ef0a0b30b64818505797a212e45ed5055806a00c455c505380b202425accb59170207cc5b54b59840207dc5ac4831806a20c45b55051a09e2ce42598b36a09f12dc25a8bcea09b2b9425c8ae2948f1bbc06c477187fe00ac2648a47164a2d640788770a09713245738ae315ae2b542cb8ae1148f0ffc2758a46a083027c0279040a09302bc75f4a5f898e13245318a5b94b613fc52f504781b23b1423449f589fe27d24dcc4c7099226f44db85011371252e27f894aa08b241c48783971205410e04f804f02a2410603886c78d8e067281fc6e901ad29f653d8a790a1229f253dc5010a0a29ea81ecb91171a0f8c54d503b89a22cca81cc0eb01b140de3a986ee95f700dc0198afaa06b02943e450338bba179c26484cd03de0e041884ca58bba179c6525031898e13340eb47dd8aa60e5c3ee502f88220e5c5de502d978610cc5ef4f2b966610cc59c4eb38e521aea753ceab00e1329e5ef8bd509722cf241ac17f062120ce5a284d1171920c626384c9106220cc27f883483471af40d14ca581c60c4a517c1ef06250a962ee85d7078e3a9a08fc4ab10e5046e08f811b1ce5082e2588a2e83bf1a147248eb2837f0a542dd41af8416077c0df82a5035d326e05a8c8b80b639ca63fc6991d2d31e61d48bca988b0454088802692f3183479549758942123c4bb483792ea12544bc446b864a18c423580da85c300cc1708c548e73143c3ba8739063d20be176902b104b15a470f42e1806a31fc01b8c9f104a0bec645902d0c0e18341dd8ca5077a0edc6538c9b0c6620dc4178c7908660b84622502d806e327c81683bb194940b672a8c45006a31fc17d8c8b104a00dc64f902d08660edc64d502d806a31fc40082c318f20bb426d8605194e18cc41748378c66134441b4825806e327c1dd803518fe209417d8c8a904b00d463f902d194a00dc64f83bd194e18cc41241a38e02068a816c30b05f61962815c1b103a540a61308d9c91d3104420788e8a04f159c1d084e8a04b15bc12a44d38be2134a811c63d0c8a17aa090c1210fb640860908221068d1f6e2f487da8443150c10f82210f65407e1bb8e08a00f1a64803501d8042075a80dc66f1e0a18d280cc5710d1d))) (q (q (ReplayFast.packedGroup 6 0xeb20c4c1891ded41be02683e300e941a61c483ab07321c1c3ad5067871e0e92135c26b04ee15127d7c44301b101de03b8faf1ef1418e05782c30191416e114807489b7136c1765055806a13ac35d903d8e2607927e3c02503ad3ea601680ef00663d8a7bac0eb0162054476080d69d7b032c75e84689e4f07ec18d4ea583e206ac0e44e7b81d202b40b48fa880071d7472780030755018e031826b0121392e0ce8e4b0195329613781ef003a02425dbc02f1c9d2d7e02a808495ef182c30481d6950f110c5804a799d8e0c4250fcaa709722aa24a2c9dd09fe277a403cbb709722ed2372c4b517b51b360308e728cdb3dcc5d54459963612e458c43558a7e11621a9c3232061072e1a9856d0bae0d9434183550d2e1a7429f85e7098e132c3368487074a1b340e58255206239fc09882d901a23bac14e827304de3e4a0e5c4c709960e9436685e50bce175c111813500f6051c11e8f0105d6201c4a28e73018a072c32882f701be243450f89010dca245a50fc4b5176d1b961b788448397175c2f382eb0dca131c26583a5039512ae5c884b91725072e73980ab0bae179c1758631194a072c32683c7209e24ac49f84ab123925162eb85e705d6131c26583a50c6217941118e730156031417d86e5039619341e3904f12191b9626384cb074a411456f41cb81e2032437186e50e1e1cdc0e58b49128a2d120e5c1cb03f60c720e5cb95106607f40e54807847a17942f389b90c9e201c17d8804937341cc5a28b8b058a2b62403c23d20e6417c1118ed9100e2b9c56f8ad515b22b4c2688035035619440e3829d21161c2438582590d861ae40f180a715c20ee457148078c62201c1e28a1f058a2c445ce89b9174d287e5a68b0916a626e625a9048900f41cc0cc8631210e0b145848b45015e19447ba46cd8a7e131c266822304a6093c09a807b028e420c36681d68ee32d640cc8b6f172a2e445c78597096e1dc238ec09915911b3682f85e70bae0af417383190c9e194457b8b5921161c743668b77162a2d8c05280af006a416a366d08b20be1c743668b1b16162c342198035014a418a38ecad715aa029401a90888d9b02bc793435386a615b41b283550d9a04f473f46cd8a7e050422cd03104a910c62cb8b3687cb2b4407a8b3886a70d94596856d0bae1a0c1aa869d0a7e088c336848708621b3438e83e50262051c582825504a640c415e80d106a60cac597905d1dd50f9621886c90dc2131c26583a50a7e179c2eb8ad107ca04d412a9031057a0b9c3288b391e5603d40674431898e132c1d28b330a7e10c41f2813504aa39fc81843e595a2131c26583a516662cb431885e70bae2c140a680af00f60f9459182eb058a1164594864f0ca22cec7958a1e88b32cb416280f303f60324372873706390f9611e9083164e2c9401a81f320622b4458280af0bce175c15e82e70ca22ce407a905b01520f92218c223028e2a4c52f83e5883e2cda1aac56d0bae0d94341853f098e132c1118487074a10c41aa845916660f940a382531526297c59b85b7083d0f96218836508b22cb41aa856d0bae1214243868315a20f944dc82bd058a40c459143e5898e132c1d28b330a7e132411180fd026a094c549828321022cec52f8b370b6e201c1f283c51e56296453bc50514ad297e1f180a300f126e6218845915a2131c2b685d706ca1a0c29f84c9160a0534057807b13722cec29085b321022cdc1278b27210602a4592803503e60f2459c80f520b526e622c8365029a01ec21884c7090e132c1d285e50bce26e4402847301c639ca4dccad11e5626e250fc4d1124d11662b685d706ca14fc34185dd0a6e17942f384c9099a19940958141027a0954129903105ce069c53b8a1e86ab10c42b685d706ca14fc34185dd0a6e088c33686cd0e3a297c53c825504a640c41aa812b08b10d5615e835494f304d40a08b0494bf1b24370843106ca19b452f8141028e2cb456880af14f22ca453dc2c101e6032253cc32515a202bc59686cd0e3a1b243708223057a0d4c064832b01d22cbc17b8aec94bf29e407e86cd0e3a10c42b685d706ca14fc34185dd0a6e094c549845988b204f452f4a7981fa1b3438e856d0bae0d9429f86830bba14dc036825504a640c422c82d9029a297e0d38a5f14ef0a541bf86950d49297e0d385dd0bca179c26484cd0bae199450fc1ef0a061c4417b8eee8e8b03a43a1c0ad01ad1c462ee85e7062e037c77545038bba179c0c1817f062d11662b6853f06ca095481882bd0bae179c21882230cda0b9c09e835586aa2cb2218c4c70ada175c1b2848709960e94242853f0d06132426682230cda4154840871104aa40c4218813105b2034422c8bab16222e7454f8b8b005e027c83b80f704061b2435e803516be3bac13781ee88b315b41b2853f0e22095482a90310cda175c3418487090a10c409882bd098e132c1d2822308b22c54551809f009e0d5403886cb0e891166336822306ca415426484c70ada175c34190810a7e1c4412a9031090e1214218813105b2116415e84cb074a297c2db83550e861d1439986cb0a062a4458c809f07c601e2281c50301ee080c18d4503953640f404f804f00e9116683c8b1c88630af426484c72102066426583a50446053407e843108b2140c50f8aa314bf201c26384c914bd287e26384cb074a132450f8adf100e) (ReplayFast.packedGroup 6 0x1a40338544a1830abc01341238246009a74bc69b1d2d42fe2c883850d1d42f67808e3b2177044c0878e729deb09ac77a50b7879e0f9a85ac4650c72172421a50b39cd6167a855c4530c421e4c22850a98bca17741dc8450a14b0dd479b50a3898215cc3d6509b8a2e07b2847c1cf0371421e3f08ecf09b141e62f49020a06f152c7f9500d842e01aa3a1c0ad0e853ef61c483ff211d3e460748fbc9d373aac84f4db98aba138a061ceb30a1d030606180c09b3b01346ce4c23812e308a6cec09700e508e611c854485fb005c0e342dd835607820f1c055013203ac0a88f911f32123484e41bd837a078c0a38c2283c706f46ce8dbd078a36fc8068db90166341c0f18d4f01d602d4693815100660b74055809f1d3606745db86ef1f5e0bf46dd4e9ba01a36e401781bd0166341c0f18d4f01d600cc16e8e9aa01b367485446c78d8e01ca6cec1e31a9e06f40598d07016a349c05580a71b3a00bc6dc83c11b7e12e4852909c9b3b06f40598d0703c6353c0758033014e0b746ce4dc180aa41e26cec6b1015606f405a8d270166341c0f18d4f01d6054481f4b758052029c320c0eb210d078e09e81bd85ba02ac665864116ea36fc85a81bd216e36f20decb751b7e332c84d84331b7206f401b9036837b332c055801b216602ec69390a316ea36fc84d84331b7219048068dc105ba42d40158e4f0dc6032415e86b91d561ac436186d1004205041db8c231b76013c038822303a6360416181bd1b6242ac85c8c8102fe023412c81e31b3942e60b59078a1570bdc6db509ba14642d43208ccb05ba02ac35f80cb006e00143718dbb0d960edc6dc90a12135428e85a90b3201a37045ba8dbf0c82332c16e80ab1a9e42e46de84b9214636e42198ebf0d7e18cc01a90aa9b3b0bec6ce50a3897200ac16e801b076e36ec16d87012146067285ccccb216a2dd46df864105ba02ac85bc3bf1b7210cc35f8037077236ea85ad0b30036037c0478c810132069c6a750b396ea36fc3208ccb0156341c8598db9086611047cfc0cb1f3e1b72859cd0716ea36fc3208ccb2166353c019802b05ba0efc6de80a709723ada859d0371a0e00cc5ba8dbf0c82332c16e8fbf0dd205046118fd7215142be1f0807296eb2dd485750a78b26107a5bacb750c82332c01582dd214e353c05382db0e02429c6a780a70c8212dc0d250a78c82332c1e28dbd077636ec1e08db9214e00ac16e82db0d9205040958c231a4e42c602790a0a15f0eec6dd50ad809e028c75c90a08c8340346e08ccb004203a407a80f31a0e36fc6d880bb017e349c8568c23009e0f046dc83bb1b760e243208b75878a36f2320cb7316ea0f8c85086c90ea20e6c26784d11b02075c1668641089611ca856cccb01e205046a750a5888640de1db8dba9e4f0b0c190425785863c9a126c24d0a6a095a806cccb201a0f0c6dc8433215d403666590a5206e40346a782dd01561afc1e38dbd214f028c84d50a581ea42ba81bc03721594036853900d078e36f2806cccb215e029c07882dd0156006c21984b90d7e392c018814f21493f8606d8fb59fa20eba16ecfb51a0e0b746d882031b820ef46dd83c91b7e110c1e18db907120f1c6de80470156036c377875d07fe0eaa7dbc43307123efc81b839c8c9304d4062446b834a3ecc37f42fd89720ee46de42dd9f6e36040fe8dc1077a3edc6c081f11b3a0bf40fe8dc11f6a341c02380ab16e62dd46dd82dd0646192432980b71b7e332c221846b0866429a16ecfb71b0207f46e083c91b7636fc0558fb51a0e011c22180db0dd61b7c1928fb71b0207c46ce82fd03fa37047da8d07008e2dcc5ba82bd201a0b747f04fb79f6a341c02380ab1f6e0bf43118d9d03ee37041e48dbf077a36ec22180db0dd61b7c19282bd05b23f866658fe1214f0f0c6dc4fb796ea2dcc15b8fb7214e17ac166802103ae181419250a79b8207dc6ce82f51b6e3ed46838047015600842ec80b90186332c693816701ae1bac36f90a71b7e0f04858882583a620940eb50a7808e3ed468380ab01ae1bac36f90a721630af406450a7808e3ed468380ab01ae1ba437e86eb1d56011401081d303ae088c2b48e1f214e353c0ce84b921530efc6de50a78082426a7dbd0a916e62dd47db8ccb057a429a857c3c91b7d42b61de8dbaa15300840eb851d06493ed65b98b75215236c417d82ff1b3a07dc0f88dc11f6a3602854d0a916e62dd40fa81fb040636746c08dc10616136c7f45091a1220322854d0a91b8207dc10190ab9b3a0bec6d850a9857a02cc66590a7808e0114055801b077a0f1c1e483c31b7636f46df8db90866033437187531f9e0f8c61181411a9e12e472590a3829e428c852c08f19013ed605f80211fd20b347da50a382b2054c68380bb1a4d3cfe1558f3ea143028c1f18072a13f013c039509d81d6054476080d88e6f1cdc378474381d2032c36e86e90e85426e0a08c22a13305e47ad5097809a025c04350959fd2039a849c19b1d333a6418f50918dbe1bfc0cd430986060c242f5508f888a0eaa17cc0b30316039a177c2f905de17aa844c6290d210b6e01b86bc859b0b6c16685ea9f673aac7d940cf9fb6033a843c03302a23c8a167c0d3059e0b742f5508582ba40e202fc0f11f55017602e805f0a89420e2018161010d41f61308084a0f3100404346bf80561afa839c38909d6)) (q (ReplayFast.packedGroup 6 0x20e1979171010617cc4f38611095e0da442b837f11b6160c73487eb0d6645b2197d171095e0cbc159902110ad37f62b182509a7307ac187432f895e18c48be847322f218448b880831bfa27142108461065d2f762f48f9b07b61202197c65d0be618c44ab86a110ae2f7408684831a72263c1978f250fa937f68be80831bf93e1e7c3866e9bfb18c423986a11bfa2712257d17d22f212bc4e24dfd88c237f28bfc11507ba12028bed1711cb245e48bdd17b10ad396672c83bb22ad45ee25889a2a2f3020c4f3450d8a1a3f728bbc2031fb945d62b18252a1f3130487c5173894222128b8c08322d7273c8b0c9e7094b12944d1408381060ddc8b0516988aa0eec22d4f3f8546099e1068338810717cc8b4916106d20e044ab89e511b6020c339890c81070e0c42b89e50106271425689a281070e0446d820d0706215c1b486290cce109479f89dd1e2a1f844d187230be6020c2c2916b04ce13f4284850103ba278476989dea2d73b3c3e0916aa2df39540a6516d8faa45ae241898ea2d345841c19167a2ca273a339c34d0ce5459642b84a71345458e2a48796a2c318c48afc6290d2145761d283caa22f445c3ef515b86d63a7a8a7c5d7098e38fc172491ba29e246a8acc1171e01455e31784251c4545560da85ea9f370ad47cd438d871a419c24051519cee04348a8515387ba009a8a8c5391ce1453e49d840d1239453631385ea85a30b442f55149826e1202348c69122921a522e3c581079e171a8a5c6270d2945262c486a6a28f44f435385891c11299e2578a66a28b155c74f420b86ba3a2a08fc20b095e047a105c20b110938de2c19144947319a42c58e3690e721cc8a384b1095228e28a3ca75094e290a0cac1950322018404851458b0223ca339c6730f55450e64981611acd21ce44a888b094a21ca8a0cdf31bc610cc66c50a58216429289fc13507f943662c590d89e6f045c79b513d8c4e1a4289dc6670b2238da89cc62907061a4276ac62907063b5289bcc9302e6345289ac6271d1144ce08b83771e6d084614a82110f1d44c61c18e089edb02b40748f6ca25f08547ca512d850606ec126512b84221e9a7c2c58d09e91efe30a8f850f7d44a62c28e2b9c5642da893c627224144761be911ca24b06640a651238c4e1142890c591070a1a5288fc38301ca0652156c11704360ab2889c4c10afa0f4c3cb442981c610a4062411da22610d208cd0df023a0464739511d82163cda88dc2b1223314f42f542b1855e0ac288bc5f90cba10843e251158c46181c191865a8e531ca42874ff789a20e6a77fc5d91fed0ab61568efea22713f41ca8e1e86f30de41a151118c3e13d27afc3971ebd443e1e78796a21b16143cb510b8a86094223cc42308f144260d881eea20f189c80a44e58ad21392363c04f013e1b1a882c5671c3d3db67b680d6a20702bc0645101805600bc21c4f5785660ddc7ab901e8c6f0ddc31b47c589821f1287fc40d216d3d7e21c8f5f018e01b40a64f438c0e3d0a87ec4c10afa1e5a87dc4250bd543e62be87ac8f7f17cc3df4ffd8aee43da3dfc6150f7d1e66053909c89ab153c0e185091ffa13542e58798a1ef10342cc47c58c361f1227bc58d0c4a13da277c1dd063213ba23cc3d308f13976331810107a2397287ac5330a860952879c5910702382278dcf1b078625e250ec54d0a922872011c023024943c606081249c6b158471a462b8c563b4a875c3cf07d9397672e90eaa1df346c0b48cf49c8b073412a4c6b98da05cc67c4c5182ba05846284c4f989e33dc0b98c6a989f05740b08c4e86af0d5c7224e938aee3a4a876c2210fb60d123c5c5fd072e1e2c875c42321d53ff62a48ffca1d70f4423c478b8f1613621c6c38d074943a628b861f09ed439e21184788f230e442174637a01214ec70444ef8c2615cc28284ef0f2218da3e1c66108461f0a274c4e3078613a2872c10b21bd438e11087db068d3b5e76b84f4a1c3042c7b050df85660dd41a34ddb8b0e16f46ed8ed29e27084c78950dd8166039a86dc5510bee1352158c5e9056239e42404f599eb214ec7ca4f4b8fb214a47a550d98422158c2a250d7822e0acc1a2502583ae4092805d00b0b35430608684809cc339847344e9f9fe63a7c7a74fff85460d2c7ff50b98d5e1bec0824a778a1229da03bc1f100ed41560fb9054800700dc0014e4b81e2392a7eec0f31fb907461af81d09e3317e478c41e38162078a84ec0b1213925d604e90b8906f25d441b4e4d80563932831c0f320c5370604e8dc0a0b7028482d5083813a420a79fc4c71e7d3ebe0778faea0df0274837508d83e24232821c0eb208506be25f81aea04f03c40654f97812e3e5a7f5c1fb1fd53c0e3098f029ef307c47bc44d38a92134a1aac52f06a918b6191862c8f5303a43d4479d8b121e72170c03105c13f363128fcc9e37183478d4f9586ee40227a0c2b121813a061ea8e81021e0d1275ec0f51d791d0614a8f408ce71d043f286729d2f187474b4f4b9c4e0cca0e8c60d03a21e9c81382170426009c15880d105d50d861b08f4a8a47148c2938f94a1ab08f414f50d3806603bc35e4f3383a63ccc0ea50d183ee1344867c1ab038d433630284e280c702440318ef29f93011403c8fc90735432e0088088a193158c2de50c7805e1d4435e800b07312d7e0a98b5ea18b14b429d824ea187) (ReplayFast.packedGroup 6 0x408223cc47904c629dc27a826314ee292c0db835911c6288c04187c18c2623322e4c7c11d9e1f4c23287cf0b921f72525c483036e3aca514c14b07f913d653187c088f30d641318509036e13d453b8479145229942a88f070fc21da45269185010513d623c826314ee15441ac8501036e13d45118a6115023fc43f08769230a292a27ac4f5036e270227ac5d30b0e13f427a83b708f2238c131835910ea3804303860b0d413ace4f389db0f8f12344d744798906098c53b85510cba13f40db84bf1d6627044ed8f1503da1f843ec88e70f1226bc23c84a714721f1c07e886312c6081486f4eb384c60d6428081b713f138e6137829694ef06dc3058a04937b05ec71748e3836e266c315c62b0b1a44c4426462b86b218ac31ac083131118ae24d89868c2314242bc82851cd906de1ac89bd1d6638e453b89bd06b2184434282630c0e182c2f685d70ba6020c43a86a1093212544d6899f0aa23fc446687df134e1e1c31a901309fa26a4315858709ea0edc1d98e01130e38d40db88e29c030e5c1dd8e009cdf267c73789869c7326f41ac8e39109d3ace24e80829cdf11846ed4a7794ee0d644de89a11c7312640414ddb872e3c1c7868f1894ef0d644de848f0105298e7648f06937b26d424c899c932f142487b48e387ae38a473848b59e42281a43ac46501051fbe30589be8fdb15447f8885086b31fbc1ac8607093226aa3ddc5511fe11c9e22f8f6e86b3181c501860713c61fb44de872710ea0d6413185510cba12fc879848311c61eec4cb47278e4e22d252ec3971c550d6652e86070e4e0d644eb4a5d8c0e257a51cc20d1e4910862108a388e771cec6c74a3988be10d2500c70f0e6922d630389d68fd715241cb87eb1e0d21d630389aa8fdf181c4f147ed8c0e182c50047eb9cde43fa3e5c7c11d9219c23e3c65d097e3c943bdc7e11e291c9e30389e30e4712344d5460d8d4e44e22e7c0af0a8f03c4848452788463d7a131c6070c1a27b4131860d136d10de2c58e3484c729743bd84370c22020c131854b1fe21f7c3c387cf09fa07b42a3426384c6183446e8a5d086e020c29385ed1e5a3c1c306848f0bae28e2293c5270a8f098c7594527886e184404187df0f0e1f3c27e81ed0ef5098e52e84370106160c30885cf1cd21fac3598ff10a96151c29385ed1e5a1fbc35a87ed0e4611943e586390f9e080c27e877b0c1a0af42e989eb1bb63b4c20481dd0976098c07b80a50e4d173e21b836906e20db421b8083091e183424c887513a204844ac4437886e020a2e5c54b1fe110de306919920361dec19dc58d22610aa623287df0fb21de43c38e270676173c2e582a9086e1f3c8bb86388ef7020c531860d13e229dc3068a5d13d217b424788b512b20db43e3877a916b183452e8a7713d2184c247857f0bda38e43f586b31e0e3cb44e885db116938e673489d106d23cda393c7271c7122d68ac84831169298e041860d14c627ac2c4860d2262466642c849b1349298e2328a5d0c1a17b453189e886b3176c2ec8359022e0d142a1848094ef29dc0414eb38c1a237253bca771d66406e30689f09d67183424c89a4947322b44f589d11472264253bc60d21e62372531c6130a96141480d4a5d8c1a182c4f74a5994b2298c2808a5c94b729dc52d45119d661442896c6210cb516862a5850921b644b42d050f1a18643c28afc38322bd465e30e86949d4707c47515195809a0212756c19d1d5a1d128c9cdd1199a10cc6e3421b86b6086a066c0f5015e03321bcc0d30299086e10d810b06f1464686d8ec91e293ae675c9076a31f0d3448b4f059e0a3b82720c4c71c81453e2f3914e9c6b19a471a497580aa25d279cc5fd1e71046629f81188f8317f43e04a1d8a9628727a8c5551ea13f9601a8fe48f2b15542808f510f2a3c0a8c6c5532309462e0488192a313174c63f4f858a5a1a0a312c6251f091dee4e8848313210fb63bd83ec919b233478a5185872e46128c3c7e10ed24612466c501119938ae1e78e2aa30b102c85b47778ae614143bb51838aee103c2cc51298ae61662466cf050f9d1f0e03e824c8f770e5c20583cf041a44a22f9c8d1050a228208ec465084617cc3e1811c8eef1eec3e746c192262334142889a823b1b043e68777023a1f3a8c0c9f10a1227fa7cec0ad1f393a4e2a68e92a2f3268424789a2a2e31acc78a41bf8ac6162c0df516d881e167a7c3c4110a9a167a513c40f144d1f2e3e687cb0d6638347c3504781de411a887c557221d45a633182090a9e1e5a809c5f12025282e207841114152466208891886c315b41b040cd9e3a0332118c231047e1512730c5231cc144d62b185ba866719dc1994343868614ec89a41a18a9619ba0cfc19f0086068278bcf170f99408610690209d6b17cc75a516781ca18bc2ec91688f7f17cc21087be9c8313242908be08f3b38fc18944ef8952215a041c4ef090a020a277c4ef094b12944e744ef8106279c8bc80830c52459c1c1879d13c23904105895721e6236c10689a30be6108c1e984ef0ba3127c4e244ef934615dc33183830c5203947e689df0982184c277916d0ba139062a6917089df0aac72084ef062d45f630583630d05459e041848522cd45e624289cea2e3121c4c7516d85462432886c161191940862c283cf0f593c961e9910c8107020c4f244af84063c8a197c53b04a5)))) (q (q (ReplayFast.packedGroup 6 0xa2c502863109fa0d4c19189830ca216dc08c82950f5e15441918319122e239c3f68963231e3fcc26489f90fca06bc3ec8e270fbe1cb43f0857f105220ac2fb85510cba179c25e82a322b608343d583390592218c3cb836900ae02bc35b89cd0f8a0e2c23b90b882330a0c18c888d0aa217dc48b88b306a2070c70b87dd054e258c5918119034d0a9e3ef872d0fc23b3c0e18b5316a2136416382cb09720a9c75f4997a1760d124c1c5370a5e0a942dc49718bba179c26484cd06223b1c2e6496f83160e1a47cd03b164523be8388b2c91d7210c189486b8bba14fc2f3852f04a2238c14a8313070e21ac06f818b1dd5238e29f852f04a20a543d7483585863f723e0c2c316a51a965e38bbb07c62a92145c28b13fe131c3e086a30d4a072c19183530c9e27c441a88b30fdf1fbc48b48cd95ae10cc5bb48b58bba17942f385e30bae04f40958eee8fdf070c5aa47c1851627fc41a8be113ce131c4f8853d0a5e13242908653078e0f0c65389c1205e266c0a083fc8517177426384c90bae1fbc290828b0f8122065ab8b8504522ab2436cb57172e0b0c57447d190c6126c4d7428b8992131c3f785210c9a21b431889ff0bce13342eb86a3039619fc0ea82e513e220ac41488b3122e070c5a28b4316a603ec14587d090f717742f285e70bc6175c0c0817d1ddd21de18e8a011ef121b626484c70fde14842ee85d707920a7c32c81cb0d451fbe4ff85dd0bae1fbc32b88768fdf1a944ff86310fde20d626384c910f627c23f7c7ef13fe20d4566886d16760a7c5c088811123239c14288b2910314dc29f827f06fe069a436c031172a21b45aa81fb005a026407b8e52906b2e544368b5503f600b43f78881170220d459d80f7014a20ac72948358bba179c0d381831069223626389f0910321a414d487b89fe27e243cc597170921de26384c913e227e427f8e4090db131c26681d50fdf072c35187ee90d717742f384c9099a07bc18785ed070d21a62ee85e704e609bc187486781663baa425c07b004d210e0c081a6907f131c266823b03a910c659d8431164d1fbe2ee85d70cae131c5f0918114051fb629b853d0bce14bc85e47dd854617fc10481c31c32395c16347c396662a8c58a809f01e23ae2366c0bb0d991f061e486588f7703c40cd477b87a20f4c4c347658106278a39ec8d9050a22a2356c5570bde141480b87d48d0f328c2028e028a33146488846158c2a1a1c35689ff1122126443c46ad93fe12742588a3e8d0f1a1c09083750d0f18544c1897b093225ba315c2b50bd5185630a862b06fa257233bc10d1ce118ae42e861b9352126c4f046158c1a2572308c4b31ad1183608b90e28c1739c429c914a875b012435e87470daa432c1d64607869e08241b685830b4117b6187818706250cce15185fb0665118e30d84628b8b19a488c84808a4b03fc33484250c4e446c7384337897e458a132c20d04ca3b7419b43ef8cee0ce21f4c3ef0a4a0fa22e0cf071d923ce22d0c6870b42171439e45a19cd21704343457d8a9619c2291c54b1d3d13c668a81591925118e2be84f086b319a487d42a98a4639847a5867084c7392451d41b7896e37e207fc463036e0d64041848b01fd06de2d0860709060d6423180ff08c210f430a82630c1617b40db8e6f14922834280900f1d6906de1ac846301fe118415481b704c6182c3158ddb10f6125c04146079342168607f835908c6124c041450d8dc21ab401e80c8855306dc1c182a889eb1a9c78844ed8a1214044f944d380120712232c48312a910ee01a8ea281ff0d6423180ff01050aa6303860b0ba61a4207fc0ff0ba6182c0db86070d2103fe26981b70c160ddc1c1838101fe0aa4446884310f6182c231884b04c611942a9843a88cb12fc2328765230a10ea232c7dd0877120c43542a9909e098c1ac84630f8215443dd87e10ed246142d0848310a903fe24d84ed036e0e041bb836909a62684131835908c61eec3ef87870ef2119415e85ed11a6253c10682a901fe120c4c3839709ea42d4286843a89db126c27644d388c606dc1ac82630c161244246860d1f9a184426991670f8228c2308c87b0f8221da306c1b7091a12441c1884e8b43238c43444ed8c1626b2269c60b22ce28d2231c1b70c0e182c2e9846307061a42231c9b510a2124423181b70c0e182c269814f0b42162427644d3933a134c24d89b489a7134c4cb87ef04c615440db84bf10ce21b43f687d90fba43cc41f45a1a26206da276c60d1101134e24189b288f30d7c3e1446388c643cc0db4463936a17b41318359119a1fbc23c877b0a1215440db85a11e2a1f843ef8ecf0f421e343c384d308c622d42cc841111d618ac508906909d91686308826306b216843f746118bda098c1ac88cd0fde11e43bd861111dd22d62bc88ee8b4314242b7835f00fa3c543f08ecf0f1a134c86d85a1072a06ec20490f507f91dee2848551140e154432e84bf14a225c43bd88f888f3120c13183590fde22d423c85090aa2283c503ca23230511e62a884790f721acc79048b58fde0d6413185090aa2281c1f08a2b11de22d42088579202d281e2418a068ef728e43bd4a23a2e21ee24cbc951119b06dc89988cc8c23184445248cd936606dc88e8851092226d2231c61508c511e62bb8996836f06dc23c89c089db184c2bf84ec8e83158c3a047dd8cc6) (q (ReplayFast.packedGroup 6 0xaf41118aa31f6641d40748b150d9a2be2378c1e70e16022c5b18b4d02822a8c1abc143173a0a3e116908c82e32ef405180a715460504599408b977a1ebc04580a9013a2ddc1378ac48117022c17d8af901d20bd45d984770056393c3778b4081171ebc12c82f517660bec57c84c7099a0d5c37886ef0e321b5c1478b7704de2b140b8919501162a8c2008f7717762d341de81fd17810a3e3d78259098e132426681f904022d345e0835303aa14841118593051d2d060ba874483cf1bac0f3835785f60bd457c8bb30e8a056c0b38b33068f04ac58a427b898e13242c985971782193c29041e796c61c5437f85dd0a6e131c2668b4105ee1a5402b8bc304f62f040fb81e709d62eec1a381e103562d341a981d503961a821a3cbb30bba14dc34a8057178614fc2f3825904c2096c1b8836d158a2ddc14e85b706ae0d1c478c1851ded0d5e5de884902fe0eec599905101e2029c0ce41e7976613240f381e506da06ac4ad8b4d20620d5c2f8427b9766177429b8bc316c6179429f84c70992193c1e39081177a0ef41e48b7704f62eec2288bbf04b610fc1ff88f096831bac57c80e9015a036c597c441088a2efc1dd8bba95d7053c5978ac504e6062458a815115d52cbe0a7815915d7069c5994abb806a07dc35c4477806a00cc5b182fb15f107760ee83190bba179c23b4a8182861a0a53bc17f034d299601a8b4d20da06ac77e4a638bce175c41f82e72061298609e8b3294a302b47784a4d827e2e72525c1411545292607880c8947717c41118070946b07d40f04a31821239ca511c8ad09fe1f22508c099014a2aea396c53f0a5e1cb2507c50109fe27ea4fcc9f902a2054c5584a0d8b3639ac2be4a078b6a0a7a501c5731cd9201e4038b2e9403431c36449f995da059455a40b5899a132c03080b5004d27c6027828c932f062c0624983813225be47c808490cf179c26384cd0bae0b941738f7710cd23e636888eb8dfa066a466c89113fd22ce4598bc690d721ac59a48b397a213ac5b3488d898e132c24183a490d72c942758b3a90d315442fb90871e29212e5518aa908662a32419cf2b15a11fbe2688b528fcb2f845e184d116ad1f7647c8b3a8fa723345bf47cd95d2412458f428ba0922c320a2c53f0bce265a08cc183034d015e02b828b02321a744c1814502311f2e29785d702961a0a2f8c4c7099a07522e4cb51152a0f8c5a642c9964e089c59641198992131c4f881191406131c4f885f100ae279c243899b0b9227020a2c51f0515015e02b828b0a3e281426389f10bee154426489f905920c645018f171e05015e502814500ae131c4f888b30f9640c43f747cb899227e426389f1028a1f7416483190bce13342eb8323140607541758f0306923c120a2c5370a7a179c29790bd0fba0b2418c80570bce131c26485d713e227e40a2832314063c0c3e987cd1d9e1acc86d8ee103760d24175414592c6015c8c78bab028a04dc58e414580ae258c8c78bab028a050c59d414580ae1f7457380af17560b2481884c713e217dc2a8822301e21f944318833160205143a180d70f561f2c3758aab1d563cea419c4c913f2015c26580e5139a0ed463c89ae8fcb05540a88bb905ee2c023eec14900ae14fc2f38bab0fba1f940968345105728143f6d18f12c51f9602b903116aa2eac29f852f0fc91f7602b8bab059214fc29782d9140a2d543ee87e59556095411688b28fbb14fc2f384cd0996326c1a28963069e22cc068884a8f8b14dc29785bd0c9e16fa3d5c24102660d9c7b082968f432a7c5ce83e317451ade8168ae8897b2a4c593822916450e2e0ea82d504a50b2625e82c90716179c2eb86b702920ba23abcaeb1566056458241458bca14fc2f3852f099a132c128814500f604cc7bd46b7897a0b241c5853f0a5e3a8448b8a05098e27c402b88b31ea21d5c3ef8e168717179c26385d705ca27c41c58a04859312f429f85e7098e14bc2eb897105920b944f88a05122e26e40598e730d6e2d240e188b30e5b01ec12a46b7922e14dc29e85e70a5e463c1a88963217a22ca2f6cb2316520afc59642c98bda0d6c14585ed097a0b222f6c971097a17742f385d70bda0d9c174812f01a2051477588691c7225bc18745ed9e6a0a5a288cb6f168a08a454d44d983f607fc5a144bd8376015c26389f12322281223bc8eb061d0ce65ad84eb171d06be24889da80af177427e80570bae06bc32d83c506710e2e29f852f049e245c15388b28673177427e80570bae06bc32d85370a5e0a2c2de8971111a18c450285930992133423883c107760ce4763884308ee0e2c41944778992133476389710bba179c26385d7206220fc7bb82e70166437417c85ed1dd50e2e101906d11f203dc1c5803508ee2d445a780a709d6144223bc4d103562ef45dd80a720a90e2e5a084d116c50ce62ee85e7061e07742648f150fc21e844fc89cd08c626ba165d0bb068d0b262ee85e7052a09043d7886b061d015e264888d00ae0462153c3511db5015e44684fd0a5e0a2c29b80570b7616f4502853f06a60c8c3288917054e3b8470b8349049e22ca153c28b13ce0c8c48b83530aa20c6429f852f0fc21da415388b304a201b420e89af1c4a266a153c7df0e5a1f8476785f70aa20d440e18b5309b20b2c21989c080af015c0d7c4c713e2132408cc9f90a02280a02bc4c713e2) (ReplayFast.packedGroup 6 0x27ea23bcb3b077e2cdc26384cd099640c482c81d5057a0b5456883c1167203d4830802b044614fc2978a9304a6028c7d98abb03ce2c9220bc4c912922022176c17f21b90226044805b077e0edc17643ad893221ca0efc49903bd0a462028aa48113016c0448291076e2cd2148c05b077e0a42083c10714610a4623b805a8113016c0448417027a0f0c1df83a70a6e020429f84c915c61b4c5da8291075a22cc5b3828104c223da1d6c3c105f62f3c57e8fbf0dd63aac3624291976a2b8c0158bd10a6e0204018853f098e2e4410180f30db22dec13f894b04be0eb414884ff11e91b665c88ae317a217742f384c70992175c5318b5105d20b0c490891f0a02248c1e0865a8da702040a0887b034d1b1626384cb074a0f841fd8d9d154d173638986d8882f0efc59b408980b617341e18409013a131c26583a507c20fec549804d00e61b1436786d10e9e022420b82590b260a7421845cd80b6102423bc4c7099605041d28081025614fc29e806b111a0f0426684cb116a009c1f085dd0a6e069c421814f01c21a547cb847700ad16ce5f0887917a911de5548aa70966077a234c0570bba17941db845b1c920d5e51681de868f02ec64542ed880610145e342578da601c2123c1c513c5077637488ea838b131c2648a7c82e302cc739413f8b66148202dc13f078a05c402d8adf177e12d4530417180b62b7c0e28bbf0262052409e8147162a2e745998aa302ae03e40b841c5878a04fe09f8bbd00b62b7c25b8a60827f016c56f8a61177a016c56f80a7027e2c540ab81c501ee2e3482c8b4d0292051c0cf8b9d15461bfc1168eab20e9071609f8b1502ae016c56f8149028e2e745518171a082088c11685f11699057e234887508d904fe02d813115bd016e09f805b171a031c0ff81fb16ee298c5a6413f827e016c5c680f302be2be405681dd1546091c06481710389091e02d8b8d098e133415e82c305822d345ce824703b107760af8af9015a04fc5de805b171a03cc26380a3038a032415e82c3169a0bb42e641c58066016c5c680f300563c720afc13f177a016c5c680f30056057c37181dd04ae2b1401886b90e160d1c5a682c320c6032458a80ab002607146458aa3045a1eaa1a3c05b171a03cc0af86e3018e179c2eb9031057a0b9c06480af026e2c5212bc15f0dc6016c5c680f304ae2d343668b15015e032415e903084af057c371805b171a418c3668b1483bb016c5c680a9013a028c0538b77158a2a8c59981dd00b205fc5b1826f0119057e09f817102bd079e13787ae82bf00ac02d8b8d01e6393c01a8b63000e016c5c684c702be0bb45a682c30ffd057e15e8fdc827f04fc58a80af00b62e340f382bd02bd079e02d813f162a02bc5c681e702bf057c7ee41e780b6079c5c6413f827e04ac599413f80b62e3407980c7027e029404f809916ee2a8c5628a6302661b344dc8af9165e05747ce413f80b62e340af813f057a079e161834682bf080c1ab413f80b62e34079802b06363f7439a80071c9d022e079825680b7016c0f38b3301e204fc045802b078e2f045bb8201014a11dc29f84c70a5e132409a81371546094c0af8a23115d1eae09b8b9c851f0134038427b84a20d9a0f3c12b027d016e09f81e70dbe131c266827b1546016c7bb8133169a2e7416281290f8509ee04581e71d561eac1478ac5009a09ec038428f851e04fc0f386df00c226f43e1cb3301e2250c06447ab827e027c04b8b33137a2b1238cc27303110a3e15e9031169a0b145ce8137027d09ee111827a827f04fc0f38b15015e022c36f828e827f04fc59982bd20622d341628143173904fe58a813f1546022c0f38eab20ee088c0af8b7704f70a7c2db8bc2827f2c5405784770116079c36f813f166603c406482bd20622d3413d81fd06af0f1c5e0413f827e293405781e70dbe032415e82c5068f40c45a6413f827e022a147c0c9027f03d409f427b81162c5405781e70dbe2ccc07880c9057a40c45a682c5173a09ec5bb8e330b6e1f2c3d5427b80562ccc07880a50d7a1c0458a808b02ae067425a813f878a2efa045c0c7005617942f384cd09962ef40458b63006a05c409f8b7703e60a3c59980f1068e2ecc13d825904ba2b141ab871900b2009c4cb808c8e330d5c147808b16c604fc5bb81f3006a00ac551815f0f850d5e09f8b7701162d8c015803502e207cc1478b3301e22ef41a38bb304f609745628259031109ee13d8bbc868f07cc01a825b04f70a4413d8bc2851f04fc5bb81e702e23aac525815f20ea0d1a0afc4c7099a088c11481d5169904fe0f3870b01162d8c0b88eab051e2b1409f8aa3009a057c5998071044617c41ab8b4c82bf0a3c562813f154601340f3808b16c605c401a8bbd1d5600ac0788a3b169a36740f886bd0e021b54512815f0e322eca512c0870816067238ccaeb144904fe1478ac501162d8c0b880350056131c2668f77169a07c438c824102660a5c58a825900aa04fc59980f102a61af436a80848e3313342638f77169a079c36f8b9d058a04d40a08b1516661bc60578a48851f079c0b886df0e322d343788b3301e20a3c02c8e730156052c5ce8a65858a0322147c02b01162d8c0f3870b02e21c645a681f1006a1bc459980f115460a3c5ce8a65044604dc3e14a65969a07c414b825914c91c660f38eab098e133481881d51eee))) (q (q (ReplayFast.packedGroup 6 0x179c2eb85dd0bca17141fa8f8b03961222039c201040607f41c58b6e80c3131c264813e80b7016c1e0805b0786016c1df80610332131c26484cd0e1a01cc1fd8bdb034a08040fb903103aa2dfc5b482d503963ddc0f7841b0e820d4c3538ca687f7016c26384cb20c201cc20a81f707f61c3402d83bf00c211ac5b384b9082d11ae03083fb00e610540fe870d04020e2c022805b077e066426384c9099a07bc17d846b194e12e45a881d5107e0d4c0e587410d4d0e2e29f84c70a5e13345a1838b206111ae26484cd03de096417a806103ce106c5698a9516962bbc55b815b232a38743a2441b898e13340ea883f06a61d041234417882e011c02284c7099a2b545ac8a971db22bc481881d5057a088c7d990430dfe2c2c0ce815902b62ae438c8b60882f011c02284c7099a0bec56a8a971db240c40ea82bd044611aa20ac3fb00e6011c022870d00b60efc03084c7099a415c57384152062075415e82230da611ac5554415808e01140308ed905ea0bec5dc8b0102b63ab21fdc0730e1a016c1df806120b20edc76c813105f606941fd9057082d0fee82c8ed905f601140fe8809111a2bbc58484b9213906965ed81fd16a501ce386805b077e018426384cb00e62f3c5ed80a711ea06948309059074a2aa409883e116362dd484f8aff0d9e05c43a781490e5a106c2c98597053e2dfa0d2c07311d62f2447a806100b60efc5e780a721162b9401582db034901ce47a8072838b3a6c35c407380b6131c26587cb00b60efc4758061099201cc05380a50a0241ac5bd83fb03ce22cc50a407380b61c343e088eb00e6219c03080f9063210543698879038a1ae40248eab0e9e427c4348ae102622c5a434c3bf10d241644908131083610045848ab30b26165c586829f03ce0a741118b0b04b23f02434c3ff15c50716433806101f20c6443c80490e9e1d8c3ba81c4882b1c34475886700c203e401586bd034b1c040d241c580c203e402d83bf09922a9c552841b0802164c2cb8a8b15320a7c0f3829d02be071411181cb152e09641d48fc10a1e21a453f41a5834a0182039c86700c203e418c805b077e131c26583a507f641ac43c86b900923aac3a78415178e2a9c84f8b1900e636747188ac908861b3457e4879805600b401488791519219e3cc82fb15f51f0602d83b700c2016c1df8bd1014e415c07c84c709962f2c01b86d3155600a435c86bd1d561c040ce814f074a0f840398d9d0096023c56646d38da6016a386c05b098e132c3e0870d10ce418455546bf815e1afa433c05b0f821c342ee85d70cb601841df84c709960e941fd8aa9154e2a6c31984b913c51f062ee85e7098e132426688670402080c0fe81f716de2d145ad81d7107e298c0f387c114f1219e26384cd172a07fc0fa81fb17022dac5aa81e703ae20fc53189710f8304c4433470d91ea018438687c100c2027c014805b076e22d45e547c180b61f0447a8061013e00a438683b7171e22d601b8eb68f8323d4030809f005217742eb865b0e1a016c26384cb0f82247c57283a5076e0f845e482db0d9222d2490cae302622c623e0c8f500c217742eb865b0e1a016c1db87c1123f18cc4f147c19792080c030809f0052016c01b82db0d9200a435c86df098e133426583a507c201cc3de800d044603240ea87c091eb018402d83bf209d23ae1db805a916b01cc6ce804f159602d458d488da0b23b645a7844305f62bba43cca9520b22a6a404c20303fa2e4482c8b508ff7029404f8a988f8703e40758afe8f3300dc01a8b648e3b1d944da470d81f21b1607b8b928a03029c38e447794aa1404529446993c6020c4924417963a2f44580879917b62a1c5e540e18b6e1a9a044c67f0d4d0186030805b0112223407042d78992202420b8a0f0a12251a070c5dd0a6e069c0c1817f0d2a11a2044c0610112016c2ee85370a7a14fc2f383bf159204ac0a08143111a0edc559806b15820d1445a8ac71ce6069c0c080e115861a541958e4907fe25aa03bc0b1208d018602d8089156a0f0c1df8b3b08ee2c8c0fe802d166e01841e08b3900ee2c9c36280a905ae1c348698aed016639cc02c84bd05f62c947bc87ab857a395216bc0b5160a1b2426384cb20c20e9454983e1009e416a03bcb37098e132c03b80a320c22a4a03bc4771646079c59281ab00c20f0459c80b5167607f401684cd099601dc5498059004e02ac0598aed01de3f9203bcb25006a2c1459d8b2303fa00b426384cb009e01dc35c8eab215e0e9203bcb05009e2c941e08b3901f603bc5948aed0f560f8472a82bd05ae01dc1168b2c8f57131c26583a480c32cdc56886d31526028c3e187ab08ee2c8c0f38b25035600d459d81fd005a131c26586b91d56018458287cb213d01860f38b25099a132c03086cd004e2bb40558fe48f872cdc3698a9301462b4459d8477164607f401685370a7e14bc21885bd097a09443fd87c30d9a2bb407484c709961ef43e5c3e107491f0e3fd8a9315a22c1483a86c90d7a1eae07a83c116711b6659181e7164a06ac055805915a217942f38aed018a04cc7ec8b2d0dba2992369c4cb098e4182362cb29167617742eb845d0c66196c3624477967611dc5948203077e2cdc2ee84c7099a132c2eb83c11672196c07d86330d8a3ddc2f88a9304460e941db80a307c22cd401b87bc8d8b14dc29784310b7a) (ReplayFast.packedGroup 6 0x175c2ec85d3059d1dde309877689ab17d426a48878cba443a339c5fb0ce522162a690fe90f3420c25b8eb10db921a605680c889b703fc26d46d387c61b4a008c17301d202b42228011148d168625985a0908f211c4304809901235b40bb8c72908f21241a788389013058c0b08c988fa31f4424e87fb8932213a165c53f0595087e07c80f70c71048e10f812286070c0c2f54133835604ca174c0ff05d11f2e757815e8f8303fc72a474389e63a423a0c3ad10e6123444741c58052071206cc15101b1004636b875d010e00441d5473789a210cc493472d85b240747e9470d805e029c07b86b88dbb05840ce46d98c5e1142186c30d1e8e0c42369c09f213d1b3e015802917dd1b36429849310ad037618f873701b908be2a78207050a08ba357c02d1ec51a7e07780d88c931044206896c8c83157428d90cc8b4303d4220817302be3b143d445198052027c320450d880a3722280c54b22b5127e1618d3c88d7162480f445b9ffe070c713872a88af370c614822d1b0d01160228dd5058a334222ac35d0837157c301869d0d05011615f8044882f161c28c4415869e16821d3c36d1e9d0e2e1cb8e171d92384a1a8c5f70fa90d1e0198e5a867f104480b42fd8a9619d2148c16918910a0669f82c51ab1077e6a28d7509a235ba0e3c61d224106963138f888333184c28287ce831b013404b8257232905c615186010aae3c2a09fc62f01fe0aac1ac403b872e384a01cc4d105fa3fda004c03900160024003800500760b142868fac82673fac7d09062818b239c05ac36f119d01161618cd680270064009804502822bb2037c05b072a1ada022c013028e004c09a8045002600642f285e7018a01bc05a8ab5013a0f1459b4045802604fc022813302820064021805b16722b4455a8b05086602b404e89f901962cdc36e83b90dd23ebc59a4133899a131c7bb805b072a175c00c85e7025204cc59c8ad116462ad459682eb08660b1404e8927166e0f1c3ee4045899a004c2638f770032010c02285e50bce01bc06281290db104fe2f280130032179c05a8b2701362ad4324806e816b0504009406f899a132c79740138032010c02d83950a7e14bc05a80a1031a05c40cc83b900262de45938af316fe110c09e814315ae1f4c12980ad1f8a01bc45d4013831a02d404b801900b6004c0f38ab515622b2c0d3814f027e04f4557413f88661d0a009c171078e06341dc80b5012e0064021804500b604fc0d28b39164a21ac59a838908860ebc7f08761002640f20d2c1a7034a140c56741a5834e17742db829f053a072c89086a2827f02d404b80190bba179c576813f156106662ee85e50772115a0c6c3c502e302d405180a116f6025c56481e700322cdc2ee85e7027f046418b40b5816a2a942ee85e5027e0eec22a413f8992132c1da40b5951e016c2ee85e5074e0e2405a8a8d015a111422d813f02e238bc5458173080a0e2a0b8c13f088a016c1c485dd0bca179c2eb8a910b8a05a41c58885091a220a09fc44500b60e241d380191526177429b85e50bce175c0a7838b05222a2c0c1817b0d2a17140ef8056816b006409e8a928033016c04f8099027e05c48358a8b078e079c5558a9707722a941c484eb00322a3c05a8a91016205440c683af1fa240e20c6c3b9154a110c1e28aa8816b016c1dc8aa5071202d4546815d088a3ed43d44019813e05c404c8a8b0d9a05c404f813f01322a2c0f38a9720d60f1c55583b9154a13ac2ee85e50a7e179c2648a910032063454f834512b60cac55082f9078a11420c6c171013e04fc04c8a8b03ce2a5c83583c715560ee455284eb00b6131c264883f152a13444f44019813e05c4548813f01322a2c0f38a9720d60f1c55583b9154a13ac02d84c70992449441f8a9509a2006420a8e731542055406f8896803305c404f813f01322a2c0f38a97152a06ac02d906b078e2aac54680af07722a942758389007600bc025818d1542055400c86af0e8e1bec83983af093e04120c6c05b078e2aac54a84d1151a179c26385d703160bdc54d82e902ae0b0c4234171827e029c02d84c7099a3ddc0c6850102962d4402c8ba3033213445e88135163206940b8841515c62ed416281551c9a0f2482741a5831a140402c81a51ce5066605384cd027e131c7bb818d16a214040f38b670356016473980ab02962e8c021853f0bce066419f81c70e121c3c371828115fa05c45328ae28503010c0228fd8838f06ac02284c71d4a071c1118351069601fc2438980833304fc0c6850104e6414a0c6c4cd027e131c7bb809900b6177426485d7078e105c5668ab709a20ee456383c515960a047638ac3031a0d1c17d8ab30cb62af420d81550c66291444c83a901ca29ca0c6cac315962b1c0cc805b0bba17942638ab108ae110c7db815b155e221c64d818c8503026420b83c507722b1c02d813f078e2b3426684c71eee2adc26880450bba13242eb8ab909d60a04542850f0caa1e942db870b053e088c86842818a6e14fc3188acf0b6e0a7c14e81cb05020e0434f441b95962b342ee84c70992175c32d8abd0c662a121c5c0430715105e09a80591ce6023c06f81a4882b062c139808c834b17942f381a487170e2c06c43fb87120eaa1c5c6ef0eba0eaa09fc0a5014e17942f38a110ff62dec02c8e73027e035409a81a5828e031209fcaf3068e)) (q (ReplayFast.packedGroup 6 0x3b45db83151a852a2e0198a8a9587317c0ac8cea958305846234abd814e068a55cc15d19d92a3e0198a8e955f2abc65f4a7582ae33920eec1dd207129360788a4c9493058453a475189a21d44524482f840207e40ff882f1b1925be02681591c8e25bc37f82851d4d2ade2c98d710b2e107c6b74ab1905e2ac20dac1b503b22ace26685ea905f20bc4b24ab183f6080c6c24aaf9972165c6614aa59a9a165c6ae40cf83f6033a551c0f71876303461090d102a202c481f870895430afc488c91109fe243a54bcec31229033e16180ce951f00dc01a8d04951700d40188c4a950f40c48aa8824950b3d9c607428185020b041618d40950336341608d9494fb058463b47518ea21b2253dcd57190e05646844a799aae05446844a7582ba3132539c86510ad1d463a8839e94d307f40fb8d7c912721944494967809a420a4a3c967128e1ae24a4c0f301e203a467b49479292251a51ac2ab05d51b4e6948c290da6371a0d5cc07181230140d58a3494cf299c04f80a71849299e60980a31aa129965328a6914cd2196208840f10c929a6051809d17c9299e60b809718e1299604f80a701322faa530cd2518e605946814a4b926a292a411c6231045294e0b98cfc949b03dc0758cac918324d44604a0d98d205cc67a46cd8d9a213a132c9ad11ca25844ec826510c117be2a585ef141923e669b8d7702a2345a190c0f111f1033e07980cf0641292e6208cb302b232a2476ca4b11d3104420689a29113164c474888911d9292e4cc9191132129166578cb519b600cc075815114891a263338fef0d123fa2524c22900f1036e05680da948f448404848dd915a0a1446e4a45805e3c8a51dc6510d4d28e6115828e91f303d40748cfe810f23e40434a3781d603e46584a3189a228b611488ac944b00dc7274a2391560a1446d40059d560014038470d8dbe1c3250ac5691423181470f488f81e2017c35f86e300161d4c1cc488b911e222a4cbc7a91ed63e424c0c0371e4521f6246849913b51d063a0887c92f714bc29e83fc880310046e08fe707f525a6139809292cf00d40188c6692cb25944b3820103e636924b3c9651b3607dc6d9496583ea080c0ff8da0929307dc1018d46928f352c0fa8d5c928707ec7934303888e0c0a49ac157052100465fb8c0b17da2f8c2028010852324d40b68290926b315c0b98ce090ef30445f78bf9182a303c07481f5058621da00ac04f009a315a006cebf0866003400a880e902f101440b493188060ffc64f491f8a5a39da22bc457183e247a497c6970c06382c2968a808d1f3e14347492b898e15a42a2441584121052168c0ff05a1181e2ac8606902f025c00841b38366074a03bc0b100ee21d440b48fb840600ac07982da871f12242178791028e0e3c1fe48c580564192031c26f00c5230e05690849183316c68d815919c922f6342888311f6230a441c883091e125445e4883918a122c46048298822220a254c8290952225453884a314e906d60da81d888b70a8c1a5845a925346341cb894891ef15e42bb857311ed23ee25088be911f223c24784951251223e49884a11255222e49f8935091624ba254c4a914ce222a254c4a922e5222647d840d11e5220e20688b890ff08b426888ac90e319244b4897a8c9319244b3840f12c921be6948d370b2e34ea41ac229186920a6414849d092e124453448299052223c2458888905312542478882904f12dc25a8e048e6f0b1439b43ad8936125c51b411f823e127424c849510dd098e724826286af0eb4247849d10e1098e1ab826314e91f5e3168e3f0fad0abe15781d4904703fc19186568faf0aac19182e887cf108c1e883971e721f5c3cd84b30ed60f9a3ebc3970fae3ce200bc01703c920862a684112251207e109908e9037157c2c486990b7120660578834902f03bc2368ec50d3d204e051909e901f42841f18fca9017131c30285ea8ffb0aac172468186ba12222b5c4d713be163489891648a931d9443f44d78922123426b85490b1a44c44274549891a269a26bc48d091e26ba12bd097009a095a1f6c05d00fd0e8e1e383a287d318ec4a5402d903e208c1f48827005a208434e841b005200ac0a584d6805b203c40b83e9104e206401686810cfe121c405881322fa0fb430087fc805b180c2a48e2d0d06206c2b5802d1015152634b8548901f0fa4242882687d30fa440784831015203e2ab880f0ed21f84414480f9286203a414c5571fe2204a1f4c81707d220622a4c48f10510fa6246880e805b00b48028029005e0fa21f6c029005e0f442a683ed128d00b62a4802c92d7187485f494b816e034a26bc14917e900b6016802f09fe135a1f4c41107d125268028e12928f108c8804943805200bc8754927929a0d3448141038162059c08149238ac63fe2490c22b044e306a48fcc390452365a034c06907bd0df6333914c8687042c1be834291eb10ac21283b491d716442c681ee91cf2bdc34148bb836208f47bb8f330aba435201cc1fd00710cce1a6833284cb0dac132443b805a10ea091c6611471019e0338122916b00dc35740b586e202d21d6c68507591e2e2a9878a90d303a443448b3815e29ea004c22d00110b760f882dc913302645af4429812e465215bc2b70851225e07f8ffa911b03fc80042e581fe0b92175c0ff05d50b9e07f82e68c1f03fc30745d58baa) (ReplayFast.packedGroup 6 0x1a2412482bd0296164c14f83c5005a44c40498a7304f207044b285fe805b063c0168a728a1b1b34073802c862b11cc321864d232e14b434b84890782387c30680070b260a7c32883c50a1a01e40ed864914ce0c5448146cf86ce299c482890909262432125cafb06ce092c2cb8a808c4b051c4bd45ff92921b3c099450d8fae0d9a125c24b1629142e539883b0f5d0fa62868c8480f301e417342af942e359203cc2af05c5001e03c807d000d09162f385e51009001e003847283bf34040b48d22800f01e4326863b0d2e0f1400383c1025a0eec50a86250272291c0ef80b30489001e32682d100f204d432680790c8601ec00386510c761a5c1e2814107d20f0450a8a47048a3fbc3448021112e209455043e98d2e12242c983c50c76193403c8007232e14e42c88a470f660a7401090c50782073c0ef42d380b60a864dc9044848b063c0d541df83be08de0c78fef0325077e07381aa80f3164c03c90f3053906ae3668291126a294c55c8ac3141613440d540798b26001c23982db232e01e41dd864d0c4a190c31d86510cce2c94126868907d20b4c0e682368357282c476894509fe264a03cc3c508e6164c00382db232e190c31d865100f2077c0a68245053a3a3c895912114c606aa122c0070b2611cc16d919700f2077c0a684830ade190c31d8667164a3a3489890f083bf15bc1e081a707fa0e1414e891a82672abc562803314a101e6239864d0782001c328863b0d2e142c0a68489021a3d6c23e847f022e03f43218e2f077628542c982db232e0da434b8667048a24b41aa8a870bd60a8403c813303bd01e62c9887112322bcc03c4245942a0914126450b8b260b6c19ad131034d0c564828915120e1fac48742db8b220a7419740078296001c0e583c10a7a17942979149078a3aa2168c3bb0c4908de8798a2e8383294c45b849e83571644333856f227643c2099c6cd02ba05846294079943a164c4388919141617fc19a8ad4800f04dc0a5800680731b34016c8c10521001e23986430c76194432686670b26001c296853b0b221a2c14e82510782285416885e91f2600560d888ea802300b47914007878a11cc321863b0d2a1a2432683c1142a194431882230cce164c00383e10ade0ff41eb83bb06be050c0a4886504922b945108b091dce0a74532825904da00540088ab91546063403c8ca1193a1b2453482da8023004401c819b189e080c52940398dfa1bfc36886c31d561c2c3838079035600e444c81f517cd004654786b10f7a1b0c0d58935096e2af2003c4730c8618ec34a86890c9a0f0450a86970ca218c411186670b260d7c1f482370286001c14e825904da38841398a6515160eec00a801115722a8c0c68c89188631d4630813318f9004648c8a0b0022142c0e08a532322224a008c24914421fd435e8c4f126a292c36482c300222b0c8378c58802b29941248a2110ee251c00a8ea6800f11cc34b8143091211d4328824914420d7c32686430c62088c4178949062a001c55c8703199e342c6168d2b015a1bd2381caef1489001e0038a530b2e127e0ae8a74800f127c2cb8f230066001c60086f519dd127e24f8033000e2fec37a8ce4893f393c38184b703390c564a48aaf062a305c6908cfd015e05a437a4315849228845528ac5006602b418a86bd0dc61b24064849f150a297c55b423786be11cc50a8667046e0b4423d886495472a8c61640399856306401c8c2e90cb0b4441280210f2108ce1218232905f2ac44178d7f03fa36ca3facae310ca1fd2571c86515790b4616889f4925b0b8c531823083bf077c6b98ae319fa11144964b4190b613fc42c4b3381ee39424c9c41113252cbe297853f04a9091673f8fb91d9508d611a82450a892c96297853f04a52c5e33380e70c523fa2526d13101cd285e6a785971ac1246e2998f1e865f14b419745098a12141450b4249949a246a11bc23704912b963458667031e0e1404882171de50496585831321e6049400e81ee8c9324643248b1715ca2c5258bcec3069622c258acd811b620b0c6654a81808a2a046644b0b86ee3d92125cec31f1908e61258238961314cc885481799a637946888c8f102e30ca57dc905081e243257cc95b09fe256257bc8d3050a228a572c59715c92bce1a68ad495df03c474c87ba95d71d2c1fd4281850232dc65d82bf1979299e5758a6719a60b0c6c84ae395c632fa24fccb9093e3532575ca6705820afc6634ae5808a3652571cd5b05863512505ca0b13b92b564cc841113c91afe07886be954313244dc891916a22e8c5c88aa117a12ace07b909294cf362c66782c51ba52886015802f00522fca4fac8251f722aca13fc2f10bd614fc13f494994ce2b5248dc949195603b465d49198b26246c207891893db27d451089ec919714244654ab1905e2ac2551cbfd18362a8c61e4ae1806a00cc6794a67814a299a56aca670152028460b4023803e008a54cc83d050a20e2529c15702ba33ba506cd2102d233f2460c93511822b5445bc597157112f63ee84bd1159222602d824d15322dcc5c0887f168520ee2ca883a8f5f2924506427f84fe1eba414ca5318e116562ca864911120a1441488b722b6227256fc055010d20ee4448865107527d628489f495ab05846314acf8c52291a566c1671a39291e02c8a470cbd2ae60ab8ab8958b33d42cb8d00862b))))) (q (q (q (ReplayFast.packedGroup 6 0x120c18040238792008a097c4b710ad022622585090605008e1e284710046052c0728593011206d2011c1430296164c2388089029204bc01583bb00462524078862b0046152425b8dcf03ba381a0dac137028625240da462b826e18aa0eec2010b2e260470141b5804610f4315886f036a03ac05881dc81b302c406c45ffa2fe2f72278c4f1160e05bc59841738bfe05ca181c30310111d5e0278f988e831244381c49b13411b76313866706051b3e04c86dc8d9b029c43c46ad830621ea344cc5118d51a1e07e89348cfb1984889464b81e6250a1d6c49d0759036607580d88c93152c8c1419f82aa067a06dc0e901b5191e0788a368c8707c486742cb8bce0b2a293c5530a4d033601580cc838b027c0e2463b8ae61ab22b3c5431d01142659f8157164113c60ab816316250cd618a81af90e60d5c0d7431590ae0d5c3a04301909e215c168c48d10a9031606280b506d6258a160c67d0c861a9a0dec87d037908de2c98a23119a123c39e41bda2f226ba088c1ff156502f645e8883118d00e6284803880f301e40ed4045980605a45fc40399282286a003c473000e164c1608045028e13c40038e0b0a7614b402285930292094c05e841f008a001c09e8149026243741e48e0b0a5a165429b86670c3a14ec70a80391532208c4a580d30bb606f41a28846817b051c168404588e604440228007066a42247f780bd017e08dc3d890530b2614341dd866708ba1874705880b0a6e3fb4180860309e2159c14d807d0629159e2b3862b8046055c4374315885e0c520e0c1c11a6d0c5618a89868bff05840ae8c54808b11cc08885930a1a001c088861d148e0cd42ff8135008917fe00381110c3a291c1dd84f10acd165630186828acf10bc427450d87ea107a217c9310d0d0cd60a0811082e7340c0b98c7283bf294c0ef4111822211ca18ac9ad134a26746ed899e862737841f18c368603199c180411182220c8c088800701fe159a180cfe91fdd044608880071c160b461e085390a5a0f141fe4111800e04442c982c19c2a0a72088c0070222382c29683130c8e0c040038f31022208dc2868e15062644e477b86671c1614b429d8537026e094c1608489022e11f431f8f0f085d0b063298a991b8633346da82c105a10c4e08880071c1614b4189850d000e0444705853b0a5a04dc1299139000e385477b8e0b0a5a199c30e8f310a6e0f0450882370a72164c20f848903b6045408b847d066a0c5432586ce8a1b04ac088c0070222180c70585390bb2120424441c182da328a088c0071c2a164c14e80070b26107c2868e151e621654329802305ee0e0c0e080930221165600385678c3a0f2432b411194e60442286c0071e62142e1c181a6893f127c87744f1800e44e2217c45707f23b0c45843f989e2359a19aca730b2a29ea18ac0c10c563b8c01343138c060c0609b868285a33db46844281907a21244308673108909e62eb85e70bca3bba125c9f90ead09262b78252836b346468485971a2d06ae11e84e4832b180c7aa417d8cae02dc167413b9902349c0b28d068267344464781651a5d00e6011886f02a223e401c85971a3104be6668cdf0b2e3372022ca61008a31940ac8cf0824b1ec404941119292373c6bb8cdd1a2e328c61f80f112dd01160a9815118a900e653c8d28805b23a44c3840f131d008e6bd8d56800f11cc31d8023000e395405990dd149a3fbc890862d002a23ac7a1801d027604bc8c54007804604c4016800707060ac2003c02308e619342c983c5000e0a7c02281a70071011609e818e805b008c78483c108e6190c34b863b0c9a0f1434a852d0b22387c01681471fbd00b60168093027a0652016c197034e06aa011c02d04f208dc09a802d04f205f4345811108e6190c34b86510c7619342c983c5000e0a7c1408e2f026e120c011813305a20eec4a486970c6239fc0928313008a092a092c66720660c040608124808b0c4c4b28a8f1e1e0112099c4730c76194458540458492292457d8597008a29f2011c9490cce355421882af01822c2c42390f1004620a42b383f9085e01e40da813285030e0c13c42498492004213cc111005a11cc31d83c50d2a14b429c83c1227d04460168315022208de0c38f5a8223001c2c9829f078a11cc3288697005a0c540be86430c76199c11b8e2f026e122408b847d022a044473985eb21e61a5c73f850b04973c3c367423788e600b434b810d091105f60be81a6805b001c2c9829f08e61a5c321863b0ca2193431883c5005a08dc345824b04f21a241dd84cd0a5e0f0482f8431060e3ccc4bd801912ca412c3cc814b01e21dc472789b920f504ce6628249050204ca13cc2370d1644c413c82b1a1e6024a13cc00708e61934328863b0c861a5c01682370d16092c8988593053e0f1401c424b8b260a7c1e283c1034e060c0c0910507763a240a0814300f2076c125881714ce2a5a11bc02d08e6190c31d8651078a465c7e685370b2208dc13c8a4703262c5c1864279878a00b4239919707823f7a11bc3c102823f7a016c0070b260a7c239864d078a0c543458335005a05347c5807f003608dc286402d800e11cc326863b0c861a5c18a868b066a12242c9829f078a3d5c1b382b10b8a1794344802d22621b340e08a0c805b11cc32880070c9a18ec3218697062a1a2c19a84891eae0d9c15885c50bca) (q (ReplayFast.packedGroup 6 0x35e09a808d87fa4112007c32320b2395406983e5003602ac007401380b600bc35c8eb71d562cdc58290b11525003e29f85e7068a2cbc00782f51f1e24d4009400f93da003a009c05b072a2cb43d08a9f0d8e2c42007c9cd0026035c0a7824b011a09640078b6c81af016c01780131c9e1bbc0d180d715d927b65ab81f116d910ee5ab843b16d91f362f382eb0a7e14bc1278f8e8f87016c3e68bde8d8b016c5d38add20922c42237c2dd0c62016c0178e4f1d6e1e1459c883308dd0a2e5bf828b15ad09fe17a827e89b327e426c81f916890f963e189ec81f703ec3628b38806300dc0188ac684f317742f181e705f609e216ed08b07c9003e01a805b005e1ae435d8eab0e26078416e800f16a2428454a400d829618c402d8bdf17aa2ba40068aac9067016c1ca883294132a9c5e88b5110fe2e8a4fdcb23165a2a4c43f8b3a81f703ec07c8b2893f313645b749ed967203bc57649cd806a00cc578447793c6020c23b49938abe4042440c7e5110222b24c0c3c70b7d25ee42f887510a124d649a897b159a33e2119c5a7046525ee0ad815519cd24d66af8d0d02a234b2011c023000d097e12f893492df07dc51249659c8221b416b494b8ca20c9249fc20303fa362212fc25b04bd191e6d38db704ba3232186c62f06190c8649f8d6281db191c19040dd81da037243dc4b31aa50c86190887b01de32aa1a3c0ad068d04261db810907f9252620183ff1905251e0fb82011b3d251628b8a1092870e847ef41bd837a45aa4a0c035006231ea12fc25f18f521de43b802d13c124fe25a84b31ac124d68148c808d271a4c0e386a6926324c45048411146524c62078a12925b0a1431549198816289a47cc73d13a904861ba812091db10fc2228d1291d70a1446a4311864a0c42450c557114123a614288d6918f12fc52e48c19c521eca45ecde70882343a45bc5f90bf6241a3b9c7730a1d09b625f826c91670da409048b19be6110468a489d878e06fa339c673127d17be28285ee9133187c3029002912b288c4f048938c3229aa441c19305ee063a08dc5e50bba179c08d85c486db255c4f3836d11b50c4e1898dec8e771cec6db487d9052347c0ba8ce090f7191c1908cc090f300ac78e88b28f9300a40ff822b0f9121de01689a908162652439c05b072a25ea03cc079059a076a276c9ed13d613b44fd4871805600a45f848658bce17c4175482f9396254c1a689088f5f1ebc4df4827904e21c23e4c0a910ca10443e44827904e20ba438c8271af121be2eb85dd0cb51cee39d8d8f145a30c22d8cee70b6216a477a45338a6614e42de41eb80b241fc0f5802690cb02a40ff87bc908f188c402484585560b9a41ec635070d20ee19790c8906b14d429d85bc905f12cc6bb482982d205bc67d48178c7a191484a480b8b6e1a8a2c0c1530b011dc63b889cd092626ba256c84510c20d34424446d887e11b208fc11f14e222542568a42874b3f1c1d243ef8bf60a8c1f7422d845a364c41a8dbe901328540eb43d787ae107a1d1c3a3083d014e02980510f2d201607f8fba845b2014613822d1b05201611582271839021e04c80868feb27744da8397131d1f9e45288ad072e22823cec2ab06463d0c311879c8faf1acc78347af914a0d3c4a845df8bb2177c32a43ed8b4a0fb23b8c499092a267a36ec213004d160604c8ade87db16b41f6457b8c463b922a8c9e512ae0d3448644ef8b4a13ba284c40b080d091e1238e408a03016c1ca8b5716da21b43f28ea489f70b0c114889c89df16b42a244a58af6160471b84fb1479116e1e483c50b790dae1b5867287b326ec4f5839713290e2e455890d131e0e2c4ee43d58d2e1f9a1b9c69722710d5e086852486032754160c48d135109de1ab84ef139d09b6770855102461f82132c4a5091e090e24c89a0838327fc4f08499135101962aa845a804701940e081cb0046164c14f41e396762f445558b1d16ea2c020e0c065078a14f4297805b072a28a409b8e71091105ce773826a80cb164c011806506ca0a7a084c3d90121022613b809280cb164c084842500ca0b04351837d22fe1a1c1ed8f9a80cb0f140328089021205cc212917f011e04dc01681c082e7069c5398d77084a11d48bf808f078237fc651843d026e052469b8cdd00aa078c0578d17020a112437c8e03085e2baa084c489011301940118593028604dc24180890d46189c084859102e625a434a41738b261a8c2c88627058205cc34a86dd03b905ce03283008213164c0448483026e008c0a1829b06be0d6c2c9802300ca1a8c141834902123f3447b830102e6090c57d88db04ca14044ab4243881e234c57d89ad0a02253a0b9c62b04c904262c9806501261a8c16086dd03ba0c02044c1090fd204dc08484830046050c0328593011225a413b8ee7060213c479e829e8113120c0328143062a20240118143026e0524084848300ca0c540b9850904ea09a413680890bb6090c11d8f3d03720adc1ea424381fe0dcc1b341098046164c14e4065878a1dc40328023028604dc0728e2080cb008c2c9829b0122090c0848065078239c42a04771828604dc072818e8d0f10948a4463584d209d42a2462b8a9642cc17e416d82da31ba2a4d1490a8328a424445318a6215041fe444b8c6a278a181c0550d990a461c483ae83bb1a1c148815d158102260448314836b) (ReplayFast.packedGroup 6 0xb262f385dd0bca133426585d7091231142e242bf85ce0a9e26382a084f7131c48689e513ba0a9c4554153801a0f140a9424b844e08ac54a4245899a132c2448c450299004e4f6801282a702342d985370a5e16fc0a941a39caa0be4316400f829200341e2800e82a7016c26383d8801f17742eb800f011a195c07dc67f01af016c1ca853d0bca14bc2a440d197222dbc2cb8b94819f03c407b8ad8819b016c59e8bd516ae2ba458f8b9703f603263869062811b0f24006400f826e003a009c53f0a5e094402d8395098e2202007c00d078a003a008cb3d15d21afc58f400f801a194c00886510776219c0a5800f04f23b6402d802f167a2f545748b1f155a03c4856400f801a194c32885370a5e16e402d84c70b662d5c5f084d113d500360068131001d0036006886f078e003400985e705ce40c44dc800f00b60e5429e84c70a5e035a009c137001f003443783c705aa003c006886f09fa175c2ee8659002616d41de808d0192281c018824500b60e5429e852f07fa03ec11181cb165e06ec0668b39166e2c1459a80a307c6297c02783890f7a1b247e4880f0e96464422f8919075503361aa8223048a03ec00c84590b2a3aac37f80d11dd6066c0aa905d100d00c601881e70f31023600781470495004e29f85e705aa003c00680fb098e14bc266801311de0324129824503aa0b9426c808d166e2ca42f68b2305922c9c3fb87c8811b116428c8e55011903260a3800e8027003416a83e5001e03ec02d83950a7e179c263852f099a18940a3825303aa0b9426c80130ff220b440185110b920afc3d0408d95fa12e457f400f801a21bc16a83c7001a179c17390311372016c1ca853d098e14bc064800f01190326006886f0bae177432c8a070bae1774006865910de16d414185e705ce40c44dc84fd01f618c411181cb019a032456888331652033c59140c980b600bc00c904d08b2068c05780c90dc61b7c387815303f612aa0a9c4d30d71033626384c9126e24e4492893b127a17f4501400f801a179c1739031137214fc29783e5049e1364066800f100611ba066cb3915a22c1441980cc801f0f94006800f209a11641f080af0a8e3e2c0a9827a85ab003443783c705a9033640080cc85ab175c2ee800d0cb219fc02d83950a7a17942f3852f0b8a1502007c4d90c62016c82684590346223c2198b9320c63f6c325400d801a04c400742a596461f7416488ac801f003c0068149054a106c243841e854b0c8c006800f028e41640a48b2f054a193c26380b51112071429f85e7068a3e3a152c2a5001d09fe4ab88ab069e279205ac5b7053d003e0068131016a003482c805b098e003c327827f048a05244778b2f0516415c43f81a285172cbc02d84c713f509fe05a824b80b60e5429e852f07fa1b12007c0b5194e092c29785d70d06003c006424b829200320d1cb5309722d4205ac1470019004602d83950bba17942f184c70bae0b544fa400d816a20c4008800d026a16dc14f8137034502d6418864f016a004409a805b072a14fc263852f026e094c4f684bc816b004409a805b0bce131c26488310c9e02d40e5867f0d3a27b414f82eb1112121c85d81c507b241147b98af906961f9a0e2c05b098e2a7c5a48a31175502d64188011001a04d409b80b50b6e0a7c0d1c353165d02d60088831026e193c09a853f0a5e094c4f68135098e222400c81c507c202d40d141c5899a132c62284888347016c5d38add153e2d245d584330ea102d60a287cc8023016c2f384c70a5e175c0d181cb038a1a0c32789ed05d6004459c8ad116762cb439b8b228023068c0e5852f0bae0714341864f13da178c00685dd08360a7c2f28537090e05347c585e704fe3b6429f827d0772219c34b805700b60e541a282dd005e006435c86df04960bdc0088ad70fa6017c5864011803218c402d84c7099200441ec80b511ba2d2c2688bb88497006402d802f04963c8a0e2c1a3001a19fc24290a90515068e00681a3029a0fd44e641a3801a0b7402d8395098e13240a581a3078e20fc13c8ee91db216dc14f8223083e0f841dc81c510661f744358a56838b006402d802f072a219c35c87bd0dbe212c546805f1521068e0a581a3001a0b7402d88310c9e1f0c4e683e1038a2c144198b3b1526427c0398a00838b0f8432786e500e612d458d8aa9038a0ee443347c380322c9c0508a92851714dc3fa41a38f8a053431881a30cfe1f0a0d1c7c5029a00342ee8537106227340d1880b0b6e1a541c0829c8347120c31885dd13f23a5c14581a306b60dec44a428b8516016a4fcd0a904c527362ee85e50bce175c49ac5c5091120c6152800c8feb382c13147c5801a0fd449a46c5898e1fd2006d051001a016c1ca853d098e14bc09a83fd0fe90036828800c8b2b016c83a8a5f1631091650f8a92801b0914318853f0bce131c266800d0b2a0d14362814d1eee0bac2a881cb0d3a0a7a122d051048909ee55a8ac909722b2a0d1c3230345091613d864f07ca1f1412282fb10622d64237424584f6193c318853f0bce16541a286c5029a09144e689ed80b60e5429784cd1e65091603d8244939b1f342438935898e1fd402d459580b60e5429e84c70a5e28a43fa43e580322cdc0548b2684f7329c006c6310a7e179c297800d068a1b142ca83230aa10036653800c834714fc297903104f5))) (q (q (ReplayFast.packedGroup 6 0x4e006835f0649002600285dd0bca179c29785d7029604d42e28073001216dc1fa86830911002600284c7099a3ddc0a580131372179c175805b0012121c8224009800a131c2668f770296002409a80131372179c2eb85e50bba1714175800d091211a40189050802700140a5801280e7131c2668f770012179c175800d002626e416b8b3b15ce2c7400c81570b9d004e26384cd1eee08aa004c5e705d6003426384c9079242041e39051019a11a2002c05b005e14fc263852f01f6004c11382530f8627b41528889038a092c456800900e60a9c2688593152a2b4c14980f10e4a001481a400984962d545738aab1ee607e400480f11189089e00980fb0bba179429f85e70bae089c4f681cb026a1e3c49a422781f6091c2f3801305ce14dc29789b9026a089c2de83f500b6131c8224227937214fc297824f0bce0b9c00682d717022eac5aa82bf044e1fda123c01301f617742f2853f0bce175c09a85c5048e0b544f64247802608ae2f382eb001a0c92009c5e50a5e14dc07d80130cfe08ac2de853d2292107424440fb8026003402d853f0bce131c29784cd00c203ec0a2827b04a621cc0ea82eb0542179c26684c70a7e14bc12981d505d6091a13dc0fb0bba179429f85e7098e13342eb81350b8a09ec0ea82d583961e3c244427b81f6131c02d85e705d609ec24382a181a20a8213dc0fb0bce0bac29f852f049e0514006801300c2091e7c7827b165a12dc5d140fb801a004c03080fa802714dc2978247078e16ec1e28012848f14dc29785bf001a091c5ea84b716790b4e00685b701c2072c14f40b58a5e175c05a42c5898e121c16942bf97562cec5ca8b5515ce2c7400c80cf03f621e2007c05b072a179c26382e5165e3e3c00787a11321078e29b852f058902d60e580b50d0500e629785370b7a179c263888900720b9426c824b1caa0a9c0f1411ba0b2046a153c00d098e13244568a0f11962322152c53f0a5e093c02d8395098e0a92115c00d0d4d03460e580d083cf003426484c70a4214dc297898083b3003438e4153801a179c1748964823714bc29b85bd0a7e094c00684c70992222401c82dd09da08ac5554013801a016c1ca86b700263902068c00d0bce131c26681d505d60c92064c5dd0bca179c2f185d705ee3dc47774013801a131c2648a5b002500e6439800d00b60e5426384c90f42003c5d580391431004e00684c709922962006c013078a003400985370bae069c09e81410d5a42a48cb811b04c5004e0098145001a03242f385d7027a0504439815303b20b9c1aa81a70236034424441d9801a004c29785d70ca2069c341811b0911054e006814110e604f429f85e7098e14bc266825302a60b9c0ec81a305aa3e3a0a9c53f0a5e094c328865313da054a064c0130bce0324006813d05ce0504439805b20620a9a0d1c5e705ce0d54439805b072a2dcc56e8b49153e1e8427d8b8a8193003400985d7028221cc06481a7023612240e580d188360a7a064c00d0192050400981450bca04f432785dd0a7e179c263852f04a627b444482eb038a3e3c497848500ae069c711888b017a0d2c41b40c98bba175c00680130a5e1a0c2f285e702560504046c8731269004e0a1800c801f016c5a484d117550036006808d01a2004c0078131028e032444b8eeb03ce11c40d1801301a225c2064c08d0026034472a8970811b00341e282bf090e0afc0688013001e0034046864d0063016c1ca853d0a5e0ff453185e705d214fc0a287a7026a3e3c1dd8b11165a2b745c58b4917562e8c49f803101910afe00985e7001e016c0688a63057d02362ee85d701a2023432b40d181a2003400786510ca641640a38339965e054a068c323001a03441e2800d002614bc32986510a6e0b162dc829e81a30344818800f00fa2cba0a9c05b098e2ebc5f08aad10fe2d5a068c00d2062003c328805b098e4114066cbaf15d20b145ab401381a2003c00686310a7e14bc06683f50f86094c00981530c9a0d1415e914f16b20ee43cc83530f322d643e1805b005e13241f28b3316de2e5454d833907b10f962648b27152621ac1ecc22b115d0d4e02d802f165a2ccc5c5434581a2121c06880cd07ea003c00681530c9a133429f852f04a6131c0ec888905f30714164c1451f1d054e00780130a7e14bc06880cd07ea094c2f384c7099a175c34181d505ca0b2409881528593179c172852f0a7e094c4dc84571135004e007853f0a5e034406683f504a60034328865300250336068800f00b60e542f380cd0592189417342c9819a0344439800d0ca60b2403e89ec8593003c02d83950bce189417540cd81a221cc26384cd019a01f40ec40cd859214bc00780d10a7e093c17c89b9090e033217cc05b072a1892066c00d019a193429785370b7a003c06888730a7e179c09a8345098e13244898f8f12222eaa066c00f05920344439805b072a40c431289b90ffe04d406642c98a7e14bc0079031049e003432885d70d06034443985e7026a054e1a28f8f175d0346068800f0592106c20f40d1801a054c00786510c9a18c402d802f0a6e131c29784cd07ca16f416481cb05aa04c41ec814708620b7417c81d91c7e0af45ac80d11666205440e839710190be62f384c705ca13644448e55038a24842cb81e285bb016c26387e685ab072c02d85e7098e133417381d90541) (ReplayFast.packedGroup 6 0x10146e783a38772372a1d0c1031aae02641c7c14f0f7505ae0758f80820705ac684814f020637441e283bb1b9e372c1e084451b8e3ef43a386f3071d0df6222837c871f1ea47e1437d8776372a0bdc3c51ba1040e0a7816b1a1205ec694838f1b9e1104058869f0dd61bdc0a08c2902060464643813d06f90e3e22084b300ed05ee093817b190e05ac6848ccd015a16841be8dce85a33b0446141039b8a05ac684804f02060b42096c12d1a510df666683c5077e0ee46e88dc72326372c07a8389080a10fc1d58fa70eb50dce1db90aa82d7210c53b8c8702563714694816b06fa0dcc159814306810df66948dc506560b421b9c84912ae03948448953092a258a1acc20314490c5617b8db4860703c418142ff826234a2168c1431b850aee05382b9878a373a135c135185105860ab8d2902c2321c0a78e2e842302cc86e82ff05e6175422380e0835f053c32f410f828e3332085c10f06b60ae40858483225e0c5408581ae82270b44427410f82260aec0878f0082270ce403e835b042a40942b38e651d1a15bc335811306b2009c108826b07423be41fe85db07450d660878113053a009c2d4894286ab46244c943538abe1a648be41038656040a043c04d013e021c72389830dfe1c042c28eab0e663674038831b079e081c2ad81f50e410d1642b89b501060dcc4f1433985663c02184c51f10450be61b2841a85d3052417442ef8bee15f2175c5151da640ac6dc42e78ae617ba0f0c25d03c217342144217842e1b7216ec55911410b5e77b8688816b18b48848f4280af02d402b41078ac6041a16ad16f03210b2e4af895d12b62534165863a85a713f47fe42cf8c6e04dc7ab41a1834217e44d942b7804e3df405982b6859b15e449642cb929e10344ae42c9898215fc295423391da22f2002c005046501e60028078858b001441e42bf800a16c2153c005102d0a9600288468543001421b4235800a08d2149c00509dd0a2e002880484f700148114279800a0fb2135c0050c6905f6002817c8473001411c4257800a4252031c00500c5092e0028742846300141184247800a3ec2122c00506f904fe002813e8457001477a4227800a0d620fcc00521e1079e00290c283c7001471a41d9800a436202ec00500b9072e002826a8183001406041c5800a0b320d1c00505dd05ce00282ce82db00144464153800a3d4a0a2c0050c7d046e0028e1a816f001405b4111800a13ca083c0051c7503ee002854481c300142f540d7803e00941ed87b281a317fc2e240cf8aba16f2066c2d9064903260028172817b23a4453405780ae21f40ae8ce8817339ac7fe40b582c621f2046c08d02de058c0bb8c56811b02340b68d1e811b055c0b08c5c80e70014184406f869a0fba030c3cf0a11016e2f485fe80af055c4144039812e095a018c5fd0a4d006605c838e802703e43e540118bfa0f9a007c0a5022100362ac8414801307ec40c4005801a131c29784c90bae00140048147029204f400781cb0d0617c4840828b05a6072c02d84c703b212dc504400f8bce175c2f285dd000a04c42e28009001a003c1e280e10bba14dc34689f8801f00140a380108013001409e80090396001402d83950a5e13340098487028e05240988019078a003a00cc05b072a14bc266811b1e6600e2009c009000a003429785d707920524341806120a21c72004c005027a004c00280090a7e14bc0a4825300220f1402d8395099a003e799853f0a5e094c26382a51112071412588ad001e22aa009c0090022003403081e68023179c2eb85e50bba0014098808c801f016c37284b50fdd00260a380058bba14dc2f380050012003c0e585f1028212140a1812b10ca00c44dc81a70d5a1a54731888a801f0024002800d002200640a1812b028a00c4531800f002500c60d382790d5a140c3884019802200142ee85e50bce175c1e38873025624d2004c0050bce131c00480190396050401889ed11120bac0e2824b090a072c00685dd0a6e179c0d386ad0622039489880bc806300140048019028214bc2eb86830396003402d85e7098e13340ea80d100c20bac4dc887320890066004853f0bce131c297801104a600644f6888905d60be200cc0090a7e14bc0088253001a179c26384cd03aa0bac0f380611faa0b240d1401182820012004c143000b00140048031002200640e585f110ca0b140e588650be214bc2eb8683001a131c26480b51296414423b866d08d1003e0708873001d0066002800900221334265814d188a041c00c800d01c221cc12240198062004c29b85dd0d1a00c402d802f167a2ba45f08aad09520064078843d067240c42f882bd04463ecc3758abb11862db417d8b028027298c19c4011800a0024018805b072a177429b853d0bca179c263883f00220ba48a480130cfe1a3402b87e510da24dc24789328027001441f85e700220ba400980090062003429b84c9099a0d9c1658ec700de407c350406f80b600bc59e8be116da140400c80cf0e162aea008c013000a20fc0048031001a04dc06482791db200441b183248023177429b8695001a1a840f18b3d16da0f1400c803500de0042018c00d00b60e542ee85e509920f241e3905110e60ef44f1808314aa112c22886a5149e0ea45154013800a20fc0048223002600c4169815311c62cf44368019019e10ea018c1cb01ad)) (q (ReplayFast.packedGroup 6 0x964111828304e609d4651832b031a08d41e683550f720d867498f870aea26ba1aac4110a9a1d9c1f543398926270a19ac283052a0cd401289e4866b27844c789a31d2626d43eb87b8865730fc0c68ca2851b083414640b98a9a02e47834311916639a2186c5732015000e05383ff000500ee351819e8063070c01d878b0f3603f43b5877d00610be60488196838b3bb40e241958b260a6c00988eb1149033e28d80ce82f710948bf817a823710443bb410781ca0c3203dc2131c89007e00f801b00f63fe2012c107004a0e3c01281070f8e279a012c025090a0d940ca871d136612344ce402586ca00940ca811b05f2153438e84110eee121426b82ff93a61634898870310a90be624284870e3a09564c681bf891a261a08dc48506ca06544eb8365032a1c742468365032a26aa083c48504c901a6247898e804b00944f082f90e39009617f832b004a162412a402585fe0cac1d18069020e06fc07183650ada199418880251e260f7c1d04025a26a0f142428487034e15b43328e55023601ec0128eed07721b62012c0250755046e1b2856d22ea084c08d431186560bfc1d18107037e0d942db83c51eaa0ee42ec86d8837f206c12a40c5818a3b34431410786560bfc1b2835507b101a61d1832b05fe0be41b2833506c23d54188836506aa15b41b28f550bb612140df8487070e0ce408387b511ce009403443118ba6176c188433585fe0cac34c8255890a0cd20fcce3d2212095208dc62f0cca0534242867b03ce07e4776811a87bf109c776807b12450f6624284a88757084c1ef80fa8747121417f83a30d320cac19a43a386560f241e381a7104d0e86317828a86570bfc181832b0487090c1c7c48513b5090e242824286fb12144d0432b85fe0c0c18ac47503790c0e34c8ed485ff0b047b441958d2e0652174c69712d50b961ba8e1085a7083403740b7816e034a168c4b71b9906de25a81b6830b06146a842cb8b1203ea15dc557230e3fc215cc57722d909ae30e86971e91075e30e86971eb9073e6b681571a69067e14d88cd0025062e6e984b71ab1061625b887a82f703fc7a080e082c312dc6de414985d20b92096c0d7076901b62a8848300da26b40b0806d025a26fc0bd841f029227f44d685771332153456a86630d26239410688c713de062c8af8f8f0ad205ec03689ad025a27f44cc854d15aa198c0c282d31429062e036812d1332198c1ca83b7078238ac8838bc5179a10fc4174185879e15343dc87b70ece428c85b89f7072a25120bdc1490b1244c403689ad02c3126c256414980da20ac24c89ac825b2584036c12d069a05243f6806d12ba15444a7858902f501b60b0812d069a253c2a5859302921fb409685fb069a3e3c1a483e10aa21f543f087690f1a38944428ffd1d2601b41ca84fd050609340c2818b03ae15a450884f4831713f42c98af9142a0b2a0c2c4fd0362073c27b8af8829304b41a68149129d05862418926825b15440968161122e1624482817b893644c42564161920a052624c8550825f136c070412d8aa2241448a8901025a12648c7412d8aa2244c48a854b021e242c7c78349120e3fc43f087690f1a24142418afb0aee124c32489270b3e242427e87eb110a3894141890f072a01b42b48a11065e1a9c73b410f920a12342a8401789d6005c1d7410382de05a468640d9864a20240e94081806a3bea02fc7c10299004e02f8d570026069a02fc05f1b9e004c0b0812e80bf017c0bd4071a1ba02cc72a8e43088e0a2a02fc4b502c2215c009c0711ba2017c68484410206355c25a80811852027c0a78012810302040388dd100be110468440879f16414c44e850c81030204379876300e237440818d5700be342407584b502bd020602f8d090206355c0a787a901b204b466640718206355c03883c51cbd01c615c81031aae017c68480eb029e029c0388ccd05a2017c1be8d0880e30bfc02f8d090206355c1dd83c11b96371c2228fbd1fa2036202fc071190e040c6ab81850316017c6668081078a373c25b8dc51a5205246e18e5506563ca44ab408180e2321c0c28d290206355c0a78dd101f212d4040819f1b9e043c61486c700260f8c21f80871b8d043e02f810e833f02040818d57096a053c1dc8dcb087e004a040c1031aae017c666809f028e30a202fc071190e062c6e281851a52040c6ab805f010209ac6e884b5033d09ae08182bb1aad020602f8103071e355a02fc1031aae03c40638071190e061469486ff0e021b7c3c1805f010237448c984b510ea11b4043c3b71b9502060388c87030a040c6ab8eab078a373c04083c102961b4a040c1031aae01c4643818b030a34a41e28dcf096e37146e1832b1d16255a038c1031aae02046948071030e34240758087026a30a402686cd057101c60408d29026202046948dc5021a040c6ab8099029e33341d086fd0dfe1b447558137026a30a4026842900e241f412c84571b4606f47889108810f040c6ab8dd101f2020469484b50d9e1bf4368808712ce09aa043c1031aae374407c84b50d9e1bf436880811a52053c6e781351852425c20283a28103040c04380fd0102063a043c3ab0206355c04380f70629021e1d582f70606051c6148e55057a0eac1b481031aae053c5c38b83010e36d21d5c10301fa02040c94303999a040c6ab80f10b02040c6668d570606) (ReplayFast.packedGroup 6 0x2b6c031802f174a00dc0218adb00122bd42608131161e02c409e8b2b007e011c1dc8b9e808f3ebc7e880be807f00240ae8af4805f00fc01b802f00122bd4019803d0986130425f839b07c62a740238b8902822cac053808b0c622eb43268ba90406030a045c037098612fc1cd83e3153a022c09a8b0e811700dc26184bf07360f8c54e8141165611cc0048af5014e10f425b909c808f130c25f803707360f8c54e804702822caa023c0eb014e130c25f803707360f8c54e804715b600bc1ca800915ea00cc01e84c109fa022c31880c303ee08040fe8b5d16e222ec5a3408b80122bd409a8b0f01161b7c37882bd0649022e0a886eb02d5011e26184bf006e0e6c023803e80c72e84023c3e3008d00de0048af5006e2e943a68759078a018c5d0404980122bd4019803d02a205640ad8b0f157e2e6438c8b71014a01240ff81f317120bd45ae4037806e2cac3a486e700122bd40458adb015a10cc81340bf88860a42045c74d006e2cac04580ab82622c3a045c6e900122bd401e81511f01011e0a38a9c806f1d34017804701162e94219803715b5022e1e28ba10e9a1d640048af500c70eec7de8b9e808f1d24373800915ea011c7c88ada808f1d34017803780122bd401984c5098604e40938a9d161e013c05886a8801300dc5ae80091736011c0fb80aa808f011c56d802b00122e6c01b8b5d006a00f426284c103ca1b0c38983bf17423f5c35d8a9d014e02745958abf02fe197a023c047006e2d7426284c1097e02cc72a8fd3057a2d1c0f88fa48013011c01b8b5d00122b6c059808b03e23f4c5a3400980122e9402382f7173200dc5ae803d098a130421980430eaa1d2438986e703d209641308abf11e203da023c03716ba00245d284c509822e240fa81e50e2a1c1c0238adb00c6010c5cd4063971200dc5ae81f5098a13040f28009174a1c6c3ba806301570f0c5d4404780122e945c484c5098200dc5ae81f503ca1c6c3ba80631752011c045c4c5098200dc5ae81e50d8600d401e802f0d6204f40a38b2b013e2a72031c4c1097e18cc101850e806f0bec5c48009174a00f426084bf006e2ea431982030e71010e26184bf08660e7201bc06301c603941e38ba1008611342138b9f006e02740518abf03d62a72021c06300860bec5c4830b060a2a2426284bf0742022c070406380860bec5c4830b060a2a2426284bf00c60384145808b89b639545a38adb0586072438587310115018e2ec8063006e0ef45cf406386162a241e38ba1014e02745958abf02fe095a01bc04305f62e2401b804787862e6a01bc009174a00dc01e84c3098212fc0178bb700921cd43a38749075e0e742308433063a1eac56d4043808600245d283c7174212cc38e404385f62e240fd8b47025e02fc54481ff16e20f0c5cd81b104e20c1c5cc83bd173e011c11f8231008639d421e8b0f078e018c0b78ba108022afa023c1b10a3a0752021c2311cf21e42004c00900862d7417d80f2808700240fb80ea8013011c26284c100122d740f286c3006a010c5958adb005600f41e28ba1014e1ac2023c4c5098200245ae81e50e361d1c05584c5098200245ae81e50e2a00d40218adb0056130c84c8b0f015e1aac0278141153900260218adb05f60c145c48845008e2cac0c083c121322c3c0a285d900122d1c0d883c91049051601e8a89098212fc2398631028a0c7c5d487730e6906060238b2b02ab03940d34047860e2e640218adb005606040aa8047006e0eec5cf4155829e05547ad8b0e808f011c01e8f228303010c56d802b007a11245cf8163006e011c791412f951207d410181fb16ba2ea45a38305061604ba07bcfab161d02ae26184c1087a11241d78b9e8087010c055813d1655010e02180f39712080c075c3c9175102ae72a8043171200f454482bd063601c4399814f0e02066c023c0a7007d010e544821105ee0bec0728e550c5a11ca01ec4c50982011c01e8b2b01e203dc0758adb17122bd417d8e5516ba3e8c26284bf008500f601e8ba501ea02aa021c2bd05b2010a01ec03d15ea03a405540c982722a7205dc127161d010e0e48b46807b010c02384c5098200f40a78179030205fc5878b99157e015405d8b5d03ca173483e40bb85f62e2407980ab827a2b6a01fc3c5174100f601f803d008e131426184c101922afc0d680ab017602cc5878adb00aa03cc3558b890e2a0bec0f28b5c835b011c54484c5098613040738fe31c8610f42238b9f05160ebc3b0871303ca083a064c0471512130c26081ad01ce3f8c721843d088e2e7c14583af0ec21c4c064820f96ba0bec5c48e5501e62b6a0d6c01b011d032626284c103c9024e15f841f01260fcc064418d93ce0dc41b788db1ec2255a028c295083e009419a90f30d46014414a89a9052a12644ff4051804a0a0c028818d0fc21e344cc854b0572261a0c6c051004a26642e5898880a3086c11a87b904e606344a786b308222f4c5eb854d043600940a783cf1c1e014410d8025093226143f68f0706a23c6c4b94051882209641118def047609046cc832b187e06b413780511b5e083c24c8709130a0bbc321418d804a08d43dc86b304e610445e98bd70a9a06346fd8275079e383c19483311bde04dc69b4275935e12544d6899f1e4240dc07289ab1fea2412139c5750aee26ba11ac28306c106362088bd9029e)))) (q (q (q (ReplayFast.packedGroup 6 0xffc64a4087856a34e2041c2330016114c4204081926229b203bc667059501d60db86111ad5018e1da915c80ab1edc2ce405181fe068c42240498092026c6114049990202845f4404388560e4a01ec66902f500e605e89c8806f07cc0f0402b877200aa00fc35f003d00462a98010805f093439d402ba0a60422005c1031a5a05d467340038c4211c432c40018016000c01c80011162002c0008d15005600bc649809702ca00dc61c402f8056053c0a0800b176230e405180a11bde024c6e1402b801600e40008d15005e33644cb9141028230e4051808a801700e46f9802b1bde12cc005402b807a00e40008d15005e33644589137005500f601c8df3001612cc6f7802f00a200e46f9800b096a359c00088b1005e33640008d15137a39ec699402b80a2265a005c0391be6000468a802f19b201246f4800b0dda3efa005c02f19b2010c0008d1501d200ac380800b1ace42740ce8d3307f2056c6ef8719002600f41a3400b801600e46f980430002345403b816502ce324c08c8dde8093010c017803900920edc8a04049800234540178cd9015a03a47cf4043800200e4458403d83e607fc6d582f51bad00e601e80430071011e074802b068d010e01e80011a2a04ac0b48d32807b0f140008d15005e33641e083bb079237a43a28df51bde000468a802f19b203a401586eb0dde1b7c01e896f116a0d646d58d971bae06c443482bd01b100f605380a30086359a01ccd670002057468a402f827a00ba01bc1291a6500be6b380391ace000468a81311a66051c61c809f1ee9000e01e8d66800301244da80011ace00e40008d67000637cc017871d07760f141e48de91bde029c0008d671046395466c80f1033a00dc380402f805e00046b3814f02ae3d6c69940379bea208c72a8cd9005623ec04080371bad000e0008d6701f2117403180830e3a011c8a083b71bd210fc236877f0f0a1d643af83b1077e000c6f740479e8a3952017c0011ace2ec402a8df3096a00bc6f4844f089a011c03a8083228239544f180b301fe05cc32c40758002359c02a8df3096a26d2023c047005f00046b380551be603e425a843d00c6057c3bf875907f6378c045843d00c601546f980011ace03e425a815f0efe1d641d883fb1bc61e143af8003814e000c20c8507005d00f604f803d187101560008d6700ea12dc02a4075936a020c23889e280c701d466c80011ace02640a7804900c634cc05780871bde029c1ff8e4b1bd20edc1dd9140810f336404383bf1c960f148a0406380c60264086913904c5026603180011ace00e40008857023e04948a140638002359c07280631be612d442b914302c6055c2588ddf1a6606243f489e680c71124031408b877e37ba043cbb1014a027c04c8dc31872324c043905307e20fdc0e540758092395403a8f450e3901d61dd80639bd20ffc02ac3c51bdd01260008d67007312dc25a8def078a37ca000c13d0001005e7b0819e8003005c0248039001637cc66c80f5087a37bc259815f0f021b7c7558785015e440c75e82bd028245043b28c3906e618840518813000241d41f08457074a13742704049802e37cc0248d33034e04f466c805101ea02bc4da80cb0dc2010c0a7817f009e324a024c179034d00e60d390991a66005c6f9817f05c2324c09e8cd9005603d401c8def00a233640578df301ea053c06586e1028230e4027804880a30efc8a0404f80aa1b5437c9097091a0412024ccd9015e015402486d50df2425c2e88104809337cc66c80f50dc21e0c065914110ea11b4023c3b71bd100e60a784b3013a100c7bf81410daa1b6c61c86bd0e9e00e420c82230512164c14f8dc2802f055484c804701ce05fc00b81411a6602bc64980552272053c61c8e49020a1bec1e283bb0dae10bc84b404781be069a01fc03f21b9010e0a08c388083181438e403f8742395201ec0a50132370c649803d1f16197c0289052807b029c1fa8dee805f0f0c6fa40019bde30e43a980011bea0ef41e183c91bd2378c6f983e31f9e005e09e8cd880031d4c3ae86d70e2e37bc61c80a30002365c0fe802f007a37cc66c8fa91a2a0bdc0938ddf1a66013c01f8de3076e37a44ba8c9305da10f417d80171b5500fe36590a0800313f461c8def007e0edc00082d901b200847e9403f8d9637bc61c80a300820f046f183e3007d01066f484fd17620f2c0208cd9019a177c311817d09be1cb2020cdf31bde30e4051802901ea28944b78dab05ea377c00586cb0dae30e40208975044638e4649403fa13e002e0958d3280031d4c36580a319b20eec1db8df31bc6450407a83e300020e7c1cc8075099e002c1118bb71c7e07dc6d5403d8ea6028c0178df301ea3ea43578d15006a00de17d8daa805f0eec1e08de91bc60e241f18ff68013002401783bf173500260178b9b00120f045d2400980122bd401b8b2b007a02b405880bb15b500f601b8b2b007e00f409e8adb0086002457a8033098a130c0a08a9d009e1aac37580da808700ac01480c915b500f60958b0e806f2e8405384b9006e2b6c015803d007e010a01ec03d0e0a01240ce4043807a1d8c0af403780122bd401b8151015500fe0178b9b00122bd4221803e806f2e8425c80a7005e2e6c0048af5007a067437e8759006e00fe1db8b9e806f130c2608443075d00be26184bf006e00bc5d280430736) (ReplayFast.packedGroup 6 0x39e0e7816302de3492071c0030d4502360d7808c8113000c7e680e1011a053c8448e0921e618dc2c480891f1e000c05a86a681c303840b1816f1a3903866af81571a59022632f8089065d01ae06b88c1028201aa00cc32300320d7c42240db872210b48a940198646188c07f80190a3e196a00cc1470646036c16f8897061207343118563078219341e2883b0b4e00643348e79046100660018019091214c414540db86460d7c3fe40cd80062792064c00313b102c6001915e813b0e0c04c408b8b4e16bc0f3402580061eba008c9cb00070044012800301cd009604580e1013a1a5c38e8003004a03da04ec0e1013a247c8be409d800603ac066408b81b6000e001899d136a121424689b28007121c045876500060274242898d0ab612144eb898d04860d4c4ea811b05fd022e001808b0abe1a748be809d890a0044485408b800612144ea8003004a121404588f921e609944ed408b8006022c24280b1013a2632058c4850aee268204ec41f090a0094058829b06fa00444aa890b04120d8c04e80e101e61a5c71640b1a1e6038204ec55b081a2df4463408b8006022c1058485139e037442a408b8c0612141bb86810139000e07080eb0006271438e869701c6009433283a1064645f41b18100800703ac06486030d2e1ec405880f90022022c191800282031e4c2b2879c8117009404540f98c5231fa058c62918fe1a5c3d88025053602c2064c0f90ab615ac391811b058203241a9848d120903e60df898e81e3061425a82d081d7121407589cf01e212844f340f181d612144e784a3068903ae245848509262682073c0251135038e008890c81570eb408f409d8d2e1874347408b85361b040094065a28e1a8202ac08b192e10146fb4031a2b2045c3ed40118062015400880f3090e009424288a9131a26cc49489a0802301540188011091a2692008c0110546198c01880e30c06038434b84870c3a009425f877b01ee08241a5855503860194395836920321eb2008c031004a027400880f6813b038c07084850d2e0274009802512aa0f5422a88f8813b0094242895507aa115414d401181c6038434b8487002202744a6401180aa00c407180e10d2e004404ec35d1eb100464ac801112a1015601880e301c21a5c243861d004a0af407580f11c5a12141ae809d12ba255444f894d12b6153c20880230cc20f44055857303ae081c14284fd2146015204ec03101ce1214243803104aa038c07086971c5a0af4012861d01e203ac01880f909220264174809d01c6038424384910132107c43b82e907a21804160834901c6038434b802311ee09ac0eb831909fa2f4c08040f981c6038434b8e2d0692121415e80250c3a03c4075803113a626cc4ea84c10ae61804208802304d6075c18c84fd01f204062ad82090546198c8b48e0f0a561cbc3dc876b058e167411483ea8063038c0708697090e187401282bd068a22ac4c789b50ab612144e7803113ba03ac0788e2d13c2277c1ae84c10ae6255c1048e5c806312144e780e301c2121c4c78025115624bc0e180310f160d740808956820712744e740f9879e2682078c56501e20edc4a240f7891a228a079c48513a103c628b84f92056399a06dc02501b503ae34e8ed1078215ea071c0c913c6121439189d681bb124424e89da81930374064820b01c612144aa40e3929e12344ab40c981c2037418186310e3a03ac06480e30a9e03c407982a30cc6124c4d384c10a0a1efc4ce40f3938a267c4e3840f0eee26c2078c0dd06760382071c9e11352032424989c88193038406e863106761c740648319224e0e0c08340c981ba038407590070676449c06488e111a6237c2a7840f0eee2352064c0dd01c203ac803833b05460e0c704852d019227cc24284c10c261e544ea89eb0c12038c4dd40c98bea03ac1a580e101ba0cec704852d04120a8c2a784d5050a3b7c06489e90376182427440eb81ce009445540e7804a1214451848d1151038e330811c81c312140de40dd8c62037438e40df8e7a123457b40dd81ba0264242870281bb124404c40c98c26032206dc4851151033601288a681970a6c47c80128193141418640c18042006c06087b2818725241f44087810e0444125821d004d02fe32e83cf1cfa19e205dc23d053102c601c8012815743cc46740a784be191a052c53b002a329412840a382ba2fda008c1c30021027e34488568137026c51c409d832a26ea04cc03d01323a5c052403d90ae1f44428809d10c2215c42e85cb036a21343f0878d0ed2026430e809f0b1a213c15d848d231a124c324839510aa216442984fd0c0a43a450a8ed709ce40ac1d9803c813f21744278857036a2134428809d10c2172c3f0878d10b615cc7c38821168213f43b480990aae197415d83cf1c4a43f41ca8225142a20e204cc85710a2027443081b5109a217c79087df0f0e029404f885d0d4e066404c409f836a213442b809d10c2217c79087e10ed221442ab884f1c4a1f8c35a897b081612ec04f87df0f0e17e43f987f101461f3c31c821f095d028e052809d10ae06d44268851109e217c24988530c4e1a441b4848d10aa1094051839710b2184c42d851503da05b42358280814b215c3fd8862814706d44268857013a218442882bb109d027642b848502250266788885a812f2ffc2598bfc812707fc06e408b8806)) (q (ReplayFast.packedGroup 6 0x54c00240038006019201dc0030075019e001806c80c7000c087405f800609fa02ec0030d250166001855080ab000c56a404f800628ea025c0030d4d01260018998808b000c53f4043800625f201cc00314dd00de0018a40806b000c47e4033800626b2017c003140900a600189fc8043000c1b3401b80061222005c0030c1d001600680050cd209ec086805a800b000c31e800b001a0d9c23d8021000a1a6c19d801b000626d42418349226215c446d89e1131e277c4f289a312ae08342a68027898202fa00dc0030016003424180050d36107c31e836708f600840a184250ca2006c1c180748037120c20f810d06d2064417d829d01e2009c12d88771a9212d46d64005800618f4005800d06ce11ec010842b085a085c21283490cd2193c35182930ac600142de85710b0e1dc400d402791a6124c46b401b936a0db400d802711fd006e0668f4d0fb2383400d4027800625fc3398a828043000c334912103b21a8a00dce85112639a2006c00d0016006c19e8645013218f411383770155006e306800d8132002c00686690c7a19140a1813701a2015c21282a6801b000c00582f70c8a18f4334809906ce02dc00640158936125c4cf400d85ea050c32880ed0c9e088c09b814b03ba077c4b4849f0402005400d8029001a012c047401b806a00cc570815719c500560228157014500360508eba8017000c2418015003601b400686690c7a191432890f30016091c068841f021a04ac1908ef7013d002e00a800b0c8a193c01084e70906003432884250856009c0d39131083e1634031402788fa109400a86450c7a19a405b814d159e220c15381dd01310086327864500160054010863d0cd202dc879802f021a0e0c013402f8006193c322800b002a008432883b7220e18f433480b7003601b415380990d1241fc77b814c8043120c095838d09c63a740d3401580060034351400b8006003435186690c8a002c00d847d048e43cc001806d021a045409580950d120262005c003003601b400686690c7a1914328864f0d460054787902b04f6089c27b8021054e002c00181d3003a01b447a82330702000c036829b012a00e409d80988017000c036800b0131008600181d300423f4c23d902b09ee00740d981db0d2623d414d8383232e0be429680d514220efc013817f014e00dc44a80c311e5009e0c98a4702990056001800d0d46006c31e86450ca2193c00a868b2262000c03686a305ee1a2c0178669004e046482e891b01823f4c0a6402780060bdc0d280d700da19a402180c1090208c48068217004e092449581b1083e419c27b88f50466262c1898099027604cc2cb8080808719a423d81a2805f19a411c83d70282291c3448321031e215a00ac003001a1a8c00d806d0cd218f4328860b1f9a465c096852d0a76164400a802f148e02ec0538043054e020a021c141110500be14e82528037003400186370d450036017800d07b610ac860400d801a16bc2d3866900363e6c13d804308f603ea021c00d003619a47cd827b085a009c10b8219052d006e2d785a70cd2006c1ee80fb042e087414b402f8132000c00685af0b4e1a6c322814f034e00bc021806d01c2169c2d7814f0cd2022c02482f31f36013c1ed822a809f053c0d38688809319a423e827a80870acc0a99009068210ac033402f8cd2068c23d847d01f60884162400d8006010c34d86690c8a193c41a853321ae01b4043800d005e012417a81a3070e162c15081d904fa3e2c08c805c8093069c070402f8132003602c8651010e191434d80430c9e18f48ab80d7001a162c6ee805e801b000c2998141107619a406080d30906455c41a90d700da18c4024836d005e1904175800d205604b417b817f014e0154479402f9076035c0ed838d00c63e0c017400d80060bac067812d0ae208cc45f8a7114de00344bb40498a660504438848301ae016c8ab814f106a164c23a80370066013c17a8f830306018c02484cf00e237c466a894701d2144a027c0d51076053c18b902b011100de0a0814f009e36fc61a8d1305f605fc6d4806b192206a401b404f90e2053c2598d2f186634446f68cd31b7a028417d817f01ea02bc1008941191e1af4027408980e233546df8deb045a30d469880ad01521bd2038c4b301de110469787571865016604386450086193c41a85330c7a0344441805d00b201c40484087821a000c021864f106a435c036812b0ca2191434d864f106a435c334847d048e09ec0d1832105e23a5442b80c51abe057468640718cd20a840ec807e80bb10b423e837880871a6c00186450c7a1a8c33483bf1da2193c02181db01b227d4109847b0525010e334841d0b5a16942db808700ba000c1dc83bf0d3618f43289015010e022402186690b5a169407d85b7049a193c768808d090243b40388f8f016600bc3b8836c81670bdc119877113890236334811508fa3e6c13d40898cd20f6c1ee8f9b08f609ea043c0030cd20efc1dc85b70c7a19140a5808706ce183408b82b302a6088417a82930372036a043c669161237f40608043042d017613c805d049e084c2f081350f6501c634d821d0432009c216826280bf16f4067856100c500fe001808d0112039c351814f00ae053402f84f10d42000c03880b31c86437401f8e55089a109c212862d1e860c8c88a8417091244242d585a3010d) (ReplayFast.packedGroup 6 0xdc8538009002f0b3c04780168013011400880b90a963fc43f0878d1d2608043b48885072a10341e783eb09fa1fac023871d13ce27744ab861d0c0a2854019806500be008c0044047802202e42a58ff10fc21e3474982010ed222141ca840d079e0fac3b684fd0fd615dc2498047110e00cc112895312b2227c50a804b12c6126c8a88098808f0284100840d0aee13045e9804b0c62143c3d187a50eb21b44755829100c2126c026828f01360b340424045879e15dc008854b0cba26d44e082cf12a2011403886490b8617dc45b87b70f5a26dc1048f1b114901164a880110a9613f402387e10f1a011474940478faa0d4433a88b7136e25e40124045840210341e780110a961da444283eb006612fc26084c317a60e7402587550c621ca2019c3cf0aee152c32e9169110e014c146402f806e1a14047802f081a429c5e98033093226d2019c40d079e00442ba854b1e0e1fac05c87e109fa1da43c68887110a0fac7498225072a126438e89dd142a22aa017c02f1346127472c8098805f267c24a89a2802300bc00880c900c60332008c685059e120c008402f819a00bc24c80328073120c01b403585fa1f843c6854b230600d42cc84130812166c3ef877907c211d4469899d01be124414282870bf2108c03e809900720e547ef91308087122c4cf40399022108421a8439133e1174233804701ca1ef404b40358af2234a008c02f019a004404c849b0065004601b804900aa0e0c70490f30ae200cc7e680350926004201ac3cf0a9a010c01c8035008a198c10684c107520b2487c8e0f0ede1edc3cf84071d260974231404980920264019849b019901261c18e090a7219dc00d40378092017404c8051131e261c01b91270926262a01bc05100ba026403689870a96263c03482cf00ae240c2fd86710fc21e3415c87d91c4e253415188d10be6148c246826706d2263407e8629016244e474e805b2262001401b830e80db261c028800b131a12344c7406980ba0264028806913160d5c00d405180a2266a02ec05d131e12444c6813f092e262a02ec90300a2266c02e894d06d643cc4684069930e124c4c7405d80a20b3c4cd405180a2026424e898e80a3263c24a898b1cb201a44c6402d890600b4005403d87760ef477f4021807a0084248871c8043008401ec0b1013100864d0849b0e3900561a6805c801701b404580930e3a014406b807300ea02647048f5700b601dc0ee8307002a10948918525048a45fc033800b007a207c1dc80210641005603a80990126005438e4077856201d6045913080e7142c0554051811638240958073022e11f4333810d013204c409b90f300a23bdc03a4073830e3d6c045914b00da0694212912301261c74333884308fe045c09f807300ce020c1dc832080db0f24036847f0cce02b404684730c4e022c8a5809f015e01b403f81a70132109403b81170262021c044800b00f228d403390f300e60b5a03fc47308fe1a1a036c0ad011a02bc0d380990116027c04a8473084a452c33385251ce20f1477383c10146077472a807f016601b405482968167008411d807309ca002a03fd17f029a01fc0d5800b00e502be056808d0161027e29a808b013e02b40468473084a150c240808b229609a414b82131dc63112056c08b1cee024c23940ab81163822015d1271c1214b401540a9842a0d6c7ca80a900620b9413b40a9842a279c15990e522b2037404c407580ce1a22009c099013a004c03a837f1446125405e813f046d01d61bf88908027027404c808f00260dfc03a40a78a960ae43dc86b3091a068201fc5f90b963c3439340178b26005a01dc593007d00a62c9803a8007164c0014019803200a203bc077005102961758028814714cc014409f88b600a204ac1e30051024e74b802881233774014404b8b26012a047c59301c5023634d80288117162401440898ac600a2043c55d005101d62c9829a80c71234019405d80ce018a027c38b019900f631782b6802f0acc8ac8117002d00a630d803d13c200a4180403f870644e40728ff5009500de7e68037007e05040fc40379f9a050c0a580a5032500a60e0804f006e00a402e88e1021a120c1ab860b132a244c1b49144809f27844e48493135100de30a803713a900ee16780e3007500de16089e08007189c34a8591007e021c03a86270d2a164489e8089006e0c840a7843d00060a6c02786311b7a062c04980e51a2100de0448037081e21dc246848313a9022601b80750c4e1a542c8852d053622546de840307fe32046dd802b10ed00de03a86270d2a164401f80fd1f9a021c0448037147a23cc51f88b906861564142896d05ce0b4c4f180b51239021e77b80870131022689e86270d2a164403a832100060a6c4d4864d055e2bdc0b040758c4e1a540448075010e447c01e40758c4e1a540448075223e026203ad13d0006189c34a803f011a022c02c810b00e902362c88fcd0169022e31b80670e81021e0438d5f02ee31b2044ca4705b500fe01f81931f9a02c48cb861d0b22291c05a82d4810f058c886403f807e0262041c5d922910206095860a80eb045c00d406380c6242a038c33f0fa900ee01d80cb0536004c247889480db18a41bd406b8376170200cc13f0031019632d80050ca9015e4938048801b015c0c88098800b0c8c002800d00ca0dd483c40658c8a))) (q (q (ReplayFast.packedGroup 5 0xe000800301261c72001c0030002022c24891310131000e001800100162682001c00309360262001c075000300042418005000e000c8708028800700042418099000a0b3c001810313b5001e05480058002120c0de8007000a000c4d080090132126c4e740098006449c19c89ce800b00440018007000a1cf44e780a713410016001800711b200444d98667000a00042a5807d001202644e789a10042172c24980a70c3a1f843ec89c305061e34713864909fa003c009801512163cfc74f80fd06d244c4072800d02860cba009c56f00fa03fc1af801f08f201ec0e2912c801f000403e8023065e44c2004c003000e1c0c4e7400789060002002c00108ca000e0028003000e255a002c005000f0b3c18a4005891a253c001c005091a00142488099062a001c18a80050022124404c8003120a00242a5800111a6083403780fd0916267c7e680e505f2065c00e802b03de163a004c01106d20e1429188d2800b268c00284a70131001618a801108ea008430e8003116e00142a586710fc2448446d8123098215aa001c003001222ac0088315000a000c00489a30a960824253801305fa1f8433e8fcd13bd0026004849101320c5423a81c700410026001800500220bf43f0848d11461c7c23a83150042234c11781bb05560c8c0a44003862a004423a80210c3a001400081d10006124404c848d000e00d424689a509fe135a003d1270085000e4d189dd094e09b40018098800b004419380150002152c002802503a226dc2fb80070fc219ba003c327002200540028001004a07444db8349133a0f4c2bb84750cba0cdc102878f0506029c4da4005864e004400a834f0002152c7f880070aee0f4c2468005115607444ee400780220d24193801508ea0c5401089a30922026401d8e7f133e031c01f40058cba1f843ec83370f120cb48734003a242236a000c01b005e005c004802f135e00244ce800100ce00b40018033027e001a001c0090002019c008894f069e228c4d190a7069200b40018f3106d204fc02240038012268c85380110a963fc40168037000a003c00280370a4a3c6c09889a500d60b8a000c02d0006012c00080230067012c00490a7135621d470240038012253c8538009006e004433c802d00660da479880051346003c212860b0102000c23f9148801f18c43f186b50fbe1de43f0878d133e001c741845f092e269425d8dd9001e226487988f71f0d00ce0048037002200b44d18045006603f40b8813f120901164cf800708be125c04e8df88067004433c87d91c4e1f843c687690a9614947388905079a05c41998e9f1ffe0fac294862b0b3208044f84009805e) (ReplayFast.packedGroup 3 0xab44ab871d090600dc2ab82a500320c8c04889b51156017c01e89df134608242528026800b000c4f3917b000e04840024007800603344f388db12ae002400188db12ae08344f3800713be13042c180cd000a268c005890d074e1cfc44380388017000400280190e39001e00180010e3a001446d89e7019a001c1b68957041a002c24180371346155c2e3801900cd002e001800712ae236c4f380cd0013181c455400780021c740668005006222ac00389dd097e17dc00180cd0ab2236c1038005021a279c2c1865d00121f843ec87971c1a0f341888e710c322712004cf2d0199001e30f90a500820292002c9cf22c2)) (q (ReplayFast.packedGroup 2 0xc0668007121a17ec4f380050e3a26d4000800b0062120c16e804f21363a1c4ef40018006279c00280010c2e02444ef400b8006001c48689570546016406685fb0552279a004c007121a001400090e112ae0a8c241803700b21c740668091136a39644ef8679222e2712003c0030cd2279c06680050002) (ReplayFast.packedGroup 1 0x2809900023964003400180061dc40004007800606f2002c001093a126c00189ae8003000c0de800313ce002404c800106de063408b89568003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26156 : (runProg 6 (evenMask 217) (s26156,get4 s26156 0) p26156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6629 := (m.poolC false [34, 39] [48] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h78 h91 h96 h100 h103 h106 h110 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u46 := (R u110 Z2348 110)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26156 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4275 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),(R (R Z5650 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,Z6762,Z1984,Z1984⟩,⟨(R u57 Z2956 57),(R Z7811 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z281,(R Z5017 u106 106),Z281,Z281⟩,⟨Z1181,(R Z5846 u112 112),Z1181,Z1181⟩,⟨(R Z2347 u111 111),Z6972,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u110 Z3204 110)⟩,⟨⟨Z615,(R (R Z5327 u32 32) u96 96),Z615,Z615⟩,⟨(R u91 Z1378 91),Z6226,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2668,Z7200,Z2668,Z2668⟩,Z3471⟩,⟨⟨Z737,Z5575,Z737,Z737⟩,⟨(R u91 Z1597 91),Z6486,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u53 Z2820 53),Z7502,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4453 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),Z5699,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2086 57),Z6812,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z346 4),(R (R Z5115 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,Z5994,Z1235,Z1235⟩,⟨(R u47 Z2413 47),Z7025,(R u47 Z2413 47),(R u47 Z2413 47)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z641,(R Z5368 u103 103),Z641,Z641⟩,⟨(R Z1420 u32 32),(R Z6292 u64 64),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2714 u84 84),Z7301,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3538⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R (R Z5600 u32 32) u96 96) u103 103),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1744,Z6545,Z1744,Z1744⟩,⟨(R Z2885 u64 64),Z7576,(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4928,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1116,(R (R Z5736 u103 103) u112 112),Z1116,Z1116⟩,⟨(R u47 Z2196 47),Z6885,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3088⟩,⟨⟨(R u65 Z430 65),Z5164,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1300,Z6062,Z1300,Z1300⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7077,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3357⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z5403,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1496,Z6350,Z1496,Z1496⟩,⟨(R u117 Z2749 117),Z7401,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3596⟩,⟨⟨Z879,(R (R (R Z5616 u32 32) u96 96) u106 106),Z879,Z879⟩,⟨(R u100 (R u68 Z1859 68) 100),Z6622,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R u57 Z2914 57),Z7650,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4989 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1146,(R Z5782 u106 106),Z1146,Z1146⟩,⟨Z2245,Z6926,Z2245,Z2245⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z532,(R (R Z5243 u32 32) u96 96),Z532,Z532⟩,⟨Z1334,Z6142,Z1334,Z1334⟩,⟨Z2607,Z7173,Z2607,Z2607⟩,Z3415⟩,⟨⟨(R u47 Z714 47),(R (R Z5519 u32 32) u96 96),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1544,Z6414,Z1544,Z1544⟩,⟨(R u117 Z2782 117),Z7447,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3649⟩,⟨⟨(R Z938 u27 27),(R (R (R Z5634 u32 32) u96 96) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1924,(R Z6710 u64 64),Z1924,Z1924⟩,⟨(R u121 Z2938 121),Z7746,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4303,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1032 53),(R Z5654 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2030,Z6768,Z2030,Z2030⟩,(R u121 Z2977 121)⟩,⟨⟨Z304,Z5028,Z304,Z304⟩,⟨Z1195,Z5914,Z1195,Z1195⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z6986,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,Z3244⟩,⟨⟨(R u78 Z627 78),(R (R Z5343 u32 32) u96 96),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u91 Z1386 91),Z6238,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2677,(R Z7237 u64 64),Z2677,Z2677⟩,Z3488⟩,⟨⟨Z745,(R (R (R Z5588 u32 32) u96 96) u106 106),Z745,Z745⟩,⟨(R u1 Z1663 1),Z6493,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2834 117),Z7512,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4465 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,Z5704,Z1088,Z1088⟩,⟨(R u121 Z2125 121),(R Z6828 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u4 Z353 4),(R (R Z5119 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),Z6010,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u47 Z2417 47),Z7037,(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3317⟩,⟨⟨(R u78 Z680 78),Z5382,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1449,Z6306,Z1449,Z1449⟩,⟨(R u53 Z2729 53),(R Z7342 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3550⟩,⟨⟨Z811,(R (R (R Z5604 u32 32) u96 96) u103 103),Z811,Z811⟩,⟨Z1782,Z6561,Z1782,Z1782⟩,⟨Z2895,Z7592,Z2895,Z2895⟩,Z3799⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),(R (R Z4966 u32 32) u96 96),(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨Z1120,(R Z5745 u103 103),Z1120,Z1120⟩,⟨Z2224,Z6902,Z2224,Z2224⟩,Z3093⟩,⟨⟨(R Z461 u14 14),Z5183,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1311,Z6078,Z1311,Z1311⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7093,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3375⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z5409,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1500,Z6362,Z1500,Z1500⟩,⟨(R u53 Z2754 53),Z7417,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3613⟩,⟨⟨Z888,(R (R Z5621 u32 32) u96 96),Z888,Z888⟩,⟨(R u100 (R u68 Z1864 68) 100),Z6634,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R u57 Z2921 57),Z7667,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4997,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1157,Z5795,Z1157,Z1157⟩,⟨(R Z2264 u36 36),Z6934,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z548 4),(R Z5247 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1338,(R Z6166 u64 64),Z1338,Z1338⟩,⟨Z2611,Z7179,Z2611,Z2611⟩,Z3422⟩,⟨⟨(R u47 Z718 47),Z5528,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1553,Z6430,Z1553,Z1553⟩,⟨(R u117 Z2786 117),Z7455,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3675⟩,⟨⟨(R Z943 u27 27),(R (R Z5638 u32 32) u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1946 u46 46),Z6721,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2944 121),(R Z7753 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4427 u32 32) u96 96) u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1053 117),(R Z5667 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2044,Z6780,Z2044,Z2044⟩,(R u57 Z3000 57)⟩,⟨⟨(R (R (R Z330 u67 67) u72 72) u103 103),(R Z5038 u112 112),(R (R (R Z330 u67 67) u72 72) u103 103),(R (R (R Z330 u67 67) u72 72) u103 103)⟩,⟨(R Z1207 u32 32),Z5966,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u47 Z2405 47),Z6996,(R u47 Z2405 47),(R u47 Z2405 47)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u78 Z632 78),(R (R Z5347 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u91 Z1390 91),Z6254,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2691 u36 36),Z7251,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3495⟩,⟨⟨(R Z754 u111 111),(R (R Z5592 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1703 65),Z6510,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2847 117),Z7525,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4651 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1103,(R Z5720 u103 103),Z1103,Z1103⟩,⟨Z2145,Z6839,Z2145,Z2145⟩,Z3052⟩,⟨⟨(R u1 Z398 1),(R (R Z5125 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z6034,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u47 Z2421 47),Z7048,(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3327⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z5390 u112 112),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1461,Z6316,Z1461,Z1461⟩,⟨(R u117 Z2739 117),Z7357,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3582⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u36 36),(R Z6568 u64 64),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2901,Z7633,Z2901,Z2901⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1125,(R (R Z5761 u106 106) u112 112),Z1125,Z1125⟩,⟨(R Z2236 u111 111),Z6907,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3097⟩,⟨⟨(R u78 Z472 78),(R (R Z5235 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1319,Z6110,Z1319,Z1319⟩,⟨Z2576,Z7126,Z2576,Z2576⟩,Z3382⟩,⟨⟨Z706,(R (R (R Z5511 u32 32) u96 96) u106 106),Z706,Z706⟩,⟨Z1518,Z6378,Z1518,Z1518⟩,⟨(R u53 Z2758 53),Z7428,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3635⟩,⟨⟨Z908,(R (R Z5626 u32 32) u96 96),Z908,Z908⟩,⟨(R u53 Z1879 53),Z6666,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2929 57),(R Z7681 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3861⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z5004 u103 103),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1162,(R Z5801 u112 112),Z1162,Z1162⟩,⟨(R u100 Z2276 100),Z6940,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z557 4),(R Z5259 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1369 91),Z6182,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2639,(R Z7187 u64 64),Z2639,Z2639⟩,Z3428⟩,⟨⟨Z722,(R (R Z5544 u106 106) u112 112),Z722,Z722⟩,⟨Z1573,Z6453,Z1573,Z1573⟩,⟨Z2806,Z7466,Z2806,Z2806⟩,Z3691⟩,⟨⟨(R u4 Z973 4),(R (R Z5642 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1954,Z6738,Z1954,Z1954⟩,⟨(R u57 Z2948 57),Z7761,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4069 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),Z5694,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2055 u36 36),Z6795,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z339 4),Z5044,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1231 u72 72) u84 84),Z5982,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u47 Z2409 47),(R Z7008 u64 64),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3292⟩,⟨⟨Z637,(R Z5352 u103 103),Z637,Z637⟩,⟨Z1394,Z6270,Z1394,Z1394⟩,⟨Z2697,(R Z7292 u64 64),Z2697,Z2697⟩,Z3505⟩,⟨⟨Z758,(R (R Z5596 u32 32) u96 96),Z758,Z758⟩,⟨(R Z1734 u36 36),Z6533,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2880 u64 64),(R Z7556 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4908 u32 32) u96 96),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1108,(R (R Z5725 u103 103) u112 112),Z1108,Z1108⟩,⟨(R Z2161 u46 46),(R Z6847 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z5141 u103 103) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z6050,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2472,Z7070,Z2472,Z2472⟩,Z3351⟩,⟨⟨(R u78 Z689 78),(R Z5398 u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1472,Z6330,Z1472,Z1472⟩,⟨(R u117 Z2744 117),(R Z7391 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3587⟩,⟨⟨Z859,(R (R (R Z5612 u32 32) u96 96) u106 106),Z859,Z859⟩,⟨(R u100 (R u68 Z1851 68) 100),Z6594,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨Z2906,Z7644,Z2906,Z2906⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4985 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1129,(R Z5775 u106 106),Z1129,Z1129⟩,⟨(R Z2240 u111 111),Z6918,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3101⟩,⟨⟨Z515,(R (R Z5239 u32 32) u96 96),Z515,Z515⟩,⟨Z1328,Z6126,Z1328,Z1328⟩,⟨Z2585,(R Z7136 u64 64),Z2585,Z2585⟩,Z3388⟩,⟨⟨Z710,(R (R Z5515 u32 32) u96 96),Z710,Z710⟩,⟨(R u78 Z1532 78),Z6402,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u53 Z2762 53),Z7434,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3642⟩,⟨⟨(R Z915 u66 66),(R (R Z5630 u32 32) u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u117 Z1907 117),(R Z6672 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2933 121),Z7718,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3873⟩⟩,⟨⟨⟨(R Z254 u14 14),(R Z5008 u103 103),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1172,(R Z5838 u112 112),Z1172,Z1172⟩,⟨(R Z2320 u46 46),(R Z6958 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u4 Z564 4),(R (R Z5270 u106 106) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1374 91),Z6202,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2663,Z7192,Z2663,Z2663⟩,Z3445⟩,⟨⟨Z732,(R Z5559 u112 112),Z732,Z732⟩,⟨Z1593,Z6466,Z1593,Z1593⟩,⟨(R u53 Z2810 53),(R Z7482 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3710⟩,⟨⟨(R u4 Z982 4),(R (R Z5646 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u110 Z1967 110),Z6749,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u57 Z2952 57),Z7782,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4163 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4287 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z990 4),(R (R Z5651 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u47 Z1986 47),Z6764,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2973 121),(R Z7822 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z301,Z5021,Z301,Z301⟩,⟨Z1182,(R Z5852 u112 112),Z1182,Z1182⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6975,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,Z3206⟩,⟨⟨(R Z620 u14 14),(R (R Z5340 u32 32) u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1379 91),(R Z6230 u64 64),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2670,(R Z7201 u64 64),Z2670,Z2670⟩,Z3472⟩,⟨⟨Z739,Z5583,Z739,Z739⟩,⟨(R u91 Z1598 91),(R Z6489 u64 64),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u53 Z2821 53),Z7507,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4457 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5701,Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z6819,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),Z5998,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2414 47),(R Z7026 u64 64),(R u47 Z2414 47),(R u47 Z2414 47)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z644,(R Z5370 u103 103),Z644,Z644⟩,⟨(R u91 Z1424 91),Z6294,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u53 Z2721 53),Z7305,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3540⟩,⟨⟨(R Z783 u32 32),(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1750 100),Z6546,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2890,(R Z7577 u64 64),Z2890,Z2890⟩,Z3793⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4935,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1117,(R (R Z5737 u103 103) u112 112),Z1117,Z1117⟩,⟨Z2198,Z6895,Z2198,Z2198⟩,Z3090⟩,⟨⟨(R u65 Z431 65),(R Z5165 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1302,Z6066,Z1302,Z1302⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7080,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3359⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z5404,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1497,Z6354,Z1497,Z1497⟩,⟨(R u117 Z2751 117),Z7403,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3601⟩,⟨⟨Z882,(R (R Z5617 u32 32) u96 96),Z882,Z882⟩,⟨(R u100 (R u68 Z1860 68) 100),(R Z6626 u64 64),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u57 Z2916 57),(R Z7651 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4990 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1151,(R Z5783 u106 106),Z1151,Z1151⟩,⟨Z2248,Z6930,Z2248,Z2248⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u91 Z535 91),(R (R Z5244 u32 32) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1335,Z6146,Z1335,Z1335⟩,⟨Z2608,Z7175,Z2608,Z2608⟩,Z3417⟩,⟨⟨(R u47 Z715 47),(R (R Z5520 u32 32) u96 96),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u78 Z1545 78),Z6418,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u117 Z2783 117),Z7448,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3651⟩,⟨⟨Z940,(R (R (R Z5635 u32 32) u96 96) u112 112),Z940,Z940⟩,⟨Z1937,Z6715,Z1937,Z1937⟩,⟨(R u121 Z2939 121),(R Z7747 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4421 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1036 53),(R Z5657 u103 103),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2032,Z6772,Z2032,Z2032⟩,(R u121 Z2979 121)⟩,⟨⟨Z306,(R Z5029 u112 112),Z306,Z306⟩,⟨Z1198,Z5954,Z1198,Z1198⟩,⟨(R u47 Z2402 47),(R Z6991 u64 64),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3246⟩,⟨⟨(R u78 Z628 78),(R (R Z5344 u32 32) u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u91 Z1387 91),Z6242,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2679,Z7242,Z2679,Z2679⟩,Z3489⟩,⟨⟨Z748,(R (R Z5589 u32 32) u96 96),Z748,Z748⟩,⟨(R u1 Z1677 1),Z6494,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u117 Z2836 117),Z7516,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4467 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1090,(R (R (R Z5710 u103 103) u106 106) u112 112),Z1090,Z1090⟩,⟨(R u121 Z2126 121),Z6831,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3039 121)⟩,⟨⟨Z387,(R (R (R Z5120 u32 32) u96 96) u112 112),Z387,Z387⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6022,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u47 Z2418 47),Z7038,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3319⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z5383 u112 112),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1450,Z6309,Z1450,Z1450⟩,⟨(R u53 Z2736 53),Z7347,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3563⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5605 u32 32) u96 96) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u36 36),Z6562,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2896,(R Z7596 u64 64),Z2896,Z2896⟩,Z3800⟩⟩,⟨⟨⟨Z175,Z4977,Z175,Z175⟩,⟨Z1121,(R Z5746 u103 103),Z1121,Z1121⟩,⟨Z2225,Z6904,Z2225,Z2225⟩,Z3094⟩,⟨⟨(R Z462 u14 14),Z5184,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1314,Z6082,Z1314,Z1314⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7108,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3376⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z5412,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1505,Z6366,Z1505,Z1505⟩,⟨(R u53 Z2755 53),Z7421,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3620⟩,⟨⟨Z890,(R (R Z5623 u32 32) u96 96),Z890,Z890⟩,⟨(R u100 Z1865 100),Z6646,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u57 Z2922 57),(R Z7672 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3858⟩⟩,⟨⟨⟨Z225,Z5000,Z225,Z225⟩,⟨Z1158,(R Z5797 u112 112),Z1158,Z1158⟩,⟨(R Z2266 u36 36),Z6935,(R Z2266 u36 36),(R Z2266 u36 36)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z551 4),(R Z5248 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1339,Z6170,Z1339,Z1339⟩,⟨Z2623,Z7180,Z2623,Z2623⟩,Z3424⟩,⟨⟨Z719,(R Z5534 u103 103),Z719,Z719⟩,⟨Z1567,Z6442,Z1567,Z1567⟩,⟨(R u117 Z2787 117),Z7456,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3677⟩,⟨⟨(R u91 Z954 91),(R (R Z5639 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1948 u46 46),Z6725,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2945 121),Z7754,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),Z5676,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2050,Z6781,Z2050,Z2050⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R (R Z332 u67 67) u72 72) u103 103),(R Z5040 u112 112),(R (R (R Z332 u67 67) u72 72) u103 103),(R (R (R Z332 u67 67) u72 72) u103 103)⟩,⟨(R Z1208 u32 32),Z5970,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u47 Z2406 47),(R Z7000 u64 64),(R u47 Z2406 47),(R u47 Z2406 47)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u78 Z633 78),(R (R Z5348 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1391 91),Z6260,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2692 u36 36),Z7252,(R Z2692 u36 36),(R Z2692 u36 36)⟩,Z3498⟩,⟨⟨(R Z755 u111 111),(R (R Z5593 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1706,Z6514,Z1706,Z1706⟩,⟨Z2859,Z7526,Z2859,Z2859⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4655 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1104,(R Z5721 u103 103),Z1104,Z1104⟩,⟨Z2151,Z6842,Z2151,Z2151⟩,Z3072⟩,⟨⟨(R u65 Z415 65),(R (R Z5126 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6038,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u47 Z2459 47),Z7053,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3331⟩,⟨⟨(R u78 Z686 78),Z5391,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1469,Z6318,Z1469,Z1469⟩,⟨(R u117 Z2740 117),(R Z7361 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3583⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,Z6570,Z1805,Z1805⟩,⟨Z2902,Z7641,Z2902,Z2902⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4982 u32 32) u96 96),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1126,(R (R Z5768 u106 106) u112 112),Z1126,Z1126⟩,⟨(R Z2237 u111 111),Z6911,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3098⟩,⟨⟨(R (R (R Z490 u66 66) u76 76) u106 106),(R (R (R Z5236 u32 32) u96 96) u103 103),(R (R (R Z490 u66 66) u76 76) u106 106),(R (R (R Z490 u66 66) u76 76) u106 106)⟩,⟨Z1322,Z6114,Z1322,Z1322⟩,⟨Z2581,Z7131,Z2581,Z2581⟩,Z3384⟩,⟨⟨Z707,(R (R Z5512 u32 32) u96 96),Z707,Z707⟩,⟨(R Z1525 u14 14),Z6382,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u53 Z2759 53),Z7429,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3637⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R (R Z5627 u32 32) u96 96),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R u53 Z1885 53),(R Z6669 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2930 121),Z7691,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3862⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z5005 u103 103) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1163,Z5804,Z1163,Z1163⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6945 u64 64),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u4 Z560 4),(R (R Z5261 u103 103) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1370 91),Z6186,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2646,Z7189,Z2646,Z2646⟩,Z3430⟩,⟨⟨(R u47 Z723 47),(R Z5545 u106 106),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u91 Z1590 91),Z6454,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u53 Z2807 53),Z7468,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3692⟩,⟨⟨(R u4 Z976 4),(R (R Z5643 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u110 Z1964 110),Z6740,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u57 Z2949 57),(R Z7762 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4445 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),Z5695,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2056 u36 36),Z6800,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z5075 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1232 u72 72) u96 96),Z5986,(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨(R u47 Z2410 47),(R Z7015 u64 64),(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3295⟩,⟨⟨Z638,(R Z5356 u112 112),Z638,Z638⟩,⟨(R (R Z1415 u27 27) u32 32),Z6274,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2703,Z7295,Z2703,Z2703⟩,Z3506⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5597 u32 32) u96 96),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R Z1735 u36 36),Z6537,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2881 u64 64),Z7567,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4914 u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1113,(R Z5731 u103 103),Z1113,Z1113⟩,⟨(R Z2162 u46 46),Z6857,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3084⟩,⟨⟨(R u65 Z424 65),(R Z5148 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z6054,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7071,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3352⟩,⟨⟨(R u78 Z690 78),(R Z5399 u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1473,Z6342,Z1473,Z1473⟩,⟨(R u117 Z2745 117),(R Z7397 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3589⟩,⟨⟨Z864,(R (R (R Z5613 u32 32) u96 96) u106 106),Z864,Z864⟩,⟨(R u100 (R u68 Z1853 68) 100),Z6602,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨Z2907,Z7645,Z2907,Z2907⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4986 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1134,(R Z5776 u106 106),Z1134,Z1134⟩,⟨(R Z2241 u111 111),Z6920,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3102⟩,⟨⟨(R Z517 u27 27),(R (R (R Z5240 u32 32) u96 96) u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1329,Z6129,Z1329,Z1329⟩,⟨Z2601,Z7146,Z2601,Z2601⟩,Z3390⟩,⟨⟨Z711,(R (R Z5516 u32 32) u96 96),Z711,Z711⟩,⟨(R u78 Z1534 78),Z6406,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u53 Z2763 53),Z7438,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3644⟩,⟨⟨(R (R Z916 u66 66) u84 84),(R (R Z5631 u32 32) u96 96),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R u117 Z1914 117),Z6682,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2934 121),Z7733,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3874⟩⟩,⟨⟨⟨(R u78 Z262 78),(R Z5010 u103 103),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1177,(R Z5839 u112 112),Z1177,Z1177⟩,⟨(R u110 Z2326 110),Z6961,(R u110 Z2326 110),(R u110 Z2326 110)⟩,(R u110 Z3196 110)⟩,⟨⟨(R u4 Z566 4),(R Z5294 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1375 91),Z6206,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2665,Z7193,Z2665,Z2665⟩,Z3446⟩,⟨⟨Z733,(R Z5568 u112 112),Z733,Z733⟩,⟨Z1594,Z6470,Z1594,Z1594⟩,⟨(R u53 Z2817 53),(R Z7488 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3712⟩,⟨⟨(R u4 Z984 4),(R (R Z5647 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u110 Z1968 110),Z6752,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2953 57),(R Z7786 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4175⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4291,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,(R (R Z5652 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u47 Z1995 47),Z6765,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2974 121),(R Z7836 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z302,(R Z5022 u112 112),Z302,Z302⟩,⟨Z1186,Z5854,Z1186,Z1186⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6976,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,Z3211⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5341 u32 32) u96 96) u103 103),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1381 91),Z6234,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2671,Z7220,Z2671,Z2671⟩,Z3475⟩,⟨⟨Z742,Z5586,Z742,Z742⟩,⟨Z1599,(R Z6490 u64 64),Z1599,Z1599⟩,⟨(R u53 Z2822 53),Z7510,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4459 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,Z5702,Z1079,Z1079⟩,⟨(R u121 Z2121 121),Z6823,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1244 57),Z6002,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u47 Z2415 47),(R Z7030 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z651,(R (R Z5375 u106 106) u112 112),Z651,Z651⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6298,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u53 Z2724 53),(R Z7306 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3546⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z5602 u32 32) u96 96) u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1763 u66 66) u106 106),Z6549,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨Z2893,Z7586,Z2893,Z2893⟩,Z3794⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4939 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1118,(R Z5740 u103 103),Z1118,Z1118⟩,⟨(R u47 Z2207 47),(R Z6900 u64 64),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3091⟩,⟨⟨Z436,Z5171,Z436,Z436⟩,⟨Z1305,Z6070,Z1305,Z1305⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7087,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3372⟩,⟨⟨(R u78 Z695 78),Z5405,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1498,Z6358,Z1498,Z1498⟩,⟨(R u117 Z2752 117),Z7405,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3602⟩,⟨⟨Z885,(R (R (R Z5618 u32 32) u96 96) u112 112),Z885,Z885⟩,⟨(R u100 (R u68 Z1862 68) 100),Z6629,(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨(R u57 Z2918 57),(R Z7659 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4991 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1153,(R Z5785 u106 106),Z1153,Z1153⟩,⟨Z2254,(R Z6931 u64 64),Z2254,Z2254⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u91 Z538 91),(R (R Z5245 u32 32) u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1336,Z6150,Z1336,Z1336⟩,⟨Z2609,Z7176,Z2609,Z2609⟩,Z3418⟩,⟨⟨Z716,(R Z5521 u103 103),Z716,Z716⟩,⟨(R u78 Z1546 78),Z6422,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u117 Z2784 117),Z7451,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3671⟩,⟨⟨(R Z941 u27 27),(R (R (R Z5636 u32 32) u96 96) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1943,Z6716,Z1943,Z1943⟩,⟨(R u121 Z2942 121),Z7748,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4423 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),(R Z5661 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2033,Z6773,Z2033,Z2033⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z328 u67 67) u72 72),Z5034,(R (R Z328 u67 67) u72 72),(R (R Z328 u67 67) u72 72)⟩,⟨(R Z1203 u32 32),Z5958,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u47 Z2403 47),Z6992,(R u47 Z2403 47),(R u47 Z2403 47)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u78 Z629 78),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u91 Z1388 91),Z6246,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2681,Z7248,Z2681,Z2681⟩,Z3491⟩,⟨⟨Z752,(R (R Z5590 u32 32) u96 96),Z752,Z752⟩,⟨(R u65 Z1692 65),Z6502,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2843 117),Z7520,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4487 u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1093,(R Z5717 u103 103),Z1093,Z1093⟩,⟨(R u121 Z2128 121),Z6833,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5121 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z6026 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u47 Z2419 47),Z7042,(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3321⟩,⟨⟨(R u78 Z683 78),Z5384,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1455,Z6310,Z1455,Z1455⟩,⟨(R u117 Z2737 117),Z7353,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3566⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1788 u36 36),(R Z6565 u64 64),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2899,Z7618,Z2899,Z2899⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4979 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1123,(R Z5749 u103 103),Z1123,Z1123⟩,⟨Z2230,Z6905,Z2230,Z2230⟩,Z3095⟩,⟨⟨Z464,(R (R Z5195 u32 32) u96 96),Z464,Z464⟩,⟨Z1316,Z6094,Z1316,Z1316⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7117 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3378⟩,⟨⟨(R u78 Z699 78),(R (R Z5509 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1507,Z6370,Z1507,Z1507⟩,⟨(R u53 Z2756 53),Z7423,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3632⟩,⟨⟨Z895,(R (R Z5624 u32 32) u96 96),Z895,Z895⟩,⟨Z1871,Z6653,Z1871,Z1871⟩,⟨(R u57 Z2927 57),Z7673,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3859⟩⟩,⟨⟨⟨Z228,(R (R Z5002 u103 103) u106 106),Z228,Z228⟩,⟨Z1160,(R Z5798 u112 112),Z1160,Z1160⟩,⟨(R Z2267 u36 36),Z6936,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3158⟩,⟨⟨(R u4 Z554 4),(R Z5251 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1340,Z6174,Z1340,Z1340⟩,⟨Z2634,Z7182,Z2634,Z2634⟩,Z3425⟩,⟨⟨(R u47 Z720 47),(R (R Z5535 u103 103) u112 112),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1568,(R Z6446 u64 64),Z1568,Z1568⟩,⟨(R u117 Z2788 117),(R Z7460 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3684⟩,⟨⟨(R u91 Z961 91),(R (R Z5640 u32 32) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1949 u46 46),Z6732,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2946,Z7757,Z2946,Z2946⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1058 117),(R Z5688 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2052 u36 36),Z6782,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z3002 57)⟩,⟨⟨(R (R Z333 u67 67) u103 103),(R Z5041 u112 112),(R (R Z333 u67 67) u103 103),(R (R Z333 u67 67) u103 103)⟩,⟨Z1212,Z5974,Z1212,Z1212⟩,⟨(R u47 Z2407 47),Z7002,(R u47 Z2407 47),(R u47 Z2407 47)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u78 Z634 78),(R (R Z5350 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u91 Z1392 91),Z6262,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2693,(R Z7256 u64 64),Z2693,Z2693⟩,Z3500⟩,⟨⟨(R Z756 u111 111),(R (R Z5594 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1712,Z6526,Z1712,Z1712⟩,⟨Z2875,Z7529,Z2875,Z2875⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4659 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1105,(R Z5723 u103 103),Z1105,Z1105⟩,⟨(R Z2157 u46 46),Z6843,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z418 65),Z5132,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6042,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u47 Z2461 47),Z7062,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3337⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z5396,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1470,Z6322,Z1470,Z1470⟩,⟨(R u117 Z2741 117),(R Z7369 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3585⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6578,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2903,(R Z7642 u64 64),Z2903,Z2903⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4983 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1127,(R (R Z5769 u106 106) u112 112),Z1127,Z1127⟩,⟨(R Z2238 u111 111),(R Z6916 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3099⟩,⟨⟨Z493,(R (R (R Z5237 u32 32) u96 96) u106 106),Z493,Z493⟩,⟨Z1325,Z6118,Z1325,Z1325⟩,⟨Z2582,Z7132,Z2582,Z2582⟩,Z3385⟩,⟨⟨Z708,(R (R Z5513 u32 32) u96 96),Z708,Z708⟩,⟨(R (R Z1526 u14 14) u32 32),Z6394,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u53 Z2760 53),Z7432,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3639⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R Z5628 u32 32) u96 96),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u117 Z1903 117),(R Z6670 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2931 121),Z7695,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3866⟩⟩,⟨⟨⟨Z251,(R Z5006 u103 103),Z251,Z251⟩,⟨Z1164,(R Z5822 u112 112),Z1164,Z1164⟩,⟨Z2295,Z6953,Z2295,Z2295⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u4 Z561 4),(R Z5262 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1372 91),Z6193,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2660,Z7190,Z2660,Z2660⟩,Z3441⟩,⟨⟨(R u47 Z724 47),Z5551,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u91 Z1591 91),Z6456,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u53 Z2808 53),Z7477,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3696⟩,⟨⟨(R u4 Z978 4),(R (R Z5644 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u110 Z1965 110),(R Z6747 u64 64),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2950 57),(R Z7768 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4095 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4447 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),Z5696,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u100 Z2068 100),Z6801,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u4 Z341 4),Z5076,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u96 96),Z5989,(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96)⟩,⟨(R u47 Z2411 47),Z7016,(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3301⟩,⟨⟨Z639,(R (R Z5366 u103 103) u112 112),Z639,Z639⟩,⟨(R Z1418 u27 27),Z6286,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u100 Z2706 100),Z7297,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3517⟩,⟨⟨(R Z780 u14 14),(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1736 u36 36),Z6538,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2882,Z7568,Z2882,Z2882⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4924 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1114,(R (R Z5733 u103 103) u112 112),Z1114,Z1114⟩,⟨Z2189,Z6872,Z2189,Z2189⟩,Z3085⟩,⟨⟨(R u65 Z427 65),Z5157,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,Z6058,Z1288,Z1288⟩,⟨Z2507,Z7072,Z2507,Z2507⟩,Z3353⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z5401 u112 112),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1474,(R Z6346 u64 64),Z1474,Z1474⟩,⟨(R u117 Z2747 117),Z7399,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3591⟩,⟨⟨Z869,(R (R (R Z5614 u32 32) u96 96) u106 106),Z869,Z869⟩,⟨(R u100 (R u68 Z1854 68) 100),Z6606,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨Z2908,Z7646,Z2908,Z2908⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4987 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,(R Z5779 u106 106),Z1135,Z1135⟩,⟨Z2242,Z6923,Z2242,Z2242⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z518 u27 27),(R (R Z5241 u32 32) u96 96),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1330,Z6130,Z1330,Z1330⟩,⟨Z2605,(R Z7162 u64 64),Z2605,Z2605⟩,Z3412⟩,⟨⟨(R u47 Z712 47),(R (R Z5517 u32 32) u96 96),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u78 Z1536 78),Z6409,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u117 Z2780 117),Z7442,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3645⟩,⟨⟨Z917,(R (R (R Z5632 u32 32) u96 96) u112 112),Z917,Z917⟩,⟨(R u117 Z1917 117),(R Z6685 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2936 121),Z7739,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u78 Z274 78),(R Z5011 u103 103),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1178,(R Z5843 u112 112),Z1178,Z1178⟩,⟨(R u110 Z2328 110),Z6965,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3197⟩,⟨⟨Z599,(R Z5296 u112 112),Z599,Z599⟩,⟨(R u91 Z1376 91),Z6210,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2666,Z7196,Z2666,Z2666⟩,Z3469⟩,⟨⟨Z734,(R Z5570 u112 112),Z734,Z734⟩,⟨Z1595,Z6471,Z1595,Z1595⟩,⟨(R u53 Z2818 53),Z7495,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3713⟩,⟨⟨(R u4 Z986 4),(R (R Z5648 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,Z6758,Z1973,Z1973⟩,⟨(R u57 Z2954 57),(R Z7790 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4261 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4295,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1027 53),(R (R Z5653 u103 103) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2000,Z6766,Z2000,Z2000⟩,⟨(R u121 Z2976 121),(R Z7842 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z303,Z5023,Z303,Z303⟩,⟨Z1189,Z5857,Z1189,Z1189⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z6981 u64 64),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z626 78),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u91 Z1384 91),Z6236,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2673,Z7228,Z2673,Z2673⟩,Z3486⟩,⟨⟨Z743,(R (R (R Z5587 u32 32) u96 96) u103 103),Z743,Z743⟩,⟨(R Z1603 u96 96),(R Z6491 u64 64),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u117 Z2833 117),(R Z7511 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3732⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z4461 u32 32) u96 96),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1087,Z5703,Z1087,Z1087⟩,⟨(R u121 Z2123 121),Z6824,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z352 4),(R (R Z5118 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1245 57),Z6006,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u47 Z2416 47),(R Z7036 u64 64),(R u47 Z2416 47),(R u47 Z2416 47)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u78 Z679 78),(R Z5376 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1447,Z6302,Z1447,Z1447⟩,⟨(R u53 Z2725 53),Z7333,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3547⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R (R (R Z5603 u32 32) u96 96) u103 103),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112)⟩,⟨Z1765,Z6550,Z1765,Z1765⟩,⟨Z2894,Z7588,Z2894,Z2894⟩,Z3797⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4946,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1119,(R Z5743 u103 103),Z1119,Z1119⟩,⟨Z2219,Z6901,Z2219,Z2219⟩,Z3092⟩,⟨⟨Z440,(R Z5177 u112 112),Z440,Z440⟩,⟨Z1310,Z6074,Z1310,Z1310⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7089,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3373⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z5408,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1499,Z6361,Z1499,Z1499⟩,⟨Z2753,Z7412,Z2753,Z2753⟩,Z3603⟩,⟨⟨Z887,(R (R Z5620 u32 32) u96 96),Z887,Z887⟩,⟨(R u100 (R u68 Z1863 68) 100),Z6630,(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R u57 Z2920 57),(R Z7666 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4992 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1155,(R Z5789 u112 112),Z1155,Z1155⟩,⟨Z2255,Z6933,Z2255,Z2255⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5246 u32 32) u96 96),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1337,Z6162,Z1337,Z1337⟩,⟨Z2610,Z7178,Z2610,Z2610⟩,Z3420⟩,⟨⟨Z717,(R Z5525 u112 112),Z717,Z717⟩,⟨(R Z1548 u96 96),Z6426,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u117 Z2785 117),(R Z7452 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3672⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5637 u32 32) u96 96) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1945 u46 46),Z6718,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2943 121),Z7749,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,(R (R Z5665 u106 106) u112 112),Z1044,Z1044⟩,⟨Z2038,Z6779,Z2038,Z2038⟩,(R Z2998 u106 106)⟩,⟨⟨(R (R (R Z329 u67 67) u72 72) u103 103),Z5035,(R (R (R Z329 u67 67) u72 72) u103 103),(R (R (R Z329 u67 67) u72 72) u103 103)⟩,⟨(R Z1206 u32 32),Z5962,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u47 Z2404 47),Z6995,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3259⟩,⟨⟨(R u78 Z631 78),(R (R Z5346 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1389 91),Z6253,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2690 u36 36),Z7250,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3493⟩,⟨⟨(R Z753 u111 111),(R (R (R Z5591 u32 32) u96 96) u112 112),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u65 Z1694 65),Z6506,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2845 117),Z7522,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4579 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1098,(R (R Z5718 u103 103) u112 112),Z1098,Z1098⟩,⟨(R Z2131 u106 106),Z6837,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z5122 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z6030,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2420 47),Z7047,(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3323⟩,⟨⟨(R u78 Z684 78),Z5389,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1459,Z6314,Z1459,Z1459⟩,⟨(R u117 Z2738 117),Z7356,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3568⟩,⟨⟨Z833,(R (R (R Z5607 u32 32) u96 96) u103 103),Z833,Z833⟩,⟨(R Z1789 u36 36),(R Z6566 u64 64),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2900,(R Z7622 u64 64),Z2900,Z2900⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4980 u32 32) u96 96) u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1124,(R (R Z5754 u106 106) u112 112),Z1124,Z1124⟩,⟨Z2235,Z6906,Z2235,Z2235⟩,Z3096⟩,⟨⟨(R Z466 u14 14),(R (R Z5222 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1317,(R Z6098 u64 64),Z1317,Z1317⟩,⟨Z2560,Z7122,Z2560,Z2560⟩,Z3380⟩,⟨⟨Z705,(R (R (R Z5510 u32 32) u96 96) u103 103),Z705,Z705⟩,⟨Z1509,Z6374,Z1509,Z1509⟩,⟨(R u53 Z2757 53),Z7424,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3633⟩,⟨⟨Z897,(R (R (R Z5625 u32 32) u96 96) u112 112),Z897,Z897⟩,⟨(R u53 Z1874 53),Z6654,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2928 57),(R Z7677 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3860⟩⟩,⟨⟨⟨Z244,(R Z5003 u103 103),Z244,Z244⟩,⟨Z1161,(R Z5800 u112 112),Z1161,Z1161⟩,⟨(R Z2268 u36 36),Z6937,(R Z2268 u36 36),(R Z2268 u36 36)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R Z5258 u103 103) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1368 91),Z6178,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2635,Z7186,Z2635,Z2635⟩,Z3427⟩,⟨⟨(R u47 Z721 47),(R Z5538 u103 103),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1569,Z6450,Z1569,Z1569⟩,⟨(R u117 Z2789 117),Z7462,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3686⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5641 u32 32) u96 96),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1950 u46 46),Z6733,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2947 57),(R Z7758 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4437 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1059 117),Z5693,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2053 u36 36),Z6787,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z335 4),Z5042,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),Z5978,(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨(R u47 Z2408 47),Z7003,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3291⟩,⟨⟨(R u78 Z635 78),(R (R Z5351 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1393 91),Z6266,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2694,(R Z7282 u64 64),Z2694,Z2694⟩,Z3503⟩,⟨⟨(R Z757 u111 111),(R (R Z5595 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1729,(R Z6530 u64 64),Z1729,Z1729⟩,⟨Z2878,(R Z7530 u64 64),Z2878,Z2878⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4683,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1107,(R Z5724 u103 103),Z1107,Z1107⟩,⟨(R Z2159 u46 46),Z6846,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z421 65),Z5136,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6046,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u47 Z2463 47),Z7068,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3341⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z5397 u112 112),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1471,Z6326,Z1471,Z1471⟩,⟨(R u117 Z2742 117),(R Z7387 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3586⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 (R u68 Z1848 68) 100),Z6582,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨Z2905,Z7643,Z2905,Z2905⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1128,(R Z5774 u106 106),Z1128,Z1128⟩,⟨Z2239,Z6917,Z2239,Z2239⟩,Z3100⟩,⟨⟨(R Z514 u27 27),(R (R Z5238 u32 32) u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1326,Z6122,Z1326,Z1326⟩,⟨Z2583,Z7135,Z2583,Z2583⟩,Z3386⟩,⟨⟨(R u47 Z709 47),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1531,(R Z6398 u64 64),Z1531,Z1531⟩,⟨(R u53 Z2761 53),(R Z7433 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3641⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R Z5629 u32 32) u96 96),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R u117 Z1905 117),(R Z6671 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2932 121),(R Z7696 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3868⟩⟩,⟨⟨⟨(R Z253 u14 14),(R Z5007 u103 103),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1165,Z5825,Z1165,Z1165⟩,⟨Z2313,Z6957,Z2313,Z2313⟩,(R Z3183 u46 46)⟩,⟨⟨(R u4 Z563 4),(R Z5263 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1373 91),Z6194,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2661,Z7191,Z2661,Z2661⟩,Z3443⟩,⟨⟨(R u47 Z725 47),(R Z5552 u112 112),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u91 Z1592 91),Z6462,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u53 Z2809 53),(R Z7478 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3707⟩,⟨⟨(R u4 Z980 4),(R (R Z5645 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1966,Z6748,Z1966,Z1966⟩,⟨(R u57 Z2951 57),Z7776,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4449 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),Z5698,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z6805 u64 64),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z345 4),(R (R Z5102 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),Z5990,(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u47 Z2412 47),(R Z7021 u64 64),(R u47 Z2412 47),(R u47 Z2412 47)⟩,(R Z3312 u96 96)⟩,⟨⟨Z640,(R Z5367 u103 103),Z640,Z640⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z6290 u64 64),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u100 Z2709 100),Z7298,(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3531⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R (R Z5599 u32 32) u96 96) u103 103),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R Z1738 u36 36),Z6541,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2883 u64 64),Z7573,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4927 u106 106),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1115,(R (R Z5734 u103 103) u112 112),Z1115,Z1115⟩,⟨(R u47 Z2194 47),(R Z6873 u64 64),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3086⟩,⟨⟨(R u65 Z428 65),(R Z5158 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1299,Z6061,Z1299,Z1299⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7076,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3355⟩,⟨⟨(R u78 Z692 78),(R Z5402 u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1495,(R Z6348 u64 64),Z1495,Z1495⟩,⟨(R u117 Z2748 117),Z7400,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3594⟩,⟨⟨Z873,(R (R (R Z5615 u32 32) u96 96) u106 106),Z873,Z873⟩,⟨(R u100 (R u68 Z1857 68) 100),Z6610,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨Z2909,Z7647,Z2909,Z2909⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4988 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1137,(R Z5780 u106 106),Z1137,Z1137⟩,⟨Z2243,Z6924,Z2243,Z2243⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u91 Z531 91),(R (R Z5242 u32 32) u96 96),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1331,Z6138,Z1331,Z1331⟩,⟨Z2606,(R Z7172 u64 64),Z2606,Z2606⟩,Z3413⟩,⟨⟨Z713,(R (R Z5518 u32 32) u96 96),Z713,Z713⟩,⟨(R u78 Z1543 78),Z6410,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u117 Z2781 117),Z7444,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3647⟩,⟨⟨Z930,(R (R (R Z5633 u32 32) u96 96) u112 112),Z930,Z930⟩,⟨(R Z1919 u103 103),(R Z6686 u64 64),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2937 121),(R Z7740 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),(R (R Z5014 u106 106) u112 112),(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨Z1179,(R Z5845 u112 112),Z1179,Z1179⟩,⟨(R u110 Z2330 110),(R Z6970 u64 64),(R u110 Z2330 110),(R u110 Z2330 110)⟩,(R u110 Z3200 110)⟩,⟨⟨Z611,(R Z5297 u112 112),Z611,Z611⟩,⟨(R u91 Z1377 91),Z6214,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2667,Z7197,Z2667,Z2667⟩,Z3470⟩,⟨⟨Z736,(R Z5571 u112 112),Z736,Z736⟩,⟨(R u91 Z1596 91),Z6474,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u53 Z2819 53),Z7501,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3725⟩,⟨⟨(R u4 Z987 4),(R (R Z5649 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u47 Z1982 47),Z6759,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2955 57),(R Z7807 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4263 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26156 ok26156)
