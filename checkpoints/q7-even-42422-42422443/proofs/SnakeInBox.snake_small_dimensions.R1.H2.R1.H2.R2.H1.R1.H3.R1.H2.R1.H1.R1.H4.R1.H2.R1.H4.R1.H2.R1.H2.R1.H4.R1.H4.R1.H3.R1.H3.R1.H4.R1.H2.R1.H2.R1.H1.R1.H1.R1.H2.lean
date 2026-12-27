import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s33639 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 8191147084731138834454) (lf 90117)) (node (lf 86441664369572614550765582) (lf 138546787123205) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685058221) (lf 1035953265466703926) (lf 12685058221) (lf 12685058221)) (node (lf 5973401685) (lf 1022424878693253158) (lf 5973401685) (lf 5973401685))) (node (node (lf 1646761) (lf 3506479) (lf 7969786161343779700768) (lf 1646761)) (node (lf 30239724199971) (lf 8412526032412612132894) (lf 30239724199971) (lf 30239724199971)) (node (lf 97926681079912863791333380) (lf 1026940568519524416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778273) (lf 7674485122781442850828) (lf 778273) (lf 778273))) (node (node (lf 7674638256168252850316) (lf 3408215) (lf 8191201142220318539824) (lf 7674638256168252850316)) (node (lf 8707709976289488486564) (lf 1035922479140831276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197963) (lf 138001326563388) (lf 13893197963) (lf 13893197963)) (node (lf 1958125) (lf 6493947546356924235790) (lf 1958125) (lf 1958125))) (node (node (lf 50029859659787) (lf 86870478815262) (lf 50029859659787) (lf 50029859659787)) (node (lf 846777897163571364) (lf 138546787516462) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 114912791199888) (lf 1022413882503069718) (lf 114912791199888) (lf 114912791199888)) (node (lf 811059) (lf 8191075026037589147668) (lf 811059) (lf 811059)))) (node (node (node (lf 1335431) (lf 3260687) (lf 8560226081394077073430) (lf 1335431)) (node (lf 122606218076303) (lf 1035944469373550597) (lf 122606218076303) (lf 122606218076303)) (node (lf 34638576148527) (lf 7600977394952135344186) (lf 34638576148527) (lf 34638576148527)) (node (lf 14698569883) (lf 1022439173015715888) (lf 14698569883) (lf 14698569883))) (node (node (lf 42334217707533) (lf 3227961) (lf 8560145022098342395936) (lf 42334217707533)) (node (lf 3288670245) (lf 954849988058808350) (lf 3288670245) (lf 3288670245)) (node (lf 98530627489893313900199942) (lf 8412643151291691417676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930430971973) (lf 8559964867118130970636) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1220629) (lf 3514795) (lf 7674728341350577111096) (lf 1220629)) (node (lf 26941189365801) (lf 9371909854331165917228) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306155323589) (lf 1022431474018287628) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389533805) (lf 8560009904213916385294) (lf 8389533805) (lf 8389533805))) (node (node (lf 120407194820755) (lf 102263641554990) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558581) (lf 98963563216948) (lf 35737953558581) (lf 35737953558581)) (node (lf 8043744303020015894674) (lf 1022418280818081818) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800631) (lf 7674692292762348781588) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1613957) (lf 3244315) (lf 6936768489915630878746) (lf 1613957)) (node (lf 10805829777) (lf 1144039658604183652) (lf 10805829777) (lf 10805829777)) (node (lf 35738356228145) (lf 1035930176393625658) (lf 35738356228145) (lf 35738356228145)) (node (lf 8523604059) (lf 1022431477239513148) (lf 8523604059) (lf 8523604059))) (node (node (lf 81604190059559036492267526) (lf 3359043) (lf 6936768495413189017636) (lf 81604190059559036492267526)) (node (lf 1400875) (lf 981871587702292510) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 9371909873022863589454) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798918) (lf 6936768482219049484300) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 84022336846697872777953286) (lf 3391851) (lf 8191327260602071187536) (lf 84022336846697872777953286)) (node (lf 11879645328) (lf 1144013269854748718) (lf 11879645328) (lf 11879645328)) (node (lf 100948774286038799349235726) (lf 1022418280012775438) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 7231970431693979353102) (lf 1957999) (lf 1957999))) (node (node (lf 1548443) (lf 98963563118599) (lf 1548443) (lf 1548443)) (node (lf 94905178124558541550600218) (lf 9371972909123995729972) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14295802005) (lf 1022418281220735008) (lf 14295802005) (lf 14295802005)) (node (lf 2056411) (lf 6051225692985136201750) (lf 2056411) (lf 2056411)))) (node (node (node (lf 598041) (lf 3260709) (lf 6493992592248802672672) (lf 598041)) (node (lf 88255274378863047984037892) (lf 6862963501421172195358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96716463925156082222497824) (lf 113257214492736) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 140202699612367) (lf 1022431477910601798) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 2214731789) (lf 3457357) (lf 8560081975002093977638) (lf 2214731789)) (node (lf 33538393350157) (lf 7822230229749414133804) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564335817) (lf 1026938370301657174) (lf 14564335817) (lf 14564335817)) (node (lf 13282160193960214593576) (lf 7674512145478718750734) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 3825410069) (lf 3252619) (lf 3825410069) (lf 3825410069)) (node (lf 33538930286629) (lf 138546787123246) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191291231262545068174) (lf 1022408384810631188) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584210993) (lf 6493929535256949604372) (lf 7584210993) (lf 7584210993))) (node (node (lf 18144022421519) (lf 112159112134720) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311931) (lf 126450682822710) (lf 68723839311931) (lf 68723839311931)) (node (lf 122610110882003) (lf 1022413883442593828) (lf 122610110882003) (lf 122610110882003)) (node (lf 1040509) (lf 7969714098252183502870) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 155659) (lf 3260681) (lf 8191183113528157863958) (lf 155659)) (node (lf 105014166282395) (lf 139646903238720) (lf 105014166282395) (lf 105014166282395)) (node (lf 1135011022429913260) (lf 139646433361974) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14564384921) (lf 1044959919260631078) (lf 14564384921) (lf 14564384921))) (node (node (lf 1812045835) (lf 3260721) (lf 7010591498306157215776) (lf 1812045835)) (node (lf 88859811120682653817520134) (lf 954849988058726430) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840311491) (lf 1144034160575987776) (lf 125907840311491) (lf 125907840311491)) (node (lf 663585) (lf 6051198665889813790732) (lf 663585) (lf 663585))) (node (node (lf 1812127763) (lf 3211609) (lf 7969876242132420296752) (lf 1812127763)) (node (lf 8707709976289488437388) (lf 7822338316140471222316) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 1022401787203895308) (lf 1679437) (lf 1679437)) (node (lf 1958115) (lf 7674539167076483022862) (lf 1958115) (lf 1958115))) (node (node (lf 10404224882845061103626) (lf 1134993976576671774) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 846777897163456660) (lf 98963563135028) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5839167571) (lf 1022424877619511318) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 7231862348601457147924) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597579) (lf 3195157) (lf 6125039693076896153626) (lf 1597579)) (node (lf 122608365592727) (lf 1144030862511161428) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823216705583) (lf 9298086856935755857978) (lf 69823216705583) (lf 69823216705583)) (node (lf 1794261) (lf 1022420481854636088) (lf 1794261) (lf 1794261))) (node (node (lf 9887797121270329483268) (lf 3391803) (lf 8560172043696106668064) (lf 9887797121270329483268)) (node (lf 7046832169) (lf 1035914782559436830) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821735768159698950) (lf 963882477960216652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598382910851810972958756) (lf 8559982881516640485388) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 10182981044251920580612) (lf 3506533) (lf 8191327247407931654200) (lf 10182981044251920580612)) (node (lf 62126769446959) (lf 1026915280557473836) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906480325) (lf 1130525561656688652) (lf 15906480325) (lf 15906480325)) (node (lf 7315693645) (lf 8191102044336818536462) (lf 7315693645) (lf 7315693645))) (node (node (lf 120409073868947) (lf 8926396462) (lf 120409073868947) (lf 120409073868947)) (node (lf 94298575369917379513745432) (lf 918833287546896436) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 12544308436063486623812) (lf 1022424877887946778) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 15638143161) (lf 8560145015501272629268) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 581639) (lf 3473695) (lf 8191147086930162090010) (lf 581639)) (node (lf 11208532131) (lf 1135033558995271782) (lf 11208532131) (lf 11208532131)) (node (lf 4362592305) (lf 954875276826345536) (lf 4362592305) (lf 4362592305)) (node (lf 6376054815) (lf 1044959920737026108) (lf 6376054815) (lf 6376054815))) (node (node (lf 113809185431691) (lf 3260741) (lf 7674674287159932289060) (lf 113809185431691)) (node (lf 3959808043) (lf 1134993975838375966) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 1135020364117442638) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 8191147079233580695564) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 118208171532435) (lf 3539307) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959857203) (lf 7516635182) (lf 3959857203) (lf 3959857203)) (node (lf 114912858300615) (lf 1022424877082640398) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 7674701296663068655630) (lf 7584210991) (lf 7584210991))) (node (node (lf 12684894349) (lf 7516635141) (lf 12684894349) (lf 12684894349)) (node (lf 105016045559979) (lf 1144013269855240244) (lf 105016045559979) (lf 105016045559979)) (node (lf 48934106587207) (lf 1022421579755667488) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020088513050675347516) (lf 7305604289999667413014) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1253511) (lf 3227943) (lf 6494001599448057430048) (lf 1253511)) (node (lf 125905692565667) (lf 8043555122140730982430) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 981901273039798336) (lf 13356277955) (lf 13356277955)) (node (lf 122609976598687) (lf 972891875365814352) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 5436088337) (lf 3440975) (lf 7305766428382346068006) (lf 5436088337)) (node (lf 90673421238059478307602444) (lf 918828887084285996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302231115) (lf 1026940569324912730) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 5903633721598635327502) (lf 15638241481) (lf 15638241481))) (node (node (lf 5973155865) (lf 3375485) (lf 5973155865) (lf 5973155865)) (node (lf 93089501971846011145191444) (lf 1035941170838618158) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8781650092016033906830) (lf 1130504671472320532) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584161841) (lf 7969669061156398088212) (lf 7584161841) (lf 7584161841))) (node (node (lf 52229017165839) (lf 116553870213125) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977645) (lf 1035940071326974006) (lf 35738221977645) (lf 35738221977645)) (node (lf 122610110881943) (lf 1022421580024102948) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389533761) (lf 6789140491931134230550) (lf 8389533761) (lf 8389533761))))) (node (node (node (node (lf 548899) (lf 3195149) (lf 8560136009401529499670) (lf 548899)) (node (lf 122606352326807) (lf 112159246647372) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738356244511) (lf 954865381221597242) (lf 35738356244511) (lf 35738356244511)) (node (lf 1794139) (lf 1022421580829409328) (lf 1794139) (lf 1794139))) (node (node (lf 10403029131) (lf 3473717) (lf 8191183119025716002848) (lf 10403029131)) (node (lf 1035920284480454790) (lf 1144001175226859550) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412634141899923931268) (lf 1144039658134208576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843875) (lf 7231790286609372577804) (lf 843875) (lf 843875))) (node (node (lf 12013707411) (lf 3440987) (lf 8560181059691454447664) (lf 12013707411)) (node (lf 34637904994319) (lf 9298077842039919706156) (lf 34637904994319) (lf 34637904994319)) (node (lf 12248998395249496195084) (lf 1022408384273760268) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1859787) (lf 6493974567954688507918) (lf 1859787) (lf 1859787))) (node (node (lf 12550660251) (lf 94566925991980) (lf 12550660251) (lf 12550660251)) (node (lf 31339772698647) (lf 9297996781644673400884) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430150867) (lf 1130517865746268182) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 6789194534027151147028) (lf 1728691) (lf 1728691)))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 7231844337501482516506) (lf 7158066364012550996100)) (node (lf 8191210140627843104910) (lf 1035947767908483077) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216672799) (lf 8412679170193105797178) (lf 69823216672799) (lf 69823216672799)) (node (lf 16980287693) (lf 1130517868027969592) (lf 16980287693) (lf 16980287693))) (node (node (lf 112711552835723) (lf 3522875) (lf 8560181050895361425440) (lf 112711552835723)) (node (lf 12416524455) (lf 7600977379558972555294) (lf 12416524455) (lf 12416524455)) (node (lf 127008023109831) (lf 9371972922318135263308) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108474179749) (lf 6789122472035066576908) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12147925139) (lf 3506535) (lf 8191327249606954909756) (lf 12147925139)) (node (lf 91880723694654925561987088) (lf 9372080991117006307372) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1695823) (lf 1022401787338113038) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 7305703364793423233038) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805797005) (lf 139647037456430) (lf 10805797005) (lf 10805797005)) (node (lf 12416622761) (lf 9298086853637220974644) (lf 12416622761) (lf 12416622761)) (node (lf 12544308436063486509076) (lf 1022431474957811738) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 15571026104) (lf 8560181044298291658772) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 1630343) (lf 3211553) (lf 8560145018799807512602) (lf 1630343)) (node (lf 12013854883) (lf 138547391594608) (lf 12013854883) (lf 12013854883)) (node (lf 4362575929) (lf 1035940071326974016) (lf 4362575929) (lf 4362575929)) (node (lf 52232909938767) (lf 1044959920871243838) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 927820697673220230) (lf 3211591) (lf 7674737337554715590692) (lf 927820697673220230)) (node (lf 12550758563) (lf 954857684640055340) (lf 12550758563) (lf 12550758563)) (node (lf 7047159881) (lf 1026937270790029396) (lf 7047159881) (lf 7047159881)) (node (lf 1071983720075411622) (lf 7674692288364302270476) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 963857191877664902) (lf 3457393) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12550840499) (lf 102262098051118) (lf 12550840499) (lf 12550840499)) (node (lf 131405666967751) (lf 1022435872199081998) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735119) (lf 7969885230639977381902) (lf 8523735119) (lf 8523735119))) (node (node (lf 1548437) (lf 138547525812278) (lf 1548437) (lf 1548437)) (node (lf 9224227824150620029098) (lf 102262098051126) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 48934106488855) (lf 1130512368859136032) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523604031) (lf 6125039690877872898070) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1253509) (lf 3375405) (lf 8191102054232423186464) (lf 1253509)) (node (lf 125906229502117) (lf 86868935163934) (lf 125906229502117) (lf 125906229502117)) (node (lf 8338874188302428700867) (lf 1135023662652096576) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1004422578034032798) (lf 1044959922079203408) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 11879456911) (lf 3211601) (lf 8560289140584953397286) (lf 11879456911)) (node (lf 103915728511141) (lf 837764096207568940) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107521091) (lf 1035953266137808996) (lf 6107521091) (lf 6107521091)) (node (lf 893003) (lf 6936651389728249266190) (lf 893003) (lf 893003))) (node (node (lf 14563877015) (lf 3473789) (lf 14563877015) (lf 14563877015)) (node (lf 103916265447603) (lf 1144030862041055278) (lf 103916265447603) (lf 103916265447603)) (node (lf 5436465225) (lf 1022431474555158548) (lf 5436465225) (lf 5436465225)) (node (lf 974965) (lf 7305604288900155785236) (lf 974965) (lf 974965))) (node (node (lf 52228882915351) (lf 125351036977157) (lf 52228882915351) (lf 52228882915351)) (node (lf 11658630518499585720364) (lf 1035944469373550646) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 118211661586583) (lf 1022439172210409508) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 8191102048734865047574) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 8191237156723686408214) (lf 1335429)) (node (lf 87421577519247) (lf 1035941173053407310) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823350956087) (lf 1035930175722225722) (lf 69823350956087) (lf 69823350956087)) (node (lf 12765696388194831515674) (lf 1022431476434206768) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 11476885643) (lf 3473719) (lf 7969840204539308245024) (lf 11476885643)) (node (lf 2751782949) (lf 9297996769550045495326) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 138546787516480) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 6493929530858903093260) (lf 1892579) (lf 1892579))) (node (node (lf 14161207443) (lf 3318163) (lf 8560289146082511536176) (lf 14161207443)) (node (lf 91277957943850287122169870) (lf 8486457131592242069548) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432139) (lf 1022420478901846028) (lf 14027432139) (lf 14027432139)) (node (lf 1663147) (lf 7231844330904412749838) (lf 1663147) (lf 1663147))) (node (node (lf 12550627467) (lf 1144008871808172037) (lf 12550627467) (lf 12550627467)) (node (lf 93696104730989123407855638) (lf 963869282075672628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134467) (lf 1130491477735243802) (lf 14430134467) (lf 14430134467)) (node (lf 8389566517) (lf 7674638249566820237332) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 565253) (lf 3277079) (lf 8191075029336124031002) (lf 565253)) (node (lf 2214846481) (lf 1035953267547095140) (lf 2214846481) (lf 2214846481)) (node (lf 17047216314) (lf 9371927876426256826426) (lf 17047216314) (lf 17047216314)) (node (lf 138553096569036) (lf 1022424880169648188) (lf 138553096569036) (lf 138553096569036))) (node (node (lf 1171471) (lf 3350935) (lf 8191327234213792120864) (lf 1171471)) (node (lf 15637749925) (lf 927828392173748254) (lf 15637749925) (lf 15637749925)) (node (lf 8486466157489772093574) (lf 954876378217087054) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1062975421309026468) (lf 7969714092754625363980) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1237015) (lf 3228009) (lf 8191327254005001420868) (lf 1237015)) (node (lf 97318323159184) (lf 981883680853491758) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232238784527) (lf 1022407284896333838) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484301) (lf 8560081961807954444302) (lf 16980484301) (lf 16980484301))) (node (node (lf 12684845205) (lf 98965106720820) (lf 12684845205) (lf 12684845205)) (node (lf 34638710399003) (lf 963869283820683316) (lf 34638710399003) (lf 34638710399003)) (node (lf 117112149942421) (lf 1022408385615937568) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007707) (lf 8191327227616722354196) (lf 1007707) (lf 1007707)))) (node (node (node (lf 204817) (lf 3424547) (lf 7969930273233320935450) (lf 204817)) (node (lf 55528894275619) (lf 139647037456496) (lf 55528894275619) (lf 55528894275619)) (node (lf 35737953509409) (lf 954876376337989696) (lf 35737953509409) (lf 35737953509409)) (node (lf 52232641437727) (lf 1022439174357893188) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 1140973581) (lf 3342663) (lf 6789194543922755797030) (lf 1140973581)) (node (lf 26941055131661) (lf 1144008871808188460) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012103) (lf 1144030862041284692) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227529) (lf 8560172032700990390284) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214797335) (lf 3424627) (lf 2214797335) (lf 2214797335)) (node (lf 12550824083) (lf 116553870213166) (lf 12550824083) (lf 12550824083)) (node (lf 122609439694991) (lf 1022401787740766228) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040911055) (lf 8560226076996030562318) (lf 16040911055) (lf 16040911055))) (node (node (lf 18144022454295) (lf 102263507779642) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224227823600260169882) (lf 116553870213174) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103367511432038939215151174) (lf 1022435873407041568) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204511707326) (lf 7010483406417541988374) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1384593) (lf 3359023) (lf 7010555469509138186272) (lf 1384593)) (node (lf 8412526040113556504708) (lf 810734798640676894) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530505183301) (lf 1035945568885194816) (lf 55530505183301) (lf 55530505183301)) (node (lf 778329) (lf 1130531064717836382) (lf 778329) (lf 778329))) (node (node (lf 14026940557) (lf 3473749) (lf 8191183127821809025072) (lf 14026940557)) (node (lf 103915460010125) (lf 954857684640202796) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698520779) (lf 1135033558256975974) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 7674521152677973508110) (lf 811083) (lf 811083))) (node (node (lf 14563942553) (lf 3506559) (lf 14563942553) (lf 14563942553)) (node (lf 103915996995733) (lf 125351842578478) (lf 103915996995733) (lf 103915996995733)) (node (lf 101553901283135817486237712) (lf 1022401787874983958) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 6493974571253223391252) (lf 974947) (lf 974947))) (node (node (lf 52228882882575) (lf 7516717061) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021045) (lf 117655261069366) (lf 139100906021045) (lf 139100906021045)) (node (lf 972895731106496662) (lf 1022418281623388198) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326211) (lf 7231916392896497319958) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90119) (lf 3178761) (lf 8560081966206000955414) (lf 90119)) (node (lf 86441664369572064459407374) (lf 138547391594560) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139100905971885) (lf 125351842578486) (lf 139100905971885) (lf 139100905971885)) (node (lf 12691760790363645214744) (lf 1022425978204897318) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 7379454317793767374980) (lf 3522863) (lf 8191147090228696973344) (lf 7379454317793767374980)) (node (lf 56628540203047) (lf 810734801861902366) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 1035947767908483136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 729169) (lf 8559928838321111941132) (lf 729169) (lf 729169))) (node (node (lf 1204243) (lf 3424599) (lf 7674701315354766327856) (lf 1204243)) (node (lf 8707655931444491223180) (lf 94565516705836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504387) (lf 1022395190134030348) (lf 14698504387) (lf 14698504387)) (node (lf 1941731) (lf 7010456380421731205134) (lf 1941731) (lf 1941731))) (node (node (lf 50031738740763) (lf 1035914784774340638) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163571348) (lf 139646433361966) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 114912791167120) (lf 792716006044074006) (lf 114912791167120) (lf 114912791167120)) (node (lf 679987) (lf 8560009907512451268628) (lf 679987) (lf 679987)))) (node (node (node (lf 1597575) (lf 3293455) (lf 8560262110191096102934) (lf 1597575)) (node (lf 122608365592731) (lf 116555749425157) (lf 122608365592731) (lf 122608365592731)) (node (lf 34638576148511) (lf 918836586081779770) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245066907) (lf 1130525564072607792) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 9887652990688889487364) (lf 3277113) (lf 7305793446681575456800) (lf 9887652990688889487364)) (node (lf 3825541157) (lf 963857187447767070) (lf 3825541157) (lf 3825541157)) (node (lf 98531217785703672605851654) (lf 927853680941187148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 5903651734897633214476) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 46732801122323) (lf 3375461) (lf 7674737348549831868472) (lf 46732801122323)) (node (lf 35737416622125) (lf 8486484153190006341676) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724033677) (lf 1130517865075179532) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194637) (lf 6493992582353198022670) (lf 7584194637) (lf 7584194637))) (node (node (lf 102815008776331) (lf 8926003246) (lf 102815008776331) (lf 102815008776331)) (node (lf 31339772813353) (lf 1135006070465888308) (lf 31339772813353) (lf 31339772813353)) (node (lf 1744981) (lf 846761398985261082) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 8191201126827155750932) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 122887) (lf 3277083) (lf 7010555466210603302938) (lf 122887)) (node (lf 88521290481808) (lf 126451354222597) (lf 88521290481808) (lf 88521290481808)) (node (lf 35738356228129) (lf 1135009369001164858) (lf 35738356228129) (lf 35738356228129)) (node (lf 6376087583) (lf 972880880249536572) (lf 6376087583) (lf 6376087583))) (node (node (lf 81605370651179753903570950) (lf 3178821) (lf 7231916400593078714404) (lf 81605370651179753903570950)) (node (lf 3154485291) (lf 8486529181489698734110) (lf 3154485291) (lf 3154485291)) (node (lf 5973286983) (lf 981897975981359182) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798886) (lf 7231916387398939181068) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 84023517438318590189256710) (lf 3441003) (lf 8560289163674697580624) (lf 84023517438318590189256710)) (node (lf 97318323159184) (lf 4295409710) (lf 97318323159184) (lf 97318323159184)) (node (lf 100949364644900102929465358) (lf 846754801915494414) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211047) (lf 7674692289463813898254) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805747853) (lf 1135006071204577332) (lf 10805747853) (lf 10805747853)) (node (lf 94905178115550791936065562) (lf 1035926877858742324) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 972894631594852500) (lf 1130504672277626912) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056379) (lf 6493947550754970746902) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598057) (lf 3309861) (lf 7674584212968361459744) (lf 598057)) (node (lf 88255274414891845003001860) (lf 774706001621647390) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 1135020364117164096) (lf 4765294659) (lf 4765294659)) (node (lf 122610245034143) (lf 1022439174492110918) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 3288473613) (lf 3490125) (lf 7674674288259443916838) (lf 3288473613)) (node (lf 33538124849165) (lf 810742498443296812) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638077641) (lf 1135024762163953750) (lf 15638077641) (lf 15638077641)) (node (lf 15638257893) (lf 8191020979543525720078) (lf 15638257893) (lf 15638257893))) (node (node (lf 5972893717) (lf 3449251) (lf 5972893717) (lf 5972893717)) (node (lf 33538930286613) (lf 139646432968750) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781587041621250719886) (lf 1022413882368851988) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584194641) (lf 6789077440436839301140) (lf 7584194641) (lf 7584194641))) (node (node (lf 34636831121431) (lf 112159246352448) (lf 34636831121431) (lf 34636831121431)) (node (lf 33539064504365) (lf 7516717110) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311441748167) (lf 1022418281489170468) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040497) (lf 8191075027137100775446) (lf 1040497) (lf 1040497))))) (node (node (node (node (lf 286731) (lf 3293449) (lf 8560117995003019984918) (lf 286731)) (node (lf 122606352326811) (lf 139647037456448) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564735) (lf 1144052852273938486) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 1022418282294476848) (lf 14564368585) (lf 14564368585))) (node (node (lf 2885787659) (lf 3309873) (lf 7231952427191074488352) (lf 2885787659)) (node (lf 88859811120685952419553286) (lf 1026907583170396190) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125908377182403) (lf 1035953265466703936) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585318751787155488) (lf 6124985642184786214924) (lf 1585318751787155488) (lf 1585318751787155488))) (node (node (lf 5570224147) (lf 3277145) (lf 8560172052492199690288) (lf 5570224147)) (node (lf 26941189349391) (lf 8043699245025388494892) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388921925) (lf 1022405085738827788) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056431) (lf 8191048001141289992206) (lf 2056431) (lf 2056431))) (node (node (lf 10404368998033136959498) (lf 94567060062252) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 34638441930791) (lf 837768491032854580) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107603027) (lf 1022425977131155478) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 7674584206371291693076) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1335443) (lf 3227925) (lf 6493974574551758274586) (lf 1335443)) (node (lf 122608365592719) (lf 117656670568534) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216705567) (lf 9371873833230728282170) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980336845) (lf 1022421581366280248) (lf 16980336845) (lf 16980336845))) (node (node (lf 9731940491) (lf 3440955) (lf 7674737335355692335136) (lf 9731940491)) (node (lf 7046897705) (lf 86868935311390) (lf 7046897705) (lf 7046897705)) (node (lf 118211393151171) (lf 981896876469731404) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076771388835266596) (lf 6051252709085342334988) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 83418980840614172431630340) (lf 3408231) (lf 7969930291925018607676) (lf 83418980840614172431630340)) (node (lf 62125695672361) (lf 9371981911925203976236) (lf 62125695672361) (lf 62125695672361)) (node (lf 13758931085) (lf 1044959917515800588) (lf 13758931085) (lf 13758931085)) (node (lf 7315693613) (lf 6936768483318561112078) (lf 7315693613) (lf 7315693613))) (node (node (lf 120409073868939) (lf 9060614190) (lf 120409073868939) (lf 120409073868939)) (node (lf 11511025036863824265240) (lf 9298077846437966217268) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12544182333624451366932) (lf 1130511268944838682) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1900760) (lf 7674728321559367811092) (lf 1900760) (lf 1900760)))) (node (node (node (lf 1171591) (lf 3490079) (lf 8560081968405024210970) (lf 1171591)) (node (lf 11476967587) (lf 1144040758115811430) (lf 11476967587) (lf 11476967587)) (node (lf 4362592289) (lf 963882476215304256) (lf 4362592289) (lf 4362592289)) (node (lf 8523604047) (lf 1022424880303865918) (lf 8523604047) (lf 8523604047))) (node (node (lf 113810124972175) (lf 3293509) (lf 7674692301558441803812) (lf 113810124972175)) (node (lf 11611234467) (lf 9372080983420424912926) (lf 11611234467) (lf 11611234467)) (node (lf 7047028805) (lf 1144027563506401358) (lf 7047028805) (lf 7047028805)) (node (lf 1071984270166999238) (lf 8560081960708442816524) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 711652314142883974) (lf 3285391) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187603) (lf 138546787041326) (lf 3557187603) (lf 3557187603)) (node (lf 122609573945547) (lf 1022425976594284558) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523735143) (lf 7674728318260832927758) (lf 8523735143) (lf 8523735143))) (node (node (lf 1319053) (lf 8926396470) (lf 1319053) (lf 1319053)) (node (lf 105016045559963) (lf 102258876825654) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232775721031) (lf 1022424878290599968) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980484285) (lf 7674539171474529533974) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1384583) (lf 3260711) (lf 6789149504627947126816) (lf 1384583)) (node (lf 125906229436579) (lf 774706004842872862) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 1026937269984591936) (lf 14161584323) (lf 14161584323)) (node (lf 140202699579551) (lf 1022435876628267088) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 5436219409) (lf 3457359) (lf 7674701309857208188966) (lf 5436219409)) (node (lf 103915728511147) (lf 954857684640120876) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107537483) (lf 1035947768579670106) (lf 6107537483) (lf 6107537483)) (node (lf 15638241449) (lf 6124994650483552600078) (lf 15638241449) (lf 15638241449))) (node (node (lf 10268893333) (lf 3391869) (lf 10268893333) (lf 10268893333)) (node (lf 93091568025198314593337380) (lf 113257214492718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 846758100450377748) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 8559964871516177481748) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 52231030448159) (lf 117653516058629) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723839311925) (lf 112157702848566) (lf 68723839311925) (lf 68723839311925)) (node (lf 119311441649815) (lf 1022424878559035428) (lf 119311441649815) (lf 119311441649815)) (node (lf 1024065) (lf 7674584207470803320854) (lf 1024065) (lf 1024065))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 7674701301061115166742) (lf 77978150488493595035746308)) (node (lf 105014166282383) (lf 1144026463994478597) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956091) (lf 963872580610555962) (lf 69823350956091) (lf 69823350956091)) (node (lf 12765696389844703002698) (lf 1022424879364341808) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 10403045515) (lf 3522869) (lf 8560118000500578123808) (lf 10403045515)) (node (lf 126455112851590) (lf 837756396404949022) (lf 126455112851590) (lf 126455112851590)) (node (lf 8412670170696942895236) (lf 126451354222656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811075) (lf 7674512144379207122956) (lf 811075) (lf 811075))) (node (node (lf 14161191059) (lf 3473755) (lf 7969930285327948841008) (lf 14161191059)) (node (lf 34637770711055) (lf 9371864818334892130348) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124497688531386380) (lf 1022413881831981068) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859755) (lf 6789122473134578204686) (lf 1859755) (lf 1859755))) (node (node (lf 14698143899) (lf 94567060209708) (lf 14698143899) (lf 14698143899)) (node (lf 34638307581975) (lf 918833285130879028) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 1022439171270885398) (lf 14295916739) (lf 14295916739)) (node (lf 137454121795762) (lf 6936768486617095995412) (lf 137454121795762) (lf 137454121795762)))) (node (node (node (lf 106501) (lf 3162391) (lf 7305631313796454940698) (lf 106501)) (node (lf 1318945) (lf 119855828041818) (lf 1318945) (lf 1318945)) (node (lf 69823216607263) (lf 963872582355566650) (lf 69823216607263) (lf 69823216607263)) (node (lf 1745101) (lf 855787289937690684) (lf 1745101) (lf 1745101))) (node (node (lf 11611021453) (lf 3244349) (lf 7969930276531855818784) (lf 11611021453)) (node (lf 15637749927) (lf 8412634118803669221406) (lf 15637749927) (lf 15637749927)) (node (lf 7896134315035445444742) (lf 1035940071998275660) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1062977070778040516) (lf 7231844329804901122060) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 117110136283283) (lf 3539303) (lf 8560181070686570725444) (lf 117110136283283)) (node (lf 91882494582086001678942224) (lf 98960341893166) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 44535523139599) (lf 1130488178395004942) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980484325) (lf 7674638246268285353998) (lf 16980484325) (lf 16980484325))) (node (node (lf 12684894363) (lf 98965106638900) (lf 12684894363) (lf 12684894363)) (node (lf 12416622745) (lf 8412670159695316156468) (lf 12416622745) (lf 12416622745)) (node (lf 14564368595) (lf 1022439171539320858) (lf 14564368595) (lf 14564368595)) (node (lf 15571026104) (lf 7969930269934786052116) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 139271) (lf 3244321) (lf 7674728324857902694426) (lf 139271)) (node (lf 12013887651) (lf 138546787516423) (lf 12013887651) (lf 12013887651)) (node (lf 35738221944865) (lf 112157702848576) (lf 35738221944865) (lf 35738221944865)) (node (lf 52232909938719) (lf 1022425980218163268) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 927828394321764486) (lf 3227975) (lf 8191291207615796346916) (lf 927828394321764486)) (node (lf 12550758539) (lf 981879282806931500) (lf 12550758539) (lf 12550758539)) (node (lf 13490512069) (lf 9371972926716181774420) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 7674701295563557027852) (lf 1908841) (lf 1908841))) (node (node (lf 963857191810515078) (lf 3482023) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12148170915) (lf 1144016568389681198) (lf 12148170915) (lf 12148170915)) (node (lf 114912858267791) (lf 1022439170734014478) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735087) (lf 8191246159524894654478) (lf 8523735087) (lf 8523735087))) (node (node (lf 1548429) (lf 139646903238710) (lf 1548429) (lf 1548429)) (node (lf 9224227824150620029082) (lf 1144016568389681206) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 47834326425623) (lf 936836690067718176) (lf 47834326425623) (lf 47834326425623)) (node (lf 115457101795695841518534718) (lf 6493974572352735019030) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1384581) (lf 3391789) (lf 8560036935707285307424) (lf 1384581)) (node (lf 6641602578041397330052) (lf 1134993975837835294) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 1144030862041055296) (lf 1613893) (lf 1613893)) (node (lf 1144036915530088606) (lf 1130531063778312272) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 14026940559) (lf 3375445) (lf 6936804530807277813808) (lf 14026940559)) (node (lf 97318390243469) (lf 9297996777246626889772) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107521035) (lf 9371981942711529554020) (lf 6107521035) (lf 6107521035)) (node (lf 892971) (lf 7010438366023221690382) (lf 892971) (lf 892971))) (node (node (lf 12416393365) (lf 3383707) (lf 12416393365) (lf 12416393365)) (node (lf 101716973740197) (lf 1135024762163740718) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965263) (lf 1130517865612050452) (lf 7583965263) (lf 7583965263)) (node (lf 958563) (lf 7674539170375017906196) (lf 958563) (lf 958563))) (node (node (lf 34636696870927) (lf 125353251864640) (lf 34636696870927) (lf 34636696870927)) (node (lf 11658900736126696718380) (lf 116555749425206) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 122609976533143) (lf 1130525563267301412) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227907) (lf 6789194535126662774806) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 7674737329858134196246) (lf 1597573)) (node (lf 105014032031895) (lf 113258624057422) (lf 105014032031895) (lf 105014032031895)) (node (lf 35738356146207) (lf 102262098100282) (lf 35738356146207) (lf 35738356146207)) (node (lf 104576584825607806998102042) (lf 936845487771353136) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 13624369291) (lf 3522871) (lf 8191201133424225517600) (lf 13624369291)) (node (lf 3288670247) (lf 9371783745845017919518) (lf 3288670247) (lf 3288670247)) (node (lf 47834058006599) (lf 139646433361984) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859779) (lf 7231799293808627335180) (lf 1859779) (lf 1859779))) (node (node (lf 12013756563) (lf 3375457) (lf 7674692312553558081592) (lf 12013756563)) (node (lf 91277957943850287122137102) (lf 954857686519414828) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980293) (lf 1022421578413490188) (lf 13758980293) (lf 13758980293)) (node (lf 9224444023323630321834) (lf 7305631307199385174030) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14698111115) (lf 1144008871808172039) (lf 14698111115) (lf 14698111115)) (node (lf 93696104730989123407757334) (lf 981883680853590068) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134419) (lf 1022407285701640218) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 8191147083631627206676) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1155205) (lf 3293463) (lf 8560009910810986151962) (lf 1155205)) (node (lf 4362346527) (lf 1035953267681312868) (lf 4362346527) (lf 4362346527)) (node (lf 139650796044446) (lf 8486529196882861523002) (lf 139650796044446) (lf 139650796044446)) (node (lf 1826911) (lf 891816086956720188) (lf 1826911) (lf 1826911))) (node (node (lf 25840603766799) (lf 3375425) (lf 8560289137286418513952) (lf 25840603766799)) (node (lf 12416589993) (lf 954849989938020382) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489704943750) (lf 9298113889528636407886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029942616135) (lf 8560009903114404757516) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 30238650343447) (lf 3309929) (lf 8560289157077627813956) (lf 30238650343447)) (node (lf 11879678120) (lf 1026919677798285358) (lf 11879678120) (lf 11879678120)) (node (lf 43435743043599) (lf 1022408384407977998) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484269) (lf 6936804512115580141582) (lf 16980484269) (lf 16980484269))) (node (node (lf 1269909) (lf 1026919680147488820) (lf 1269909) (lf 1269909)) (node (lf 33539064422427) (lf 981883682330198068) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564368581) (lf 792721501991600160) (lf 14564368581) (lf 14564368581)) (node (lf 1007675) (lf 8560262109091584475156) (lf 1007675) (lf 1007675)))) (node (node (node (lf 335889) (lf 3178789) (lf 8191291202118238208026) (lf 335889)) (node (lf 55528894308389) (lf 1144052852877934716) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362543153) (lf 981897974504865856) (lf 4362543153) (lf 4362543153)) (node (lf 122610245099727) (lf 1044959921273897028) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 2214731791) (lf 3375437) (lf 6936768496512700645414) (lf 2214731791)) (node (lf 24741897609229) (lf 6862999537914772619308) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399365) (lf 9372081013107238862932) (lf 14027399365) (lf 14027399365)) (node (lf 108807456308923179341512744) (lf 8560226075896518934540) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3825410071) (lf 3473779) (lf 3825410071) (lf 3825410071)) (node (lf 837768498751226002) (lf 119852807749678) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609439662223) (lf 1022405086275698708) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718415) (lf 8560262105793049591822) (lf 17114718415) (lf 17114718415))) (node (node (lf 18144022454287) (lf 102263641997370) (lf 18144022454287) (lf 18144022454287)) (node (lf 1548349) (lf 117653516058678) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151126) (lf 1130525562998865952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204511576254) (lf 7231844335302459260950) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 1646737) (lf 3408175) (lf 7231916398394055458848) (lf 1646737)) (node (lf 8412526040113757855876) (lf 7527082316872943042590) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042054213) (lf 117655261069376) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376071201) (lf 5903597691702104670220) (lf 6376071201) (lf 6376071201))) (node (node (lf 11879587985) (lf 3490133) (lf 8560118009296671146032) (lf 11879587985)) (node (lf 130304812884133) (lf 963864884029161516) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 1144040757645934694) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 8191029986742780477454) (lf 811051) (lf 811051))) (node (node (lf 14564139161) (lf 3539327) (lf 14564139161) (lf 14564139161)) (node (lf 99517816152213) (lf 126451354222638) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858316945) (lf 1022405086409916438) (lf 114912858316945) (lf 114912858316945)) (node (lf 974931) (lf 6789122476433113088020) (lf 974931) (lf 974931))) (node (node (lf 52231030431767) (lf 8926396480) (lf 52231030431767) (lf 52231030431767)) (node (lf 12685107373) (lf 1135024762163740726) (lf 12685107373) (lf 12685107373)) (node (lf 999917878962077846) (lf 846767996055027750) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3416479) (lf 7305703369191469744150) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155655) (lf 3211529) (lf 6936804516513626652694) (lf 155655)) (node (lf 88521357615255) (lf 138547525812288) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980091061) (lf 126451354222646) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 1022431475763118118) (lf 14564384981) (lf 14564384981))) (node (node (lf 1138699) (lf 3211569) (lf 8560081971703559094304) (lf 1138699)) (node (lf 88858040197222780681601030) (lf 9297969747952281223198) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943859833552900) (lf 119854284357696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 5973352481) (lf 5534689831825006821388) (lf 5973352481) (lf 5973352481))) (node (node (lf 1543675923) (lf 3473751) (lf 7305793455477668479024) (lf 1543675923)) (node (lf 8707709976289488486540) (lf 1135001672419377196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504331) (lf 1022398488668962828) (lf 14698504331) (lf 14698504331)) (node (lf 1941707) (lf 7231817309306648477710) (lf 1941707) (lf 1941707))) (node (node (lf 50031738707987) (lf 86870344990750) (lf 50031738707987) (lf 50031738707987)) (node (lf 828761849185206420) (lf 1144052852273938478) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 114912656949392) (lf 846759199962005526) (lf 114912656949392) (lf 114912656949392)) (node (lf 111830139851395718072385586) (lf 6493992585651732906004) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1204363) (lf 3326223) (lf 8560289131788860375062) (lf 1204363)) (node (lf 105014031999119) (lf 116555749425159) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705591) (lf 9371864826031473524794) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956382669815962) (lf 1044959919931719728) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 9887797105876965343236) (lf 3309881) (lf 7674728328156437577760) (lf 9887797105876965343236)) (node (lf 7046766629) (lf 981871586225684510) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 9298086866831360507980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280644) (lf 6493947545257412608012) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 46732801155093) (lf 3424613) (lf 7969930289725995352120) (lf 46732801155093)) (node (lf 62125695688749) (lf 981879284283686956) (lf 62125695688749) (lf 62125695688749)) (node (lf 15906513101) (lf 1022435872064864268) (lf 15906513101) (lf 15906513101)) (node (lf 7584194605) (lf 7010510423617259749390) (lf 7584194605) (lf 7584194605))) (node (node (lf 120407194820747) (lf 9060220974) (lf 120407194820747) (lf 120407194820747)) (node (lf 31339772813337) (lf 1144013269854847028) (lf 31339772813337) (lf 31339772813337)) (node (lf 48933972254741) (lf 1022420479841370138) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 8560136008302017871892) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 188423) (lf 3408159) (lf 7231916395095520575514) (lf 188423)) (node (lf 2617548835) (lf 126452897808486) (lf 2617548835) (lf 2617548835)) (node (lf 4362592313) (lf 1144016568390123578) (lf 4362592313) (lf 4362592313)) (node (lf 6376054863) (lf 999902478013808700) (lf 6376054863) (lf 6376054863))) (node (node (lf 81605370723237347941498886) (lf 3195205) (lf 7674638258362913259556) (lf 81605370723237347941498886)) (node (lf 3959791659) (lf 1026907583976079390) (lf 3959791659) (lf 3959791659)) (node (lf 7047028807) (lf 1026933972255146062) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563297027211302) (lf 7305703363693911605260) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 84023517546404981246148614) (lf 3457387) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466419) (lf 116553870131246) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 1022420479036063758) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523751535) (lf 8191201123528620867598) (lf 8523751535) (lf 8523751535))) (node (node (lf 12684894357) (lf 1144013270325116980) (lf 12684894357) (lf 12684894357)) (node (lf 94905178124557991190806554) (lf 9371981916323250487348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1761367) (lf 846764697520144416) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 7010456384819777716246) (lf 2072701) (lf 2072701)))) (node (node (node (lf 79791760605869320014184452) (lf 3162407) (lf 8191093047033168429088) (lf 79791760605869320014184452)) (node (lf 88255274414894044227608580) (lf 7527046288075924013086) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5033730115) (lf 1144027563506122816) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612319) (lf 1044959921408114758) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 5435957261) (lf 3359055) (lf 8560118003799113007142) (lf 5435957261)) (node (lf 90673421238059478307651620) (lf 9297969755648862617644) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143177) (lf 1144031961552912470) (lf 15638143177) (lf 15638143177)) (node (lf 15638257865) (lf 8559955861018387841038) (lf 15638257865) (lf 15638257865))) (node (node (lf 3825475609) (lf 3187075) (lf 3825475609) (lf 3825475609)) (node (lf 31339638464533) (lf 927853678659469358) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125297806) (lf 1130500273425743892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194609) (lf 7305586274501646270484) (lf 7584194609) (lf 7584194609))) (node (node (lf 52229017165847) (lf 113254932676613) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860085) (lf 138546787123254) (lf 68723570860085) (lf 68723570860085)) (node (lf 119311441748119) (lf 846766896543399972) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040449) (lf 8560009908611962896406) (lf 1040449) (lf 1040449))))) (node (node (node (node (lf 548875) (lf 3326217) (lf 7674692293861860409366) (lf 548875)) (node (lf 88521357582479) (lf 1035940071326973957) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356244535) (lf 918836583665762362) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368537) (lf 846773493613166640) (lf 14564368537) (lf 14564368537))) (node (node (lf 1812062219) (lf 3375413) (lf 7674674284960909033504) (lf 1812062219)) (node (lf 92370185240710) (lf 86868935229470) (lf 92370185240710) (lf 92370185240710)) (node (lf 125907840344261) (lf 125351842578496) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859683) (lf 6493920523659648335884) (lf 1859683) (lf 1859683))) (node (node (lf 10134659219) (lf 3359067) (lf 7674737344151785357360) (lf 10134659219)) (node (lf 34637904994343) (lf 8486421102795223040044) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388872717) (lf 1130491476795719692) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 8559982882616152113166) (lf 1958091) (lf 1958091))) (node (node (lf 10671579283) (lf 810742494416699399) (lf 10671579283) (lf 10671579283)) (node (lf 34638441930775) (lf 7822257255745224917044) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107619411) (lf 1022431474689376278) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 8560027921910960783380) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597587) (lf 3277077) (lf 6789122479731647971354) (lf 1597587)) (node (lf 7010483411371519295630) (lf 117656804786262) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 34638307647519) (lf 954865383100809274) (lf 34638307647519) (lf 34638307647519)) (node (lf 1794253) (lf 1022424879901212728) (lf 1794253) (lf 1794253))) (node (node (lf 11610988683) (lf 3473723) (lf 7969885240535582031904) (lf 11610988683)) (node (lf 11342766245) (lf 1134993975837982750) (lf 11342766245) (lf 11342766245)) (node (lf 127007486173379) (lf 1026932872743518284) (lf 127007486173379) (lf 127007486173379)) (node (lf 130307766132933) (lf 6125039685380314759180) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10182981059645083369476) (lf 3424615) (lf 8191291220809935880252) (lf 10182981059645083369476)) (node (lf 62126769446957) (lf 1135001672419770412) (lf 62126769446957) (lf 62126769446957)) (node (lf 15906480269) (lf 1022398488803180558) (lf 15906480269) (lf 15906480269)) (node (lf 8389501005) (lf 7010555459613533536270) (lf 8389501005) (lf 8389501005))) (node (node (lf 8043618172539877081226) (lf 138547525812270) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11511056563710617518104) (lf 9371864822732938641460) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 12544308436063486623764) (lf 1022425977399590938) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1900728) (lf 8560172037099036901396) (lf 1900728) (lf 1900728)))) (node (node (node (lf 1237127) (lf 3522847) (lf 7674674281662374150170) (lf 1237127)) (node (lf 12013838499) (lf 1144040758250029158) (lf 12013838499) (lf 12013838499)) (node (lf 35738222010417) (lf 981896874993221696) (lf 35738222010417) (lf 35738222010417)) (node (lf 6375989279) (lf 1022425979815510078) (lf 6375989279) (lf 6375989279))) (node (node (lf 711647915559436422) (lf 3342661) (lf 7674701308757696561188) (lf 711647915559436422)) (node (lf 12550774955) (lf 94562295332908) (lf 12550774955) (lf 12550774955)) (node (lf 5973352521) (lf 963886876006727764) (lf 5973352521) (lf 5973352521)) (node (lf 1071984270166999206) (lf 7674674273965792755724) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7895918115861830975622) (lf 3375473) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959873587) (lf 139646432886830) (lf 3959873587) (lf 3959873587)) (node (lf 114912858300559) (lf 936826794463068174) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927759) (lf 8560172033800502018062) (lf 7449927759) (lf 7449927759))) (node (node (lf 1548449) (lf 7516635143) (lf 1548449) (lf 1548449)) (node (lf 105015911276699) (lf 954865381221548086) (lf 105015911276699) (lf 105015911276699)) (node (lf 65427317923927) (lf 1130511269347491872) (lf 65427317923927) (lf 65427317923927)) (node (lf 139105000063164) (lf 8191048005539336503318) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1646727) (lf 3309863) (lf 6936723457217891975200) (lf 1646727)) (node (lf 99517413531813) (lf 9297933719155262193694) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 1035944469373550656) (lf 13624729795) (lf 13624729795)) (node (lf 140202699514015) (lf 999913473130086480) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 9731956877) (lf 3490127) (lf 8191291208715307974694) (lf 9731956877)) (node (lf 103915460059301) (lf 94565516623916) (lf 103915460059301) (lf 103915460059301)) (node (lf 5167996939) (lf 1135026961187209306) (lf 5167996939) (lf 5167996939)) (node (lf 1049465172316979368) (lf 6493929531958414721038) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10805780631) (lf 3416479) (lf 10805780631) (lf 10805780631)) (node (lf 93091568025198314593337364) (lf 1135020364117164078) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465229) (lf 1022420479438716948) (lf 5436465229) (lf 5436465229)) (node (lf 7583965233) (lf 5903651739295679725588) (lf 7583965233) (lf 7583965233))) (node (node (lf 17044242358287) (lf 117656804573248) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723839311917) (lf 113257214492726) (lf 68723839311917) (lf 68723839311917)) (node (lf 122609976631495) (lf 1022431475628900388) (lf 122609976631495) (lf 122609976631495)) (node (lf 925761) (lf 7305658333195195957270) (lf 925761) (lf 925761))))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 7674728322658879438870) (lf 1138821)) (node (lf 122606352326799) (lf 1144026464464650316) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738356211759) (lf 981886979388473402) (lf 35738356211759) (lf 35738356211759)) (node (lf 12765696389844703002650) (lf 1022425978875985968) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 11476787339) (lf 3408183) (lf 7231970441589584003104) (lf 11476787339)) (node (lf 126455045701766) (lf 7822257243650597011486) (lf 126455045701766) (lf 126455045701766)) (node (lf 8412670172895966150788) (lf 1135033558256894016) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 811043) (lf 8559955859918876213260) (lf 811043) (lf 811043))) (node (node (lf 10403111059) (lf 3490139) (lf 8191291214212866113584) (lf 10403111059)) (node (lf 91276186993368266130636814) (lf 927836088755142700) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249124496039062568972) (lf 1022418279878557708) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056395) (lf 6936696425724523053070) (lf 2056395) (lf 2056395))) (node (node (lf 12550627475) (lf 1035922479140667397) (lf 12550627475) (lf 12550627475)) (node (lf 65425170161703) (lf 927840484519837748) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295916691) (lf 1044959918186889238) (lf 14295916691) (lf 14295916691)) (node (lf 8389566565) (lf 7231916391796985692180) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 172037) (lf 3211543) (lf 7674566195271317061658) (lf 172037)) (node (lf 2214846489) (lf 1144034161046044762) (lf 2214846489) (lf 2214846489)) (node (lf 140200551866527) (lf 981886980865081402) (lf 140200551866527) (lf 140200551866527)) (node (lf 2072789) (lf 1022421581634715708) (lf 2072789) (lf 2072789))) (node (node (lf 13758734477) (lf 3277117) (lf 8191291205416773091360) (lf 13758734477)) (node (lf 11879653541) (lf 918821192918990878) (lf 11879653541) (lf 11879653541)) (node (lf 8486430125394151096454) (lf 1135019264605814860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1062977070778040484) (lf 7305631306099873546252) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 14295670933) (lf 3178857) (lf 7969930296323065118788) (lf 14295670933)) (node (lf 91882494649641645491159056) (lf 927840484519739438) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232238784583) (lf 1022405085873045518) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906676941) (lf 7969786151448175050766) (lf 15906676941) (lf 15906676941))) (node (node (lf 1319067) (lf 98960341893125) (lf 1319067) (lf 1319067)) (node (lf 101716906541208) (lf 954862084565925940) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311307530389) (lf 1130525562596212762) (lf 119311307530389) (lf 119311307530389)) (node (lf 1024123) (lf 8191291198819703324692) (lf 1024123) (lf 1024123)))) (node (node (node (lf 204807) (lf 3277089) (lf 7674737332057157451802) (lf 204807)) (node (lf 8338730055520019054755) (lf 138547525812336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362575921) (lf 1135019264605519936) (lf 4362575921) (lf 4362575921)) (node (lf 52232909873183) (lf 1022431477776384068) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 927828394254614662) (lf 3260743) (lf 8560226089090658467876) (lf 927828394254614662)) (node (lf 837764100167843978) (lf 94565516558380) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027399367) (lf 1035944470044786772) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 8560145011103226118156) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1253401) (lf 3359091) (lf 1253401) (lf 1253401)) (node (lf 12148170899) (lf 112155286831150) (lf 12148170899) (lf 12148170899)) (node (lf 122609573945487) (lf 1130525561790906382) (lf 122609573945487) (lf 122609573945487)) (node (lf 7449731119) (lf 8560181040999756775438) (lf 7449731119) (lf 7449731119))) (node (node (lf 846764701211852940) (lf 139647037456438) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150619963546) (lf 112155286831158) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232641372183) (lf 1022431475360464928) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203773386943) (lf 6789122477532624715798) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1646725) (lf 3440941) (lf 6789194540624220913696) (lf 1646725)) (node (lf 8412490009117514285188) (lf 1144001175226794014) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042021443) (lf 981902372551442496) (lf 55531042021443) (lf 55531042021443)) (node (lf 1144036915530023070) (lf 1022439175700070488) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 10805715085) (lf 3391829) (lf 7010591507102250238000) (lf 10805715085)) (node (lf 103915728511117) (lf 918828887084367916) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893214411) (lf 1135032458745348196) (lf 13893214411) (lf 13893214411)) (node (lf 909387) (lf 7231799294908138962958) (lf 909387) (lf 909387))) (node (node (lf 14563877013) (lf 3408255) (lf 14563877013) (lf 14563877013)) (node (lf 101716973740181) (lf 119854284357678) (lf 101716973740181) (lf 101716973740181)) (node (lf 7583965261) (lf 1044959918052671508) (lf 7583965261) (lf 7583965261)) (node (lf 958547) (lf 8559982885914686996500) (lf 958547) (lf 958547))) (node (node (lf 52228882915343) (lf 125351036977159) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665325) (lf 1135023662652096566) (lf 103916399665325) (lf 103916399665325)) (node (lf 999917878962176198) (lf 1044959919126413348) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3260675) (lf 6936768487716607623190) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3211535) (lf 7969930271034297679894) (lf 1138823)) (node (lf 122606218076311) (lf 113258758275150) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823350956079) (lf 1135009369000771642) (lf 69823350956079) (lf 69823350956079)) (node (lf 14967070931) (lf 1130517867491098672) (lf 14967070931) (lf 14967070931))) (node (node (lf 7453250302387237781643) (lf 3178809) (lf 8560136014899087638560) (lf 7453250302387237781643)) (node (lf 3825541159) (lf 918821190502973470) (lf 3825541159) (lf 3825541159)) (node (lf 56630687899719) (lf 1144052852273938496) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859747) (lf 7305586270103599759372) (lf 1859747) (lf 1859747))) (node (node (lf 14161240211) (lf 3440993) (lf 8191201146618365050936) (lf 14161240211)) (node (lf 91277957943849737030778894) (lf 9371900847131911159852) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13758980237) (lf 1022424876948422668) (lf 13758980237) (lf 13758980237)) (node (lf 1941613) (lf 7674566188674247294990) (lf 1941613) (lf 1941613))) (node (node (lf 14698373275) (lf 98965106622510) (lf 14698373275) (lf 14698373275)) (node (lf 93696104730988573316399126) (lf 1026919677798383668) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698569923) (lf 1022408385213284378) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 8560081965106489327636) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1220741) (lf 3326231) (lf 6493992588950267789338) (lf 1220741)) (node (lf 10625612834976808763408) (lf 125353251962980) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 17047216286) (lf 1026922977138868282) (lf 17047216286) (lf 17047216286)) (node (lf 6376087639) (lf 1022425979681292348) (lf 6376087639) (lf 6376087639))) (node (node (lf 43433863553039) (lf 3522881) (lf 7674593222366639472676) (lf 43433863553039)) (node (lf 15637815465) (lf 8043744273325080887326) (lf 15637815465) (lf 15637815465)) (node (lf 1646665) (lf 963883577471844430) (lf 1646665) (lf 1646665)) (node (lf 65427989127207) (lf 7674584201973245181964) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 47832446984211) (lf 3342697) (lf 8191291226307494019142) (lf 47832446984211)) (node (lf 97318323159184) (lf 1035926877187244078) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232104501263) (lf 1022413881966198798) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906480301) (lf 7674674275065304383502) (lf 15906480301) (lf 15906480301))) (node (node (lf 12684845197) (lf 1035926877187244037) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124558541550665770) (lf 8486529193584326639668) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368533) (lf 1022413883174158368) (lf 14564368533) (lf 14564368533)) (node (lf 2072827) (lf 8560289130689348747284) (lf 2072827) (lf 2072827)))) (node (node (node (lf 598033) (lf 3195173) (lf 8560226083593100328986) (lf 598033)) (node (lf 55528894341157) (lf 6641602572536254922782) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362543137) (lf 1026933971449659456) (lf 4362543137) (lf 4362543137)) (node (lf 140202699612375) (lf 1130531062973005892) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 3288473615) (lf 3391821) (lf 7010555472807673069606) (lf 3288473615)) (node (lf 33538393350181) (lf 810742495222071340) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270277) (lf 981902374027870294) (lf 14564270277) (lf 14564270277)) (node (lf 13282128667113555558440) (lf 8560289126291302236172) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5972893719) (lf 3506547) (lf 5972893719) (lf 5972893719)) (node (lf 1482805) (lf 125351036977198) (lf 1482805) (lf 1482805)) (node (lf 131406606491791) (lf 1130491477332590612) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129856913489) (lf 8560289127390813863950) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 34636831121435) (lf 1135009369739460666) (lf 34636831121435) (lf 34636831121435)) (node (lf 35738222026805) (lf 119852807749686) (lf 35738222026805) (lf 35738222026805)) (node (lf 103367511432038939215052822) (lf 1044959918857977888) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1148555359906676926) (lf 7305631311597431685142) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1384601) (lf 3440943) (lf 7305703374689027883040) (lf 1384601)) (node (lf 1368103) (lf 7822230222052832739358) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 1135024762163740736) (lf 55531042086981) (lf 55531042086981)) (node (lf 778321) (lf 6493893502061884063756) (lf 778321) (lf 778321))) (node (node (lf 14027071633) (lf 3539285) (lf 7231970450385677025328) (lf 14027071633)) (node (lf 130303739076749) (lf 981879282807078956) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198019) (lf 9372081023002843512934) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 8559964868217642598414) (lf 614443) (lf 614443))) (node (node (lf 1269787) (lf 86870478667806) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 1135033558256893998) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912791199944) (lf 1022408384944848918) (lf 114912791199944) (lf 114912791199944)) (node (lf 974899) (lf 7674566191972782178324) (lf 974899) (lf 974899))) (node (node (lf 86441664369572614550798358) (lf 7516717063) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021037) (lf 1035947767908483126) (lf 139100906021037) (lf 139100906021037)) (node (lf 999917328870719638) (lf 1022420480646676518) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3514795) (lf 7674638250666331865110) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548871) (lf 3227913) (lf 7674674279463350894614) (lf 548871)) (node (lf 88521357615247) (lf 139646432968709) (lf 88521357615247) (lf 88521357615247)) (node (lf 16980091053) (lf 138546787516470) (lf 16980091053) (lf 16980091053)) (node (lf 14564384969) (lf 1022439172344627238) (lf 14564384969) (lf 14564384969))) (node (node (lf 1006739467) (lf 3244337) (lf 6936804522011184791584) (lf 1006739467)) (node (lf 88859811084653856798556166) (lf 837756396002263070) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943860034904068) (lf 1135026961187029056) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 729121) (lf 5903624713299868942348) (lf 729121) (lf 729121))) (node (node (lf 1812111379) (lf 3490135) (lf 7674728336952530599984) (lf 1812111379)) (node (lf 8707709974640019669132) (lf 1144008871808335916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8043708269824413548682) (lf 1022399588180606988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941675) (lf 7305604285601620901902) (lf 1941675) (lf 1941675))) (node (node (lf 50031738707979) (lf 86870479208478) (lf 50031738707979) (lf 50031738707979)) (node (lf 846776247694688404) (lf 954862082686631988) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728595) (lf 1022420479572934678) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 6789140490831622602772) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1335435) (lf 3178773) (lf 6051252716781923729434) (lf 1335435)) (node (lf 122606218043535) (lf 116557293158484) (lf 122606218043535) (lf 122606218043535)) (node (lf 34638576082975) (lf 927843785336537146) (lf 34638576082975) (lf 34638576082975)) (node (lf 16980336853) (lf 846777891659677752) (lf 16980336853) (lf 16980336853))) (node (node (lf 81000834017446539126980612) (lf 3359035) (lf 7969876233336327274528) (lf 81000834017446539126980612)) (node (lf 3825606697) (lf 1026907583170478110) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821735768226848774) (lf 954875278705459276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280612) (lf 7674539165976971395084) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10182836929063844724740) (lf 3457381) (lf 8191291218610912624696) (lf 10182836929063844724740)) (node (lf 62125695688745) (lf 9371927868729675431980) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027432077) (lf 1022439170599796748) (lf 14027432077) (lf 14027432077)) (node (lf 8389501029) (lf 7305658328797149446158) (lf 8389501029) (lf 8389501029))) (node (node (lf 120409073901723) (lf 113258757996590) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953542169) (lf 7600977391653600460852) (lf 35737953542169) (lf 35737953542169)) (node (lf 64327135043605) (lf 1022421579353014298) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 7674701299961603538964) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 319495) (lf 3440927) (lf 7674638252865355120666) (lf 319495)) (node (lf 87650737709102135901454371) (lf 1135033558256893957) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 35738356162593) (lf 927853678659469376) (lf 35738356162593) (lf 35738356162593)) (node (lf 8523604055) (lf 1044938474623098940) (lf 8523604055) (lf 8523604055))) (node (node (lf 81605370723245044590043142) (lf 3227973) (lf 8191147092427720228900) (lf 81605370723245044590043142)) (node (lf 3154468899) (lf 1035914783230836766) (lf 3154468899) (lf 3154468899)) (node (lf 5436416069) (lf 1035941171509903438) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777095) (lf 7674638245168773726220) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 84023517546408279848181766) (lf 3506539) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691421747) (lf 126450682740782) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644899552838074382) (lf 1022421578547707918) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211023) (lf 8560136005003482988558) (lf 7584211023) (lf 7584211023))) (node (node (lf 1319061) (lf 9060220982) (lf 1319061) (lf 1319061)) (node (lf 105016045559987) (lf 1135006070466281524) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232775721043) (lf 1022420480244023328) (lf 52232775721043) (lf 52232775721043)) (node (lf 8389500989) (lf 7231817313704694988822) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1187975) (lf 3211559) (lf 8560027928508030550048) (lf 1187975)) (node (lf 99517413499043) (lf 7822194193255813709854) (lf 99517413499043) (lf 99517413499043)) (node (lf 97322144410151951708749891) (lf 963886874261880896) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699579599) (lf 1130531063107223622) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 3288604689) (lf 3408207) (lf 8560136018197622521894) (lf 3288604689)) (node (lf 90673421238057828838834188) (lf 9371756731943835041836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 8486529214475047567450) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 5682272792713718054926) (lf 15638257833) (lf 15638257833))) (node (node (lf 5972959257) (lf 3219847) (lf 5972959257) (lf 5972959257)) (node (lf 33538661720085) (lf 112157702848558) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125265038) (lf 1022418280415428628) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584161873) (lf 7674521155976508391444) (lf 7584161873) (lf 7584161873))) (node (node (lf 34636831121423) (lf 113258757996608) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860077) (lf 139646432968758) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610110881991) (lf 1022420480512458788) (lf 122610110881991) (lf 122610110881991)) (node (lf 1024113) (lf 6493992586751244533782) (lf 1024113) (lf 1024113))))) (node (node (node (node (lf 286739) (lf 3178765) (lf 8191201127926667378710) (lf 286739)) (node (lf 105014166282391) (lf 112159112429644) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356244527) (lf 927843783054721082) (lf 35738356244527) (lf 35738356244527)) (node (lf 977398781112287384) (lf 1022420481317765168) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 9597722763) (lf 3424565) (lf 7969822190140798730272) (lf 9597722763)) (node (lf 1035920284480454790) (lf 1134993975837900830) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7822338331541218279556) (lf 1135032458745249856) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827491) (lf 6789068428839538032652) (lf 827491) (lf 827491))) (node (node (lf 10403094675) (lf 3391835) (lf 8191246178216592326704) (lf 10403094675)) (node (lf 26941189316623) (lf 918828889500385324) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124497688531386436) (lf 1022407284762116108) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958059) (lf 6125039686479826386958) (lf 1958059) (lf 1958059))) (node (node (lf 10671579275) (lf 810742499986800684) (lf 10671579275) (lf 10671579275)) (node (lf 65425170178103) (lf 837768494254080052) (lf 65425170178103) (lf 65425170178103)) (node (lf 6107586627) (lf 936831194120192022) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 7674593213570546450452) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597603) (lf 3293461) (lf 7010483408616565243930) (lf 1597603)) (node (lf 8191075032088930599054) (lf 1144031962022789206) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216672815) (lf 9371900854828492554298) (lf 69823216672815) (lf 69823216672815)) (node (lf 2072795) (lf 1022431476971077688) (lf 2072795) (lf 2072795))) (node (node (lf 13758472331) (lf 3506491) (lf 8191246169420499304480) (lf 13758472331)) (node (lf 11879653543) (lf 1144001175226941470) (lf 11879653543) (lf 11879653543)) (node (lf 127008023044291) (lf 9298185946023162839116) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307766132901) (lf 6493974566855176880140) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10182981059645284720644) (lf 3457383) (lf 8560226102284798001212) (lf 10182981059645284720644)) (node (lf 62125695672337) (lf 1144008871808729132) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707800064226900869260) (lf 1022399588314824718) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 7231916388498450808846) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805797013) (lf 139646903238702) (lf 10805797013) (lf 10805797013)) (node (lf 11511056563710483300376) (lf 927840486801653812) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 12544308434414017740820) (lf 1130512368456482842) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1769656) (lf 7674737328758622568468) (lf 1769656) (lf 1769656)))) (node (node (node (lf 1368199) (lf 3178785) (lf 7674692296060883664922) (lf 1368199)) (node (lf 11476983971) (lf 138546787516421) (lf 11476983971) (lf 11476983971)) (node (lf 35738222010401) (lf 1026932871938015296) (lf 35738222010401) (lf 35738222010401)) (node (lf 8523603999) (lf 1022431477373730878) (lf 8523603999) (lf 8523603999))) (node (node (lf 7600770206283894702214) (lf 3162439) (lf 7674728330355460833316) (lf 7600770206283894702214)) (node (lf 11611234443) (lf 918828887084220460) (lf 11611234443) (lf 11611234443)) (node (lf 7047094345) (lf 981901274516242516) (lf 7047094345) (lf 7047094345)) (node (lf 1044962122311188646) (lf 7231970430594467725324) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 963853893275631750) (lf 3408241) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3691405347) (lf 102258876825646) (lf 3691405347) (lf 3691405347)) (node (lf 122609573945543) (lf 1022431474152505358) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449927727) (lf 7674737325460087685134) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220749) (lf 9060614198) (lf 1220749) (lf 1220749)) (node (lf 105015911211163) (lf 963872580610506806) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232775720983) (lf 1022425977802244128) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089087) (lf 8559982887014198624278) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1187973) (lf 3326247) (lf 7674593220167616217120) (lf 1187973)) (node (lf 125905692598437) (lf 86865713938462) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161600707) (lf 116555749425216) (lf 14161600707) (lf 14161600707)) (node (lf 1144036915530088654) (lf 1022439175163199568) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 10805715087) (lf 3539279) (lf 8560226090190170095654) (lf 10805715087)) (node (lf 95119232770189) (lf 837764092986343468) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107553867) (lf 1144034160576168026) (lf 6107553867) (lf 6107553867)) (node (lf 893027) (lf 6789077437138304417806) (lf 893027) (lf 893027))) (node (node (lf 12416393367) (lf 3441021) (lf 12416393367) (lf 12416393367)) (node (lf 93091568025196665124454420) (lf 116555749425198) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843434573) (lf 1022424877485293588) (lf 62127843434573) (lf 62127843434573)) (node (lf 111225344864161882050265136) (lf 6493947549655459119124) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 34636696870935) (lf 119852807749637) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570810925) (lf 1144027563506122806) (lf 68723570810925) (lf 68723570810925)) (node (lf 122609976631447) (lf 1130517866685792292) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162371) (lf 7674593214670058078230) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 7969876227838769135638) (lf 1204357)) (node (lf 122608365609119) (lf 1144026463994478599) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738356211743) (lf 1026922976333267002) (lf 35738356211743) (lf 35738356211743)) (node (lf 12765696389844702937114) (lf 1130512369932877872) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 13624270987) (lf 3424567) (lf 7674692299359418548256) (lf 13624270987)) (node (lf 1384489) (lf 837756399626174494) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167501956) (lf 1144040757645852736) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876195) (lf 5903633720499123699724) (lf 1876195) (lf 1876195))) (node (node (lf 12013723795) (lf 3539291) (lf 8560226095687728234544) (lf 12013723795)) (node (lf 91277957943850287122169894) (lf 7896161321232462676012) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124497688531337228) (lf 846753702403866636) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056363) (lf 7010483402019495477262) (lf 2056363) (lf 2056363))) (node (node (lf 14698111123) (lf 94566926385196) (lf 14698111123) (lf 14698111123)) (node (lf 93696104730989123407855654) (lf 954862082686713908) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698602707) (lf 1022405086678351898) (lf 14698602707) (lf 14698602707)) (node (lf 8389566549) (lf 7305703368091958116372) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 303109) (lf 3227927) (lf 7969714100451206758426) (lf 303109)) (node (lf 35736342749201) (lf 1035953265466703877) (lf 35736342749201) (lf 35736342749201)) (node (lf 12819316894) (lf 9298140900131284402234) (lf 12819316894) (lf 12819316894)) (node (lf 2072781) (lf 882808887701962812) (lf 2072781) (lf 2072781))) (node (node (lf 7527046280383705464964) (lf 3309885) (lf 8560226086891635212320) (lf 7527046280383705464964)) (node (lf 12416524453) (lf 8486430102297896402974) (lf 12416524453) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 1144026463994773580) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1044961022799544484) (lf 7674566187574735667212) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 7822230218758660702340) (lf 3211625) (lf 8191291225207982391364) (lf 7822230218758660702340)) (node (lf 91882494649641645356941328) (lf 963869282075574318) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 44535523106831) (lf 1130491476929937422) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676909) (lf 8191147080333092323342) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094669) (lf 98964972503092) (lf 10403094669) (lf 10403094669)) (node (lf 1531963) (lf 9371900851529957670964) (lf 1531963) (lf 1531963)) (node (lf 14295916741) (lf 1022407286104293408) (lf 14295916741) (lf 14295916741)) (node (lf 1040507) (lf 8560226080294565445652) (lf 1040507) (lf 1040507)))) (node (node (node (lf 204805) (lf 3359011) (lf 8191246166121964421146) (lf 204805)) (node (lf 1351717) (lf 139646903238768) (lf 1351717) (lf 1351717)) (node (lf 4362575905) (lf 1144026463994478656) (lf 4362575905) (lf 4362575905)) (node (lf 69825364451359) (lf 1022435875822960708) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1187857) (lf 3293511) (lf 8560289139485441769508) (lf 1187857)) (node (lf 1417261) (lf 1135001672419229740) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 1135023662652325972) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498697) (lf 7674728317161321299980) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1677910037) (lf 3391859) (lf 1677910037) (lf 1677910037)) (node (lf 12550824099) (lf 113254932676654) (lf 12550824099) (lf 12550824099)) (node (lf 131405666967695) (lf 1044959917650018318) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718439) (lf 8191291195521168441358) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302559) (lf 102263641604154) (lf 1302559) (lf 1302559)) (node (lf 9224218816401005428890) (lf 113254932676662) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 65427317907479) (lf 1130517866417356832) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204511707358) (lf 6936696430122569564182) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1253521) (lf 3457325) (lf 6936768493214165762080) (lf 1253521)) (node (lf 8412526037914533249156) (lf 6862999530218191224862) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412161093) (lf 1026938369496236096) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376071249) (lf 1044959923018727518) (lf 6376071249) (lf 6376071249))) (node (node (lf 11879456909) (lf 3424597) (lf 7674674293757002055728) (lf 11879456909)) (node (lf 130304812916909) (lf 927836086473326636) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980291) (lf 1144039658134306916) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 7305586271203111387150) (lf 909355) (lf 909355))) (node (node (lf 12416458905) (lf 3473791) (lf 12416458905) (lf 12416458905)) (node (lf 103915996995749) (lf 1135026961187029038) (lf 103915996995749) (lf 103915996995749)) (node (lf 7583965257) (lf 1130531059751780372) (lf 7583965257) (lf 7583965257)) (node (lf 958515) (lf 6125039689778361270292) (lf 958515) (lf 958515))) (node (node (lf 34636696838159) (lf 126452897726528) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685107381) (lf 1144030862041055286) (lf 12685107381) (lf 12685107381)) (node (lf 999917878962176150) (lf 1022413883576811558) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3293443) (lf 7010555464011580047382) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 8191291199919214952470) (lf 1204359)) (node (lf 105014032031887) (lf 1144027563976278094) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823350956063) (lf 1144016568389730362) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967070875) (lf 1022435874480783408) (lf 14967070875) (lf 14967070875))) (node (node (lf 1155085) (lf 3211577) (lf 7674701306558673305632) (lf 1155085)) (node (lf 7046766631) (lf 927828389891932190) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 8043708269816829296716) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 7674521151578461880332) (lf 1876069) (lf 1876069))) (node (node (lf 7748434236364146507923) (lf 3473761) (lf 7674701319752812838968) (lf 7748434236364146507923)) (node (lf 1450033) (lf 963864885774172204) (lf 1450033) (lf 1450033)) (node (lf 14027432133) (lf 1022425976460066828) (lf 14027432133) (lf 14027432133)) (node (lf 7584194661) (lf 8191075022739054264334) (lf 7584194661) (lf 7584194661))) (node (node (lf 102815008776339) (lf 9060139054) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 1035926877187342388) (lf 1515577) (lf 1515577)) (node (lf 14698569875) (lf 1130500273828397082) (lf 14698569875) (lf 14698569875)) (node (lf 7852433461) (lf 7674674278363839266836) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1351813) (lf 3162395) (lf 7674584209669826576410) (lf 1351813)) (node (lf 10805829785) (lf 125353386180708) (lf 10805829785) (lf 10805829785)) (node (lf 35738356260897) (lf 9298185936127558189114) (lf 35738356260897) (lf 35738356260897)) (node (lf 6376087631) (lf 936852083230507068) (lf 6376087631) (lf 6376087631))) (node (node (lf 43433863667727) (lf 3547567) (lf 6789194542823244169252) (lf 43433863667727)) (node (lf 15637881001) (lf 963857189192777758) (lf 15637881001) (lf 15637881001)) (node (lf 4899528773) (lf 9298122896727891165262) (lf 4899528773) (lf 4899528773)) (node (lf 57731273252903) (lf 7674593209172499939340) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 47832447049751) (lf 3359083) (lf 8560289158177139441734) (lf 47832447049751)) (node (lf 11879678096) (lf 98963563118638) (lf 11879678096) (lf 11879678096)) (node (lf 100949364644900102929465414) (lf 1130500273023090702) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413527748780) (lf 8191183109130111352846) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1269901) (lf 98964972896308) (lf 1269901) (lf 1269901)) (node (lf 94905178124558541550665754) (lf 1026919678603984948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311307415701) (lf 1130500274231050272) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089211) (lf 5903651740395191353366) (lf 2089211) (lf 2089211)))) (node (node (node (lf 335897) (lf 3227941) (lf 8560289133987883630618) (lf 335897)) (node (lf 88253503491431971867082756) (lf 774706000950558750) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362477601) (lf 1035941170838618176) (lf 4362477601) (lf 4362477601)) (node (lf 122610245099679) (lf 936857580788645958) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 5435957263) (lf 3440973) (lf 7674638259462424887334) (lf 5435957263)) (node (lf 26941055082509) (lf 7527082324569524437036) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 8486529212276024311894) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960348811304) (lf 6493920524759159963662) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2214797333) (lf 3539315) (lf 2214797333) (lf 2214797333)) (node (lf 29140480991253) (lf 7516717102) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297862) (lf 1022407285298987028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211025) (lf 5903633724897170210836) (lf 7584211025) (lf 7584211025))) (node (node (lf 52229017165851) (lf 112155286831109) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026797) (lf 125351036977206) (lf 35738222026797) (lf 35738222026797)) (node (lf 103367511432038389123694614) (lf 1022408385884373028) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523849841) (lf 7674566193072293806102) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1646745) (lf 3457327) (lf 7674638256163890004000) (lf 1646745)) (node (lf 30239724216359) (lf 8043591150937750011934) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926090784102505085681668) (lf 1144031961552699456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376005665) (lf 6936615359831718608908) (lf 6376005665) (lf 6376005665))) (node (node (lf 14027202705) (lf 3359063) (lf 7674692308155511570480) (lf 14027202705)) (node (lf 6936768500368374268044) (lf 1026915279751872556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698537163) (lf 1144052852273938544) (lf 14698537163) (lf 14698537163)) (node (lf 109412288176133264657432618) (lf 5903651735997144842254) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 50029859659795) (lf 86870478733342) (lf 50029859659795) (lf 50029859659795)) (node (lf 101716973625493) (lf 1144040757645852718) (lf 101716973625493) (lf 101716973625493)) (node (lf 941365585509941392) (lf 792716004433461270) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 811091) (lf 7969714097152671875092) (lf 811091) (lf 811091))) (node (node (lf 86441664369572614550798350) (lf 9060614208) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091067) (lf 119854284357686) (lf 16980091067) (lf 16980091067)) (node (lf 1777753) (lf 1022421580158320678) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 7969786155846221561878) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p33639 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c388809d23cd421e952908708b641da952c45d08be43ca2a4c54908da12d2951c097019d30de3dc87bb186d4a8634b86b50f5a0adc946529f8e5609741725293a52601442fd529d8d3a1c4c13b8302a53713a42b68542a53318343d7529788b6117c84846b3a2ba1aca94ac6050f5d4a4e2fd85f708de12d2948c4d709ba11c2947c17102de1eba946c7ab0f5a4a2e0bd83b4a51316dc3c952878c1217ea942cc95093e31f2818c06b004209da78ccf191fb607b481852838c161eaa940c6910e9e1e9414186c2914f05848dc48019002229a93fc68f12462234353836b24fb1b4c93dc39f0f5949e6448887792a621da93bc4ef229949d622f8e0ea4e700f401f8d6d1bce0d947145211807a00fc8b4487988c2484443c515585924552475c95311d549a612e9268a4e30d6c3c9526f8f760b2421083bca4cb487c9324927924e254c448526d858a0f7c8e6526b88020ce2934c79d0d1e1cac19182c307d21a9c1729267924a258c43a525b8646496a932c34707420e5a931c87f115945c68b88784a4c30a64704524ba496019292fc065249602a292ec36506ce118292dc2c3062d49668e1850e925b24b44b188e8a4af18142fa525592a6249a403c961100e0192929c16f010520ce4b28832a47f05dc91f495792da255c3c25251a49e2bbc1f28adca49f0f9c1f78b8a9053259c414524d80ca028c925c811100949260828142998318f431f86411981491e0b8814a912f258c44b52458f3a25664b189590f09206e4b2881aa48724bc456481192ce2042920c179247f03ec041523d89c21eaa91dc0fd010548e60bd87aca46f20444b38834a46b22a444a5233903e217e4b0885ea3171efc8c5523181e6020a917c17b010548b616283e7078148ae1e088470c3545460c883fb22a1240e1ac835723d122c63dc834d0306456c30a8847916222fc48b45dda456151434186890bba08044818963108d48ae47488eb12c6254c48188490bba1a1c10052298f7e1d5c3ec52138f4e484a913c0fb048548964b1890291db2484476522381fe020a910c8bf1161487e44c892f92a624ba90ec3230631486e3dd834d08460ef24b4c58112d147363dd840d239948662c6863d0c25485e3dd81830c86185a90ac411229523964b988e4a3a71a448e95213827e0e72360c49f0d8148464b988baa41f137c041520d909e20fe4b2883ea4172154404c80900c922864b088a0928325044b688e6914b246445251eb8b1a176a400c80110e125164a286fe92d71f0c3c8835706b247ac31247fb8ff625aa904c2cd07f602d4182490d92e62432903c7c305a606ac1eb5205822a054a901c6010bb548062c98595006147fe3e184350fb90cfe065833886770cfc03c833aa3fb1f0c21a87daa3f71f0c0d3865e8d8b1a4436251f98d321d6425886d0a3ef13d48f151f585660ab435a428f8d321a741474915922a1bfa8f9c513238a236c3bf893f900224fc37f51f18dfe0c5c4a0896d10f524564a386130ffb1ff448a51ef816a0c1a8f6c96d121d47ae2818030a3d313ec27b803087fb0ff439d8300a3cf1a6c34e80308cbf165c32f862491c3254c47051e5833e068c01851e38e7a46728f0c6970e661ad28efc2510529220e34b873723391ffe3ff8882a3bb11341cb51db90fa47664b1892ca3af0b2418b51d585860c9418b514fa29e1bfa8e9c49f0d89474607b8340a39f1bfc4898953128947361a683bca39715cc18e86fd0a854726164834d0789471e2c485d8a38b184c28991c3921a25cc46d51c18eda1d9c88c51bf921a25cc4b4487f92a621fa8dec10d026d0a36027828ca3772b8c57387df15c946e61d68065114620264a58808a36f11a425a51b5807e0ab41248276a367013c157828ca36320a44b388508227038411e4111822604443c951af86a20f428d6c7910be946ae2f08792a35300f40b98082a32f1b2426c9196a34f092413a51a58d2e1a6c24851a3a33a1c6c3e081aca33f467c85484c7216d428e85184c1097e4292851d0ab098e428a8d0d1a1216212fc85451a1898a132c851519f899e132c852519d8f860b3438d519b82f613948cc5197809e465a8ccc04f0562020a8cbc291005e12da2f6c5ed0f25465626a91938a9e160a8c8c05109b2020a8c7c7690eda42da17ac2f50685463634c91890f26462e3e1843aa3131a648c3c7bf0f2546161c383b4a3070df41da5181838607241c3485d92ce21728bfc2ad009e0924148517d809e0abc149517b801a000c00080650942200c467c965119d45e63da88a7115e20043fe8969122a185430b87750de21f228bbc427017e07fa8bac7bd0e661f32218c7b70f4210c43e9517389c6020a377c6ef0f9225a440088a712aa0ef437d87848ddf1bbc3798785077a45c64ac8963115545be03b860ea2db238c37f87fd128d16064b988a68afb15f403d85808b3b1674312516b895600c28a9c68f0f3a1cac8a9516986a20e1a8b3c90d0b1611f440088f30b5145963de873b080e1f328b1ccfb0fca324a8b0c6970d65457e41b8961103d22f63ff88bca2bb13743d5515b83060f128acc7c10b2e196c27f8624a2af25d4454c96d115145561a483bca2a709743555151859a0f528a7c96d128145363dc858b0c25452e3dc81830781452609a83828b3b16742cf8030a28f1914274849f0a7d451603b807d0685) (ReplayFast.packedGroup 6 0x12e42c180d3093e02fc7a786890d063c6c0bc8f50a5ab20cc3fc52d38ae24b4630487aea59f024c06752cd89d6252a965c6a5259316a447d8928a58f15b44af51d58c76193c32691d4a29b03cc069484b89de212c8a652c191d6244a8e2c73b15d915c695b8c070ae24b048e292c3258b48ac8ad52c38cce456a960c6370af94afe2c692bd89d6184a94ec70d0fad212e48988eb0a8515c6546915b0ae218ec3eb875b0c9a2fb22b8d1c522b62d2495b8c07109615c43d6927f857a1bb22b8cb49238a456c95b8c07109630143a78a8d252a1eb45f986ed00f23b8c3eb875b17da034c05f8f371e7e116c2b8484ba2ea1a5c3df8c050e9e2a3494a8bf31dc61f5c3ed870d0eb6102c5f680bf139a49dc5ff859710961e4c1e38bd0a37313bc3094ee38cce19745f68bff017e162c2778613139b244c475929b0c6e2faa4e4c5a911ee2442425c2c9017e165c312879302fa0d1408d83c5029622b445785fd11d6212c24c91770d1215122b8c29700f22d244e489cd151a1f5c3ad8bed01a602fc79b8f571e7e03ac344857123723c7c0b081c71dc5497e08a814a866f20144458336a49f17ec2fa859b029549263cd923f88fa1a92916c2c9078947568ea8c08a4571d6c3eb521991d248942ec51f381e2034a8f7c2c3127915863868560a38b4ae48e287aea3ab1f5c3ad8beca393453c49549158cc22ffc3dc858d09d624528e2c6350c1d460e3f787f8a2b730243f28be2a2ab13ac8a651478f3a49fa2eec64d0bb925ce3dc91f292db00cc92f49678f7648aa4b2c7b923891bbe3da86ee812f012c04b49638d2e4a72458c423116116763e0859c8d671a5c35946c18f461b024b0c7bb22b5257e3a6914692bb0fb4927495b8f7645524aac0452491254e15d923e92a31eec916494b8f7248624a4c16f0769251e3a491d4928b1cf48f749438842472249cc2b72305248607b82f487831eec1e046a58d1e1a92093c035024d098601b826084c700dc131425f806e097a242c0390909120601c848088ff00e423f44838072120a053c033014d028e01980a2814b00cc05240a9806602a20a2c0450289050e0228142828f01140a34141808a0502095c0350255030602180c0818b010c06240c38086030a063c043018d0a1e02382868513011c1444285808e0a12097c035025d121e01c848684cb00dc132428b808e0a2a096c035025904a601a81288947012425144a580921292250c049094112a602484a8894f012425346c38d221b0a439c96d10e523764b688dc91eb25b447a485992e62162233c97308cd202e4b9880a91ff25cc47f47f592961fd2464c94b119121ae4a5886a90c3252c430481592962052444c94b111120864a5882091ab252c46a47f392c21fca469c9611271231e4b088c690d32584434483792c220da415c961105522fe4b088d2913722fc44d4893917e224a426c8bf1099241e490890691f7248447d48e39242238a425c921109524f64a98944924b254c4a8424792c6091a447c963111d23de4b188f6919b258c49248b99172233249dc8b91279236645c88d89233246449d48b7923222da445c919111521b648c886c90c7246443147f192ce1fc2462c96711891fbe4b287ee90cb2594432478592be1e12487c95d0f0923064ad878490b325543c246ff92921bfa42bc9470dfd20364a186fe88cf2304233424790b2091a405c857048d01964068064900b202c0324803900a01923fcc80300c9004e3fc80128feb1fd400947f78fee004a3f9c7f300251fc63f880128efb195c2158183077e1e0c3db83c10dfa1df437b87d312ea25b4487861a877b1eec1de43c58f760f121dfc7bb077d0f0e3dd83c28f931ed43e447d38f6e1f4a30bc7b90c2d186e3dc861a8c271ee430946158f72185230cc7b90c311a9e34786a68d531a3c35446ab8d1e1aaa2a4c0510a914a8e02592a2a5231a6c9485247809a491a904c73d241145463e19150a3bf013c8ef52bb855a0a328fac69723e946f601e91bca36f01448db43fd859a0ff2902c04d2409197e3e0865ea35f1f0c8d751a7855a469a8cbc2b3232d0a460278290852b013c14a44b780a212da25dc051097512d602884b48967014425944b980a212e23edc7bf0fb51f663df87d88faf1efc3eb47dd8f7e1f72149c04f052509d601f827487b31f0c1ec46258f82189212ac69d04a911c634d847081a3012c06840d580960352368c6990da10536026814c829f01340a74153809a054a0a8c04d02a1034e02580d2819b012c06640cf8096033a05bc03b016d04de01e8136829701340a546b58d2e1ad235bc6970d6d1b3e34c86ce8d9b1a6436646cb8d321b2a139c03f04e509ee01f827a84ef00fc13b4279807e09e2248c0410921123e020848e892b010424a44938082124a24bc041092d0f463e183d087a71f0c1e943d58f860f521ebc7c307ad1ae634b86b88f9b1ef43e64c378f6a30da818c03f20610a3e027828ea34b01048d2494192821bfa95ccc07256f1fac5f147ef8fde004a95ac6d30f594ace931831c812f033404a80970e354ac6032812710522012877c7690eda43ba56bd2b115ae2d841928b0495af0ca41968ad6a56332645c0832316594abe25b869b08de1e4a956c793023e4a92955c71305a60b443c992a98b32166c01852a7a54e425c3419098a54f1a24343912aa54b)) (q (ReplayFast.packedGroup 6 0x4d9e30a86170b1613bc65c531f98de31845af931f017e1d54344884aa6734ce4581536584764c7a9b1c7eb16bd272e2c889cb252a18143c991890f561a5c975536189d6485a98ed31d03f94d7e3ff86fea6bb22841d75323869a4c8a9add2ab07ad4d6634c8792a6af162c09f87a70c0247ac48091ed12ae1be430953478f321cbc9a3535591ea24029a9c08f00614d461388388a69f1cb496d534d82d6052a9a5c2710d694d261418316a43f1e941419281243e0e5a9a3c3ef0f914d1634887a512b10f4e1a883d2a3df1d548f75343826a170a9a0c6170c2a13ac2c68ca8a67f13bc2758ca2a63f10b498f45298a521c6a99ec6f10de6108c1a68183078a211c90b521b858a0f9c90d533b817e1d5418c5339863e4822905d20b04794a6e05f875525354cde48385daa66b1b8c3665333827e1e9c901c58924054cc6333932aa65f2e046218cd70592162c458532d8e320c12995c58d0b163332994c13f0f4e18048f55327827e1e9c8f5532589de02fc3aa8542a64745e41df532182e2054298fc4ef017e185c0ff931d909a245a98dc8930f094c6627a8670a62f0ac414953158e021f62989c0770b094c461a88382a5c30fec97042fb85f61c6a987c16d02954c3613887370d714c2e1ef82c507814c261a88792a2b7025406a462b85a648021fec3fd0c564bfc8ad53078d064c1623e850ea6071e4c980c46b091d4bfe3ab87d6a56f1e7c4ac462ba56e18aa969c02706b54ade95b8635180d18ae1fe862b25a6456a2ecc79b0b1216a447c88f324aa23fc35285d90da6126436552d397e64adc603863b0cce19845fc8bff0b1a180431b8beb259a244491292d30ee21e6c2ec8c0309324bf637192b8a5a72fac5f98bff25e2272460186e325a54bee3fe8614a5731b2c367870123eb47d495c462b8c56456a97cc24d04e54ae614682490d6949a62ec827d09321b42546c469096518ae546865d17f20ff45f6926918064ae43158beb0ada13a497b862717e54bde39486010f36162497ac47d0b52143c96fc8e111f149a63719269258a1eaa483c907121d4b163ab84d709ca1b2a934c7570dc61eb436586cd056212cc017828c951b19d43388a8d17d947564628480a38b1b2c8c6c6d104a23d4e159828c9dc705cc1da4a8d87fa48a43df86991ea64adc60387ab0da61b8c6018a8d0bda2f8c5a48437078e0d443e68b890e7649a45764a8d87fa4adc6038f530f561b9c3ab86d107fa48a431d8a8d16920a343aa82511dc646342c88bf29ea71d5c3df89158d32179c2f086cb0da20acc3c9825105190ff61fe891525890ff68e283fd17f13016300914087fb30145f6849f151a475448a83fd00f62d2406980bf25be3d4a8e2c91507fa01fc30391c5249d4bce23f88b900c94b7e26b91c589b21eaa359c6e90d65272e303808100fe01ec2c892832322137c96f448d8e6a12348b04915922a456a4afc7fd121d245660289cb17f218ec1fe808100fe2a344af875b0cc21f645ff92b7180e4bb49798bf30c624a0c5f586e918061ca41da863b0d222d2421b874f07f224543e682c323894bce2c6808100fe180497983db17c60ed41fc840317a22bb40c182c50c2a211c90a52f3a2ea1f3460187390f362fac978c47d13914bbe04980cca5db1eb489ec4e50f5d257e6028bf90f4618ec1fe869117da19c43a6849f256e301c3158beb0ada257c474922523b21b0436992830f562fcc2ff91c6939730143338bed0e9a0ff4040807f00f6272c30392b7180e1eac8c884df227a2fcc2c892df8b8617e4086814aa27b18ec96f8a8ca15f04544e6c16f02950ff68ad89cd17f22a348ea83fd180a48ac5f684b91692127c05f8f5301a603bc07990af0d1244f24e6c3fd22b62a348ea922b0fae1f6c5f68b490e021c343a080bf256e301c3e689cd0c6a2fcc21b927707962ffc2cb8624a5d70afc37652e1859a0f5a961c3f707ad46de15d83b4a15b176491289108ae3222c40243fd8ae22a341fe90ad02f605dc03e92c317c62fe411d87e50fd63024603866117fe1eac3769175236e18d45f951b78c020ffc0e08bd1030640da856c57107fa01dc546858317da05ec0b9816f02ee30145f1823b236e2fe425c849f215a42aa8dbcc0517da1d349708bf30b22170c8db85f8a5c31f9460487eb180e18ec96f43fda5c215c496192b7180e0ff42b887ab057e1bb48ba840507690ff65fc92b7180e183c8ad863117d62a34330875b17fe1f649668917117a2f8c11d8b4917c6102c3d4839f086e4bac5c4928d056e0aec1fe8aed07d20c8c23052eb8f7a0fe41a887cd0b661c0c3c952e98dda1eaa970d2e10ce230145f68bf90e9a1a4495b8c070c562fac2b6895f11d2476436086d30f56189c30752e784ba451a972c6d30f5542b6344868321594b8e04980d4a5c330142b892b7180e4b843d582bf0dda1a5c8ba92e30c5e2ffa971c3db0f7a2fb431d8a8d09de2f8c1da83f906e2100c5e8879315da10440c182c50b0e259a970cbed0e9a4b845ff865d22b54b863028bf30c762a34308867525bf3b8c5a4523f8e5248fa4e4c9c922a94b764ba91ed22a94b6e8df87c8a5b31cbc3e452d788fa18042c4879b0b514b4e239847d18061ccc8b04f4f8fe220722b8d15b0ae24b4c7a7807d0eb61f6495b8c070f5a1bb48ba8f5187fe10da7a7cb4917f201dc6028a8d17da) (ReplayFast.packedGroup 6 0x239c47788eb11da215c46e884d123e0b1c28782010d161fd4264813b1216180a2bcd3390c624cc2278c1fd260e17640be86350c6e0ffc4889225112e244c92a81d707fa105c8ba84f10cce4cac478813f0f4e176c2ff87af0f9a0e7c3838399068a0f5a278c3ff22ea2444447891303ae0ff43dc933f0f9a1c1c38e873b07ae0d141a8857911d64dcc1d088f51972331458a938b09e123d6475929b195a2c3c34791ee8bb34c1c0eb83fd03fa18d431b83ff0bb2199c48b884d1226495420b917526d623c69958ccd195233843bdc729270917660fe86370c6a4c1c0eb83fd0476075c308867107fe245c426891324aa105c0ff85d922ea1ef43e687010e061c743ec83cd23561eac369877b017e32e4651924919891dee5bc8b6f24922d9a2ecc3ff22ea1f34488888f122623ac383873b07ae0d141a88579017e4dcc65c8cc5162a0e843cf84f08af32de456a8b3f0f3a0e84278c3e926cd0a0608a814c83fb4c1c0fe89150502310c0c18411242e185437e86f509de1dec3c1858d078a332467192210cce25ec3e98cfe85034c1c48a82810fca33fa23dc8ff12350a060eb83fd0f864c1c48a823b14a207f45c082810c6632d49668ce30cce272c3029295199215f41a887ab057e0ed42b680bf00ee05dc0698f1c850324549838b81082e08ec5278a5303fa184431c8cd7266214242c5927702fa05fc0c0861319921bf437884e70dea13c4333875b19c623d4300813f0f4e2b5c8f58905244a21fc48e831706321a2c13e8283050202ec67c87f10d9a1b8c4788cf50af211ec2ec41fda60e1f940fe48bd88361186161933a87370b341fd83d083fb4c1c98f8461260e07f41cd932f122e075c1fe9221109a105c9b2834d117a0f1467186fd047604fc98e5365882e4dac619439ba60e075c3338591265e0e6c1fe533d984e15b4611439b882e243448d89172442244c47087eb1992310c11d84ef267a0d341df83dd178e18cc65a856d0a1e1a2c23985ff268507f64889225112e244c49793070c22075c9b286710eb60ff40fe841719c6163409f87a70bbe176c24c85ff17021ebc3d5839f0da60e6c940827d0da233e29b2c461122623ac30881d70cce07f46648b81253618cc65a4461a60e118498fc7eb19fd1186230931ea2970b248a5532f83064ca63f58c42a64710dc3ec531f83ae0ff499789158fd64c1a45ec3e1264511863088911244a075c23083fd03fa335c9948ce288c3184431c8917109a244c47593070f72075c33383fd03fa4d9498f8cd719922e040be823b0b1613bc9928755017e15ac2a38201093204e452a8a510f7e245c45e8911122a1ebc2fc839f0f224b849ad8ad707b6118248aca5514a21efc48a92e123564d6c56b833b039a36f248ac5ff0f7e23dc1a28351178e1e7c2d4934508e633e49b78914a6cb4c1c30881d707fa07f4664936517014c1e9cb9369193618d4637930722aa4e32983cc6f0b16244c48b88e124424e6c60d877d07b645d43e68c8d0e3a1ce43cd8c5309d64c1c978539d8d06143a9cdc91324aa31bc2c5863707fe314c8ba87cd191a1c749c253998bfe4b929cbcc9926d21f8464d537ba6f630b49b08ca6a6f7162c8aa937b0c294e2e3cf938aa71332dc67b872927114e566228bc9165e0d24162937ca7174e2c5da53938f721854309817d0df213ac1eb8ca7195a0d143cd8956a72333648aa8637196d4e3e3ac84b10d951a9e12e879d0d4d4e2e3cd8bbea713336465b8cf70b164e163cd92f108fa17fc97286a4a6ef0f944ad5369a6d2306c0c19377267218543199384a6ef4ddc9b48c1b03061ee448b922112862d7a9b4d38926d24e2c630866718f64b349c6c63718a54e2e93b9382a6d32444912938926ee4e2c333863526d14e2e48988eb271218dc9b653898f9e18440eb81fd19314e1e39d87cca62b4c543e653858b1631ba9c1c63518dd4e0621382c912c14dfe07080a8a6fb060c1e1537b8306308a9bcc72f16054d9e12e836aa6634d9c9988614a6ef075c1fe53758b1618529b9cba925362eba98ed31d0c2d4dc623e86aaa6af09c41c341fd83fa4d063f58c9aa35f0fdc8d75339a682185c333933e87a70fdc1e94ee386a24aac8d741fd8fd607f24fec4990bf123d61fd82cd0e7a46743c783d68ff70ad41a0434f89de1d542a341fd87fa4c7c0fe817d0ff619c463d875b027e1e9c2c6834f0c66314c95f8913122224bc44b922516be177c8f584990bfe1ebc3d5839f0da60e6c940827d0da2324a1a7cc7b0b1a27e44fe818102fe05f43da863918de4da428487970c0224049ab91ed11ea0d141a78347129616b42d48ba109e204841fb83870fde0e0c1eb82b7104e230c16682d1024e09d4030869f09011fee98f87b50cce31842778b5f017e1d5499c86330b22314c9b6872d0ada239c8f688dd0ff6184c28787750efe11cc3e4914f07b60b041eb8605252a0d442e187ab057e3b8a99cc75509de18e46379277122621fc475854709324ce413e828319261d5c3685339863a0c6c1619338a6df1c04387870d0faa14bc0e983d4a63f10b420b8b5e83fb0ff498f863326de4d044888917244a21343f58c7b027e1e9c0fe868723d54dbe333933f0c2e244c47587eb26db3184629929b16bd4c7e98f932b0c2a244491287eb26d14dae09f823b03f94da6637932918f54c7e33387eb263d))) (q (q (ReplayFast.packedGroup 6 0xf42a18c6d11ea61b2aa17c6b9057245825b2c5750ae62d92a16c73509121ae2a15c73d060d50a607b80ff0a5d509e07792ee92d71e444b542d38e320b44169859ca84b11f4a075423856e09eaa10c02b04ed507e1fc87cca69f16443c952bfa69e4afa4a4c25d12911b0634886c0a83b1d043ec541b80560a32a0cd07f213e1104846541782de05424b5c6250a0a25aaa0ac5970be9504e25885f4a6db13a429f531b85960b3c9b6530389f2197a949c0e30662028c4088884a51f24f44604949a6620d1c98d46e98f561b8c37487af057e1a5c9159293251e252449c837126061ae2a08d2551225503e352850f281b238c494540b892e137c8ae5409857209eaa03c4df092d1dde37187b08ee323ac29f43998eee1dc43ba8897244a0e642ed839f0bfe1ebaa02c2570d71500e16283bc8c571e449f2862b07ad500607e8242a7ff0d540988382a7fb0c241828267059e00c29a5c73726953b8e3e18ee2a7f74a04141893311360e729fcd3ed248d4fde2be858501e615a29fac0db089e076c11e53f386ca097a9f8c16f27df053c9f6c119022e1e4a9f5c4a1104b236441253e98e021c34297452d8da21bb228ec52d0a3a1c6a9f3c35307694f961ab82d107ad4f8e452882ea78712fc2318129278611fa9f0c6bf050d4f7e39b86b4a7bb154c2bf53db906605049ecc1d701991ab601980e50ff11486356852109214f5e9c88802a7ab138c2c253d386fe04da5d9c8d91079159e09083650b4a170c1c28bb28ac315842b34333900a222c19953d1883a103c20a8bd2a7674ecc42d53cf9172206291ec4e324794f3607f8584a797149c2c253c981f2160a163c07d058d4f1e0a0800f05094f1609493c3917220c29e0c08100f2160a9dfc6d509014ef61a082b5060d4eee2628806a77303fc2c1808106814ede45283aaa76b24bc46053b390ca0a1a982c0ed26094ec63588492a75f046c3c953ad820a04a29d5c24d04ed4ea6030805d00c6097c431882f102e4e9e093800901454e6e030805d0016003c9cd53a58bd6053a9d1c5c50c1d4e8622d83aea73f218c40b539b814623740945397820e04a29cac54f0be612ca9c9c835272320a40945389801202929c2c06100c6098c9b9812ea6f7219442d537390c620ba9b8c391048a0a229b4c08726d14dbe408881c91ff049c47f8142a6db0d5401840c5810e03129b4c0c326d220729b5c1090316050c41b8840a6d3204405253658112028c0c5883f101d4d5604780ed019d198e27f86630c494cfe15a8276a6730adc13a5331868e0e841b5532f81f63a8a995c1e102b2480c084881f106e050a907c041241d4c763588496a6172e8c58283e318392e465c883df15c94c1e1f483dd15e54c1604780b6a263165c2fb512b8b421e4a84cd131225619fc84c52d9a402170a928c1090281492606e80db20fd480e04680c2a3d703a406f8f10a213133426391089e2f00d401c80371f113a8e0bb82428dc3201448c86e0967f0b2418c4adb848a097a56ac2f304e92896078833883fb49444ae83e107d62b6a09dc13b0c5e07f4511c7e50fc232620fec13b0c5e07f44bd49cb8f860d441eb87130f2525ee98f8c9a923b05b40a8491581de034a09dc13b03fa13c62788c849217049c47fc829106911ee3a987d283fb07f4317847a91eb07b478b477d911e0db22c7c3f906a21f3438383d688f704ec0fe8637195618d466783ff03ae45d41fe8b7519d21ca43cd847d08f6330c3338cdd0c02162409f87a70bb64d542d4447b8ada13a494d877d0a1d07f62c7862d0c5207f432e866103ae0ff43f58cc919c6335c65a823b027e1e9c300856d240611ec34548f1868e4d120fec58f0c5a19840fe890511d64db2477c3651d611df647288da8b1f04ec67687eb0b1d176615288088b1f04ec64244f18fca33ba0fec13b03ae0ff42788c850c5207f2278c65d19090ba63cb92d883fb31bc9998c7a82ff0f5438787d8827707f409d86350c6e4dec09d930702fe060c2bc930703fa04ec0bf81830476243448d891310ee238492a8637184613ac31a8c2d0b16163c399917507b6101c20281cd03a2074c5788b8f0e621e7c2788667186618044e4868b08e6143435c91611d72095c3d482e908b63ac2278cc230afa4cf4345850f0b4a3df20bfc917244207f431b863502764c1c27885790bb245d40bf45d987b6101c202877d272905fe489925502fd15e63f28c4489e34c1c0eb84f103fa18dc31a813b260e15e42ec48e78e524dc246ec815105915e6486891b122e48840fe86370c6a04ec98381c1080e10140e681d30af24c2c3bd8ae28af330b46118b8f0476162c3cf8ea30af2199c61986011392143434545d9922e488448988e124aa45d42c7930b0bb21f323bdc34907ba0efa2ecc73b16362c3c594858b09d61e6c97885d90c02199c58f45d98e3a1cec58d8b0f162a2ca42b693048b1f30b46118c3d0b161dea2bcc57d267a40d2278c41707f90b1e03b8340830313ac28a413b827607f4983863503021f949c84181922649541ff86370c6a45d40bfc7e5271104ee0fe930703ae0ff4278857902fe060431a863707fe45d409d86672656184c2758ca7195204fc3d3860123d624049c987070f9904ee20b87b90c22075c338933f0b8a184c3bf858b0b1e2dbc5128a23194e334465c80bf0eaa4a6c11d87290ada) (ReplayFast.packedGroup 6 0x492606f9248a3d703ac8f5495582ae2552acac2af0521250e3dd894292430aec490543b89a650eaa45c0ed291551a626e9468951b134c546454989aa15228d3c03f234d026e08e809b03593cfe0f081e51e7d55be1aa956eab2747a4481819507ad4c9632a9324847f090411f8082ab2309c44a2942d059e0b2c018835502620e1aac7c847078548be15d922eab1b0ad41798342ab170ad4139489592ae22541cb53cf81ca143424393cf015114d62e5853509414536113914cab13458413a5587853e1a8c1228260ab0b0204ac1c07b06814b3e079855504424b3a98ec4df263911fe3588276800f00e44638807000e11faac0c0f125dd4e6e9cd93a8aaff0d94097557d88be08f2abdc5090afd55e60ed94beaaef222442a557584a60b52ab9c6e30d6945ce15e91728133026c04c871a8b7316e43c955718a3e16eca9d46c781fa16122a8c6c70aa212d2ab7c353006155b60178274a577092495d54c188d25302ab5c0f30afd55a639684eb0a1d48ee0b6923aa46b0d341ce923507794c263e19308a33b4b848ce9567833206548f3556589d2143aab1c4d50969457ea73810922bd0c663a48318aac31a443a1893eaabf48a4376555d8d361a5c249555b81620b3c04e555984ba43029c9c1052725546e26384630a6a546a9d6c1572759555e408952eaaab0eaca548140aaa3021caa8555385661eb2aa8c0d901490bbe177871aaa5714d4a95554f8072131c404554d89ae020aa76c08d29d9552e10680ccaa9307cca765471844e51c2aa3c8d900c954ce04480e5249654ca9f1c127275f4f8c1d7430986ca0eba17fc2ff0e0e0c2208ec11d275d5516043805d102220a405284770251550e28690fea5b3009400f801700564b62aa0cbb30949457e8af8140a9bf1294a6f8482aa7f1b24148548389be124a9c8c273287a09da484d4830479180e3019391121154f609391b1047954ee23484d3091d54e6291857eaa6f05e4a9ac4dd0c1d54ce072850d014954c61088150aa5f0224052552d8cce5372a95c4c1094154a615f8082aa4f155406954a9914a20ea9c9c157272652a2a92c7050ad1548e04380d901855486270855501e6160aa8fd50b2519547626b84b2aa3717542505519821a08940a6551785724642a8ac10d029d4eee02493baaa270d448d55511802e007c041550f849a0d6aa86c015003a020aa85c3730f2553e610e94f8a74f20449d3550980ee01e41b883b4aa0f01140ec920aa99b4fb4a66550589c203f42bf550389c2160aa80c04908c64bcaa7fc37304ed53f609b83750f2553ee0af9396a9f317a414054f789c205c42f4860ea9eb1ac424854f38a7207a406153b189be4ec2a78c313018150de1569436a9df214c11e54ed8a6e030aa75c1ed061e0302a74c079010202dc014848ea9cf07b490153d7806a4f5aa72c4630d7e128aa71c21f25dd5386043850d014d0a060b882808a9b15342ab871aa9bf231446854dd8eb61f72a6dc3dd081e256aa6cc667245512562358494a9af18e4a6ac1c122e9534e10e8280a9a317440a154cf820e0d9409354a7853a529aa66c1710bd20532951c5592545532e08a9246a2df01ec8b754c9804e0332a63c299048a098aa62c55b259d530e2c886050b8545ce07f9172a983136c28f85c1091d52fe04680c0a97b101c3e654bba976383c22c8e28a977113c2298e0aa973024c8f3532b81b64caaa59c713296552de03383409acf52646f18e2906ce359aa5ac0db1a9d52ce183949d060952c63b58dd4a95f143407280a8a95b0d8c0b08126a957055ca54c1050281529e1c583a8a92f525472d84c71ce14986a4b92611be952961b38adaa94703b404780cca9430384a4fc0890145527634b869d267d526e1c88b86a93352646b683611abd52661b183651bcd525e152829f1bbd525626784cb1ca922ce41588b2a9235244401549381c203a469053a790524e9aa48c829025d523e1bf9450a91b011c0218d3aa917023c06843338ed60ccaa44d4891c4a0a6c704548985520a7c6fb546389ae518a73ace751cd619ec7374e758d0a19fc73a54879072050aa42cb97173a11f45c95483909e20cc0a054518d2e1a74a2854818b022232a3fcda11b360d946ac547d8aa612d2a3dc6a31b9551e60ac8142a8ef01240228d8aa8c31e3434c869b0bf217dc2a784b49bb351846ec54758d2e1a7415c8276a5971ca423e92caa8df51bc6e554738aea11f472a54718aaa4d528d2c63d0b1a1852318c6970d36124c31891a4a8df1a2472a546d8d1239c2a35c6891bd951a634b869b0b76124a4b1c06f00f203e407f89629bb337543418dd8a8cf1a5c34c92eb24fe5132a32c9191009518e34c869b0bce12da199c30f0665518634386891cd549963d2841525020a0c932545f9022028aa2ec51f09b61242a2dc4db28b303e42918584a8af1a5c34c806d00d61bb29e5c0f927955156738876d1c49514e0bd808305760adc18141a589ae1eaa0d0c1a50342479aa28c2b704ed513e6e08db706ca356aa26d44d1b82116c6de544d88ba117c705544b857e0ed2a24c6970d32511e03f807d0dd90efe48b9221077d5116271944381fe160aa20c19b032e00c2a1fc25106b550f639b9160a74b05c49d2543b88d2124a2f8c5f10f2550e61588290a37b05ac8de5437849209caa1ac7990f2a2ceaa19c35705a2)) (q (ReplayFast.packedGroup 6 0x41447f567f85920ef2b1bcb252c6e2eeab3ec64118b559ee3208cecacf30f741b55351826a4d42b3bc2cb051959d62348490ace71c8c58856718ae632d29b6c56d26d955deabb823cacdf011c022839cacdb1eec1628725127932862b9857519412e9e2ba8ba6a5bb4b743e9566b9746100458256698c824af29d9c2452766098ab33c4b10bf94ed634893b5250159964979280921f1a3c23e890e88c30c942305633ac665882b31c2c912d159862c0895aacbf0d341e2565d803e5972b28c11702a525a64b483bca4370f9c90d896992d21f22ae9c6532ca147fe3ab95d287ab0f5438791feacbb01a409b565b8d221d3c8e744ab895611c23bec77d12dd4ae68b0953b2571596614188ab2caf225c1cb5655a7da054aad5d5ab1209490e4a192432501505632e9414aca70ffc0c883d49e8b1eec16284e91e895946211834d0f76162c0c1964f0c3645c637e86f922e22582b27c423069a060caee4ee387f23b8ab26c72b10ad592e38f83250d4e5926933929ea9030d24162825d078652041b756478b02248ab22c4050f9925461f3895105d157f627795fcac871f643ed96418eb619c2b1fc70f060958f624484708a0b066c2828624ac771c7c49e514b884e452ab18d6312c7358840c99632ac6f1cec20187ccac6b589cb1083cb2c671c34b165631886e589a4a8c96912a158be1bb8792a6930b0c1919348ac5b165c32e8624ac571604a01414d82d60532796d0791fee078479648bd864622f28f8c6910e9e0a0c8f855ef882257bab14c7fd22a91b1614186c4814f021c06c80a6ac4f19743ed56258cc248aab11c66b0fb5588632e87d6a3ff19ac8ff561f908e4dd24b3c4ef0306104432a8966a33b10041a882cd233a25141339592921704140ab890aa5ab4b540a1561d82f2090ab0dc7570d95586626e8496a2db45b4ab25617808200fc35c56138d2e584ab0ac43507a5584e98483510b324d6cae7819904d64aa2b08c43522a1583e31f9276ac1b1b4c9c752f18b164bc2b05c4e92bc958260338030ac0f1a443a684ef127917c602892a90be2047ab02c19108790f4e0c883d2ac071c443c946ef869a1e5c37752ab86a24aac96156018b12476a37dc6fb0f020ef2377c5890ddd17362e68958abff1a8c24052c386a24b0a0c0c47d030157f63aa893c8ddf1e9c37755fb809e014436855f98e320c0a435c28510d620e2aebc58b2bad57de1418946abeb05f49af490b92160502af9c035007216baaf8c6910f4621628edc69123b557be0c195bd0ef7211c3bd55ed805a00bc93841818b5e0604090809f03a957ae3dd834d24da1e9c8b8475d88fa1e6c34784eb0e464954470893d247e1d7428755e9a81a0602487c5a911f6243aaf3c5070e355796348874d12790f0642383c0abc7165c3c955e1805e1224a1751db8f462562361c31723b61b0a12ac35304a9577e3ab86ccabbb1eec488891712b2488437d83c4abb7137424755d98306259aaebc4ef0c3109561658254abab1c1438c8306aba709f436655cf8d72573c35a55d188d6573e26f848e995f1c8c38f8caeab9b00b40d655cb823a06b2adfc6912b7d402607b80b69faf420c81581f11fa53d16398893c9e7f0aec19c4f1584ce0c1a789cf151fae07e484d4ef19e26403c0f48ef09e2707940f08f449ddf3bbc8488fd503f23c4a777cf3f201207a477755c98b161954277861aab8f19548aa55c583d23bb2ae1c2d312d60f5aae0c6910f4a56fe1418894ab771e6c23e95bb2b7b162c2758618ab77504435555b989ba124a139d42f04e6123aad7c6b50d6e134c2348735091d2b66ad78ad9165d56de0ba8136aab30fa4aac55b58e1a1892ad9cf390a7a4442ad8c2bd068556be1968323170556b62c58618a35b03fc1a14ad986522b625a5d1ad248e17f2139d42f0102137c13986b494e72d2c20a841714e52d2e547841b169550be35c942f04e556ae49786c4ab530b241a682832b4f0e5c18b95a590fe2262065c0cb0ac1568e97180d5012a0f5a0a6c10d0299478e27c91e2ab4300c4028958cab3f00bc237958c84ab099c12a535f86a24b8299dc4ef26be4ceaacec73b1635566e1f4832305864a7aa15c4d909654cfe39e942b267e0c12584c7290e562c22aaac6d52501500e1a483e32805541e0ac9506a6b71f0c9ad497389d625ca04dc715013555160af95448c07058c3015501897e5402a7ec15b2aa905ce0b994fca96f01aca5b559989aa183aacbc4d50b054fc634c93f0a5571f0c95552af80a24aba4b2c4eb12c956462009590a79f131c9e7515f83da457aa89c7c32a25552606f9548a9d70234a7553f582ca4fd29fdc7a527f527262c589c8a5e31e6c978558d8eae50c229ac4c30a6955fe0b0957ea477013491d54cf82c2533aa76c0df29d953ce06f94f2a9cb132ca7254d182ba5342a70c0df29c1529614c94a48253057c094536981b24da29f0c29f27c14fce15193f2a717168c9c54a238fc6288a09dc63b02754a6e326929a88cf1a4c23342478d2a091a405c6951015556e07b958ca29b15548a6447f857211fa290c4e30a41154626c8550a5b313ecaad413382664b62a7fc2b729fd54660b59518a9eb137ca7a553f856654fa56dc29915b5258e3818962a9671c0ca5954c5844253129e9c17327a51b063a686c0a72b13549ca40c581b2031256ac2b515a9) (q (ReplayFast.packedGroup 6 0x5c5e0b696f2ae2b37843518e12ae271a6434d85eb096d5c4607d96f2a8f751ec6db570f8f465ab2b86c2df1a555c2e38187ccae130ae40d5970789ca14b2b82cd071b1a14346c457039ac6169470954738d2e3244388878d0e061a6497587a909c6137c6ec95cb18e651cc62b81cb0a5d5c063f38c9cadff0acc14756fd8f1a1e3c3c3820f04124ab2b76c6970d32228e03d96ec87570eac4518adaadf71374aae54bb96c60c945834dc1a976371c6e0844d1b795be634b869d05e25bde15a8274a9633774a588dbcadeb097459756f3841e090ab51cdcb1a3a36a4070815f2d455bc629880d2a9730454a5c56ef89ca1bb289ed13d0dd937267158e1108b23722b76c0790dd9592e161964aad070384ae1c15f04793ea67de87d11f5156fe27584ef188d55ce07d8f3ea4631384918552596b60c9457e551798de3184646968318a54d063f68cf6a43b1fb467f51fb8e6e55ca4d4c323065a26a23bec77d0f9145ae30287aa945b0d244888917111e4884b3c8445077924b63f68b2e8d834b1c49686c094571c04a924a1b8b2e5baa4c2c9db0fda275a4b5c7572bf5191e49591ed2d490b4e5f2842116c106ae01f9516825704ac007826283530b0c90e41a785a656fc9a081a7035206ac3238ce283570ffc0ce863b0c8e28ac51695c2834f069c0d4c62f19fd069e31d81a70c9e13fc8fd9159035226140d5898723ce165c3e0916b0f25069e31d96ed0c96069c2cb8a1b143a25aab76c64f0c962ae2b75c04d00a217f2b16ca1d143600c28b5cb4b00a245aa9a0c2d30fc24d028ead1d5100545ae1ab916b16953d3e7a780c2ab7f0b4c622862f0fc2310a169d6eb05a610d4adf862f188556feb7582d3086a1fac60d55b58c7648aa8fad3350e6e1b8c8fa55af8dc656ba169c2d3152e19243268c3329b2309a169d62505a54a7655587eb159125ae4b5960285a75bac169863b033a5bb494e962c85a70ff4205863b16d6287450d8c6105a6067431792c319922ebc1a383a10f321ed431d92ff198e1e94adf87d70b0e56d2b76c64d0c8a2afab75c63b0fb555362f4814ea69b0e4414451dd821a4d32454c0512a99226e3aa834d081a1e9c14191d3125624cc45487ff11363d148ee91d6921f1e6c48755a58a6219142b6857d2281200690995a506391bde10d94ca8637536c400959a862b0c6c37b8314add30d1c3cf889587422252b71c74f2dc55b9e26a84b6a3a71e8c8e956598b023d12b01c7c12c061892b1dc7a52cb14ade2c592b68de31a6425887592cce1e4c36893ed287d145e347963a8a23145c3788510adcb1d2494082830ed20c5ab26c68f0f760b14b26446d8da21b34236942aadc710847a2828324c60c5a802c2b904e90b461ab82d107b13cee79d81e120095b86161832323e1474e3a691d2adbf02440184f2985063ca2af1c7c12bc55b7601f803d070956be3ab961b2b5e1b32b6dc66b25fd51963479464a3fb19ac8fe56d98f765b62b40c4012d01186e2c681830c35080e101861aadb319540c184ef2bfa22b44899177a7021e0c30d4845830613bc8bb884523da22a430d878324590b4e1e782d28407245c4268202ada31a3cb6856838e525a0c91f56d783a614ba5e5c429085e2f2ab6ac2e701c60b92b69d255247d5b4639591eead075034b4142db8dfa0b6ab67c47d22d957f616495fcad934b6c93b55ddabba186aa32c47d0e525192ae9c7a72ba557a62c495e88b5f162c23e85aeabd318042d454658ada45b23a5c4eb0b161ca423e87b70d1e5b1c8aa92f11226244492a88e1127a23dc91f85150a1e1d2c2d782a5099e03940b19464ab5711f4af488e69147218445145dfab56177a92cc71f08fa13ac8aa857524b14cde2c486010f760d3409f87a7266d571eb6495c6ad9b057ca9e41818b160602256c4ad286115163a480bf08c215cc2a256cb8ae6583cb64d2c126490b6e16d8514a5ef15b427492f6a73b455448988e109d611f4394939d25e15196a3286dead8f4554a0888e6ad8b1d6c2af56c389ae12daae5c1c70b85026604c95caad8323749d65529812606b2620c4e32a51306662087ed18315afe336922a8cc7064c33156bd868e1e7c4ab56bb8b2218142fb56b98cd61f5a2a3c8eb0a8d4f1e41b8869278d5ade04380c0ad6b17943c956b386b20f62b58d23f08fa57a24a4c3e9129147268e49280ad5f0a0c64b56ad8f724b342c6895ead5745d464856a98fea210c0c45605826a0e1a1cdc39b2c0a4b82b53c3f7026a4c42b52c58d0ca246e2b51d24b29414afe32892bead2f46c4097531b880204d4986969726ae122c98d56a1820a4f5ab4fc4eb12795a768f094370d995a6e583825d17494ece14c93b2abff132caff55e18e6a5782aa4c08d2a9153ae06e94ea91cf1e6c473523f8f3648fa657c721195d1a9e39586a6a9ff0934a7f5699a322020c02585608acf0e7c2b356978e6e100409a930d04e20c1c9ab848b015a55bab4ac4eb0a255a4e0af93d6ad231ca4b415659869a59647a2568f8e021f5ab46d34510195a2e06a8f56a41b041c044815f03164834089568989c215fa90dc72f24355a1e21b87daab5f4aecad756858aee482a96fd2df0a29585e3999616ad0711f4b41516d89d245b2b41c56d2ac9563e162958e8a8b15144768880ad0302d417f526fa7da052a7a2c34d24dd23067a288c091ff) (ReplayFast.packedGroup 6 0x1b7e72a94630f52394c72d94970d7e0a7c3b386dea56b05bc15d9725247a03fc3d595112a9946063c786970d3a03a40728dcb1a3a2b548c04df9853e396cb928df89bc7075c6f182431a9207846e54de383ae090c6e580e703b2200c6d492cf1caa53146f152b18b8a1a6434d85cf0baa395cb618e52a4e7075c8ec8d4901e2538c6d481d91d46372a8ecc1d703c24cbc6e54e3d808e0a7c4014df99caa1ea46fc4e2b8d2e0adc34c84bd1c5638d69758e5a9c575c04a4a84c501fe22a47294e11841e08347258a751a91382e1cf87ad0d2e1a6493f84e309ca39546fcc6831cad37de0728e549bc713047294ddf81b603846a48d1d044a023c06b80cc9b9312f4b8084c51b4b5c4c7294d8b8f1e5be41c1949c9b0f04149584d7d839238e2605c15f024d2f4eb7b82d701452f169578e52970b063c8f34b4d8fba2b9e3e8819e94eb1a6434e831314e92a6e34c869d29e229d614a8e009413320412e8afc93ab039cabb83308daf2bfc36a86d7066d26be06d80e71a7918c6a3d8b40862f2b9c0ec81db1a5d067e18b89af0c620c5c20587130f1e10842168415155e307c5058a09033e0f624d7c40b135e29d24e9c417081a2a6a318c63117cd26c63f38c0a8c632d344e989d5062e102c389878f27a2106c1ec819f15210c5e318831717ce2e144d8944d039a38a422d8e0e970b0c5c5f389d313aa1c0c1ed87cd17a6302a4d8c317170a302c5e2916513612f4e1f0971917a52e1618b87e718110c5eb9b831696835bfc3d64ae79af607b469a49c5807a1a7434d8093021e00c24b4c2c512d11c9e2c09146862f0c5c5b187270d321a7414a89c515ce2d047088df7087a083c1c88d809683116c5b14ae78c6251324e2cb630c622b647054727938a0fec39349c5862e2d8c31884391c56116c70849b1adda56c2393c31713622b9c71a86311c522e145a0872724e65c62393c6310e4e38a45c289c52e311c9e3c7871307ae38a45c286992dba0e041c1819f22fe1c9a5a0c6311c522e143c78d7d1b0e362c5a096dd0706477408681d7041e08948f38dc71a8a02140b28d4781b633f667e80c09683351c5a04da182c24d726c5c6311c5210ec107845d1b8d35f63188e290d321a741c88dfd2aa60a426a3c6990d3a351c14a8dfc9a8f18c471483a507420d7434b869d0722361c6be8d4700fa05ac13b94989afb0d743188e290d2e1a74086949928ea09dc72480810d7e38f4b8987b09a8f052c0eb821b041e08946d28dc71a8a036ca5f8cfd9036213c11e4b85809a013cb9c4ae795ce0c5cb8587130f1e2e145a083e516a65c6c1eb4ae7862e2b9a679cd7d1b2a1afc6c54ae78c621e3c1c0869d0d2e2b9c8028bc58c621eb25bfcd9d1af20e446d04ae7a2ca5cba4d8c699062e2dfa393d1dd2e710c5e34c869d052a0c5c21c8dff2e5a0a0cb9887271c6a0f841ef8cfd22ca2caa393c6990d3a0a5418b84391bfe0a0c3188e2b2e5a0e845e283db0e4e101467e47278d321a7414a8317087237fc14187272e610c5e389878f1a8e26c41eb96f91b920c5c14186990d2e33cc3c7871307ae18c41fb92e1178a2cac1d0825d1bc50c5e6e4878f0e2626c41eb8d47063e1a6434e82950c6237e41d083f725c22b9c5e282c30e9e0c5c43e91d9256a4a026e4c7130f1e26c46a383d72df21a6434e82950d2e3244b578ddf07ee4b84b4d49b18d321a7414a89b114162824b57819f087a37fa4d8c6990d3a0a5431889b11bf237fc21e83cb041237f42278db893631a644d882831496559a6a3c6310d325cecb9689b10506292cb9e819f087a37247089427061e351ab9ec6992e5a18c4389878f07b210f4b9e8e0b07223604107944cae7b1e3c38983d90d320a0c318830f06462cac9af8bc507423504109944cae771a6434e82951bee45743c7839aae73361c1c88dfc8e4f1a6434b8cf305920d343ca872712d15cde31897358f5a1ebc27297338d321a5c93f573198320a0c5a955a98f4a1d3c21095a8ae5f2e0ca5dc7e7170951ce3438e56a43b01fc04083b4a2bb2b64a5d8c9a8c6325ec90e8631243a51cc8ae4e61ae5e3982b86d70d1b9d517634b869b28b95cbe73886bf1c095c366dc86bf1bb95c0626584d11cad51ee34c869d28714c7e25a8e52949b347469285a51a0926c64ea8a4d050626c290ec69d0d2e4c7c15b827522ca25ee4bd921d2e014c7eb97931f28f60aeca3987030fd65c3467f572fa63e1fb4a3d570dac8a4a32a3dc2bb28e6326c94687030fce591464e531fa8e61a5c34c931f1922325c64d86d51bea5154712923d0fce32748b28b0727965c3298fd47328f6117c34b87ed19ee068c98f87032e2b07343e6547b8d2e3894b8a9340834751ec6ee419f833e068c8f3572dad5e2d8ab81d7031c3d5bd667b96f517915c66389878f2e315cae22b8e34ad5f5abc5f3572982de54444e651e584263a8a53acb4d16c6105c53a49af8e261e3c34e869b135e2d344d88b63081a2d4c8f283d8ae431fb46045473ae421c0cb22921d28e6326a90ec7eb24395c9e34b869925d55c9634b86992e47138c9755721857e51241da56478d4e591ca0156f78d2e1a74b7b571f9bda343c2868deaa6ff20449bf571d9a3238e42868e40ae3726bc4d89566ac13342c6de82df1b6d365e34e869b00de5822698cd791a6207846cb428f855e0a3ab8cd56707ad))))) (q (q (q (ReplayFast.packedGroup 6 0x37ac71c83670362372c0af8127020604148f3804d1b110bd636f801110220bd46a4808701460b5c0d980ff1e7d0bd617a8285002220a40258093087a372c0af8127020604148f38d89156f01c410c814a8dbf0a1407080d91b96352421ec177040e489a17ac35d0dbe06ca142c43d05ea372c00888111b520a1468e8ab71c26041c414812700b2527c16b9572887b00444088da9050a347455b843d1c252ade07181fb293d10f617a8dcb06ba05dc8db42f59b520a1468e810703660044414881102be528409381fb06ba2ada142cda9020e0cd40d9801110522f146e5815f024e0d74a288deb050a0bd415297251cb50a160d986990d3612f402e82850f52396c6e484c51b1210f47298839096a2084298855329ce3522142c0f90076395cb8082850986396c0b78e53057e464219ac04706692f165e28e1317a635f408380111052049c1ae836728a237aa5e9c177036603e401d801110ba058c0ab8e571b1213848cc923b1c020adc6f581c91c720b74a524bc5836600ec083801110520aec5e2812702c6055c72b8d8909c248ea5e2c69d0d2e2b546f583671af90bd60d98da9020e00444148dcb02be049c1ae82f5156f384c36fc2bb2e4a4a3217acdcb02be36a401a80e7100e207c17a8d492af20c3c19ad47b1c010bd601a8dcb02be039c6d4803b036604843c6878f0d3a1a6c025808f0062047ca388e5903be117c90541b3a8de06cc70980110176204417a81cb1a390bd60fd949f036a36a20fdc6970d3a0b5c16f93391bd506ce008885d28f6380405d88110366352417a8d1d010e07ec6e580a305ae5bdc19a8dea83f706cc6a482f51a3a021c008947b1c0202ec02381fb1caa204401a815f17a637acaa88299100e207c55b81e70dbe392a55bc56d01851b7e0eb927303b636248578da885eb0aec07b82f50d3a1a5c56a8deb002220a471c8367037e072c6d48dcb093b041c60541b3802202ec414804b0dbe37ac24e8dcb02be06cc01d808f23ce040c0e98e39110b0d9c09341b3806a51ec700801110ba02ec36f8deb053207ec023849d1a3a06cc71c888505ae0704b51488581e23cfa36fc04b0576004440886970d3a00fca28827515aa0d7416b8d1d274e527c0ab8da92972362224ec01110ba51ec7008deb0396347419ac1cd1c7206ce17194a48177395407280e91a3a072c6e54011a8f620d409080351c02011c19a8d8902ae37e421e880300223954072849d1a3900460088e01066a36240ab8df9006a011c41a843d1006035c08280bb279634740718a9b1c2502ee06b883511a2138426a84e31cae394c72d94d10ba21afc0eb80bb094e5bc46a440119c020cd46c481571bf200d40238835087a200c09081b31a3a12740088e54893b1e3c34b869d01d603a47098dcb05762b540e48177230900460d98d1d106a0cd421e8d891c02219c46893cb09c213542718e571ca6396c2e893e10d7e0044252443d9b121a6434d84bd03f60a143d48e5b098a394c25a84b70a9e154c2e28e591a9207e44aa4285897a1e3c3c38699087a395a0d9ce01066a36240ab8df9008e00d43c787870d320a140d9807f02f605dc72b8dcb01c2200c0fd843d898651845e24285903a035c40181fb01e603f46a48dcb03c25ada0fdce111ca906ce70083351b12055c6fc8105008e20d401a81fb1c260a146a481b31c960e4ca5581d703de4bbc6d441b3850a35240718803097a20d43c787870d3206cc0a185c525624abc72c8e530456130424e849b1caa155455b41b381c622146f18e5903e207946d48dcb036638e4170845506610a16071881d2d6e07e46f18e5883f70cd46c4881d03f6352406c91d92d6d07ee19a8d89020a055c41a81fb1c9649cc21e814304564ac472c41fb9c020cd46c481571bf2011c4338835006a0e4c14294ab048a07bc0fd8deb1b52396401f8e2b259e37dc401443d85760ed4512843729c64d7a19ac81d02de0cd472586df087a384c71a931f1a3a377c6a48225019a00940a5531f887a384c15d816f02421e3c34b869d15aa24848c24ddf903a0cd472586df087a384c6ef84bd02de3804023803501b25adc0eb81510c0e395c0b1935c9bbf38d415d816f009a5ca404181d7041e089401d8dcb1a9234746ef96b69c6b1a6434d807b01e203fc07b8d491caa347406285310a6e4c7a21ec3351c9610f406b80e301ce037468e8dcb1a92023c10780cc887b380414d83351c9605bc0238035087a38d4401815f2de6372a71ac6970d3212f46e48e34887b380419a8e4b02de00d438496ed1cb6372471e815f02c6372c72b820f02a210f42f487d68dbf0cd4725816f1c02011c01a86df1c260a6c1878d49044a052c01280cd01ae03bc0798dcb1caa057c4018e11899a525c3d48e568dbf0cd4725881d1c221b7c8c0c7090fad38460cf843d03ae384411282290436372c6a48e591b52377c3259202866b380419a8a75061a352470980f115370aec1a043359c0222148c08e1305362a6c72a80eb08921db419a4a9b9c0246047098709081605bc34b86990fb2067c3e88e5915365c8c72d52b5841a090a54dcdc910ce2074468869b272a45347298d490d7e4f8406e800b00222a6c25281d70b8a05428c0c40b0e1246043ec819ea3031f4472c86df857605bc7008047126e00d41da92b51caa460436f8e5702c613349aecdf91005) (ReplayFast.packedGroup 6 0x1f446ff4b47800a118c34c86bf29ca30644688ce71bd210a42128b4699cf001401c86970d32091435187f1030e339a61dc78f0f1a580c4d7828f00a6035c00280390e261a5c34c8e071be236cc6c98e631cee09149ec84630d461afca728ac319ce234411287f107b2061c61d4da589c65cca6d0c08f009600ec8f3878d0f1e04e46c44ab7956e050a6bec463094121ae4358140956f20e446a84a0935f039c074878d0f1e26bc55b8e190096023c01d91e71afa04e40df8d89839e047a6becd8128e21a047104d6f81c253ec46e952e9a9313044044d1d9c5e113c7204c0b81e2538a5e9d557100529d6a3d8a74978b041c9eb4b85857e483a0dec04d03792ade07380e11a2529d602480471c05271607494b4933f1c24388948b019a08ac2af498d857e46a24b1c76728a900160029469000a0bd43d548a1a45e1eb2445c30f25252226212819e910f0e449c9485382ae23fa40bc63104851b7e68f853d1a4d1b5e10b87d88c6306345c2420582da0454102814a89db055cb5044b790da208a248c5d526d510f607e81f303da346cb8b8d0685eb1a5c34d84df290618cc24841fb809a045419a40bba6de028a007c53726d100160028d6f001e395c0e386871b95003e0fd80bb0bd2003a0fdc0051ade0bd40a6800f9b1200146b781bb038e36a46e581fb001d0bd60028d6f05ea0cce0b5951485eb362419982f51b510cce05d80051ade00f40878091031e088c8f38d491c96013c7008a750726267a17ac0051ade071c17a42f980964d4a17acdcb03ae003e0ac8109000a35bc0e881cf1c72347404480e1001e5284409880f1022217c41f8851031208f41ee844f0c6238b4700948f15b637aa12fd3c10dd907ee0028d6f03b207846d480911a9106f608691e6817739640028d6f038e1a046e5409180962712008c6990d365b9a007c2d705c60b846f596f71c25001600280111c5a048415382a31c26362c6f54005812200447168161000a362408281bd1a3a07ec09380bb001d07ee0088e2d0d2e1a741ae836506c637ac71c82f904f106f60028d89020a01140488e55002238b40b08121006a1a5c34e80e5001e049c1ae83651bd6362ca3a82791c26396ca4b82d70ed6116c19b400f820a011472a80111c5a058401a86990d36209c4168833101212f4a4b84c11ca612dc2e2814507225bfc7004005812239540088e2d02c200d402681bd03f620b417a80051a92010c401885d066637ac1b294cf024e36a4081800f04be0cd468e82e3038238e219ac69d0d3600ecb6f43338122395417a81bd002238b40b080051a9207ec41681210f1e0ccc1ae8383024e041c0e08da8866700440908d8b1c26010c7168161006a1a5c34e91b528ea09e47008e5b05ae0cca002c0911caa0bd40fd882d037a01340088e2d02c200d434b869d066a384c0028deb007e52e46d48107024e0d741b191b528ea09e471c8e011cb60b5c17c8e3d1a3a20440f5400583f620b419a8e130122395417a81bd009a00447168161006a0d94a6781271b52001400794b9100600ec42e8d1d05be097a19ac04d002238b40b081211b1637ac1b294cf024e36a40818ab729710bd606b80df01ca03a46a48d1d1b960a16047954a83f7024405d80911caa06f40088e2d02c200d440480491ca607ec26b84d90f6107ee01a80911caa06f40088e2d02c220240218d490092394c34c869b096a5c4c2ad8e570cee39620dec4bd099a13046d28e5681230044090878f037a0e146c58e131c5a116c0488da9020e004471681bd06ba0cd40b093e2837b00447168e0b1c2602446d48107002238b40b081bd024e20bc4528335002238b40b093a083d7022407180a2837b02446d480111c5a0cd40b08121006a1e343c787870d2e1a6434e869b06ca0d8c6f58e39007e362c13b9475206209e48da82f91c26020472d82d71c0234740718047293e204c40393bb1b92394ca3e92ac812302440da8dca8123004471681610242024407380e101b6384c68e8d491b1600ec0de804b259e52e46b38e591b124ac40f288fe81230044716845d002238b419a81610d2e1a740fd823d0122392c142835d06ca0d8c6f58e3904ee09e417c807905ae347417a8813102e222c0f543358d2e1a6414b82ab1cb6138c3764285802238b40b081fb047a024472581d7050a204c4438335087a56046a481e903c239646c494f928e510f600881210f1e0e146f58e2d02c2384c21e84ed037e3472276c03505be028c9d3898d00164ea4401443d8e261c0c18181bd06010cd600881210d2e1a746c58e13066a09e48da82d712c63804198830f25de352219ac01102421e3c1c18309879610da142c0111b4238b20fdc0111c5a0584090885310aa228444481b31bd6362c70982a703d60d741d741eb802238b40908d8b1c260a9c0b080350d2e1a6434e869b28ea09e48da82771cb60b5c700808127760cc4729830f096a154c6a441b390a622840b081b185460c22048c1eb03ce39649678d488023024470981b11b96039c0af8285036615ac0088811006a1c4c34b870308be06fc0e083351a3a0c140fd8aff0152028c9d3879d09da1ca4a0743359c260aa407383350e261a5c3818699037e070468e8e39060a07ec22986d716010bd6051808729c635220d8c1b505090246142801110521a5c34e82f51a3a00ec0488ad5037a)) (q (ReplayFast.packedGroup 6 0x340c2ad80d2831b024468f8d0700a6342c02e80d70f1a18ec0c6961d0bed06366828105000a11cc3c787870d324abc26b8a4d1a4a173c30140919a0e00143c6849908c6023c6828105012218ec2ea85fd031a06f411b8d0303f214f419a423780a6509c68541bd831a175431d800508c61e343c78d092c0607c419a863f157906362ea863b000a118c24c80531a161c240eb83350dbe340c10987dd0c96067a048c08f00a6342c69380911a0608540c68d2101d6344c1478d11037a3414683800508e61e343c7817702f2362c68a8a4d0b86343c1c28365293506f60298d0b01ae090a0c6cd2700a6342c0488d03042a035ca934091811e341c04880531a16037c69080dd1a26341402c81b5039a342468c843d11fe0d741b3949d1a1d024606f8d2101ba344c6d28d2b00a6342c6828105000a118c02c805d0b8a17442e98d2502f2138430785a3036a342421e808d275a4f0c413882d107e23240c584830d422592047c053038e342a029c05d01ae001407080db135e023ca498d031b4a0a3c6958d111876347c23186bf00a6341c0488d09021207640c684a5176651e20c6cc3b1a3e17542e88d271a4a1554a814091800a30ec68f846301224b3c6828d2703ca1754aa0895480a7038404789af2926369469580db1a060a3c6888c3b1a3e1afc0c6804b2972014a0c6c0050d2e1a6401f81bd1471014e04780e1135e036c681828f1a22524c6d28d2b1876347c35f804b000a1e34389878f0d2e1a646848053007a05ac0c68d1907ae30641dc8d1b044a54648a685f51a4e48c40ef82b5158606f63518d0e831b023c07089af01b6340c1478d11292636946958c3b1a3e1afc00286970d325be468786a3031a089456182371915063668487090e261e3c34b86990379014e070808f1a1226bc06d8d03051e3444a498da51a5630ec68f86bf01ae001438487130f1e1a5c34c818d2df2343c35180531b1206f668d83d903ba306456182270fba22246004053811e03844d780db1a060a3c6888d0f048a0014a498da51a561a8c68281071876347c35f846300a6017401c86970d32009404281bd1a36077400987f515862364421822729ca12940c586511a4d06f60028da51a56343c3518d050f1e1a5c112914d139a349c68a838503be0d94540418d84660752047c9af01d2016406b80050e261e3c34b869d00762b540c689c503a637b4025808f051e39048f38e0502060ea43518e71037e36c41eb8861037a362442d83871ae2393c4178367087e0ee40ee88a514ee529c1138e2f0f5239d2430c18d138a012c01d808f19ce479a42dce41007622121d4c0e90d3a26bc34b8ad5031a37b44e2828f1c0a012c01d808f23ce040c0e98e4100b21c4c3c783a91c9e0f4444f885b10c220b44908d8d110b06f44428d709243016406b839327b5227e122805b01ae1a5ca63826105ae0fbc1f180b70c6e30fa1d4c9af07520aec074869d0d2e2b540c68ded138a0a3c7028245009600ec04791e70206016402d80d70f1a1e3c6c48a2529c603344cf8d8d023e0b5c0eb822b2352098473784d710b639ac41985cf02850ea60c680e9135e0a3c70281d31c821a7434b8ad51bda016402d878f0d3238bc68e838106c22ef4a63885d113e0ea41418b3a831b06344d781fb9b4a1eaa0c6c0db15ce06346a58005135e36946ab869d0d2e2b5469c86a30076035c34c84e103f634bc1478d3b0d7e28ec9178d41072230020fdc4e103f6001406d8ae7031a352c23189af1b4a355c34e869715aa34e4351803b01ae01340b88083055e34ec35f8567119655ecaff456780ba016c48c86dc83f7001406d8ae7031a352c23189af1b4a355c34e869715aa34e4351803b00ba035c38487110a6215a4545804d03f61384a7b81710b46020c24182af118634ec46794e483f700ec573869d135e1a5c56a80db1a72063454581fb0a62352c0028da51aae1a8c389878f0d32159ca3d89211a7635141eb94e50d7e234460c885d298e0f8cac3456781b62b9c6a88005135e36946ab869d0d2e2b5469c86a308e61e343c78d410ace073c6964a8b8a62036c6a58005135e36946ab86a30f1a1a5c34c869d1a5e2a2c2708d510bf2174466f86bf2b2a34ea545c0db1a5e00144d78da51aae1a8c34b869915163544a3085d119be1afc1478d3a9517036c69780050d4626bc02d80d70d2e1a641478d3b29ca1afc46b8a3b10da48bc9b88d40866b016402e8ab6831b00144d78da501b62b9c6ab869d0d2e2b5469c86a301ae014400884d5168e153c0c680db15ce13545a3854f1aa65c4c33d8d50831b354c01d82330f1a1a5c69785f703ca48bc6a0828f1a760e44545822f031a0cd261dc553168d2b9e0df808f01ae2b9c0684b478d321a6cab14ae79b42012c01d808f23ce040c4d78da50d3a1a5c56a80d70e1214c42aa855318762d1c6ca8d890fba2b9c7284b478d3a26bc34b8ad5011e368429885550aa6035c5a3828f000a1c24389878f0d3236746cd8d791b5a53941228d890d7e235c3ee83d91b4e3064436819f08524f825a3c08f009600ec8f380d719ce2d1c6c4c2250199339e3c6878f1b112d1e34e89af0d2e2b546d2808f009600ec8f381031b4214c42aa855318761e3c3c696030e121c4c3ee83d9033e2d1c3e88e4c968f012c01d808f23ce040c4d7828f0d3a1a5c56a8053168e) (q (ReplayFast.packedGroup 6 0x36c0ef8827103620fc901863f03152a2e2f4932095030b840f54a57802e31022ecc4c50bb129460198bd2894307640a141b382c206cc08940c390422354061800d0941290601980e5100928f615b837f28424f4a51cc03301b21fe251ac553019d28be2c8925694530384a974a1f898e133c8994a15806a00cc74343ad8da647fa0a3c29d07220eb4a548146941f1c94161832505c9280e9988bf693f70f8c669825d0e562fdc1a491472cb22dc24f9cadb246653aa058c73d059e02c418149e1802e1e44b7584ab006127660b7926e937f086c85745d9806e17623bac15d028516c61fc91688b5716c43ba85aa936f005c041922f057a1eb2450c01701fe45cc45049af802e013492949a981be14dc06349a38f2e4b6cad64997a64a4b04ae449918072143426392f290b71c0438783068e4f3c44189906880eb1e6403a44d987ca4ddc00d88ad0ed2599203ac3e52cc5010638c852e802f01044fd87e7002d01ce3ad87d880df079c0fb8fd2802f010400b8a0280831fac00b87ed14a100fe1b29060807b102c914403ba8060974393401780de005c02089b6802f005c26c87cd0e021f643eb803d007e45a401d8a1480df01bc03a80170f9a1ce42c280730e760cf40209617007e268c4f989fb1322278412e8325135d01c603886830d0e3df2038cfb30d123dfa020c06f00e60d0400b806f007600fc020807500e226a44df95590fda265c42d87cd13b21ce41ef8585141e3b04aa190fc942b10dc111821703a926feb0b87ed1479265e3f689be80e3005c01d803f05fe1fb44cb4017880a005a00dc2c92dc5005e1ff801680331e749b3401789b2585c0398075251a005c21b955e802f13640398071076a1ebc9468019002e0d6cb0b80752d7e1bb426c87bd0032006c03a86990eae4bfca1891ab0965136651c84d90c6a28a226cca3909b218bc51a44d99472136431b8a1489b3162c51c961714821e6c394847d09d6295c95e84d90da64b2c33b940e89b328e427596171482295c4a58a2f149a287c2c5879b271e1eac2ff84d92595295e23e858b0f36244c488925511ee48fc9cc85a8949b5a448e1960e94970a0c8e94a3b8da65b4a51cc7e50fc627ea4e2c4ef239e583a4d7c5752189267e1a389688e971e6c3a544ed808a13b24b4c68f2489241e2c68907264d24861b2902692130d240c1958f242d23fe0fa81ed1fc523d678f81f11dd1227e2869550911340bc47a8fd8910b060c1dfc3bf0c2921862d0927090b70fe490848179216176a3fac72f12d11b7e04380d901765ada350c79b2595136652b86d5149510fe35383e32c9110f623e915287b3118c032950111b2168c9d184a0867f03cc19f43b98566136436486ec8753134cb3a433f89aa4f72198d3f305f34dcca67428f861e0cc211bc1f3297d081e0fd8b6308222d4a0fdc42b083e2d3a0dec0df2a9d06360ec8159121102463d293b4811f1ca4a12401580a6005404781cb1af5023e00a81cf002a06fc00a805300b20014239878d0f1e1a5c34e811f011e02446ad8d35020a037c06e8dd51b7a2b546d2828f1b6e068c6dc81d31b8e0d9c0939373298d02460e58014811f00ec34e869b05f100560298059000a11cc3c687130e06023c07180150122063400881bd1c2a36f46c08e1f0ba2572c0e381cd1ac65c0c18281052786028458b41bd812200540fd418d8f1a06f42fc4091802a023c07180d901ca014c06b8dd51a9e38643d7828f1c0a39ac6c687090f1a1c4c3c7817723ca090c7278215040e0e4c73785f70fba0f642e78bdb179e104c0cf4015811e038c06c80e500a6035c3c780911baa353c70c8179009600540c684d7046e0aec91791a9048600fc8c2833f08020ed211bc18d09ae023c072809101c63864b9987ac831b005404780d901ca02446a780531baa05e40718e190e121c442af8215244d0056048808f01ca038c70c80d91a9e0a3c702804b00a637540bc8d8d01ae1c243c6878f0d32005403a84e509ae39c4730818d23ca090c40b8e4f042a580c1c98e6f0bfa1f5c6608bfc831b023c07280e31c320a3c7028d8d000a11cc38887030a5e1a5c34c8e2f072230045f486a308fa5c7c5f8949d026a362a00ac28f1c0a012c0bc8d8d000a1a5c34c869b096a005491780831c5e0ad415e83911bda39c473086a31801024606b84e10122160a00ac01501a10246002818d011e038c06c8d3d187638542318d81012205e4270805d0f1a14c42aa85fd1c42183c2ea85a30942234441493ad0b7a358a0c6c0d7153636943d6409189c2023c07180d900a6035c00284730d2e1a6469a8dbd009630ec6d2828f2e1a1eb4917803f034628e2047c0911a3e014c685818d011e518c10a8d0301be348400881bd89aa5182047c18d03ae024468f80511a0e014c68580d7000a1c24388878d0d321a7434d81bd0b8a17dc04784d71a0a12d44aa883b10c60ea4681856501ba344c6d28d2b046e5bf4aca8073007e3444687958705ae0ce211bcd270e1208da1d4cd2700a6342c3848213046f2d3468d41bd9a4e1e3c3c3869900224abc69084d70cee34920c6c0531a16071c0488d1f0d321a6c0c68d27037a004411b84ba837b001423980911a3e06346939463149a34140de8d06846f156c69080df1a0506f62e2810500a6342c02c93ad104e20cc0a181bd036a34220dec0d703da) (ReplayFast.packedGroup 6 0x449a738c6891f6939be1c894fc9cd7416434490369b3b032c6ce4e6381e2020a72dce5b211e1a0c8464e5b8d121a1c8924e598d62502272bc02506b5395612e847d219d394e3ac8e0a9c27190c0c1961f26f9380e02782b3010502461a38090891f380c139848f1c2539463eb863b24b1393e3cd91672b793936126827880770d241f1803a9c974b4c0d64861835a00a4013886097e35a4423e8bf09c730b14b2f4e159a2238525b4c7490e8e1d0c5b44a2fa9860ea45174bc18f361e7c5e04e358d121a1c8a04e2d8f4e5ab2212cb8f084a2e22493c019124e454a715c2e3067b1a8c57f408180f6020419e4e21a67a30862ba85731841387e70f876d0ed2417270fd0470ece412a70ad0cb05be3b42617c769222927ee5db8b1d13f630ba372c6cb225a1a0484b46cb8cfa1a2484d41a58526349437281a50d95384e12686b89c231cac9734e0b8dc65a72703c5bb2c31380e016802f06b50a3e25f828e9c0303441174dff9f9a07847854df9810201f43074df78d46132c3704df186a609d25a5cb4b12212586141874f085a0b241a692b312c12ca6141864723a52bfe5948afe9bdb0ffc9f243bd86920f741de4b298fda2ca26f5c473000937a603b83b49bc73a640f08e7c8d8b1d3c3624ddf965e15d45894dcb851a0ac4aa94ce58b1613ac23e88e72d8e3394494867711c6143a672c47d2592239a63fd229227a1eb203fc07f26252c5e15c82bf07092b0e561863512f518ae0e681b50c552b0e31a8a22948f0fdc3154a43869225a251bc2dd089a0d8456e4a3185be5282506c4df08d6124a503c2bb056e0bfa500c38106a60a324f7c105295927ae291848e93d30364a4f49e595862d0c2128b4e93bf04240f6818a936b26d4196832516a926d6629832316cd25d634b879290d7239432092fa8fa723943209628801700d40af80e70ff1002614d93c7103e0304004800b10d51ede0ba85bf2a691be62f48211029914e608485cf0941031e29c80c688f710a423d46f58f4223943fe86410f6e162c30986f50df21f4cb5e897492f31f9463748e592f21f9432087e316be2c5c23d473987fe18e224ac3a9092a58642fa43c18782575a354cce50fda31fa295c7b92d3d06361c8818c8a2300cc01b8039006a3a242958f8886d326544fc89e513de28c450087bd11ca27ac35487cb0c6e277c28888df111e0da44f49645141a1e7c4da436987b600e40028037006a164494a8793073e0dc41a2836913691aa68ba87cd13e21ce435489de93cb28c43178a008d531aa4a06851091cb28c45008a37140e27e4472863713bd239628888db121a239496692c713de58944f24511806600e42884a378fc627e2518c7e713f128861fb8d08941b00cc01c84eb0e464b7c6e546a98e3e1aa24dec1112b6d257e3da858b12be49da354c03700721b5435445118aea14424caca43148e26543178a30932b290c5238a0d146e26f45218a47006600e427589950a2a237c47b8ddf1bc61e7c5104de39486291caf98a209bbf290c523858b144318d451049959486291c38e8731297a265251bca43148e101451b4a0d8c6e28325f8d40d22a528de5218a470c6e2834019803722ea18d451b8bf11441372e2c595f29b930dbc93c82e694871f9c521459986221662485c391121536e60b7820f24dd36ce071829b249607aa6d6c293052a020401784b48c631e8c24f874d0ca213bc2c692190a7d005e00b86309b53005c9184da7802e559a6d2c0172e3108fe00b823e9153005c4544da1802e4c6a6cec0172d31366e00b8ee28be3005c2f84d95802e584a6c9c0172555362e00b919c9b13005cad04d7d802e48ea6bdc0172b2535e600b95909ae3005cab74d5b802e48ba6abc0172881354e00b91728343005c0d04d51802e514a6a7c01727f918ae00b862a9a97005c9ad4d49802e4aa26a2c0172559350600b92a49a77005c9204953802e254a481c017120534e600b91e89a5f005c9004d27802e479a2cec0170b39349600b91989a3f005c8cd4d1d802e4642018c0170061020e00b80829a3705e43d74203817e080a68ac29b054e438a688c2e105ba3af21ecc4bf07b1342600b971926110f560c8843507a9341e347879d068e255a681c7570521339e00b84e12445337e0ad814099a7020429194e904de125a660c5092b49310632493368a8b19342a24b3b80922cea5a5c7b9256d0636084818c80eb0d2403a48458f222d2a379c42710890b6e37982da98031ee4afe45d98f2e5b22219c0490bb106f602181bc83f710cc0fd443f858a10fa4b1c56b12c5274e20c89d297fb03bc8f2446d8e1a11b22d7c79b0b5d2fde39496b097e31ca4ad54be98ca64c9a5e9c4212c752d1e1f18b46979f1ca4add400782ae001a51ac0f314692f2e25f8d7c977b1974898459981b655e2255c59909552dc606c96b68dd31efc3744b538f724cea5a6c3492cf12d1e3ce94808ebb1ee43ae409b8e22026a4c8c4e32325003600b84e5057a4902003c105024d000e286800710260294001800d13212cee0748d48818707e40ab81050baa030ca4343f5802e4d7c1fa8135033245a41339200962f1e845f14a5b8fce296a573c7010e0a158a56dc7e513fd15c60f381f71fbd0a3e14d8571051d2b0e20e8bca957b4554a08923e8abb4b3496092c68663091419845598aba156438d4ab7811a)))) (q (q (ReplayFast.packedGroup 6 0x20545188f8d8eda43527bac1331bd64fb27adc15f20ba44bc810810708a647fa781c2212a513b56027924492f7039c07590b6864f0c9c0e6897a937f0b7c054497b8f5a0c9c1be813506ba168c76a8fbb1e063d6c78181350f5a0c9c20290110f563b547dd837d06ba168c91d87691f1a26fca7c94dd214242ec3e8897a9e07074c1934ed58f5a0c9c20287ab02f6138476a80f324813b562d18fa906ba494c7ba8327080a40441fb86290c6607043b4815f025e20a442880e707b63b54abe840b08be288c4bd86810fce5364b358c7d183a315464382c50b1a3c0a7d4d2531eea1eb419390110f5605ec298837d026a3ea481152538f5a0c9c20287ab02f6138407c92418762020c22f91d98fce28127bac7ad064e101480887ab06fa04d41ae85a323b248ec7ba815f025e20a442880e72afa075c511897b29b24c8291dc17b1f530ec46d44f7581ce14c47ba89bf29f253747d451d9809a05ec27080f91e1b0ec40414ed582be04bc41688151e1a0cb42238ed49f1b40ec8338ebb1e42041c16f91d913d13dd63b48f751d2a3e347728a3103b64dbc901515d80863bda19ec2df06793d6e3b48ebb01c63d6a84ec0dd01c639ea811c76901ce3dac74a8f8d1dca48ec16f81e1017702eca9150118c6615f27d8c10502893d6e8338fe51d760a8416f939b09d90c9e3d686330afa0c9c07e8ac30eb61b5c7514f4795fe0cb41928b5c864f18cc2be807f0c6a1eb409a835d0b4645740ea8f5b09c216ec2c280d701e60c9c9208fb11e8e408a7d8d2531f753ea63b48fa912f50c9e1ae854f29f242741938f478ed2057c097882910a220bc45b9231047a3ec40f08f471f4a3a0a7d8d0111d423e963f382e107e50c9e3b492311ed63e947728e951f623eb4022815903c200cc17086df097e0c9c9054f5b8c6615f47ad9257a4562b0a929c7690d023ef2920d24122d7288c4bd4f5b826a4574319857d06ba168c2aa916b1eb642767dd90238ed23f9484e8f211d7603749294fbb8ed23e0a7adc5a301ce3eec0af812f10521da44289231047a408c0f086871eb5408e34390229f771da47dd516b826a0754319807f22d6534a929c2e12497021c7c752459ae200c41248386a48326fca969200a47f058c0ab8fe09ed305640b38f68a4773b940438e94a2bb4a0c9e5425584aa02b46974f0d81ce057c097882910a208f40f78e8b03ce3c323efcad70fbe45724c5c32d0652262a919c021010548c622a845f213948be0af96972d05480608a814ea26703f42c2913324013eee3438fbaa44703e42c2521384364812908d3cb28b6480627085c2a1a7434c3eb51ff83b254f2828c5f302a53b6e3b68eda9dab3b540f59050a3d31db47db4b4387162d0a8f3c16d01de4ad28f2c161275e04ba8ecc813105604b28e9c7bf0f7a25ec3de8a22a38f14242d1953aa317131ca9950fb8e061c4429750e586f61e4a804c2f320114386107918b1b71436687090d905520a6c87250d9a1c2436414f90faa1c30a7415582a721c141ae14f82ab20d541ce839829d212546ce12491b29d633ab414e8eb087e3113c1b183f0a38705c445451bf8a4a01fa8cec5d129a22ecc253433588c60cd2817c359108921ae2c5886a9f8b00bca174f0389d65762779c7691f9d3a3e3b48f0c9d173f1481781e11e0507be74581f303ba07bc7744e8b9112076c0ec8ef280130c3c00448ff91ea23fc0ec81df1df5051e0a38e8e91eb3a2c47f88f49d173bfc7df81f920713a163408e70828f05947428e8b08ba051a1d5cead1d0e3a5c7588eab02ae0e4414e83650755466e7bd8f791eee116c8ccc15b028d464631b914ca07b328c653960f19550b8e81e82e31d49346e7518d1b0485459e629856d18c145368a681cd22e93e3eb6080a281873b1c883910d222a3e6479980c31ff90a3e7d78fab051e3e3a8a6d14d23221f5a8a6d167036a381c8cc81790f7a07343e687010e061c1438386d7048601ec07a80ef0c6a02747c4914d23561eb48c688a2946f3e7c7d08f8b146e3e628ccc4d70c6a07347c487cd0bce5a3a8b3c1cd0f9a1c0436b9166818712fc06151678f5e1eac0bb81cd0f9a1c043ec81b522cd464e38086d68e771cec1a151918e025c528b9c79325125742061c53d018527ce7c78f991f163a4c7708f731ece0b7c4f946d78dae1f5a8b3d44b0b1e10da8a9c4711ae14536033807922de46ac2f085e708e235c41da513d903e548a2a3c2830cb2127c2a3513389b61612898c471006144963f68cb8a15b163485696a495a30cb456850fda5fe48a4869c223086d295e60e894317c920060bb80fd14ad1bf634b87370e350ba69ba91bf05d1151e05f87552426200444c86fd0a8d36a60258da881870364061504b88c622fc46393bf094540de38887090ac5409e29b9549104a128a095c16106ca04aa7f1c6b12ada53d27ecc0f909b654e27e6c6b129fe1e4c2c88a0c903312fc231853729c2128c46c88189f6712cc54685930b85180e2e881050c053e260bc860e8ef7104490b81830ef53cfe95d82b3140123fe0ed88fe9e3f1a5c35c942f005609348954f0b9e0240ac0f08fc29dc7097494f926711cd255e34887a30c02162424f89571202471a72bc0271cad3b4612882909d833c74837830f20fd3af60b081651ebd39de7fe901b202a3d9c0738049097e2f1273ad0d306ca) (ReplayFast.packedGroup 6 0x8fc69e8f111e723cc4a85815f08663c8a097d3ad025e057c7e948dd9bc63aba464c635116e06c431984e10b0a03cc033857d026a16cc90881c106e245acb5f92b2916f18cc0d886352d4e121c8b545f5820e2adc24e4487a47615f211fd52303ae10da0d8c635047e06c40da81cd0b6618a48ec916b0c0a0ec430589cb0be908fe0d881cd0c5218d409a96a707121eb427282b923b245ac11f860513250fce263848284db4aac7cc41b18b6604b40d8840104da1ea41f988b705fe121c1b98e191c3a1e4a45bc1b104da1ea431a817b0166476492592ac87e706c4200813507e607542dd826d0c6a16cc31486050c16100445b91d922d634243df950b002e264a45bc4012baa0e1c8b491d922d648ec4c990fd0972063c8a9482fa56a3fac91880871f1e49221f9c1b104da18d40bd80b30c1647644db426d8b7606c4986840105ae18d4096813506ba168cb5393ff071209b43d684e50dda181494c814f11922c5c46e83f30d123e621f9d283105e22dc34490f721fe11741f948dda0fe41ec7bc8eaf295e237475e4b1789ca02cc93348c985e64902452c04b1cc506c60d887a903620cec2dd85b30c6604b409a835d114a49c42438e191c3a445c883950b0f261adc86283711c5643fa452cf971f1a074c0df93051c3e3ecc083848721fe3ccc22b81db2d99121e3448f9683630cec0968135257a0cec09685bb0f5a18d483b96a70b6618a409a835d0b46121c0af812f105e22940d886891d8e43fc87b844f22d648bc30291ea8363057c3448e191c3a43dc22e81b12c5e4312243d10306ba168c83f907b20ea36fc75784c70a1a0584001812f162e0a8c416835320c22324802869f090d41de319812d026a0d742d181d3037e4c148a4838906a60ae48029077257b3e643448f78a0ef41dc0af812f1052214434490ff1e6643dc9fa9046a0ef41d483b84510dc64794768829d20d14ade88b84cb220d4ad675b87671d753af69d6812f1d7a3f52959d16b0c0a1efc9908d449d1707bc74581e703c63b9a7b8cf7316763dc2814cfbf2052242c81652b181f60d02957c4e10b094ab63058082a55743dc7fe890b21bd4aa606c80e51e654a963b39002a5274eb409781631ffd4a260f68ffca5074eb409781611fe549ce79987671e7149c676587671d8d440e88180e101d23b1a881ceaf01ca41fa63fcc7f1e2203647574e7ba20639ec9384ab18aea15cc5585193a3263c7273dc0e501be39ea938ceb701b23c72881c0e101d2036c7404443a1ee110c881524b87621eb2924cfdf0ece3f92918cf1d0ece3c8285bc7ed216d47ae0eb8992a32715c484f4f3783c2079479b4feb9efa1d9c7c14f6382ca05647b14fb3a49247ac7994f9d82be5a5c11e4f97a0fe1d9c8424f8d9f3a1d9c7cc4deb826a3fac8a44d899f363b7c29e8f969a9f3c447e981f9210531fe07080db1cf92b4e28495508beb08fc4c945958f2a4afa18fc7e70fda318c5f28b6118fa321c5948c94857f1fb460e4255905e0e449db412d826a0c7c0968c7f057e1ea412a9231080218cc0e581b505fe4d7c1b9827104ce4aec1aa85930b2a1644561923b0bea01b403d8d4f2326346a2fac6ed1f6656321aad3431bd6137c1d4924a85eb5494196832915a5095663f812d0f5218a431a86d3026a0bd43c885930b2a2b0c31985b724621004986838704ce09540ea835503320fd46c4806d25d50d562c8923b21fa3e34697818f0ce25a1a12acc7f05ea1e4409a923108020e1c09686350f522b0c31992bb0b221b4c0df825526be25ac91d8f8c85eb31fc09687a9076618cc9a182f515861efc8b9835524e2536493985f50bf219ac0a5527389be11a41d486e3096949c60968c7f0f524d0c17a81350c662b0c3df917306a60dc498484df057e18d4369923b1f6656343768f8d1b4248c27c6c57d1f1a0ca44d689a107c24a9a933c08323b31fb48ec4c7f8c6a31fc929c4012141492e385852ca48b083c2fe523b8eb65afc9914acf959e0ca457a51ff9efa3d9c0f08ee0962f139458b935912ea1bb263fc12d0f5e1394b538635063e04d41c482b9247648c49a886ed23fe08fc21b8c7f22d547feafd87010e1e072c1824993886e47fa4c5c98b134a0c944c9523b8f5e04b409a838905721394b53863524624d44376923b2483075487e916aa47704b43d784e5026a0e2415c923126a21bb4306914906a618d405988a92b1a45aa918c635214147fe3ec96412d0d469e88d8ecd05c244be7cf8ecd1e7a492c80350d588aa421a85bc7e7155942863f38ad6a0bb469c371917e9f4b057c91f4f8d93ee278c4f686c113cd39ce7e581eb1d3d2d5e5ab8af50ade2bda5abc325136a2a062b78b56864f148ca7a412d863e04d42d187ad064e3e9470f8e730ed20d7476d91e901c6041c096882d102a527c54082df1f1a0df43b6912e9ce7072c7394deba68637ac3c94fa980a2134c0414fa5836a39ca7adce9f05c24032739c3270f5a0c7c09a835d231e3e9470f8e731f520752739c3271f4a1eb409a876923d2074c8c7831f1c3e0d7424e882910a2515407392312b86075c3b680e706ba39cc4ec8f5a9f4b0c9c09a85a3037e1da41ae8edb038247a48c7815f025e20bc45b92310eda3e9489750239e1207847e54feb856e0e1a1f9c7e707e53eee74f8feb14623f2a7d4c37d0ed23b6c8f4849d105a)) (q (ReplayFast.packedGroup 6 0x15cc5ca46a58f3a1a94b30892294c329841f28a6c9ec7057c9054d2f806234bc2384487890e41fa781c15f02ca3e7a301c6031f324434781904685b30b6418586de9e6b56cc88c4f23ab8646c4a7d4f019e463c047d083652195346e68d8f7c9e4f40ac7bc907520c20cc4834403f9ef200fc83a4f239e020d8c1b08f8a9e0b3e6487b836521891c8639087252ce5346e846836520c52df62ba8c5496ef346c7be4b6d96da2dcc5be863116ed3c0e0248bc582be2f12780d0c91f3e0d9c88d4eeb8092011c0218f269dd31ccca174e91806a00e40198e908c574e449d5862a9d273bac7744deb83c607847a4409381ae005473d8793023a012c1108093298a3c0c1ab92a3226134f6024915c946337ac744885110aa20444148d3d1e023dc47498a311f1535be5598e89047a21547828d6f054e0a847f44d6f95663a2459d85751f923d946b78e9c9e0b2acc11e8851105201149d696851e030a9c1508f86886710cc7af815b1ef5077678081dd03b23fda780d04303c63f0a574c57515d12e9e2b98ba6890f43fc862848721ed3bfe6f5815902ca3fcc3b5900a948f291c7614eeb81ce440a774d10301d6038c75b4e89806a00dc0198e889dcf00a4ae64ed996ca2d5e1948b5694df29bc1928a629c4b26d457a4de19bc207640ef90249bc33f3c0f2905e9a2740d485a81f11fbd317e0d1960915fd303e00282ff1a26383c7128e2b1bc1136675e856f17ae317c6318b9509b2303a75ecb5518aa2f546068b9309b23142755c5730aea311a745c5e70da1287e2608a1e9cfb39f488f9013072243aa73ece7d200e0e2c7f74e7d871a0e4c8714e63a94619b4a4541ef9d1607ba726c03500723eaa71ad01f224e416c0c690ec9c3b543c3c99475296137ae0ac8165200d349e08f8d269bc71a6caf64ae597460cb45724d3da9f64eb47e54bfd97fa07640ef901e910f41d47e99069110e3de2171c04505c5347678281e11f8d346e837908d206a0cc48314cfd83d23b9a2b8cef90ae2404a5fed05b03ca3f2a178c04505e12c5e80d81d920a922260738fb283ef214411e41ef911207bc77f81f71f7d2b0e0fe8b9117452ade7e181df20012ace0af8f628227021c0f0811319fa2144192945e948f3b643b58ed68c07180c95b49cb9396442c25f91109397132c262910491df035c2c2910291bb393413c862b8d3a1e4a301c4c7099e442a2dbc575156514b6151836523c9122e1b191e4890f113c1b081fd17450fd60cc803085e301240238fec85c7011c0218eea84cf013c1578082847f23bc755412d85e20cea056c63522d604bc056823f025a03bc3d78d1b17fa08543ed423f8c6615f42aa9256825b099c096812f047e444c343907e847f04bc133812d0d121a0c84041f39ef23dbc0ec8f60826741fc82381d91ff902b631a916b026602b40da81cb025e1efc0b6804d0f5e3dd46a0814b029e4384b114133815a18cc099807f0afa03f456196bf048504ce31a916b04ce04bc09681331e6a1a0c7994133890e02b40da8267025e04b409a835d0b4604cc94983f51edd04ce31a812d04ce02b40da8487025e1eac0eb87af076247640e5826b255207343198629026a209c416881b102a04ccaa881f30b86530c315899283e70b5c2db8fe313960b8c0f981ed047e15bc7fe42e385c64102243c0ad025e18a431a813523b21ebc85b87ab07660904b5f86d7170a1d5ca61831e83e707cc0f68ff687eb07b47b043739ff214347fe426b9cfa3a640f68ea48267527c05180871e0102b631a916b025e04d405683730b860fd409981d50c6615f492b854f0eb61f643d5923d27aa019c8698791026a0e1c6f58199257634bc135852c87eb02b431983f7090d0dce319857d0b6e5174984923a826702b409793cb09c61eaa056c12f026a0dcc2e18591026604b413386350b4647643d787ab07620ecc0a780ad0202347404184bd07ea3de47e990810c0641f2056c12f026a0dcc2e187ab0b261e4409981d3070e122c76a80ad20b9122e2d1835d026a04b4133812f06e6170c46e863523b206fc52381330b221ebc1d9814f15863ecc31986292476264c0eb848a91bb074c87f8f9920fe115c46e448ba2122d943448f791fa641a491f8b1704fe4e4a1fac68907531a1c88943738c6a45ac31a812f04ce16dc23980050f5e1efc1d883b30f261eac1a983a91b960dca1d4c1011bc50dce09787ab08e600142db87bf0f2618d43d783b3076218cc8ec8b85015635c424588a30eae0ea21aac6811c69099e55b82bb256234f455b82bb025e18cc09a83731c3a0cec1a0958508024d5c033838703aa4bac1338dcb06aa2b0c1fa90fc9c3b04bc3d543739a7a2adc15d812f0c661e441b8835306e64d0c3d5833b06820a3442d80671b420ea626f83a90a5934f655b82bb025e18d409a80f71a7a1e449a187ab0766378e8ec920e962f13b458b80431dd134f60e9955b070d3426152829f21792c5e01a9490956f04bc3d74a218126087c0d648dd9e66072c0df8fb320fe411c0ed8f9c919307847fe48b7810e53ca219c16102be055c7ea41b1a0d641ca097c8b70f5218d445b81b10c6613842c280f301ae019c2be8531279a04d42d9913300fe484409685a30c0a288446481d5240245ac3df96bf0eb648ac85b87d90a9e23740978f791ec2078476f412f86ba04bc413882d1036) (q (ReplayFast.packedGroup 6 0x10143e584071d264a3427287a90c1e10cca24893d05d60bd476c82d908be08f4712884f106620fc3b0830b1e1235347408ef91dc23cf47a580890212337c0a18f2303120d342d38e2c861708f44288811109e206c1858fcb02263a9a185c723297e0c9418589e912e50b6678e868b1d6e374c16c891f0eca1d843f6852b1c490bae2be8e9305d641fc7cc90471d8e43dc7fe845d03660634862943721bd0bae219857d1d26102c5b28c21174e0bac3a487bb0592256c456887f06321a242994bd7853a462a49ed40b091e45ca299cfd31b7640ac83a83910ec624f4299915e978b37e411681710c1e139431c840525192dfe3f68f229683000c33286a5a29a18e2001c6a50676000a518c4331d2628c43b68d1516823dcc826852d207d2d060ec8e76946308f46b78a309243180c318876d204518c60ed81d90eda3be2301c76d16810a56490902883933c2c0e481db03b23bb20e4cf1103da3f4a001c12f0392180cb1296430d4a182c2d187bf17ae15542ad93051b623a4c2d9863508120f1c990879312ea4d64a3b869d000a258c14a86ed0f52519c14b84330b2a131c318800316fe342c5e28d049b6303bcb0e4bd7825e072430196252c861a9430587bf17ae16cc31a8a1f943e1e4a6c6c0f1136d340e8128eb6995f50243d64ca18fda298a5ebc78f0f1a2f842c292232dda019c3d694171a8929be3f68a6e96db2da45b28c212cfe22b443f876d167d2d067ef8f1d03da40d250fc3c7081122160ec9020905f1c0c389896328ea0c0a3bec58d11091a960e486032c4a590c1fd84368c07072431486708b2b00546c68b411c0a37546d8818d1c5d142e2ba8a9c85a307bc85b41c9825e072416884350c6a1022232cf0504d90bf6192832915ba2bbc9058e2508f21a92175cb6518422e9c3a48b5712b6498c8eb42d1839204bcb5f866503ae183430587bf0fb21c04384863505a20bf402582152916089c0688083136e009c14b85b30b761e4ca1788dd0afa3a4c91482fb0b460f6c8ef82f108ca1b4c3d4843305d62a442ca882f1a350bae2198b65174e32845ab964b110e15d457482eb1f9d11962be8e931f2e387c23290a10c0511962be8b65143e2d5c28542fd8fb21c2430687bf039a3542175d26516190b463ec8701245204bc03c863508124a3416888a30b7650ba0e4c6652d7e075c1ed9611080e0bac0e4840b042e08ac11487d503a60b5c097857d0c1a182c2d187bf0bfe39ec2d985bb1bc63a44a8e8d3d05fa1b4c3d48e0308661b445b4877d00d60a5c15c86eb1a8a0d142328b77057a39ec897843308ba20be2ca823d14623c12232cb6518420b24232477d81065444376802106b625d217ecd3d0afa39ec16b87bf0f5a20bc946943d2c360e7c69291b700d60a5c6578e1f1a8a0d145eb860321de340c5b682fd286a1df470cc45f1e45340e194830f1e463b825ebc57d143e3d94285cbc51f190726b5f860d0c161f64380870f0392012ca45850a83931f64384870f0e0218343df81c91aa10bde3f38b7c8393101c306860b0392476428542eb880e584409796bf0afa199430687bf00f2019c12080b30b662f5c11582290faa04046a28e57076a378c17b82eb2e6a579a5ebc0790afa19943df87d924521c0438787091aa2089c07883031a060ed470c8a911cfa2f5a70cc5750ae6311c3f48ca49aa34fbc1164963a8aa258c3b48e188a17020c4db8d5106060ae43d6446596ca30845d38ca12cfe1eec38f88ad0d4a145c263850b08ca4bca81bc44b08ba43d27cbd18f1f2d402e8c6900a86ef0ddc97c495192a22e8a816c4ff09ea18e2812cb7720370b7c8315013a0ae07947e4500ba5760e12004c15b00110a0610d82809fef0824b0e45f5a08e3e6479985f522290106383804095cb0fdc21b4529adf614a2248d035216a42ac2488fde890f10242438f010fce2b927f7c61f0c713fb60e790fa95235064221ca9108853fae27d809c9d7b43d47fb839121b92bce5798b38924324848164df1870637c41c44d278f1e1e346934a819ae20e0a0f8cfe5217607c481d44d99d7a13645404fe996720d9c1b190be9b6701b4034860e86d33a4c1b4906f206a41fc6d98eb680130e440044fe386822aca7e7c57706d13f1e30f86652c3a07527dfc1790416090a5a1c313168534f60228d3c86a70d4c1c24fa1809201147ee4a47807200cc5234f9f82e24802681c2491a050da61b4920a87573c9c07183aa956f2adc0f281d920913e3ea81852e9f0f1c0438787092c5e0c0a787c2bd11492f86a31903697bb0c341888f0e97b710843184bd797ba2f845ea8bd70aba2f6a13bc02704ed373e3818713060d34d63818713060930fe382932c95671c04b1f4433956610ca25ccfbb1fbd0bee26b84b885db0bb417d4819800a5c3469a8dd51b9e20646854a9188b2111c88f4595973a16545c94a87849609e221fcba5183e2c1c21f8c9093a7274c543841315212eaea88950d03592c462ba83ed96222e4c56f83ed17552bce0fe8b3d187e2bccaac8c1c96233e1c5be83e916213e1e1f583ef15e92cf60fe83dd07c62c1259cd0c121e60d947c94b378aea2eaa59ad04725123cca318c57517a90bf659e8b39166a18c459b42ef85fa0bba7bacbe117ba2f6c3188bd69ee31c14afc428f851e3b822cacba3172a2e642ca8b9a9ecb2d9419484d894db) (ReplayFast.packedGroup 6 0x1d8c0078e6322de37e400187bf0682247c0e580b302f605043ea8435039e02d405781d30a3a0b54129824b230905063df8d508167000c3b1800f1cc6072c33280b30faa10d405a80af22de37e41a0891f0f7e147416a802f0056094c89540b3845a05c4059400f80061d8c53286650cda45bc6fc850906823a4c0a08637051e1f54114822b001e1ea40bd81a5251a387c6a68f970c1e12341ae8033145212f4409882b093a0da40e88a3d042f4284344821686d307547c6893923d21dac4f9400f80061d8c336866502820a3c115822922de37e41a08a651d26142400781750c1e22a425e92c509ca34f41498e1f21b235347cb8eff14a1003e33280030ec619b431b8141051e10d411582290faa45bc6fc834114ca075c0ea840906ba1eb4272800f0dc60da42599197005e401485084650d1211b67e9907520d2242c7bc4369a0161b42007c35d0c6e45bc6fc83410a120bec14990a1001e09b2147c6371bf245bc1a0891f14ca075c3df92290fb24fa43db84dd03aa183c0b8817b045a03441498029004a168449e93b1031b1fb485084650fce15cc631414180061d8c33686651bf245bc1a08a6503ae584453787d5045208ac0c681d502821004945418d8e7a1edc0e88c3f0a5d050620586370e7a0b5c8b78df9068236cc28481d50866050402096d7060613dc95d951d08da29ec27286ed04d234e408187ed05e23a442198e9305de29fc0c6828f0eca34541b490a32d9a275403a8c63190e31f464a8b2917c9063682390df20fe43dc0c68ffc94ff1db4007c6891e223abc007907c828310cc96c873d05ae37e48b78341123e36cc28487bf09ba146c546871b05da0b2cb3b943114f61bb4a16803102061fb42198e9314fe2ddc232823d109e21444198811097202a40a08ebf07223b3253fc76d0d123c9a53dce931c3e35347cb81f7945220443f681f694df5844532916f0f7e1f649f48ab309ba10043078171045a034401480251cae124c2d0897494d31db48154a65aa6e4fa436b43619fd23e441b08f84948f1e3c3c68d44862f0c5c698497b81ce4272444c75b23ee0cea3b1c63300051c1e20485b78e7a0b2c18142ef8fce307213dc29d21cd05360ba80b38c1e13943d64003816637e48b78341000502de790903b03da3f92001c0b322de4abc05b961d1bf2000c31d814d22ea18bc3e69387264219c438386d309ca1ea4307817503aa37c404f930504f60bbc5738763077229bc232850b0b6e556453e8a7b17ee29fa383c7cd0e0e18bcb2193871bf245bc957891f2c3a1efc3d6817b11522b9c98281d5137a4b0c21b476395fe29a4532925914cd0536059916f255e02dcb0e876302ea053430784e5110a42da3b1c003016602dc31c866122de4abcb0e8fc726aa1d869908d6e87db48e430740b78166000c31d87bf0bfe5afc332857d1bf245bc1a0891f0d4a02dc0ba87b70c1e12f496284e51f2e387c0e786391d26291c8ba92ed270e04449e9814f05261a2410b845f1c4a3d1c17a8e1525e22be210bc76108ae43fa05bc0b30cca5afc2be8df922de0d0435281d7000618ec2ff81d50c72398c8ba8e070f9a4e1c38080b70fb200a401382292a3a372c13a97071e2e1eb47cb8e1f02f6222430784bd0d12085c3b4845f1c4a3d1c17a92f112f5085e34487ed0ec102ce30585bd0006085c0ea93cb0c1a18d405991d9216e3754a5182efa6420b62059c60b0b7a000c10b81d52796183431485bb0b6604bc31a85a30f7e075cb5f8e811cc60fb420587d5045210d46f1951d09161d8c3b490a101660bbc283c45f0c050bbe16b8e4d1a7a378c4bd87a9086616543c98e570a0e0bbc7018b771e0222247ce828e92f7387c7cb8fb712f63c8a3b1cfb320fe411c87f8f9908ae3c8a245cba70ec62d9461080750fda2df21f6c7bf045a1f64135c70927dd085e2de85b32266072c30686290b7604bc00186350b461efc10b961d0ce236c491390b700f2035c5f093210f264a343d4826b166a38148d38455054e122c7708f6703da3dca135c76d04d63b1c2868ed907da0b5c17f93cf0d3e4eaa76ccf2b208207b47fa4ec79e5e41140f68ff8842f18d431496bf042e48a418f445188ae114483a4e8181ee474403589b69cef26dc717c06b068138b63ea871a9c0b40347a181ed209d375607b89b6910b3e5c70f81d9110a36ee3b692a4910b3e5c0998769110935be16c90b69a9b49c43b48eda9a3b1da48104d09a452462436883c7283650fa5e2c2a727ad2d067c6876923d1000e0e8800292e72e4c6278c0d2c8e2bd22d3c7ed0b4d248617692f88c630a9c905430b9e3234740ed81d91de90b660e4830b05b1180e7cb907f0f52116c84642d98c0618c4811400380060b6449096252c863d4431c4921800645bc6fc834100060b640e686710afa45bc317897301a62482442c8851c3d24866fc891f124127a67638f99241a411a490c7bf299a14ce2998921216d25ce16c8ab1000607348b7932101a60c2a49ec7930f5a0dc4946491f8d321a5cb7789628ec3445c7fe8d092a0d169e53c8aa714c600ec5494533826642da185c76d03910bae79987691eb10b660018df922de0d04001916f2d7e19943df82d9045603443ec8029004a1c242d086390e72101472b879285b32d040018df92d7e15f433281d707b618ec3df85ff178a08a421a863903a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1efc0eb84351c02395c1498029004e0094042879304e6168420386110482124414780c28503003c0bc8df91f1213941da87ac84ef04bc53442758eda3de2097c76d20d241d47578bd720f5046e08088a301aa009ca1740c38ec627a203acc21174e2d943b6895b24c62cfa007c633025e000c3eb800f0fb601d438487bf0b6618a43c983cd023501d600187d70e121efc007811d0fb60a04915870f0e024bfc17d840b086a087c31a85b30b7607043c9950f10b60cec061400f825e1efc00187d70e1216cc3c9870d0c4a01d413a81d5001e1f6a13ac0030fae1c2403a870f0e024bfc3df81cd0b661e4c2dd860b0c1a58749138079060a4a3497c86b90dd9084e55b8fd680eb16ec3df80030fae1c242d98793245615f430685a325fe0bec3ed81d7086a4fbc72b8635042607541178e01081201e406b950901e201d47688103048209d413b828f88be1a0471a4277a08e2dfc7cc427585e210cc851908d110e2f147be42418fb6102c91592ff0fda1362109c6350f7e183400187d70e124fbc3ed84350b76182c387870125fe48ac17d840b0482084c0e68e77018715f418290a10916030a007c3c71325000e00181bb001d095661082c916c9092e3df87ad0372092ca478dce8497281c2da81750f260dd41da422186c22ce204dcd1d1ff902664ba95b88127117422b8f3a801f003c27093cb001e024c8b795030eb61f64b5f92af09ea13843078db3000610dc3ec87bf079e369c8df871a8127000c30f86350136092c001800f04420b543ea80930f7e095431993d50e7e5bb404c42558006088404d82d50f7e158a125c0030c3e003c04982210006026c16a94d50dd646b43df8697023a1b8c3ea87a90b4653e42b18099035a04bc357802708121fb414890a105de09540fe8b3d1745026e04d800e8443003c31992af00f2092a049c093001e0884111c0ff057a0d02110c0030c3e000c007809301361efc338875b0a9e152c11082ff1a6a0ae4111888325765c1a111c11d013206b4097873704ed08860e08002813719b480840938f5a003c04980ff1535024e0018093038234d2049c7ad0f7e024c17f8a070b66547c3d640938006003c3df80930c4619849e0893c8127003c270800301260b541e587bf0faa0264097873d051e4aba049c7ad0cda088c2be944327821f6439e8ab30e1e0c0c1be928c801f000c0df80030c3e003a03ac70f0e020c0c7c3950e801f026c00187bf09ca024c3079449023a37e411087a929f205f433896430eb6102c23c8141038218dc0078767013228840d6871d0e7a2b9c01391451be20ee413a87ed00ea428417784b315e6254203acacd160a2bbc03a8adc801f1d6c3d484e50f7e0f3c8fb9311063e14a400786ec88f30884b21809b00061efc27280930c1e512408e8df90f52070431c94d7270e511c6f88861063f1efc08e83cd0f260bdeacf85a08237046c28e40938c661efc001809b063e151c2b1812f0faa102c2d182210f521b4ca7c861f038216cc2dd80930ece0bdc6058a21023a0014a26882f123e51d46b389730ec228dc14b8b9d2e0a11e427642f78f7e000c04d8221063e1f542b1861f0ece16cc3388635038204bc3d48be1091a1e4c37393ab0fda0bdc78087e717451d9e34b86e3023a2884246476388ba43da3b0c57512e5158e1e685b30f26515c6d34547836a000a28ec12f1c9512ce5798ac304ab3e4c8798b391fea436c86082a32afe058412a448d8ce23b9c04c96c315cd0c7e24682218136000c11187d9041608843d494f92452199433685ff063e4fa42dd8df922de0a4c1a0851d0d1212ca28ece7d15223dd2259c76d20ea41a47889079088a2d0a18fc003044648a4332809b09ca0c7c6fc94d70dd911b66108b65081e2f6a1f6c7e713110c2621685468137000c0df809a85d737e46d987ad023a11b40bd80312522183a125c12f2519026e1f6824b000653e43df830905aa1f5428e8db31bf245bc30f8671013618dc6d391f711124bbc7cb84b305d642dc85088c889673e5c85b876d24e61d9c0f09002861314748b783091f8e0c2428e916f1bf212cc3ea83ed000619c431c87cd0f5a1c140bd88a925de158a04dc7ad013605ec4548563181628844b1811c8a3b000c30f84b307da000c33885b30a3a2f8460589628a3b1efc08e8793079a1472184c4b307da0c24001451d8faa19c4510809b1dce158c87e96c289670fb4246c2d5000511b63d6879302f64f9a1f6c003037e0fb2232c07907690fb6232800304461f649f484dd0b760fb2232c00304461f643808665063e0f2631c836983821f3218fc003044619b491486650c6a0c7a16ac61f2c85092e001824b000604bc7df828f80f24a32125d16f1f7d06969e987ac807f00fc3b68d1a801f1cd4af08f1e8007000c0078527034908ae75793691e2106963b1916f001e540cb5f96252c86138430781751f1207543df8db30aaa53dc523800309ea1d6c292871b079248ea0a6c03f08d9050627c9318815f2a1452e83e714ed003e007876322de58746fc8003068202bc3d49321110a02ce31b90b6815f1d8c8b78df90682003cb0e80030c6e02bc7318760815f000c31680030ec618dc6fc916f0682247c007961d0f7e19c4b21875b015e033404b8029004a1cf42d0814d03aa2b9450f40af89ea45bc6fc83412c3a158c8e18d6e801f) (ReplayFast.packedGroup 6 0x3da22dac4db13d513de27b963c89fb05b4b8841c58dd60712255c4fd0955060639481808b670fdc6ca4565805617c22b1c4e11141151e33486f08a671d545a9452987ba28b228ec4152dc113d639e8d8a89b31c646bd44b38fc6067a103c0f3040d12463f189b0891b1f9c3f18b3080df3cb40378eed03c63c42245cdbf1a7e07a471144878cba45aa23ccd45078e07ba235ca9114f22a745318aa71caa2a82228c5e9089b1f5c8b5443984a2372a103c557012d07ee10381fb084e106c60f43cb8c1249ba1e4d4d922d50efe25f804924150ee638587150ad1085e1e382168713461c8b54375845e19ac8b543698dae45aa1b0c7e3297508c6980953b0bf908b611685e904610cc63648dac860f03cca8142ff9f4e3b4c88f81b321990bee38887090ac90bae175863f0c963222115cf11210641f429e822a85d759f46324295811a277a149c7e314b50a3e8e08c2f22850a063f387e3159509be848844d213509b681c90911f024194198907084d70a547b6424b9ef2041c8154217887208c2104c0db01c239fa0f8d4bf16e23a9a0e2c26f27bd06e601a88a6801f1c7c3928afe8007000c915800e834b095c507418f81e64bba088c1fd2615043e1048c62801f043c00780030b7a06ec3eb87090f7e1c3c4de92c32d0d043e001800f042e07c4ac2833b06661f5c384870d0e1e1c0497f82fb02ea1efc0e2810f057a49fc7878111068208bc03381b9060e0a3c3db8269031e34ba087c33b0fae1c3c380826b021e06e412581a5060d09ae3eb87010e1e0714ac2833302ea08bc12ac04b1b19071619d81c501f64ef210bc00f00061f5c0ba85bd04aa085c272860e84ab073c2de87b705fd085e00781bb00060ccc3eb87090f7e16f40e3817503a2073c55987010f9a4bfc2be8e931a9a3e5c70f80330f5a044498b93d30c1e12f410b422181fa540a10fc7ed2415082661483dd1761003e007817100061efc13587d6831b16ec16a400f801e06340f8c2c72b0a3a020c6c00f000648ac0f880032456003ca458209031a06fc16c418d8006003c3eb8701031a074c3e690b68413063400780f52c3907c627093c8831b003c10481f103190826b5f948a83e3072c007418d8006003c0df822e831743541404127a1763c8429e90b0818737840f840999de63f0a007c0030f7e48ac3eb870f0e12003c04c80c3024e5a1c984835107ae04740c682ff08d6062a0c6c09900061f5c38487bf0186063409396870e1e0d441eb811d22d24c241d887a90e02003c13682552b1200bc0c5c19d0b41049e0c6817b00061f5c007922b024e54d417f4127800648ac2be818d0f520264001825506760d740938f9703ae3a4c5a0821f1c3e1f5c380800f03260f22093c7bf00061f5c3808709001e02640c6826d04aa0cec0eb87a901861f6c110835d245654141048d4d1682387c09386110d49049e08380890676062c420884310562054003812700b24d94a9783730eda3d6a136c7a909ba4c04b0c950b0d69095600187d70132030c0c683b1001e45bc7f1418d80061f5c38692ff24560bec04c80c307061e443d6838909ca0ae437686b108e2003c17f827125764c443ed870904420d7421b833b03ae3e240ea818f0afa2a044c5826d0502278c2b789e68187000c04c840107ee1f6c3eb87090442030c31b922b001e0bfc26e92ff1bf245bca81860f02f61eb421b86ed0d62075c149833b031909062c583be84431efc0b893ee818702640e6840100060cec1fb835d24561f6c06187a9086e075c0e0857d1d263e5c70f8b41043f041c3f696cc818702643d684e5001e07342008003080a0fdc1ed87d70e021f6c205922b25fe37e48b784370dda0a4c0e081d70afa1c8419d835d25fe08bc70080b90052573c12b80c3214209b2061cb6918422d9412a8b6d16ae2cfc1a6887b15d221cc17240998132000c007922b0fae030c17f84dd048104660bd860e8133000c91587d7001e030c17587db023202640ea819b843e4b8a04cc0030fae030c007922b05fe147c00187d70e1e1c0408c8305018618dc915800f05fe137417580990c1e05ec3f6819b1cb21eb20cdc48714da428411040998186000c3eb870f0e02046418286370fb6003c91582ff01320bac21a90b72142066a08cc00324561f5c00780c305fe04648b787db24560d843df80d10052009472b95b912ea18b42d04361886a45bc06942ff8e1a1c0417f852e8233000c915800f05fe04620cdc19b1a9d0466001800f013248ac3eb80c305d604640e082d8863f25ec63f42ffa2de540a08cc00f0132070417f40998f7e05c40a7802d0232045c04c42ff800648ac06187d7001e0bac11780b285d71c34380916f2a6e3e3a16ac4dd2602378caed40c38186003c147429189d6268a147d58504830b1c307419b9e6e571480040c38006030c3eb870106d2000c06182412456003c0cd87a90f7e1f5c380870f0e1207041828df90afa18e40ce86210f264be42438b110d950a0622890868337030c00187d70e020da4061800f00061f5c3df87090e1a18e40cd862105d5090600180c30fb6003c8b78ff68187003c6d9916f0186561416389b68187003c6fc928b0502000c915857d001e45bc6fc92ff05f61f6c3d684e50dda183c0aa81710186034c16c8ab103aa3d4429940c3a45615f474981d50fae1c2438087db25fe)) (q (ReplayFast.packedGroup 6 0x536406940c38de6031204cc70b0131026e04d8ddb1b3207d469b409b813636d40f48d328137076c0ef8d54813318b431b81c103a6074439a80950dd61824272809b0a32147c6d486b91d220c7c05981c903de0c2c058858300ce026406188f48133178433a87d50f7e02648c340c383de1ea4219869f0a121abc77782a70186178c8b587bf08f210da061cd3d202612fc23191d4816353642bd82930105026e31b81c103a60254375860909ca026c08082d907da020a04dc1d31d26074404a87a9086618b431b81c10a1218142e2804b216e026c0588a15018a18ec2f085e70cea461c27b8fa1018604cc0f9824b1fa640ac757907520fa54bc2608813105620dc403800707460512061ce930d3e14243d4876d1d6e180c81a908d2a5e030c1538813007e418c390885f04c90316109876d1a2502c604d80950e6a18dc85b862d0382181437985e10bce19d48c384f70f7e02c40ee915b0faa1c6c27d80d4816318b433a863b009618dc0e9845f0186035405890a081870d1439a83db27624fa429787d91206102c17787e718e2321c053c1830481026e31b83c8813358bc4904095839a182430385c5013217942f485eb012a3e5c04d81d11f2e4f2c28485250a32147c8b091a10186029c7579085210641f483d8f110a7a412c4099550814f07dc3b490b121523c840938bcb11a222fc408881f014e0c9406240c39f2e0c1c6d485570a62030c6df908520fa41ec2a684631796234446295ff20c258bc1768a8681870a5c50a81f701c61da47c190b121522f2c1ec88d102c2204484986b5056e419a04ac0990bd617a42f280c3012a026e957857d00f203cc1dc893c812b181c06193cb013217a40e885090a4a147c04a81d70136044c24583ca840f057c0b28f90822717ac4e586091b520a5c18385310bd217ac08986070b8a08d411c80491d2245ec40183d910220294761411383ae385c88781e9040e3cc204dc1d71d2245842f585e90bca182430385c501ce1da404d821f0226094c378873710420a6c150864d21ae43c473c962f2369208637884bf0092039c40388132aa219347ae473781ce2082378cedd03d23a0a129d13b03d23d32089c3071b52155c298829707b2044a10fc15f1aee0f2a089c0f303ae397404b409b83ae399c89f81e9040e3d5204ac5090c0e030c9e580990bd617a40e8809b0942025476580e104a63cd49b48f38812b074404c85e90bd6181c06193cb0a12026c250851f1396149428c85c5012a0c7c089815f1d1a3e546c48edf209644f2089c6f1102a213c42888cf10222314aa881131e5d02562f589cb1d2217a430483071b520a5c378821f02be359404a46f18d023b2210fc04901c2087a250c681221d026e28f85090c0e4f2c2f585e90c12171407387690942094c04d806102be3a547d68ee51f7a118c29e93eb2a45026e3b48e9101361a0476e409b80921da422f86f1105e12fc04d8ee50a7a3ef204dd68301361cdc428482fa27614f47a646f18ed2039c378882197960f64468873786564dfa129c51f0a3214942848607279617a430483071b5214c414b873702be35dc04ac54d2d6a02549f6825313c11cde74886f107b301241ec46f18d0244ea250c681227d081e10383068137039c04d428f90a25a0a089c463277e1292061c0990bd21a04147409b8136482a05bc159102a213c334883312aa3a3204dc32d12d902660e081d10c0e171404c8f970136044c05b87690392548410940b78186548405b41139f2e4f2c0898eaf20563de44aa88351072204441088d50942035c18f88ef2a06147c298855320f62f2c83e44a1aa5e1424957857d01e614c4a738f108227044c3b4903a822707dc071811283ef1da475d41138ed23aec7c18955106a20e440888212a5e527c2848325255e2dc40798f2081373f943b48fd281330744303809b0226075c250809903b207940f08e8f060e03cca9085570b0a36d429280968133128404c81db0ed207da250c1c92a422ada0fbc0c32a423bf2089c60703a2026c9e585c50226035c07080e7063e540c2c287371d4a14c42a9851f02123b1419a8ec282270744303809b2796171408981f70a1208ba0fbc4a103ee056440a8669909e214441988112712050a117d2af0afa03cc334822e81372d0404d81d31d25026e04d85c50de22554419884f02b22052089c5c5022612820fbc09910c207da250c73702b212844208ea4894312843b48ea88943056408484a11066213cabe47379d321da475041138c0e171443d81590226210c7b7882f12a9044e0ac85c51106117c08988850e6e3a3a442c88302b2044c74780f30b0a18dc140488382b2042425088351066204442794a1065a08f243dc09910c207dc284857d29b221ce3f687e3155d21860af8f610ed23daa04dcdbb0135210e0ac88418212050c417c833109e20563f6823c8ed73adc3b3c955246e54ba3b1c84f10a220cc408876114523f2c4aa8f728ec33a9c74f873f8212128239dcffd10a63e6239bd4d9060d1c8675b901b20fd1c2e8e993f88de7084c3b68bfc8de33e5c70f888503be17a414746d7860e4f247f5857c8d973bc478946b581c626fa357c17d11fd1a963dc96068c970af439d40c781be031a29cc1670a7112860ac84a08c43010c51c429985324dc2306c6550de50bee5f082fa8be3055c7d845bb82be) (ReplayFast.packedGroup 6 0x51a4a2b860501360254a3487110e06074404b40958f1a1e3cb0180950c71026e007870908a1025eb6b84e528ae1e1c9e59521148d0256388878d0f0e1c0c2fe81d103a65b5c61d8a4680eb003c38485e90fae12ca007c1cd001d00fe2609026801f074c0e0800f012e05240e885e90bca02543d480b700ea026c11280c92c46030c3b6916b1522375c84f90b507fe10143e88e1d007e2e92061d0830cfa41fa04dc09703a201d405b800f0bd617a42f2804d012a1ea4304860509ca08b4061857d0202380c0418eeb0dd60ae4a03809b0eda340a04dca15205641d47bc907f02c204ba03ac0b7001e025c0a485eb03a2179404a8605018a0894b1180c900ea117c74981d70f5213943b6916b1e061ef43e583ff080e10143c9809b05aa123c21c8e891a2a033ca4283bf22463ebc1b290d0819f3b5c89090cf03663eaa03ac0b7018a03240078097044a02e404b81d1012a1ea410384e511de003cb1181490bd617a42f281d70c12181436983db22d620543de87cb07fe101c20288550f26026c2478e89019e1d7c2508b3b052e36742368074819f110c17f91150fa210fa064c0f3255d031604a87a9001e075c04b85e903a202dc302804d0bca17ac11680c30afa139430481011c063bac041829705721bac0628e8908160c7c36983db0eca1db406487bd0f260f1c20384051e06033c17e8f46819f1db440a884f10361a040f88f56819318e432f96331ee21f7a062c6890191030ea6c83b9042e1e4a05bc0970bd617a42f2800f016e08b406181490a12075c31b80cf0455030e00780b7045a025c2f485e5012a1394062851f0a4a052431b80cf01861e4c3408e2281871e2c1e3809b0d72030c8b540d588c612fc25240cfa4a60e243c583c701361c1c1ad40c5812a139430286090f52003c04b85e50bd207442f580b7045a0c7c026810101060a5c37386eb0572144498181490272075c31b80c5040e128440a88551676032678285f4818b075c22f876d24a603143c98d231bde38c40d98d72818b102c369878b068a0f1c6f1835b290616dc9f496b909220d8419293fb23762c8c58c86f51655030ea6c92ff04bd02de0078097044a588c058c63722d5026eb17950e812f070400781d7012a1ea430285c503a2074c219809b045e025c05880b720fe3f4c7578f790a1a214c83d931d007d02de0eb87a90eda07a47ef8f7d10a64aec01f40b18b8a1ea421980971d26181440a884f10a220cc41480b101863f0c7b08ff3016e533c98e8fe6818725540a181091edd02de1b98e9881633a4c3d48433102a2144408884f106617143b68761016e36447dd8e7305720b5c1bb91ab016102de4aa88831ee502c63b68681203d026e3d481d10866074c0eb86090b8a142431b80970a3e0dd4219809709ca0c1c0798da90aa614c470182970572026c135814d01620cbc1d540b19d2210cc058919b12aa214c41a9557047d02c67ee83d91fb5026e04d80e101ce051c7528ec31d8a3a64083833481373a4440a8851102202c404d8ff907b23fea058c84f1066255433481468137026c74d83d91d39026e51486b51f81025e7498097102a214440887630eda02dc7e18a291d31025e74980971fbe40d43b58f7c812f1db413a8fd320561d9c757400f8382003c04b86090c0a026c31c87bd24dd026e3e0926e801f025c302800f255e15f407994d922b21ce4439843b03dd003e04b80950c121814272800f01360b64061804b0bc2179c04180b10f7a1f2c31783ff080e10148d580c50cea123c0e440c58ab20324aba40b18136030c04b86050161026e00781d31d2602543d481d10866025c304860509ca171404d87bd0f96101c2028ca110e6536455880c523560ddc3908815109e214441988110ec2033c782873a819f12e416f89551f150316a6c92ff04621bb4a17811b2465003e0e981d1012e02543d486090c0a139403c82970dd60ae41599407001e0b6406180b10f7a0ffc20291ab018a395c06740c58186179c17880d50a62536421d87ed01890356744843304ee04ca062ce891d2610cc0ee876d1462044c0938e7d08fa2f7a058c4870c71003e0e886050b8a07cc04d83ff080e101400785a70816112c285846a813718e4b1982808133233c2524097818a18240e08637012e36a404c85e9216e026c9fc4099818a182404b8da90132025427286ed0c5a18dc0e080b1216e07d42f085e70cea46243ab970704a2563204bc0c50a3e025427293cb03a23a4431b81c10a4a14243d4860900f20a5c15c93c10a62536404b85e90bd60f2c38b83b9060603540ed8dbf1aba37446868dcd1b86038c0b083d883b73a440ed815f02ca35a20edc1db03be367c6d58daf01ce0f620edcd291c4637cc16f848c812f025406293c129b214c414b851f09ca4f2c0e88e910c6e070429285090f5218242198097063e0a0418583d903ea179c0ed8f1b1fba07b481941db83b63c1c0f08fc883b7076c0ec8ef683eb1abc47a8dff03ca33f204bd3c100f254842ab85530bfa1e2404b41f3807e07a47e9824b20ea39bc83441e98eda141c7ef908d233241ba062c70b0132025427280c50c6e070485b80c30bc2179c8b581c98dda48a43ab8ae51a11031630480c523a649ba062c637038203146b741339a0604ca062c63700f203148b54127962e0f64089d05303b2405206ac281018b))) (q (q (ReplayFast.packedGroup 6 0x2c3a16ac2f516e90b46348874f0a550a4e3d3899e85031cbc8f742778d1e5b3a135c6e304d64bf2138c27123f509d627791cf2d4909be3cd808e84db2f4c22d801a84d72a34a1e426587420d1c20a95c084631e9c1a6895883e711ec8ab81f2827308c409c41a18f1a1e3c0d096028013037400440118e1200442b442318462447422c910084bf16ec7d28f7e84a73aac8b34251800a11cc87d424b80fe5002120d21d00fe11942c2423d8f1e5bdc1c3420798fa304c1f28b988293081c0a483e107d629da04ecab1013908b6116823c847f3f1478f421f8d0e087a116c355045908f61aa90b90cfa42ca0fbc4db260102be0fb80ae83f707ec4e989e5155d08e626f8e028463114c22790f8845f03fc9ea422d8d0619e485a422b8d063f7a10fc6832069085e80482f3004e562a109c38d19bd081e53c8aad07ca2a4a0fbca6107c60fbc54c40bb810e02ea0fac159047907be75681ef1d7507ce214922c83e31a3c3cd8c4083df1afc75a41e997f618045fa41df95f22bfc23e8af483bb1eec52141db8fc6306a0e4cb9b259a2e4a0a4ca9907ba2a120a3c3b31e1904e61379082825f0aa4370411f859600c208dc2c7236d044e0799688819f19ac92287dc812f0d9416f8ade80eb001426584bf1cc900ee03a862f0075025638881a10cbd00ee03a81d1039a070431b81d30226025c3c6807522ca1a5c3c3840511ba0ffc00280390c0e1814aae87090f1e1a6434d800f0bfe00ec0cf94d90fae025406784b50bd23a4ca3b811b0f52317ca35946d054a37dc35182351589046e34b87ad289a1b4ca8b403b823604bc6378b1b176a3344584803a822701d404b87092d7218dc1ff8112819f53643eb9503060e17a40338d44818b187c50d4075812e01d43849621018902de11d8aba80eb181c30280972aba45ac06785e90cce1c443c6878f0e0607440e08075023e02da067d16b2302025a062ca23033d029e02580510ac1025e04b83fb0676029a04bc0970292033c09c80c5029104e605381490676003c20083db2db658c409c87eb028d04e6302813918dd04be0e487e5182a190409741c98fca30420a4d16b012f025c05340b1881a3022053c0a707fe029c0588605001e58d40e480a70162003ca6c91fd02924a740ee81db0fd633245c0960f122621fc1fd88bd165907761ed8c99190a31842ec83fb26f1076e3f58cec82930524321864d19850526560863f1571029e05380b1029218140078c6f0c5e1814a6c8cb9185a46441ed8ccf09de18fc0ed8abb080a1dec5da41db8cd65b6c5b781e917e633541cf8bd2814f052431780b102921efca6c800f0bfe076cb43863b23560d140ee80a7190a330c5608b7508220f6cb3f88ad10fe23ac2038637117a4a6c58540a787b6077c0538411081e29c2053c0a7157229c4b0788472cfd077e55580a7084e2d7a0eecc1b186a2a5c61392770476243448d868b0c6e38820edd19129b20f6c33596b92c465b6c38087410816076c0ee81df16ea2ffc6758bd30742006c191963683bf0f6c20281ef03be0d341a48b8883df1b4c3d481ef0c7e07a20f7cb6b17da2ebc9328cc683d34a5c87c845d2105077e2c587ad25420e7c9c581df2c1e2dac5f68bd3198d077e3dd8911122e488437d967f12b22dec3d28b4883bb32146308b5f17c6583c4238f4483b7306c61a8c2718322d445e887b90b16583c34882830f4a244cb74887f171e4d242018af08293052406780b08293052405880c5801e0f6c0ed87eb07b6003c30294d90189076e60d8aab193232140c1864322f2452c5af41498c0a003c0a481c999ae06ce3f58c6e82930524b1c80b0829302c400783db02720f6c0a484010fd65b6c6218b8115ae301c00d8cf8829b536c423960e82931facb6d814798862e045e38c0719f20e845e9413998362d7c64281392c1e53646304139922e48847a28be28267500c57e412f981a4bc460b403b882600ea096c6e3287902c605883ff22d502c6058916b0c5e044a08dc7e5183632145558c5308561f4a089c407080a181400783db0bfe044c4bc85ff07b6003c3028405080e044c3f28c8518a6046c3e94113993633646228cef196e2f2459783490e620b14089812d0b0204bc70891631ca633da097c691115a14ac3a78b8282271e7c275858b0226184c9ce89c919ee11cc2948733280904b69368c088237046c209812788522d7a08dcc1b083a2d42089c6410c7e332a067c1c12c65031666b8b811592310c6648ced0592109c0c183c081871cac01d409d956a15b455c4095a2ca45148db9734801f003c04a8097880e0cea04ac3c90382003c0e68095067647cc1fd916b012e1f6c2f482d0812f10dc04ac095001e07340e081d122d61824b6d866b025a0cec8be82d7080246dc04b8b770cfa09b204bc7ed0fce1a243408e851cea2e8a04ac00f01fe38bc304856280eb5b5c31c400f801e02544b184e12796074404b807503821e343c7811f0c6e027205bc4e10e26160c36b8d96813b138438887130b0a032404dc09d1b2d025e007809512c6074404d81c109c21c4c8ec916b1a4e536436b40958382003c04a860528921394b768e030d2e1c24b8487a900ea0054a2496ed28ae020c14b800500721a5c0e881cd0c6e1014a338585290a1654a3f944f0eda15dca838d80812b070430280950c7258cc8b54095801e) (ReplayFast.packedGroup 6 0x744a4781cf1b9e0204008401580221a5c34e81d10f1e01d41c38ad50e0610740bd800508e61c4400a852f0ac61c0c3e6805323b227fa029c7030f9a476400bc7eb14a90056008869d03a201d434c943906ba0aec20e87a902f60014239801709c203fc2b189af1152014c00a85a3298602ac4e389f713da2694b868cf3050604fc7ce8d6081571c0c3e686990fd627444d68a4905065c3422b8dfc802f004434b869d03a21e3c03a838715aa1a64a1c8703083a1f343d4817b000a11cc34d80ab04aa0bec02994c3096a005c1298e610875005e20e87a90d321a7403a943903a2004411e82d702f61c0c3e686970f1e0e1c56a80ab04aa1a6c17d84b51032014c0628067000a11cca61862903aa369400b8437132607ecb9540c5883a1ea434c869d2872004415d817b1152051c056842b1489014e0e88703083a1f3400886970d3a1e3c03a838715aa02ac02981188157074420e806d0c16074a03ac011083a05ec8db401183a202ac3898703002201d42938305083a13843c786970d3a1f343d696ed200a0e0406281750b7a5974041860f07924f02062c78f07021c0c3e68dc10e260c146b389b917462b746d286330c5a0754b04895d172e2e6c0be868105d102ae0088633083a004403a85270f5207443898703060a07f438487cd02f613843c7860f01560e1c0dd916b07ae1f64b5c84368157107403a80110a4e1ea40e887130e060c140fe8697181e0cf43e6878f015606ec1eb81108157004403a8527083a1ea40e887130e060c140fe837d0d2e303c22f833d28f61f3428480ab0ed227fc6d2844e815734ac6ba8df51c121ad4170939f294901d60e8841d0f1e01d405583810d2e1a6421487ac815701d40088251083a1ea405580b503f902ae0e8800508e61e3c7f6838680eb074403a8dc10022001423987ad28ea3fb438187cd1ace2e8c3f38ba080eb01d4a28841d0f52258c34b81a3191901d6389870303a2514418087cd002209443c781bf07ae044422140538c7207440e980c503a90046389870303a2004402987ad291e0c043e6841d0d2e16f40dd81cf0c720df4607833d0d1201d4270857d22b2046203ac0050d2e3484a358e2b28d9014e20e81d10e061f3400887a9289a0014389878f0d2e1c0c34e85bd03760f5c0e78305200a0e040888de71c1e346416f81de80230c0c20e87ad01561384a3d94890e0607443e68005007211cc38887130f1e1a5c34c869b0afa03242099223291a014c18281fd070e0df4607833d08aa074c2d194c32d86004403a84650c3e005c6d38673015e000c11a833705ba0b8468741d38d3a1a6c31c8d5703a902ae18187ad0e06074400284730e261a5c055830503fa317c6078689067a34440d18afe8157107418187ad02f6258c384870303a21f343c6878f0d321a7434d83850c0a181c0e986391aae4564b019621096a17a48b18d27085602ac6924385883a0c0c38181d10f9a1a6434d96c308060e1434c841d0606258c38181d10e261a5c180930505f618a40d18cc519c233c4656855d19d10e1634c869b083a5b0c181870303a21f346d98da5070a100e8bf843e870b258c38187cd0e261e3c34686970d320c041c3930505f6068c6688cc519c233c467a8cad187a2efc57f938b0b121d343d187b506922302181c70303a21f3420e800508e61e3c34b87a909ca519c1c183031ace52145d094c3000645aa0e9c0050d2e289c508847d147d07460e881d2856f138434b86992dde5bb42c286331bf1074e15b87ad083a074c181c6970d3210a20e9c2b72e6a0adc3c78385083a13943898703289a512401d860f03a618d4181803b0e1245ac20487d700061f6421a8402856f070415b41a3800a11cc0d1946b0d4651b215bc41d0f520adc0bd86990d36114c270947b00760464b6185a314ea01d40e9863308ca03fc15d926b236d1196930800508e61c4c34b870300a60c0c62f84130192350408196931a0a357c6ac8d631ac234b4044845f05be222a229c41d0f520adc34c869b00765b0c0e98453057651ec215843b22ca18d48b7834288a710743d48703000a11cc38986970d320c0c4b18c5f28d651b43518cf128f610aa20ec4530f5d0df66e780050d2e107215bc00508e61e343c38697056e0df4315433d800a1a5c68c8de7067a3922029c0531b7a038c68544539bb21a5c34c97230f55114633884350cdd07f600284730e061a7415b9588822304440fe93071721113e22b8110888749d46e3443f885610ee8b5800319261fac67c442b9cc21a24b86442985725bba20ecdb71b8e342c7158ddc882701b40338584882317bc9844353a5760d4c7a9440382762aaa1e7c7c3079e38b210fc21f1cd50fb626a93c8801f003c00143d9a1021a0c83f43cb8f9a00ec3d743bf8bf601441df427b855609ea1dfc5f70f22352a1c4c5910bf10d6e84c838906b505762dd815c84bf03cc1df415d9f4a097c0ae8f5e878f0b7c13043c1878242cc26490a48783133426390a6877f154cacb432386462c921d5c6e322c10e361658d48871319ec33b909686ef01e46f44375995615b466143738b8e17321b0c57d22590d6e896868521350d565a59276866b15b4b38432f89de5a9485689130d061dc2185cc9305062d7a183c2f519090bfe3f087e3178d0bf623784ba85e716342c58c6685e30c945ac42ed936a)) (q (ReplayFast.packedGroup 6 0x2e8c3f38bc706462e821acc7ed17750cde2c584eb25e907ce1a687a103e50c168c98deb0ae10b8e0c19361108e38e2166c2dd25290b1e30280028523197400142698e9e0cda126c72d052107f6358837b060a07f45064141821a05040a7423386fe50da101d3eb240507be1bc8176837b211ca6d417b82f64874307419f8722056492841418bca05ca049c4e31c0501d62a78a8c804f01d41fd83f527ca1cf40c880270f8611b41668945049a0d640cf839b0fae07440a0407587ea009c16683fb27ca06441ac873d08da067c03a89cd01260504968814a81270fd401382cd07f64f940c883590e7a11b40cf943300ea146404941b19f6a0d8c89340a9a2520d8c7dc4093a41213f40c894cb045901d690482c707f618b41fa802f059a2514134824927ca064439e8027241256042368359033e09442378519016a06d4049851b0c6e0ad416b81bd040610cc73d8a1505c614242268675028217140d886ed08a60f0403a80a912da204c4158837046607bc7bd829d1eed07be0f78105212a52b484542339faa0a747e841ef800e17c49d683a30b4a423a03ace871d663a5c75c8eb100e906c60d8919f2bbe01944b684b511b23acc0f781311d69080e8db9208837b0fec90482cd128a0ad4ac14093a412046c1fd862d07ea11b41288027059a4f940c883590e7a067c237851b2412560428c8637128a0924273817d28660b5c1db81bd028219d431d840b07e2113c049845b0466080c1b18689200d080e5ca8b9b172e2ccc2c5820288b71a2480643f185ae0edc1f8844f88b6113c54743f183c208cc1f884790d123cf21f8c6891e8508ce119868923fd06f63408233086639c4372847b08f20fc47f88efb203e406445a829d037911ee344912688f30fc445989ee88df0fec0dd93e488db0fec1fa9209059a2514134802f016a11b49f486332b0a124a236d20907f60b344a282b501fe0d021fac3590c660fd21acc359032a4b821fac0b507f60b3499f894524120ad439e84d9058e0d0409b80fb2852075424483f4885f366c6a5840b085d11ae3d2846a83cf079c22383111a8d116e22d846d216e4a72236c03b270e0cea22dc45b058e489a22dc46d08de046ca6c87b3288a116c19d83fb08f242dc5558a8307d64a9a23cca85155a0e8472d446f876e10da236c7af0f560aec1da83770c9652f48a2446b8e9e0a0c36144658d123f82231c1830caa13bc8bb445b95321f9c54b4453a5fe1d5c745441d855e1072227c7e707f90a063da828080330fa4acd9279003111262f08002888745d49c38afe887f1f943f18c5288770ffc8ba442f82fa21aa215cc4b0fda32a2214c2c506920f8c709437586ea15d42b98c9e883b4aec5004411896e2dc2062c0c508221114224907488230314844845b20f110263a3893e88072c940018b26823f0b3c08f43e797ba1c9a1f0d30112e90f3e24f807a85eb1e843a982f487931a44b4643878d2223c4406432387c20fac5c74319817e21fc47593250eda0c62048c6d501210c1e37192b885eb10bc96e42d5860e0bd419182d4870b1ef4399823e85db26d456782ec87071c8c3988b2e86530ca45684381873224421bec13b15690da609f8be48687045492f89cd25a10cf637187aa866f1a4416491c8800b00142084317800a0f3a182c00521c90c0e0029654860300149f742ff800a58ba17dc0051f990ba60028db885c300144de42dd800a276215bc005230d09e600295e284ab00149374251800a47da11ec0050ac908d600291e283fb00142dc41fb800a4c220efc0052a250476002811c83a70014a854173800a05ca0e8c005269d073600293ec834700149fc41a1800a17b20cfc00523450606002871a82ef00143c94147800a1f0c94a89d92d7504c623184a4825704ec5644029805200bc281859c812b1e0c04a411986764d7c08d40c99f6a169489b40bb81b202ea062c45f206d02be324933281571e6c0c0409d8f4e241a04dc03b0dd102663cb895e812f1e6c67240958f46177a040c4c3233901ee32890ac80a70a8c095401581321fe2008c0ff09c2356a002c011000a071c389878f0d2e1c0c00a87cd036a072c1eb898500a60e0c81894b31ace26ec4d989c3131e26741a684210f2a0f9c3fa4053802a1c0c3e6800500ce014c00840758b4a13b2002c0750022071c00a869d0f1e0e0c34b81cb296609e46b3807b000a03f438187cd0f5a540c15b94d905fe067a03dc7af00eb004400280fd002a1c0c0bb87cd0e120da41214005802a3694008807b036a071c0e58251000a00343d68011002a1c0c4a9932f0f9a182c03a81a10c71001600881c70396020434e87130e060c1434b878f070609e400287cd022102063898703060a1e3c34b87a903fa1f34607838702220cf203dc07b0f5d00163c783832966094400284731c1e35b46f38d192e3a025c714407b8f560044b93807b002a1c0c3e6800508e61e343c781b5038e572c0e582510c72580c75180758f0e08541088a4680a71c241b48ea2802b0734008c0112e6a0054a4781d100220aec02980ff039e373c19c4053802a00142398fed002a06eca4781d100220aec3888713039e373c0298131144a026c1a1405383a20054a47841d0b7a1c0c3e681cf1b9e18e4389878f03760f5c0bd8011237a5974029825502320bec18b8095015e02747204053802a) (q (ReplayFast.packedGroup 6 0xee600c916513f50e6e65b858b06f61e742758abd0d4219dc047438d8b1611f42d781630b510dee5db837b175a1a7c5e092f10cfa00721bdc679176e4e745d64379858a0d2423e843d1dc6249c49184412c550d8e2c582c506920f0c45787fd0c310cde31a80198032163c0c8833685e70cdc00c82f32c2a336219bc01905e6066c6378abb0316336420f88e50ffa0cdcb348362866f161c0fd43298b1e18dc0be83368317507c09d968e80330bcc00c897919b10066179916507fe31bc5da8b1b23222dbc19d917503162fcc668839f068e0062179d16505e61fb421d8c6a85e30ca41788af885e71f8c0cd87ed15f231cc179871f0d1e2d643a482c30a560d8e31b826c85e72be438f868f0f721ef448282f31542464419d8b590e920b0c192836318b215cc277894126490d8e55094d918ce0c0c5ec813f17d21a1c7e942f392265afc62c863f09de47f4179861281930324619436186c21fb4994436185de306a1abc7ed18590d065a887ed169d0b2e1658f1486731d642564337a6ea185c275826c86474e7433c801c85c314c431f8360859f10fc62b4273887e32da136cc490fda329a0cdcc690fda333a080c19b0201032e25880ca84ab05c40e6412d88b218c200bc0170259043e00b810e8487005c2174027802e009a014c0170051004600b80108457005c4004207802e2e120e6c01719cd003600b800c8363005c4c641ad802e36820d3c0171b35029e00b85b28107005c6c94073802e13d2036c0171af101ae00b8d5a80d3005c6a94067802e483a028c0171a95013e00b8d3a809b005c69c404b802e1672018c0172351008e00b80308043005c041401f803e1a1c115401f88ca407200ec729066d005e00e84130c6e476400b89fe803b007400f87ed0fc6282a00fcadb14b10076011801d003e28741398986803f007c3f689e70cda260200fc051009615843f689e6803b01a403381d704860134034806703ae090c010801f003a276c50e89ff014e198433381ad1466060c3f5821f14aa18d46d9404d83ae0084034806700960134035806d23b20d0416c862f1755008e01191d90e8e00840e6896b0fda275c4fb87bb0d2218dc4f189a50e4613a416486ff229e1ffc49596e5138d008e011802112d6019c027804b00d629144ed89ff0fd6295431b8a1113560d042b68ec108ae09b44e74023804627fc3f5919114a9008e8c891d880430b3c12a81cd004206c40118073034e25f20d8c069009e013403583d322a2081c1da898b1d79008e01082cf039a25ac0258023130601cc50c80bf0ae63d22011c021059e09540e68067009e01ac14190eb0eda0d0486e4021859e09540e6896b003e00740108023148a26ac14181b100e658b2167c25512d601a4033804f00d610d41a082cf148a26ac4c389ff0506090c3f5823b14aa41a41ff845520d90b3e035843512d60144025806d23b20ffc31787cd22ea1c0457386ed0fae19c43d581df251909564e787ed138d073612a81cd139e10544ff41cd84aa0734167841b085a271a167c40b0fb21c3c167897f082a260212ac40b039a26ac3ec870f04aa25f4167d65323b1095620589ab00e6069e4d38573034d07360e6825513b507363f381cc84e719b405341cd839a27744d0804f009652dc8c883e70896275a0e6c255039a26b421089d0839b102c4b5806b00da1f6438086350f9a073400792e884ab26ac20789fe840f019c0359151067106c6028804f009606c20fbc2c305a10736b228021004645d4203863704e506c679290e90a6e43aa0d3c06900ce012c02681d704860c120c6c63f237105263d286c48223165c3e0897481971d64afd938f09ca47e415981492cce05c404181110c0a032c2bd8da928164fdc1dc84ab0a0207340d18177025a00c41ab85468197157c065871504a905269c791f905661d640d387a90fae06346d48a2b0291069e2f29286831b157c3828149879645aa096cd7102ed047e36a826e822312c497e410f8e7a0604167838c8193069c31e8c3481531e7cb00407f8c5a45ac087807f019213fc191836306f20e6c62a8ba3069228143dd81110f8218a4330875b18e2536400182070b12180405480290c4a167c0fb814f023e1bf4647847d121e44e42eb901681530c8c1cd8363019218a463883791746043ca6c82070c02000c330807f0326065c0a481370c920904054410f819245aca6c832306c603248b5862909fe1984b62953b073631c43ad837906f6315450281110f82000c10383bb0c02192489a814908fa064c3318c8f0052167c08f86fc819315f48b5832306c60de4087837b0736315408887c10c5231c41e081490c9a04b41dd80c9031a31c45d1913708fa323ca1e82e10f5206c2064d41522822ef4a9d91bd01910eee0018c05040d04b6191836306f20e6c1bd857d22d618a4638810f0e8e315439187bb0cba187c00182070c024bdc7349059191e0eec096847322d90f06191839b06c618a4638857d22d60de4087874718aa1c8c1bd8a050f76064c332802916c20b2413b8c8f078204b6088916b0646043c1cd8c55287a04b43698c950d8258cc10343c186460d8c3148c550f7611cca9d95db22da505472f8e691cda172c103439b86460d8c3f6837886f72df41ee8b3686f32f1c1ee8c9886c70c8c15f8c4286471fac19183e518360c8c1f282ee8647) (ReplayFast.packedGroup 6 0x389c1038d251c8e37ec2688047019a002c6a18157811a1fba033c4db009e383402a86950d2605b46be820501fa0a5c6d18067123a4c3c8ee80250206045c6b58035029e389c1038d251c8e37ec2688047019a350c06e808d2305053e6b580250d221a3c0a78e470572024c6f28dfb06ca4ecc18780cd1a85053e01285c51a021a4c34884d1030a24d446784a5047a38ea033c2051b460a5c0b6804f1c1a1a54348820f041a38cc6a180dd062208dc40f886911a60a1c6fd82b10472389c0c28e46809f1a54348804f09b603fc0338e2702ae37140b68d7d00d2099c14b82b51c8e37ec6f2814f1c86061449a893710ca217414481b9071635ac719820f23b9053e6be82b51bca053c9908333041e3e246b58e330b4611142964157809e019c7138157066635ac3438e4304aa3e7c14b82b51b46057c6f24157809e053c3438e42829f05c412a8069052e0ad472382471bc9019e15d8202809f013c6e28e3f00ce1a147214067809e37140b38e271c7e34040b884dd029e391c15e8f0f00ce350c07b8d1706021a4c2e285e90bd6391471d88b7104a54aa0a7c17101d2015434a86930556133c1218de5056a008445280f71a86345c02180330d5a021c0ab87ef0206053a121c2ab006e055c7cf83331b4635ac0afc2f90371013e0b38e270d221a3c1218e4309ba0034027815f1c8e09ec15a8dfb1bca091c9908333041e08346b58e331a860d9418993b2848f00dc348868f00c2055c2b388d6848703ec0b681671c4e38fc02a84cd0486099c0108dfb052e0af415a80471c8e37940c28037127624640328a4101be345c1428d42848713340b686930d22137c2698e471c76061449a88cf094a14d42e295311c89059e71f8d010d261a440b782bb02ce26bc7d484dd1c76090c6e2820505d2368c71982dd007e08346a142438486390a0b3ce3f01f603c46e28d43048e059c721424782de340434986910cfe391454594f90bd208a46d1814f1c6600fc0168e3b27e25b0a121c6851c7d080e26d80ff135d0776264816883731a54347836504c50616348868f0556134436e41698d261a3c2d2848282cf38fc07d81658d0a37120b1c4e10c1d057e157804e82af17ac71d804900aa0184262954682ab03a40738e3f1c1a0abc0e641418d1238fa030c6930d2217142f58e3b098a129202fc29b053e38340068e4680b31a4c3478483090a0fcc25e85090d8e38fa02bc67f1c89015602a8dc502b236140af8d6b021a059471381671c8601840aa8d010d261a44347833302824e942e285a30b7e38eca6f8e3680ab01541028d8502ae06bc6b5405580b201843498da300aa389c0b4816102b6390c6b58d850df247741998e4503ae08342e285eb1a8638ec29e820280ab368c0e38d6b02ae36140b18e43020e015c02a86950d2606e468b80f500be24d43f7808d1a8608340c2405f8f52391c030805f0d221a3c36e41b99b46071c6b581631c861ea4723810700ae0154030805f0d2a1a4c348868f01121fc449b86dc830f1a54347835d06fe061a0c4c1c31a2d061e1318de4830b03340129246808301047f54095861204fc32c849f012904961a882428247109c277865503065b643bf87730ef21e04aee40bba2d618dc00e40a58f722712051c8f11811023e3dc84ef0811007600e91650c2218e200ec08f06f61e7434f868f0f7200744fd858b0146285c5098b13184a1cac12e834907c60b140c48187253e5b5417382a9024602ec052812510260dbc5a38869112222340c292550b022164355940308ea1fcc4058395061a096a0c3c3e306920974369879d10ea223c93d836a82470b141f1834904ba1cac2c5879d100e1fe44098865049a048c12c82e710ea21c4466888f03ba16041b583c32806061c1c781b90636096c355824708ea1fba12dc6bd0515096605d80a4849b0b141f1834904ba1cac3ce8b471b92061c05241898db232da05dc3e3011213cc1b140a38d3e00744fd837b0f3a02ac051401d803a022a055c25d012f1ca404b40a3963a0c8c33e939c813f097421e8bcf125205f447188fb0155022e62b87ed196d00761bd879d0c22007458e82f318e6336c12e83ef268e25bc4478a02803b1ca41bd801d07362c1a00ec729011e0dec1dd808b003a025c23e872909d60d9c2d788f911c2377c287408b9336266423e872909d61e7434f95bd179e393c489891104b6134447088f70a2a143c1c680e510062044051808b0eba5bd200ec3bb06f6023c39480971332266c1268b3107fe11f42c5872909d61e7434f868f0f72007428a88df11b623dc48685af0b5245541af863b06e62c8424a8ecf039619ec84a401d82fa26644cd824d16620ffc23e872909d61e7434f868f0f72027c0c4801d0a1e17fc46f88db11ee24342d7915502420d7c31d81d506e62c841df8495149a190c8f380bb1e810626044825b04b205f423e858b0e5213ac1db879d0d1e1ee426780e50146204c40788bf100e20fc1d38125071a23cc47e890d112645541b6834506960f5c3f981890582119c3298655127e1aec253424d88fa1ca4275879d07d61f24126897112de495447088f711ce1454ab4838d04b6022426780e524990eee394837b0737097404b408f811e0e6c3f68c568773194c30d408f87360dec3ce84eb077215d404743b98736184434f83b90fce336a1cdc39b19b1))))) (q (q (q (ReplayFast.packedGroup 6 0x19414b80151c86016c6b58175118a073471f80491a8622942728e471c7a0a946fd92bb1bc9012600a8e4300b635ac0ba88c71026230c467803900be38ec02480f7113e345a02fc6930d22019a02dc0391172004c6e280151c86230c41988cf0002361402280550d2a1a4c34881050fde016c032805f00b2350c70680871a2e03dc0308e27002201ac71f84d71c76019e29b84a280c30a8c14e8de5236637ea02dc0131b8a22e441888cb10c600046c2805b01ce03840748e0d1a2e38fc00880071c4e0d740dc8527042e379202fc0011b0a015c4aa85c5295620c4022805500ca0164706805f1c66302c6d1849d29f60d741d185a302f6389a02fc0f100023614a55810504260e4c7138dfb1a3e4aec72382a51bc9016615382a91c4e1ea4723405780023614022805503b207840f18da31a8638cc6058e0d01ce019414d82a9054237ec7238de504923d4a00ac0131b8a22e441880011b0a00546b581050b4a04a2027c5d101a9010e07081b71a2d005601c88c30026371400a80258376368a00ac8330002361402286950d261cfc08485390ba21fbc7228e3b010a02340448d431a2e156c07680d08027230c01c80250026390c2d280151ad5004e465886d008e231c40988b9118600e40008d85008a015434a8693008638fc00980d701f603bc07a80651c1a350c68b805f054e0a84a7080871bf6389c6f282d70fde08cc0828d6a8027010c71f8179119621b402388c3119e00e40008d850d261a440248e3b2a36128c72285310a6e004c48a8d42809322e446580011b0a011402a86910d1e135c454829700ca037c0758d431c1a3c3c2b38e46808705e4465886d008e00942d188c3119e24640008d850d221a3c07e84e100423e2414b85c50dba03547238e3b0456380c02140478002361434884c9098e132c25f8e431c7e391c71d817901fa024c1158043835600fe6fd8e2705323792012c8b9106200046c28025275a35aa012c8c3007200560008d85008a1a5434981c3035e345c6d1808902121fba009c0011b0a011434a8693041608546d18d430212055a000c0150002071c6b54001802a08146d1816d000238dc01c86950d26041c01281d7041a350c021808d0fde1fc4461881d03ba390c02c85a300263e240b184d71c7e53b471d4013800238dc3498039002a08146d18107004a08346a180430d2a02343f788c303ba390c00988d90d2217142f580d51c75009600a82051b46041c0008e3700aa1a4448e85c5004a234406a8e3b0bd6390c2d293c503b9009600a82051b46041c0008e3700721a5434988c503ba390c2f58e3b00921fc404481cb1a2d00560008e3700721a543498dc5002a075c01f8d6b004a39141138229043a350c7198da30086036c04681072d521fbc3f8884f103a570c20794be807f00540eb8dc5000238dc68086930d221a3c08683330b8a009472285e9044e08a410e85ef0be6390c6a18e331b4638ec26480db011a04c446888bf118a207c241859929e2168c7068dfb237a05cc20e40258d02371200acdc523ba35ac0008e370d22005472184c90cf616940b48e45118622e4467883129f604a46d18103240a41442e281311c750056545800a8003000471f8015004a3714342867f1c862a2c7224025802a247498781171a02166c0bb4015802a390c0008e3f004a39141088164804b000471f80150cee390a00ac025002a368a012c1d7000238fc0278e0d0d2653e408a86f71f3e086472293a51c6617146a18e3b062254ac41289a8802b00546e280011c7e0094046803e804b00546e280011c7e009401fcd43044e015a012c0011c7e013c70680550cfe079c72282291c6500560eb80011c7e013c70686950d261a44102820f042208346d18e331c8a350c01f83110086023471d80c7274a2074081810d0fe200d46b54001809e383468084db0002390c00a8dc51afa081414b8da30346075c107820d1c66350c18880dd011a030440f88bf10be21a40238dfb05620ab41598e271bca391c0dc8061066635aa00ac0011c8634040d1804f1c1a039c0008e4302e2136c0eb8015066648043078d6b1b46168c70c40158002390c2f4800b8d023912000c4db009e383402a80671b8a002c066800123ba35ac0a5816f1c4e009415380e70092130c00a88090b8a20b43008153020604a200ac6930d22130c00a414ba3ba008492f80f903a9033601a80331ad6345c0b580f9004100060008e4709a2013c70682a900ce37140af80248003019c6e2804f1c1a34040a580011bf6033471d814f02be0a9c1508e271bca05bc17d8300829f340401a8037029e35ac6f2802f03fa11fa0afc04903ae039c02a86930d2220243fc8855119e12942e285cb066639146b582291c66111cae1414f806e00cc6f283271a2d033623485510a420332000c29b0001052e033814b1b890336a9f86c9049e15240c040478d2a1a44066400b809e38340338dc500f201f414b800b008e391c0498dfb0002052e26180259c7611a49ca8024819b0a1c186830f1c6608946a1404783ae0a5c073805509a200046fd82b11c4e11640c288d329dd00060eb80e700aa00046a18227004b19ec7224001808e1a54348830f050e219443487f9103e0004060400b852e01f403c80671b8a136c0278e0d0d2a1a4c92f814b02a247746d180250206045c6b5814f006a) (ReplayFast.packedGroup 6 0x940048d170a4603e402785b5092e00846f2802d29d256dc16b934b04c24dec0244009800e38dc00985bf02ea010c26d80011b0a0154347800d0012383400880ff00d2073413382b5006e389c7238dfb1bca219c43684c50722217441d8e3b298e56641ae85c5026e040c0a24009801a001c71b80130086002472384c52ae238ea004c025002605d40038e370086136c34a868f007e208c004802100920ae44338de510ba0f1a01fc00d00ba00940038e37002616fc018804309b600046c280450d2a1a4c4368863009203f40798dc51a86002c043803f109e002440f87f3020656dc0c38e2708b207d2004c013004a010c07e8dc5001238ec00580f31a86001c71b8d012a462dc429e830f1c8a37ec3db85e1087205da01fc043000e38dc26d8025002621b402480f31a86021c07e8dc50016218c2df80310002361402286950d26206c3f78b7102060c3cadb8dfb030e3cfa006c025002600c40038e370086136c0008d85008a01543498691001a233c43280371c1a038c4028919007e391c02480fd1b8a002471d8047094900fe01286910d1e015a01bc01302ea001c71b804309b600046c28691002203fc0e68267056a00fa006c025002600c40008d85008a0154348868f126a1fe407080e31b8a383400686dd1c8d00960038e37002616fc0ba8043052e073470682a705520a847138e471bca1ac451e40138086001c71b80011b0a390c01994c11c76130c00981c711b2371441e873f004900ce2e28043000e38dc00080331b0900c60038e37006a35ac2e080308067173c2e88e4500ea38ea018c0071c6e010c01a8d6b006e37940198d17009e03e42918691132a136c669849700621dda027c0f909b605d42df8cd30041011e2e287b68087010c0a08dc48087001c71b80471c86137471f80011b0a011402a86950d2605e40da8da30212072c68b803301ca02243f887ef104e203c0218d4301de008414b804f100635ac260952f272e471c71d40438002361408481ed0085013e3498695000236140da8da30212072c68b8033008a02243f888671c7e03940038e37008e390c26e805500f20a5c4018049099e391a023c6831c7d010e06f80071c6e00046c2804500aa1a5434987f1002a20d42988537028638ec2e28a8c802b1a543498f4e80271a4c34885d10949001e349868f000e004c72184c903ba12046b580430026390c00381dd1ad600046c286910376368c08481c71b8a002c01c80151c7500e6a688bb3009d005600a80070026390c0ee8d6b0d261a3c26484810a12071c6e2800b000236140dd8da3021200e402280550d2a0cfc26a83ed1a8615fc68b8209011a03fc3f887ef1c1a2074401880f03d60c845b84015800e004c72181dd1ad61a4c34784c9090214240e38dc5001600046c281bb1b4604243488531010238ec19f854f1a8639142e7932a8027001c349868f002a38fc270805b1b8a004c24085090d8d004e00a8e3f09c2016c6e2817901fa008414b80131ad6132c25f80471c8e38ec433822b0356217471381b91bc9016e00a8e3f00b6002e000800b1b09016e00a8e3f007200046c2804500aa1a3c02d8e27002238343d480e71c8e1da4265812e80b7005471f80070d261a3c02f8d1700b6142424084cb1c8e018422c82231c190186349868f000e017c68b805b0a12120425f8e3b002a38fc0098d6b00023614082968310a2551412f8d4280b7038400a8e3f000236140098d6b020a00e402d84cb097e391c71d822f067e38346a184592a8a0a3a02fc0151c7e13849e5405b800236140228055025a016c70682ab045e391a02dc0011b0a011422e8f62802b001c349868f098e12042868d1703961a246e24013800e00e4349868f0026391c2658481038e371400a8e27008600046c2804500aa1a4434780111c1a0aa407380651276015e3b486da802b071c6e286930d1e001c0098e47099612040ba80390002361434882ab00b6383400a8e3f09c203fc0e68267056a37ec6f282990dba24ec437401382ea001c01c86930d1e139400984810a12015c71f80691c1a1ea4713805b0d8e371202dc2a70002361407384592a0e009202bc68f0d26001c00980150901010e71f80158a1a073c68b401382ea1a543478063098e12fc71f8e3b00d238340048dc5008e03f443381ab10ba379413082df031100260008d850012002e0ec81e103ca368c6a192cf1c8900260048d4301e62644005400982ea01a470684e50002361400981b11c06389c0048dfa80271a5434880f91a2e004c6fd830f08220a1a009c3310a9e002a003c0390002361446588c3118a22e4436881b10a220c40098dc5002a12f4031805d0992131c26584bf1c8638fc7238e3b008638340038d6b009203cc07c8d431a2e07845b89523061e14c41988dfa800f20cc0008d85008a1a543498105000e1fbc0eb81e1010a28d46a140498002361434a869102ea06c47018e27269a37ea003c0011b0a52ac00395c307421ea47134043802a12fc71d84cb1c8e131c71f84bd0026230c40d800101fe51149e5825f232a14c468b8d430d96548a00ac0131b8a230c41988b9007200046c280151c86015c02d8d6b02ea012407380e902aa010c7068e3f1bf6368c008819f1c4d012601c88b9002a390c0008d85008a0154032804900b23832024c0011b0a011402a88b90072)) (q (ReplayFast.packedGroup 6 0x102c3be40bba2ca2c0c348804522ea003c31b8af50c5e2bf41a481c123222bdc2be863f0aba0d5410f822d15f61e940c1866b14bd0226022862f06ba459431b80d1058a02241368c4d18a6314421487250d221d0c03380a52d7e311a044c2c5069201148ba83db06ba459431b80d1232202ec02a80672d7e15f419d808918de033400780c50d0e0f62044c0450c6e0f6c1a482c500aa019cb5f857d04a613ac398879f0112324c5af8c610d221d3c052408987b601148c8800f16d21ebc3d5839f0da602246e986871cd102ee1a487bb008a45d41ff83db0c5e0d748b2863701a2320c0cd8c850d221d0c3cf8575001e1ebc3d5839f0da602242748c5b29b2010c63a840b015222ac06040898e620b141a487bb2cda453c42b8891129e238c1b5876f05be144a022c62f0c6e02ec64280d50196022402280670cae3234629825d2d8e4e0a06ac0e70111032e044916501c6032c070808881a31ccc06840cb8c6a032a068c0e52a760eaa065c04500ce022405d8c6f085203aa05dc7e301130114033916506ba2c1c3178c890c6a31cc044842901bd011602280d901c2011631a80bb019602ec02287e30c6e03a462940bb8c6a326c06a835d22ca022402280db18ca394c64b80d118e6162c3cf8b070e4a0b141a487bb09d60f245f34045a2ca0d740778b07183e18bc05d863719122f9c19b804516c6315c64d87b9068e1e7c2c5808905861d241c184eb1dd20f24a9d92fd192d03be07880e10c8203ac07740f181c219040ed80f304ba1844078833681e718448b28aef0c6e0cdc57a9259160503c6b6387e3271903be60b862f0c6e3204039833716ba0bd462740ed8fc63232075c43b03b503a61db87e3008e1f4a073d16501c5039637186cf286e4782071c7e3160503863f1862f1909037e21d8c1e81b7459458383e318e6162c3dc879f2c1e244c488887701b6325c4788be681b72c1c3718c9b23c206945b140d98c5e322206bc62f066d035631b8c5681a31d043a18e0b192d03361788c6e81971f8c63740c78ae6265a01ec03d28050316129857d21fe003c88940c18266305205dc1911bd902063dc808081670cec080409d9752308c65680c3161d024e5da8b1b19a2030c616408f818a019a046c747011e015a044c0bb192101f6a118cae80971fb4674402d8f460f3a015c15102a601f4016802b051a012a043c087115a244c231408785920c62042c7fb10b502061a684230b1a45c41dc858d2c9d00d61858be2804300841da84bd06ba00d203cc37102ed01de6168bb516362aec4848c2d176a0f8c58d405589d6015203acc390c7e30aa039cc030fda2f7a024c351240e1f0c1eb93e50e3201240bb406b86d231f2022c5a30c4e0cda01ac045006a361a033c06715550026347800880cf019c85b40698b220ada033c63500cb01a403a8aaf00ce1ccc0328a9d22ca298c3988aa122ea5914555862f07fe003c53c8aa515261eac3cf83490f72162c27582c50dc62aa43488743251e02943d1806a80cf01cc03340758fc62aaa039caa722ca298c0328a9d154201cc494843d14f259143178aab0e023944552407380ca2a7455088e311f65a4496b806b953e53645514069955a1f9c555406790e62aaa032c0b31555018e2c492c7093e180490c406199de02ec67b405f87c2125a02ec05d198618f465e405d8c8a18fc66e401d803a32c202dc68f0f3a0d1c44a40599922322463992f118ad015e4a6876e80ab485c423937c809f127c3d1800c80971b44a1586cc8093187402540479836049c64d40438fb619b4b21403f8816030a01bc4e90f760b2494d8755128100ce3dd82308063108c171402f8f12043a012c02f0671005603980268027032ca094011a71e47e415984b101961d642b4828d249e01dca64400d8c7e0cba005c7b9013900263dc8274800f33b4621860d1991000602180071c6e136c008800b1b8a147c07e857f0a6200347218033000236140048d6b020a00c402286950d261a440e58d17002638ec25488d10fe202240da8da28027010c2a780251c8900460008d85001235ac082800d1c8600cc3ba8835000e38dc02184db0d22004429880811c76153c722802528b2345a008c6930d2a00046c280091ad6041401880450fe2001c71b804309b63f6468b80871a86147cab5400d808600340088d43000e38dc28f8112801b010c0088d43007e38ec0068d17000236140048d6b020a00c402286950d261a4429885551c8a175425488d111b21fc441e808912aa368c0eb818e802300fc71d800d1a2e00046c280091ad604140188043000e38dc02286950d261a4406c80870fee1fc443688d1002214c400a84a90026128c005813f1c8e018c6e2828902f203f411c8dfa80231a4c34a80011b0a00246b58105006201140068d17010e1fc441a881d0fde00fc71d804300aa00dc023895529562dc424d862104fe37ec95d8de500b20a8c70680111c4d011e02180011b0a00c40048d6b020a003468b80450d261a5404387f31026002c6e28ad32a0900de0008d85001235ac0828031008a003468b808701b2010c00a800b006d00fe0038e372ae2010a01bc2211b8900960008d85001235ac08280310086011429885531a86036404381f90029004e3498691098a128a006c043000e516c71b4009800e38dc02184db0d2a1a3c00981750b7e) (q (ReplayFast.packedGroup 6 0x4065926d06ad032e8b280c98fda2c6a000d1650192000457540c98c5e00645e6400180b2030c01e863704da032496689172442244c1ef87ed00023362064d2cd122e4884317801922ca2b845c6926d170d01f61ef82c52429012e31a826c80035afc3178019080a5914000871d2b3a30b465c82c5239a30045a2403d8c6e00f4317804b0c5e031403e80c906b21fb43178c352c2a062c56040c98c5e031431a819b01921fb465540c98d1e17148b2862f0c0216243cd86a10da61eac00184032bd62ffa03ec35d0c5e00f48b280c500fa032c317803f00ae032461a831b16e903268b2862f07fe0cec16a9558818b18bc3f68cee807b4594317869f018a0edc064803d00ba2c9a01ec62f018a032434f9165007a032e3f68b2481931ccc317964506b1031631787ed22ea0ffc61a40c38fca0162058d1630143459406840598c6e18bc0058059173618f431a8b970c0217145c981c925e2244c5ce88e10016459456e8b930e6218bc5cd84eb174215d428784730709016620291750c6a030c3dc863722ca18bc02c8c6f00322be4635826d18224b3427582c51226145c3a2874718e63164b5f806500622f6202cc40522ea18d4061863d0c6e18bc30080a1059e016497880ec81431804b22871d080a45d431a80c30b1a18f431b85c522ca4c540628aff13e227d46468c4f0aea000c96684eb12ca244c488890d01422f7c470922512361e9c28785db17d21a2c23b815900ce482cb5f832b0afa02c2062c5c522ca1a3c9ce879b18a62bd400187ab0da62f540628067086a5afc6068253188e0bb4162808c818b2fa4ae98901181a47b419440c38c6e10142e2862f033631343008589190a1f8c644800322ea320497286a081831e744a440bb80162e82058c33b222502a63f68272814b002c5d240338b121e6c01940358fca002a00dc7e70fd61f8464d80098fce1fac1db87b50f8a2f8c4fc923b0842318401a929d00122e843cc83e526ee22b445588af10fe24bc3fe801b19264bfcb6d866518f65a9464240358fce1fac1db923b18c22f8c1a681d7017e10dc9148c930612258463d9631190900263f387eb076e48ec630875517c60b243e2929d006a4bfcb6d866518f632143d396a5001a245c24c922125fa3d1464687c7001100d61ae87e70fd60edc91d8c610eaa2f8c210834d05921ed464980350f4a029436987ad073e0e5c5e988990f8e21fc49795e5063a14ec0a440a588420d343f582c90e9e4fec90f924308d60a0c940815b054e0ebc0848933113a1ffc40d8833107e0c740a180dd24062ca414a401b912e0d243a782c905061e945e9801b268a4a040a49235063a59bc15383a5021603742e984c525a90246322895680bb18dc01f805d0c6a18bc00582d70fda1f942788cb719b22b64058858b0f3e1cc416283e9077a22b445588af0b0221dc47b87fd11760b948aa86790d0249742d6405d807e002c3f68579001500fe01e8637007e015c61e805718460d04161873105ae002c1ae86350c5e30b40688c351832011402a8c2729b2032202bc7ed00150156398834105861fb46168c350f7213acb2d915480871fb461e403f80160ffc8ba93150f9a10d438087ed158a04ec3eb403d8c6e002c3f682c50692002c1f482d7007a00fc39880550c6a13ac3dd83b700160d74021807719a25afc0688cb916de3354af288ad29b5010e1a4835d0f3e010c56280d1158e1a440228ab929b25c3c55f40458d221d34052404380165afc0218cc5029a2de2021d6bf0c22002c1ae873322ea034402191551226245c91094db16d61a945bd40438c76026c02e403f807a18440058635194e10a455a96bf207a06f45b3403d8c5e32ac39882c506921eec16b800b06ba18d43178ce903360344675803d29b62dd201ec8ad115602a466e94d92c16330a005c635008a459402b800b007a022404894d92c4a010c01f8afc8123015c01e80890c6e45943178afd189a066c5f88c5a807b002c02b80450c6e45940488aff18d6313c16284290e62019cb5f8c5d16ba18fc93b8913122e0b44910803d1915024600583490f76011431b91650d1e0244adf809f058a0f8c395825d0186451c205941d127d027e57a8af9149a2bda048c6110016011431b916529b248ac021863b0816030c57a939d15f1002e02b80450c6e4594048800b15fe2bd457c8a4d273a56d457b40918c5e0d748b2805700fa18dca058089013e2824048916505a9027e8b2833a8123430c3178c4d08fa066a044c62f1901002e02b80450c6e4594048809f25fe48a431d840b001631ac6468c4f22aa1c942ba891316ba3d1c43f89250e921dbc1d689468017011431b80570122027c914840b25fe18ec347879d0e5602241368c0d086a2d544da8bd500ce0b0c1a38533188e5364215860100150226022863700ae024404f92ff0c761844044939d0031027e6288c6d0156322a048c7b900ae18dc04f826d189e1e7c2c58b5518a602445ea409f8f72184402b804523221cc4275808907fe006404f8b5d0f3e162c03982c3191a1d241c34089982e02ac6084057808a18dc8b2835d01a245d431783ff0112306c60a8aef181a30643928575001e1ee427583410e861eac16183250da6558402b4089808a45d41ed862f06ba459431b80d10692022457c8b0115fa02eca6c922b2d7e010c57d863b00ce) (ReplayFast.packedGroup 6 0x66c27783df004200c401d862f033618dc8c8801922ca15f411681c10cd6087c03b818300ae29f2018c62f0032459498a91750fda102c04940218c6e09b42b691910c5e066c20282e10afa1fb433580b7212d002e00e8005000218d4005862f172e066c00c8c1118ce31cc31b826d2c8a1c045ec96b90062019a00ec0050fc61f949c140058c6e008400280010c5e007466e8c35006a536427840358c5e32141ef8cab06ea15f401a91650c5e13c48c8833b21fe41fc01d83a8806b18bc64283df09e2117c8c89097080a2eec1bc803e803b001401080010c5e00f4196800b18ea313460a8b9b0f760b14202801d006a316ca32917519010076317832d003900f600280010c5e00f43f68c75003b536400e403d800a00843178035007a1fb462640358c5e1d1c01a403d8afa18bc8b2833b007a1fb40058c1517360b14202804322ea022201ec62f006b1fb462d4021800a0004010803d0069010e398856f1c3609da01ed1650c5e0cec16a91910fda3374a6c91fd06ea15f4560823b20fd00d68b285a300420cec002862f05aa00040058c75189a32145ad8b9b29b215d41618749008615f462d80891c365192010c0050c5e008400287e501890086642801d8fc63222002c047003a00d402284eb000a008464b8c9b080a15d408f96aa8043007401a8045008e00143f68c0919f61cc43dc84eb0a3a2e0a002c047006a168c00e84eb0b160004b2287010e661f5c31d8613273a244c48b80732442001463b87ed19c1001649296450e021f5c3ec87cb29b25ae42be800500aa00f2002d4d923220d74398800122ca0d442c781df000a0cecad181bb037e02cc3d787ab02ba007c18f807107660ec436988530042062c195857516d21dba023c0350b4618bc3de804707f20d440fd80510eae4bfc2c781bb2b3e06640ca8ed505ee06843684051806a011c1a883f9003a01142d1805f00ba014402c817d2b7a244447b9341012e16bc12b81210b61017e00086a8808f007401a80450002011c3548001003a00d402380450b4618bc02e80592682293402f8c451812332c936938f147622b202fc47d149a1cc4275857524b209bc28786d311b64e3c2c0807524da2fba02ccc9b00b2324202ec733060d01662ba84eb0c5e4964137960d05d5011e275858b2c8a48a497f87330c76184c9ce891700e6488402396db086d0156018926d00c9011e63b926d1861011600087e30fa6102c3e78045034e1f94023404598f610645fc4035808a00d4022801d0fa6016402a87e30876109202cc58b2cd2244447b891311c219043cd925908fa025caf982db13821d2a02acb9d083201ca022c0450176011400e800100b2168c3178bc917122ee4a6c8baf0c7e293493b8bbf122e02848ba922117860ffc936805480b3011400e85a30c5e02ac01f806108760172022c01d000201143f6800b173202945ce8a4d29b22e52022c01d0e62000402c87ed00162e6400587330b460284a6c8b9f0f9a2e541ff8045058a2e2a02cc7ed0149010e39980a6803b007404587e5059e007602c801d000210aca6c80431726303462395bf080a18fc93b917518a61ff462787472c99010e02c801d0b16010c16283df2322000421594d90afa1fb45d48ca3080a259c372866b156901662d18001085600741ff80591726314c041812502fa064462b806529b23aac623899716a901661ff80010856007402c87ed1752049465b405987fe0f543e687010fae1fb41be401d80b2000421585a306ba002c1ff805f22ea007202fc3ff00160fa402b83d529b2464455a857d02761b9202cc05f00b100763f2801c80bf002c02b87e5196e00fc005831b0fda2d9a02cc00b00871fb4611403d8e6230640fb83408003000402c80c30086017c9a08059018601f40218001007a1ee496689110b1a0a4cb90407d80b2010c31b80a880bf017c34f91650c6e45d458983ff00b9017e01e92cd122214241ae858d0f721fb402585a30f3e028c058404b8fda18d466c404380020164061803d22ca010c025869f007e18d4064404b80b2030c01e80010086035c2c687b900be012c03e92cd1226244492a8877111e0a4c8b2809d0da61eb41cf8aed0f3a0974acd8b4d068102763538aec80fb1fb402c404b8c6e012a021c6010c7a459431b804300be4bc403e87ed161d01f631e86010c6e010c02f92f106ba459402b807d19664bfc914840b013a10d41be407d8d1e16343dc87a301822faa02fd165007e2bfa021c79f0c02168c1ae858d0c7a1ee42e291650c5e1ef434f87330d66028411f803f08e6017c4e495e9068a2c34af888f28003016406186370002010c01e86010b46163431e85c522ca18bc3de87ed17522b8c96692f11222245c5df88f7244a48843999175014208fc1ff8bc308e601543d185ab00fa49b440b404380b2030c01e8637000203343f6840522ea18042c6863d22ca010c8b28b0f17d632b4347879b2bd6308cb0a818b1569010e96692f11222245c57f8073244a48845f4926d158a585402140cd880a0004300863700b2030c01e863d0fda45d467b92f1196d000631a8059018618dc01e916504da4b3448b92210002032c3f6807d1635032e317801906ad000602c80c3007a18dc13692cd122e4884317801922ca000454a8a6724da2a22000c059018600f431b826d259a245c910862f0032)))) (q (q (ReplayFast.packedGroup 6 0x1943a8803900fa0ff4218897711d6006c3168197007a4db424c884504f101d6030801b22b205f403a819d00ad01d6031805d03e601ca031c01b29b200e400d865d00c201f42cb8065017e18b4282857d01b25a2a02dd4d900c900e600d81932c66001200dc073003603b403e802d816e0174014c4350025006e00280ed00fa5afc03280750c8a015c02c87bb005a025c014805509de00e42ff805b00e21eac371801a80b7163414989110c2500e603a80550b1a025c076807d2d7e01943228057081a1eec3d3807b0eae00e40388d0700b6240493440398dc64bf499a826b151a50dc35b402d80ae016420680ed00fa5afc03280e500ea00a402a802d0bfe1804018813500c601d4300803100aa015c20680ed00fa5afc03296a5122e48849368035035a01c4319868f00aa01d4076807d2d7e0194b528911112e244c47588e109de191407280570f4e00f407180d90aba1ca43ab86d12aca5a54600827d0dbe0e742a0813d0071018e3d38a8d0b86164c17e942b2d4a577c3d8891104fa0e7cb2b402d80520154076807d2d7e019403a87a700c60164014807500ae03b403e96bf00ca00b403d87570f4e586c368827d026a015c02c840d01ca01848e2835325760b243aa839f2c0a569c20080b280f703b403e96bf00ca01d402b804b11360182031c49900f500b602a84ef0f4e00c44a5802d00f62444025849900664bf4038402981da01f4b5f806500ea191402b87bb01ca1e9c31481930c5a19940188029007a03642be85890c02243c031914100e2012ca8e92fc81db01d40eb80b700ba192409f80f900c210b402c823b0206019407680bf0eae4bfc1008671109221fc47588bd253600d411a803c8207075c05b805d01f203ee09d922a81f301d403e805707fa108c07280fb2c4a01540c180f9245a018207dc0ed25fe19c41fe805700fa0184314962500ca02fc08196330cba03ec2cb92e325fe17f4025864d1b5a3ca2081c03107fa01f403a80ed2b5e07c40384025804a16840fd40f38d6250a2029c82910ba014a078c0930fce324a075c06501d31fb4044404d80a21fb402a401b80e60184074804a8027006c3ed804d0cca004c00387d90eb648a407687ed01ce01da026c01b000e1f643ad9229009a023c035c0eb01d21fb4028808900ee191c03540e981d201d2075c0930fda012a047c073009f1fb4050404d8212027a011c7eb0fce321463080ff009e324a00dc01b0fd61f9c00387d90eb648a4642810317c6318407f8b291925006e3f587e7000e1f643ad87db24521994004c0eb01c1001e01180df0fb619ac0268009009a008cb1387d90eb6041400d80590476001a026d6270fb619ac3ec875b018a021c213804c810f1f9c037c7ed013d01363f687e7013e022404380508077048c04f40238fb6008c2f4866b0fb21c3c07887ae804700ec0bf81b50fb21c3c8d7962700460134013833a80471f6c33587d90eb600ec0bf92e30e1e0f44a1980f30046023a01dc7db0cd61f643ad870f00760fec19d80f30f5d008e3df811d0332008c3c887d90e1e46bc38687db24524a543d787ad25da179c238813b019a11fca16802724fe035403741098fda0412083c111060504169b1806082071fac00c410181be1fac00d8b5e81ff31ec3f5807481fb016400d801881bb0b1c2c882cd13f9004e062807c8023004c008859101b903ee1a1963280930fdc024404d82364a54021402f8b36013401740338d1e00ca07cc8af0ffa469207bc58b0c8622c207ac0bf0c9a472a042c085156503ce8d78377243a034c751858301e203bc182806f0eda04ea078d0af2d662732077c0c501c103ae0758c7a81db01d41fe807d00c2019404a804a81cf024c05080e7011103ae1fe8b5f1926025463040e980ca2ca402a40e7813e0256141874f0129034606887e901910026538800900f9039602b834d00e5038e02a803d00ea01942ae804a80d7022404f80a1149601da000c00100d5001e000800681c3000494e40df80020d8203fc00100fd0376000902c81b7000409540d980020cd206bc00103d1035600090a081a3000417740cd80023fba065c00114ad032600082be818b000485b40c380020b4a060c0012cf502ee0008a72816f000451140b380022b5a058c001186d02ae00092848153000464740a78002293a052c0011609028e0008c54814300045f2409f80022d8204ec00116e5026e0008cbe812f00045e3409380023252045c001183902260008c6280fb00045644077800231f203ac00119c501ce0008c0680e3000467a406580023322030c0011701017e0008c9c80bb000467f40598002326202bc001188501560008cec80a30004643404b800233e2023c00114a501160008ba28087000431c403f8002329201ec001196900d60008b2c8063000466b4021800231c200ec001197500660008b610fce2d7a005c525048100168b580018c6e18d48b28019000a18bc592800b0002536458a863f161e2c0c58d939d15fe110c399809b080a0ffc3358ae315e257bc535401980ae006400291650fda2b7200cc00b000253640028637080a02b422187ed22ca18bc04f8afc80030004002916515f61fb458f400b801600148b280e30fca002e0029165125a2c1a002c005003a002c02586350016001400080190fda333200cc0050016536406591250c5e) (ReplayFast.packedGroup 6 0x13a4b5c809f05921eec2058757012647c43b480268023005400880a28017002c009401d8c5a589400385750ae61f9c01f401bad7e03ba00cc01d0c02026a005c00501de1f9c20580b30012013c3f680d100de0294164872500161d5c04995a924fa11aa005c00901a201bc16496bf01d215cc3f687d72d721994001804d00d61eac37186d301521a3c04640098022006400492ff0026002c21a80112456001c00d801700ce001c01480950fce01da005c013086a004403380092456102c003802d005e009414180230292555424c902f001602fc00a80888017001c3a48315110223b400d800b09de1f9c0268111015100be00b8006805b4bfc014c7e701250096009843500ce48ac205828300461da494040238e9224c449988ed0ffe03d400d400b8ae619342a14009800e1fb400984350f86001c004800b0046000c3f3833b00ce01dc00080b3004a008430083031ffd00961818fff0d061a1c7fe8fd30c66092a011c0670026102c00394d9002a0224052802901ba1512005c009002610d4033800b000e4d7c01194d9004a1f9c014c05101125b2c0104025a9b2004c21a87c3000e0b1c94a82cd07120ddc08c91951d46034c16c402380164d7c0048013086a019c3ea863b081611441288015008a028403b80510002028c1a387a70b1a4b343dc89110732476c4cf809323ea02a200ac7e7000d0026009843500161f5431d840b000e58cc33082910092008c00a8067000e0cec3f3808f001203ac022807701ce02942308545068e1e9c015887d0ffe35fc6c18fff073217243c24023800e03540038015846a005c003801500371f9c0444015800e3aac2be80670e9202fc3f38009008a01dc07380a3068e1e9c8fa802b25361774054901d1b1e23a42e4896880231fb4003400b800e1fb4005800703f611243d586d30c46004c21a85870f8604740be863b00ce004422880ad004a005430a87e700a10056489892f002e4a0400a8c78802f1f9c050401592224894489892f250202bc63640118f86004c21a800b03f6188c1e681d129b2019c0be80108017001c3f6819d002610d400380c5079a05f43e1800b29b20744008c0070fce03ac02880c70041002e0ce8013086a001c06280090026484c2288007000606d400f854b062e002c3d74009800e1f9c0004007800e00240d98017003600440eb8005002e005430880070fae48ac0a392ff0e82008a013c7bb04d1006e09d801181c2004400b40158012001c0d98629000e1fac6424009800e1fac07e800901c2037c008c0290009002600480070fd6001407f8017002232140ce96328023075c00280070026005c1fe87eb002a324c3d28691001203fca6c8c61020a02fc3aa864d0816583c277884b0132244c48b82810d120d1c426801103fe57d45d04015800a001c00b81050fd6002407f94d918c219342d187b50eae56bcb108c8d190a4e74b0784ef18a6244cb6880150021005e08080068013075c00387970fd60014009840b002e32140048c1b07fa310490d86ef0d1e1a44008807f191a09c40784009800e1fac0028017190a58942e281d7001204ec97f4017800a001c3f5858903ae005c06f83fd015e24048f6818d01f6318200bc1d7000e1e5cae983fc8023001c3f58b02800f001c319801a800f00e402a801100ae001c03e818300ba00c400b93748037001c03e803900aa004402b803d26c2005e01c8055122e48840088057000e01f40c1807312860182003c0050022015c013805907ba025c1ef803507b6017401c805500361efcb5f866b00ca01842778755005a00c493b891311d6001c2b5857d277214fc05a873d15665a0424c82cb005e074c0678138800f004402b80610592001c20580e50072015402e803124ee245c91083c502fa244c47589110b1601cc00d87bf0f72010c05a873d00da0b2c038879b268a012c3ab9431005e1264257943b069e005c05c8040805b06b409a8633145d009e0eb80070022015c02e803900aa006c2e280050f7e5afc335806500c201cc7a288ad115e1ff4b0780310b2200b404b8027026a3e8c429900f041e086c0ea860524220d6a016c0050022015c039801b00c201641d08bd32db6012a013c01b0062164443f80610eaa00e402a84ef00b2001c205805d0f72029c0238097080201e417f81ef006a0cec05990c71f3606a4b68925b21f2014c1518245270a058405e88028023009c3e1801b000e0f340e8800500c200b403e805900e6105c02d8097004e05f411d805d007201543dc801b0062162c9ba879f122e0994426804b03fe02fc03286670021016e0028351004e05f4016807d00b208ec02e803900aa006c0348061017600c49ba8917109a07fc05f805a804f006c0138083012d009e002807300b20e841ae800700c2102c016807d0476006ca6c806500c6009c01a80b307d221e445e4063800a006ca6c806500c200b403e803900aa00f406c95c70062036c0a34007800a001c00d405d80720154031807d018218fc02e96bf00c9018e01c80550036195432b805b00b900e603a805d00c600e403e801b0c9a016a03ac0630072193c03e406380c6017400d80750cb601943a8803900fa0ff4218897711d6018494d862d007901d6031805d007201f400d859700ea01943a883fd086225dc475807b0c4a13e401e929b00c101ee031805d00ea)) (q (ReplayFast.packedGroup 4 0x13bc31f960f0ae6244c43f88eb0a2e14fc054849900da4bf405295f70125004e006800500a2008432180090116060c9ba89172442022c02881830196027a008c0090022004cb5f84372a59004e004808b06920034010879f000a01442c587bb01121d1c277863f2c1e15cc489891111d614fc24c809f0592145c05080a9268a4bf404940118012022c1a4800d00420014028801b00225afc077809f0306587c9c04011811201dc004808b06920034010879f000a01443dd960f01222444049833d015200cc00b400d801218cc0004005801218b4000c0050192003400a800300025afc332862900221fb401240118046004466080e8800303bc006801d002a000c008872300261fb4b12857d0c52000411687d5019a087c013801f03b242cc6e98018804f589400187bf282e59440a887b3020e00aca23400181de2474000401981ae006409f803701390006000901d004b01dc3008020801b00343f68050801b0054006801b8c7a18fc321801b0135003600a800d00471fb403b400d809e021c0088015004603bc06496bf0f4e02c43a482c909d6000c96687ed01d2244c006851701560cf4054402389d6032421187a7027e02041c083b8802b536400887232c62005407787ed0116022401d8050802b1fb402780132d7e0044391808b0112) (q (ReplayFast.packedGroup 2 0x4005873d016a00440078003001a0084002805101161eecb5f809f01121d2416484ef2c1e244c28b80a92d7201b40e2870d010a2acc42d80f32519002e005800901160294162800d000a008402880f7014100460088045001a008400280510012022c3dd8001002603bcb5f809f0112028406187490592) (ReplayFast.packedGroup 0 0x1c3f687e700021f8c02f40018002004c07740018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33639 : (runProg 6 (evenMask 217) (s33639,get4 s33639 0) p33639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [34, 39] [48] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h91 h96 h110 h112 h120 h122 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33639 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3341,Z7235,(R u1 Z4 1)⟩,⟨Z730,(R Z4461 u96 96),Z730,Z730⟩,⟨(R u78 Z1543 78),(R Z5494 u91 91),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u48 Z2243 48),Z6418,(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨(R u68 Z173 68),Z3542,Z7429,(R u68 Z173 68)⟩,⟨Z928,Z4946,Z928,Z928⟩,⟨Z1735,(R Z5626 u96 96),Z1735,Z1735⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6725,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨Z384,Z3718,Z7649,Z384⟩,⟨Z1124,(R Z5122 u96 96),Z1124,Z1124⟩,⟨(R u117 Z1913 117),Z5914,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2737 117),Z6920,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z614,(R Z4072 u96 96),Z614,Z614⟩,⟨(R Z1336 u122 122),(R (R Z5308 u87 87) u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6186,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z2927 57),Z7079,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3386,Z7281,(R u65 Z26 65)⟩,⟨Z746,Z4569,Z746,Z746⟩,⟨Z1564,Z5521,Z1564,Z1564⟩,⟨(R u110 Z2328 110),Z6482,(R u110 Z2328 110),(R u110 Z2328 110)⟩⟩,⟨⟨Z244,Z3583,Z7459,Z244⟩,⟨(R u4 Z982 4),(R Z4981 u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1787,Z5657,Z1787,Z1787⟩,⟨Z2572,Z6762,Z2572,Z2572⟩⟩,⟨⟨Z440,Z3763,Z7706,Z440⟩,⟨Z1183,Z5164,Z1183,Z1183⟩,⟨Z1962,Z6006,Z1962,Z1962⟩,⟨(R u53 Z2755 53),Z6944,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z638,(R Z4200 u87 87),Z638,Z638⟩,⟨Z1395,(R (R Z5348 u96 96) u120 120),Z1395,Z1395⟩,⟨Z2131,Z6250,Z2131,Z2131⟩,⟨(R u57 Z3012 57),Z7131,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3445,Z7333,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u78 Z786 78),Z4690,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1611,(R Z5577 u120 120),Z1611,Z1611⟩,⟨(R u48 Z2404 48),Z6546,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z302,Z3621,Z7502,Z302⟩,⟨Z1023,(R Z5032 u120 120),Z1023,Z1023⟩,⟨(R u4 Z1825 4),Z5724,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2634,Z6819,Z2634,Z2634⟩⟩,⟨⟨Z514,Z3803,Z7834,Z514⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5207 u87 87),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z1999,Z6058,Z1999,Z1999⟩,⟨Z2806,Z6993,Z2806,Z2806⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4299 u120 120),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1471,Z5407,Z1471,Z1471⟩,⟨(R u110 Z2180 110),Z6306,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7174,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3493,Z7399,(R u4 Z156 4)⟩,⟨Z887,Z4907,Z887,Z887⟩,⟨Z1627,(R (R Z5604 u96 96) u120 120),Z1627,Z1627⟩,⟨Z2441,Z6630,Z2441,Z2441⟩⟩,⟨⟨(R u4 Z345 4),Z3675,Z7576,(R u4 Z345 4)⟩,⟨Z1090,Z5078,Z1090,Z1090⟩,⟨(R u68 Z1862 68),(R Z5803 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2692 u60 60),Z6895,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z560 4),Z3854,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1299,(R (R Z5245 u87 87) u96 96),Z1299,Z1299⟩,⟨Z2025,Z6118,Z2025,Z2025⟩,⟨(R u64 Z2868 64),Z7041,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z710,(R Z4422 u96 96),Z710,Z710⟩,⟨Z1504,(R (R Z5438 u91 91) u96 96),Z1504,Z1504⟩,⟨Z2216,Z6354,Z2216,Z2216⟩,⟨(R u64 (R u48 Z3267 48) 64),Z7197,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3355,Z7245,(R u1 Z12 1)⟩,⟨Z734,(R Z4466 u96 96),Z734,Z734⟩,⟨(R Z1548 u96 96),(R (R Z5505 u91 91) u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u124 Z2278 124),Z6442,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3548,Z7435,(R u1 Z180 1)⟩,⟨Z941,(R Z4956 u91 91),Z941,Z941⟩,⟨Z1744,(R Z5631 u96 96),Z1744,Z1744⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6734,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u1 Z398 1),Z3726,Z7662,(R u1 Z398 1)⟩,⟨Z1128,Z5128,Z1128,Z1128⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨(R u117 Z2742 117),Z6926,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z620 u14 14),Z4116,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1340 u122 122),(R (R Z5323 u91 91) u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u57 Z2086 57),Z6202,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2940 121),Z7087,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3413,Z7294,(R u65 Z30 65)⟩,⟨Z750,Z4586,Z750,Z750⟩,⟨Z1568,Z5540,Z1568,Z1568⟩,⟨(R u110 (R u78 Z2381 78) 110),Z6494,(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩⟩,⟨⟨(R Z254 u14 14),Z3591,Z7466,(R Z254 u14 14)⟩,⟨(R u4 Z989 4),(R Z4986 u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1791,(R Z5676 u120 120),Z1791,Z1791⟩,⟨Z2583,Z6777,Z2583,Z2583⟩⟩,⟨⟨(R Z462 u14 14),Z3782,Z7724,(R Z462 u14 14)⟩,⟨Z1191,(R Z5179 u120 120),Z1191,Z1191⟩,⟨(R u110 Z1967 110),Z6020,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u53 Z2759 53),Z6968,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z644,(R (R Z4238 u87 87) u120 120),Z644,Z644⟩,⟨Z1415,(R Z5359 u120 120),Z1415,Z1415⟩,⟨(R Z2157 u46 46),Z6262,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3098 124),Z7143,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3464,Z7340,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u65 Z840 65),Z4704,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1615 64),(R Z5588 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u48 Z2408 48),Z6562,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z311,Z3637,Z7516,Z311⟩,⟨(R u53 Z1038 53),(R Z5052 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),(R Z5748 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,Z6826,Z2649,Z2649⟩⟩,⟨⟨Z532,Z3809,Z532,Z532⟩,⟨(R u57 Z1242 57),(R (R (R Z5218 u87 87) u91 91) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2004,Z6070,Z2004,Z2004⟩,⟨(R u53 Z2810 53),Z7003,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4353 u91 91) u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1475,(R Z5414 u120 120),Z1475,Z1475⟩,⟨Z2191,Z6314,Z2191,Z2191⟩,⟨(R Z3183 u46 46),Z7181,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3501,Z7411,(R u68 Z161 68)⟩,⟨Z897,Z4913,Z897,Z897⟩,⟨(R u65 Z1689 65),(R Z5609 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2445,Z6653,Z2445,Z2445⟩⟩,⟨⟨(R u4 Z352 4),Z3683,Z7598,(R u4 Z352 4)⟩,⟨Z1102,(R Z5090 u91 91),Z1102,Z1102⟩,⟨(R u53 Z1874 53),(R Z5824 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2706 124),Z6902,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z566 4),Z3873,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1309,(R Z5263 u87 87),Z1309,Z1309⟩,⟨Z2029,Z6128,Z2029,Z2029⟩,⟨(R u64 Z2877 64),Z7048,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z714,(R Z4429 u96 96),Z714,Z714⟩,⟨Z1511,(R Z5449 u91 91),Z1511,Z1511⟩,⟨Z2222,Z6366,Z2222,Z2222⟩,⟨(R u64 Z3279 64),Z7204,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3373,Z7255,(R u1 Z17 1)⟩,⟨Z738,(R Z4500 u120 120),Z738,Z738⟩,⟨Z1556,(R Z5511 u96 96),Z1556,Z1556⟩,⟨Z2295,Z6458,Z2295,Z2295⟩⟩,⟨⟨(R u65 Z206 65),Z3568,Z7441,(R u65 Z206 65)⟩,⟨(R Z967 u91 91),(R Z4965 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1761,(R Z5642 u96 96),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6740,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),Z3737,Z7671,(R u65 Z421 65)⟩,⟨Z1137,Z5136,Z1137,Z1137⟩,⟨(R Z1946 u46 46),Z5978,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2747 117),Z6934,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4138 u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1349,Z5338,Z1349,Z1349⟩,⟨(R u121 Z2112 121),Z6212,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2944 121),Z7107,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,Z7299,(R u65 Z34 65)⟩,⟨Z755,Z4629,Z755,Z755⟩,⟨Z1572,Z5553,Z1572,Z1572⟩,⟨(R u110 Z2391 110),Z6512,(R u110 Z2391 110),(R u110 Z2391 110)⟩⟩,⟨⟨Z264,Z3596,Z7472,Z264⟩,⟨(R u68 Z1004 68),Z4991,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1808,Z5697,Z1808,Z1808⟩,⟨Z2602,Z6782,Z2602,Z2602⟩⟩,⟨⟨(R u78 Z472 78),Z3791,Z7760,(R u78 Z472 78)⟩,⟨Z1203,Z5192,Z1203,Z1203⟩,⟨Z1977,Z6038,Z1977,Z1977⟩,⟨(R u53 Z2763 53),Z6975,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4252 u87 87),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u124 Z1435 124),Z5371,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2162 u46 46),Z6270,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7156,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3470,Z7368,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z851 65),(R Z4714 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u64 Z1619 64),(R Z5593 u96 96),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2412,Z6594,Z2412,Z2412⟩⟩,⟨⟨(R Z330 u87 87),Z3644,Z7546,(R Z330 u87 87)⟩,⟨(R u117 Z1067 117),(R Z5063 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1838 4),(R Z5775 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2665 u123 123),Z6842,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z544 u91 91),Z3829,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u121 Z1268 121),(R (R Z5231 u87 87) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2009,Z6082,Z2009,Z2009⟩,⟨(R u53 Z2820 53),Z7017,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4364 u91 91),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1495,(R (R Z5427 u91 91) u120 120),Z1495,Z1495⟩,⟨Z2198,Z6324,Z2198,Z2198⟩,⟨(R u64 Z3221 64),Z7189,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3527,Z7420,(R u68 Z165 68)⟩,⟨Z908,(R (R Z4933 u87 87) u120 120),Z908,Z908⟩,⟨Z1706,(R Z5615 u96 96),Z1706,Z1706⟩,⟨(R Z2449 u112 112),Z6666,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u68 Z366 68),Z3690,Z7630,(R u68 Z366 68)⟩,⟨Z1113,(R Z5111 u120 120),Z1113,Z1113⟩,⟨(R u53 Z1888 53),(R Z5853 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2724 53),Z6907,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3877,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1315,(R Z5276 u87 87),Z1315,Z1315⟩,⟨(R u48 Z2035 48),Z6146,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2914 57),Z7061,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z718,(R Z4445 u96 96),Z718,Z718⟩,⟨(R Z1521 u14 14),(R Z5468 u91 91),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2230,Z6390,Z2230,Z2230⟩,⟨Z3319,Z7224,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,Z7269,(R u65 Z22 65)⟩,⟨Z742,Z4536,Z742,Z742⟩,⟨Z1560,(R Z5516 u96 96),Z1560,Z1560⟩,⟨(R Z2320 u46 46),Z6470,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨(R u65 Z218 65),Z3577,Z7448,(R u65 Z218 65)⟩,⟨(R u4 Z973 4),Z4977,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,(R (R Z5648 u96 96) u120 120),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6752,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3756,Z7685,(R u65 Z428 65)⟩,⟨Z1153,Z5152,Z1153,Z1153⟩,⟨(R u110 Z1952 110),Z5990,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2751 117),Z6938,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z633 78),Z4185,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1364,(R Z5343 u96 96),Z1364,Z1364⟩,⟨(R u121 Z2123 121),Z6236,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2953 57),Z7112,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3427,Z7304,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u48 Z767 48),Z4674,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),Z5565,(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R (R u110 Z2395 110) u112 112),Z6538,(R (R u110 Z2395 110) u112 112),(R (R u110 Z2395 110) u112 112)⟩⟩,⟨⟨Z281,Z3613,Z7480,Z281⟩,⟨(R u68 Z1012 68),(R Z5008 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1816,(R Z5713 u120 120),Z1816,Z1816⟩,⟨(R Z2611 u122 122),Z6788,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z493,Z3795,Z7809,Z493⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5200 u87 87),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z1986,Z6046,Z1986,Z1986⟩,⟨(R u117 Z2787 117),Z6980,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4264 u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1450,(R Z5386 u120 120),Z1450,Z1450⟩,⟨Z2171,Z6298,Z2171,Z2171⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7164,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3481,Z7383,(R u4 Z152 4)⟩,⟨Z873,(R Z4720 u120 120),Z873,Z873⟩,⟨Z1623,(R Z5598 u96 96),Z1623,Z1623⟩,⟨Z2419,Z6618,Z2419,Z2419⟩⟩,⟨⟨(R u4 Z335 4),Z3651,Z7567,(R u4 Z335 4)⟩,⟨Z1079,(R Z5072 u87 87),Z1079,Z1079⟩,⟨(R u68 Z1854 68),(R Z5785 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2678,Z6861,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z551 4),Z3837,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1280 121),(R (R Z5237 u87 87) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2018,Z6106,Z2018,Z2018⟩,⟨(R u117 Z2844 117),Z7025,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z706,(R Z4406 u120 120),Z706,Z706⟩,⟨Z1499,(R (R Z5433 u91 91) u96 96),Z1499,Z1499⟩,⟨Z2210,Z6330,Z2210,Z2210⟩,⟨(R (R Z3259 u123 123) u128 128),Z7193,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3536,Z7425,(R u68 Z169 68)⟩,⟨Z915,(R Z4939 u96 96),Z915,Z915⟩,⟨Z1724,(R Z5620 u96 96),Z1724,Z1724⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6704,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u68 Z373 68),Z3712,Z7640,(R u68 Z373 68)⟩,⟨Z1119,(R Z5117 u96 96),Z1119,Z1119⟩,⟨(R u117 Z1905 117),(R Z5864 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),Z6911,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3885,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1320,(R (R Z5299 u87 87) u120 120),Z1320,Z1320⟩,⟨Z2053,Z6170,Z2053,Z2053⟩,⟨(R u57 Z2920 57),Z7070,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z723,(R (R Z4453 u96 96) u120 120),Z723,Z723⟩,⟨Z1533,(R (R Z5477 u91 91) u120 120),Z1533,Z1533⟩,⟨(R Z2239 u123 123),Z6406,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3327,Z7230,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3351,Z7236,(R u1 Z8 1)⟩,⟨Z731,(R Z4462 u96 96),Z731,Z731⟩,⟨Z1544,(R (R Z5495 u91 91) u120 120),Z1544,Z1544⟩,⟨(R Z2266 u60 60),Z6422,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u68 Z174 68),Z3543,Z7431,(R u68 Z174 68)⟩,⟨Z935,(R Z4948 u120 120),Z935,Z935⟩,⟨Z1736,(R Z5627 u96 96),Z1736,Z1736⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6729,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨Z387,Z3719,Z7654,Z387⟩,⟨Z1125,(R (R Z5123 u96 96) u120 120),Z1125,Z1125⟩,⟨(R u117 Z1914 117),Z5954,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2738 117),Z6923,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z615,Z4104,Z615,Z615⟩,⟨(R Z1337 u122 122),(R (R Z5309 u87 87) u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6187,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z2928 57),Z7080,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3388,Z7285,(R u65 Z27 65)⟩,⟨Z747,(R Z4573 u120 120),Z747,Z747⟩,⟨Z1565,(R Z5528 u120 120),Z1565,Z1565⟩,⟨Z2334,Z6484,Z2334,Z2334⟩⟩,⟨⟨(R Z249 u14 14),Z3585,Z7461,(R Z249 u14 14)⟩,⟨(R u4 Z984 4),(R Z4982 u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1788,(R Z5659 u120 120),Z1788,Z1788⟩,⟨Z2576,Z6764,Z2576,Z2576⟩⟩,⟨⟨Z450,Z3775,Z7712,Z450⟩,⟨Z1184,Z5167,Z1184,Z1184⟩,⟨Z1963,Z6008,Z1963,Z1963⟩,⟨(R u53 Z2756 53),Z6947,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z639,(R (R Z4202 u87 87) u96 96),Z639,Z639⟩,⟨Z1396,(R Z5350 u96 96),Z1396,Z1396⟩,⟨Z2136,Z6253,Z2136,Z2136⟩,⟨(R u57 Z3013 57),Z7134,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3446,Z7334,(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4693 u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1612,(R Z5582 u120 120),Z1612,Z1612⟩,⟨(R u48 Z2405 48),Z6549,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z303,Z3632,Z7504,Z303⟩,⟨(R u53 Z1027 53),Z5042,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),(R Z5728 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2635,Z6821,Z2635,Z2635⟩⟩,⟨⟨Z515,Z3805,Z7840,Z515⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5209 u87 87) u91 91) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2001,Z6061,Z2001,Z2001⟩,⟨(R u53 Z2807 53),Z6995,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z689 78),Z4308,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1472,(R Z5408 u120 120),Z1472,Z1472⟩,⟨(R Z2186 u122 122),Z6308,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7176,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3495,Z7405,(R u4 Z157 4)⟩,⟨Z888,(R Z4908 u96 96),Z888,Z888⟩,⟨(R u1 Z1663 1),(R Z5606 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2442,Z6642,Z2442,Z2442⟩⟩,⟨⟨(R u4 Z346 4),Z3677,Z7582,(R u4 Z346 4)⟩,⟨Z1093,(R Z5084 u120 120),Z1093,Z1093⟩,⟨(R u68 Z1863 68),(R Z5812 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2694 124),Z6898,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u4 Z561 4),Z3861,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1300,(R (R Z5246 u87 87) u96 96),Z1300,Z1300⟩,⟨Z2026,Z6122,Z2026,Z2026⟩,⟨(R u64 Z2873 64),Z7042,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z711,(R Z4424 u96 96),Z711,Z711⟩,⟨Z1505,(R (R (R Z5439 u91 91) u96 96) u120 120),Z1505,Z1505⟩,⟨Z2217,Z6358,Z2217,Z2217⟩,⟨(R u64 (R u48 Z3272 48) 64),Z7199,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3357,Z7246,(R u1 Z13 1)⟩,⟨Z735,(R Z4468 u96 96),Z735,Z735⟩,⟨Z1553,(R Z5508 u91 91),Z1553,Z1553⟩,⟨(R u124 Z2282 124),Z6450,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R u1 Z181 1),Z3550,Z7436,(R u1 Z181 1)⟩,⟨Z942,(R Z4960 u91 91),Z942,Z942⟩,⟨Z1746,(R Z5638 u96 96),Z1746,Z1746⟩,⟨(R u48 (R Z2476 u46 46) 48),Z6735,(R u48 (R Z2476 u46 46) 48),(R u48 (R Z2476 u46 46) 48)⟩⟩,⟨⟨(R u1 Z402 1),Z3729,Z7665,(R u1 Z402 1)⟩,⟨Z1132,Z5130,Z1132,Z1132⟩,⟨Z1925,Z5970,Z1925,Z1925⟩,⟨(R u117 Z2743 117),Z6929,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4124 u87 87),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1346,(R Z5327 u96 96),Z1346,Z1346⟩,⟨(R u57 Z2089 57),Z6206,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2941 121),Z7089,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3415,Z7295,(R u65 Z31 65)⟩,⟨Z751,(R Z4606 u120 120),Z751,Z751⟩,⟨Z1569,Z5541,Z1569,Z1569⟩,⟨(R u110 Z2382 110),Z6498,(R u110 Z2382 110),(R u110 Z2382 110)⟩⟩,⟨⟨(R u78 Z256 78),Z3593,Z7468,(R u78 Z256 78)⟩,⟨(R u4 Z990 4),(R (R Z4987 u96 96) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1802,(R Z5683 u120 120),Z1802,Z1802⟩,⟨Z2585,Z6779,Z2585,Z2585⟩⟩,⟨⟨Z464,Z3786,Z7754,Z464⟩,⟨Z1195,Z5186,Z1195,Z1195⟩,⟨(R u110 Z1968 110),Z6022,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u53 Z2760 53),Z6972,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z645,(R (R Z4240 u87 87) u120 120),Z645,Z645⟩,⟨(R Z1418 u60 60),Z5361,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2158 u46 46),Z6264,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z7146,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3465,Z7341,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u65 Z843 65),Z4706,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1616 64),(R Z5589 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u48 Z2409 48),Z6570,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z316,Z3639,Z7525,Z316⟩,⟨(R u117 Z1056 117),Z5056,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1834 4),(R Z5749 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2660 u123 123),Z6827,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R Z540 u91 91),Z3823,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u57 Z1245 57),(R (R Z5220 u87 87) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2005,Z6074,Z2005,Z2005⟩,⟨(R u53 Z2817 53),Z7010,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4354 u91 91) u120 120),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1476,(R (R Z5418 u91 91) u96 96),Z1476,Z1476⟩,⟨Z2194,Z6318,Z2194,Z2194⟩,⟨(R u110 Z3204 110),Z7182,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3503,Z7412,(R u68 Z162 68)⟩,⟨Z899,(R Z4917 u120 120),Z899,Z899⟩,⟨(R u65 Z1694 65),(R Z5611 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2446,Z6654,Z2446,Z2446⟩⟩,⟨⟨(R u4 Z353 4),Z3684,Z7599,(R u4 Z353 4)⟩,⟨Z1104,(R Z5092 u91 91),Z1104,Z1104⟩,⟨(R u53 Z1879 53),(R Z5828 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2707 124),Z6904,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z574 68),Z3874,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1310,(R (R Z5264 u87 87) u120 120),Z1310,Z1310⟩,⟨Z2030,Z6129,Z2030,Z2030⟩,⟨Z2878,Z7051,Z2878,Z2878⟩⟩,⟨⟨Z715,(R Z4433 u96 96),Z715,Z715⟩,⟨Z1513,(R (R Z5450 u91 91) u120 120),Z1513,Z1513⟩,⟨Z2224,Z6370,Z2224,Z2224⟩,⟨(R u64 (R u48 Z3280 48) 64),Z7209,(R u64 (R u48 Z3280 48) 64),(R u64 (R u48 Z3280 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,Z7259,(R u1 Z18 1)⟩,⟨Z739,Z4509,Z739,Z739⟩,⟨Z1557,(R Z5512 u96 96),Z1557,Z1557⟩,⟨(R Z2316 u46 46),Z6462,(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨(R u65 Z212 65),Z3570,Z7442,(R u65 Z212 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4966 u96 96),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1762,(R (R Z5643 u96 96) u120 120),Z1762,Z1762⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6742,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),Z3738,Z7673,(R u65 Z422 65)⟩,⟨Z1146,Z5137,Z1146,Z1146⟩,⟨(R Z1948 u46 46),Z5982,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2748 117),Z6935,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4140 u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1358,(R Z5340 u96 96),Z1358,Z1358⟩,⟨(R u121 Z2117 121),Z6222,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7108,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3422,Z7300,(R u4 (R u1 Z36 1) 4)⟩,⟨Z758,(R Z4636 u120 120),Z758,Z758⟩,⟨Z1573,(R Z5555 u120 120),Z1573,Z1573⟩,⟨(R u110 (R u78 Z2392 78) 110),Z6533,(R u110 (R u78 Z2392 78) 110),(R u110 (R u78 Z2392 78) 110)⟩⟩,⟨⟨(R u78 Z268 78),Z3601,Z7474,(R u78 Z268 78)⟩,⟨(R u68 Z1006 68),Z4996,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1813,(R Z5698 u120 120),Z1813,Z1813⟩,⟨(R Z2607 u122 122),Z6785,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z476,Z3792,Z7801,Z476⟩,⟨Z1205,(R (R Z5195 u87 87) u96 96),Z1205,Z1205⟩,⟨Z1981,Z6040,Z1981,Z1981⟩,⟨(R u117 Z2784 117),Z6976,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4256 u91 91),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u124 Z1436 124),Z5376,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u110 Z2163 110),Z6282,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7158,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3471,Z7371,(R u4 Z144 4)⟩,⟨(R u65 Z854 65),(R Z4715 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1620,(R (R Z5594 u96 96) u120 120),Z1620,Z1620⟩,⟨Z2414,Z6602,Z2414,Z2414⟩⟩,⟨⟨(R Z332 u87 87),Z3645,Z7554,(R Z332 u87 87)⟩,⟨(R u117 Z1069 117),(R Z5065 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1848 68),Z5778,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,Z6850,Z2666,Z2666⟩⟩,⟨⟨(R Z545 u91 91),Z3830,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u121 Z1270 121),(R Z5234 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2010,Z6090,Z2010,Z2010⟩,⟨(R u53 Z2821 53),Z7019,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4366 u91 91),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1496,(R Z5430 u91 91),Z1496,Z1496⟩,⟨Z2204,Z6325,Z2204,Z2204⟩,⟨Z3237,Z7190,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3528,Z7421,(R u68 Z166 68)⟩,⟨Z911,(R Z4935 u87 87),Z911,Z911⟩,⟨Z1712,(R Z5616 u96 96),Z1712,Z1712⟩,⟨(R Z2450 u112 112),Z6668,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u68 Z367 68),Z3707,Z7633,(R u68 Z367 68)⟩,⟨Z1114,Z5113,Z1114,Z1114⟩,⟨(R u53 Z1891 53),Z5856,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2725 53),Z6908,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3881,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1316,(R Z5283 u87 87),Z1316,Z1316⟩,⟨(R u48 Z2038 48),Z6148,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2916 57),Z7062,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z719,(R Z4446 u96 96),Z719,Z719⟩,⟨(R Z1526 u14 14),(R (R Z5469 u91 91) u120 120),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2233,Z6392,Z2233,Z2233⟩,⟨Z3321,Z7227,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,Z7272,(R u65 Z23 65)⟩,⟨Z743,(R Z4538 u120 120),Z743,Z743⟩,⟨Z1561,(R (R Z5517 u96 96) u120 120),Z1561,Z1561⟩,⟨Z2321,Z6471,Z2321,Z2321⟩⟩,⟨⟨(R u65 Z219 65),Z3579,Z7450,(R u65 Z219 65)⟩,⟨(R u4 Z976 4),Z4978,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1770,(R (R Z5649 u96 96) u120 120),Z1770,Z1770⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6756,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3758,Z7691,(R u65 Z430 65)⟩,⟨Z1154,(R Z5153 u120 120),Z1154,Z1154⟩,⟨(R u110 Z1955 110),Z5994,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u117 Z2752 117),Z6939,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z634 78),Z4187,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1366,(R Z5344 u96 96),Z1366,Z1366⟩,⟨(R u121 Z2125 121),Z6238,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2954 57),Z7115,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3428,Z7305,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u48 Z768 48),Z4676,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5572,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2401,Z6541,Z2401,Z2401⟩⟩,⟨⟨Z289,Z3614,Z7486,Z289⟩,⟨(R u68 Z1013 68),(R Z5017 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1817,Z5715,Z1817,Z1817⟩,⟨Z2619,Z6791,Z2619,Z2619⟩⟩,⟨⟨Z499,Z3799,Z7815,Z499⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z5202 u87 87),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨Z1990,Z6050,Z1990,Z1990⟩,⟨(R u117 Z2788 117),Z6982,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4292,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1455,(R Z5393 u120 120),Z1455,Z1455⟩,⟨(R u110 Z2173 110),Z6301,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7165,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3488,Z7385,(R u4 Z153 4)⟩,⟨Z879,Z4732,Z879,Z879⟩,⟨(R u64 Z1624 64),(R Z5600 u96 96),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2438,Z6622,Z2438,Z2438⟩⟩,⟨⟨(R u4 Z339 4),Z3671,Z7568,(R u4 Z339 4)⟩,⟨Z1082,Z5074,Z1082,Z1082⟩,⟨(R u68 Z1857 68),Z5788,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2689,Z6872,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z554 4),Z3839,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1282 u91 91),(R (R Z5239 u87 87) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2021,Z6110,Z2021,Z2021⟩,⟨(R u117 Z2846 117),Z7029,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z707,(R Z4408 u120 120),Z707,Z707⟩,⟨Z1500,(R (R Z5434 u91 91) u96 96),Z1500,Z1500⟩,⟨Z2212,Z6340,Z2212,Z2212⟩,⟨(R (R Z3260 u123 123) u128 128),Z7194,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3538,Z7426,(R u68 Z170 68)⟩,⟨Z916,Z4940,Z916,Z916⟩,⟨Z1726,(R (R Z5621 u96 96) u120 120),Z1726,Z1726⟩,⟨(R u48 Z2461 48),Z6716,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u68 Z377 68),Z3713,Z7641,(R u68 Z377 68)⟩,⟨Z1120,(R Z5118 u96 96),Z1120,Z1120⟩,⟨(R u117 Z1907 117),(R Z5865 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),Z6914,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3886,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1322,(R (R Z5303 u87 87) u120 120),Z1322,Z1322⟩,⟨Z2060,Z6174,Z2060,Z2060⟩,⟨(R u57 Z2921 57),Z7071,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z724,(R (R Z4454 u96 96) u120 120),Z724,Z724⟩,⟨(R u78 Z1534 78),(R Z5479 u91 91),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2240 u123 123),Z6409,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3331,Z7231,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3352,Z7238,(R u1 Z9 1)⟩,⟨Z732,(R Z4464 u96 96),Z732,Z732⟩,⟨(R u78 Z1545 78),(R (R Z5499 u91 91) u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u124 Z2271 124),Z6426,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z175,Z3546,Z7432,Z175⟩,⟨Z938,Z4950,Z938,Z938⟩,⟨Z1737,(R (R Z5628 u96 96) u120 120),Z1737,Z1737⟩,⟨(R u48 Z2472 48),Z6731,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u1 Z389 1),Z3721,Z7660,(R u1 Z389 1)⟩,⟨Z1126,(R Z5125 u96 96),Z1126,Z1126⟩,⟨(R u117 Z1917 117),Z5958,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2740 117),Z6924,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z618,(R Z4106 u120 120),Z618,Z618⟩,⟨(R Z1338 u122 122),(R Z5312 u87 87),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6193,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z2929 57),Z7083,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3390,Z7290,(R u65 Z28 65)⟩,⟨Z748,(R Z4575 u120 120),Z748,Z748⟩,⟨Z1566,Z5531,Z1566,Z1566⟩,⟨Z2347,Z6486,Z2347,Z2347⟩⟩,⟨⟨(R Z250 u14 14),Z3586,Z7462,(R Z250 u14 14)⟩,⟨(R u4 Z986 4),(R Z4983 u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1789,Z5661,Z1789,Z1789⟩,⟨Z2581,Z6767,Z2581,Z2581⟩⟩,⟨⟨Z456,Z3778,Z7718,Z456⟩,⟨Z1186,(R Z5168 u120 120),Z1186,Z1186⟩,⟨(R u110 Z1964 110),Z6010,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u53 Z2757 53),Z6962,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z640,(R (R Z4204 u87 87) u96 96),Z640,Z640⟩,⟨Z1397,(R Z5351 u96 96),Z1397,Z1397⟩,⟨Z2151,Z6254,Z2151,Z2151⟩,⟨(R u57 Z3014 57),Z7135,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3462,Z7335,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u1 Z814 1),(R Z4696 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 Z1613 64),(R Z5583 u120 120),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u48 Z2406 48),Z6557,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z304,Z3633,Z7506,Z304⟩,⟨(R u53 Z1032 53),(R Z5043 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),(R Z5739 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2639,Z6822,Z2639,Z2639⟩⟩,⟨⟨Z517,Z3806,Z517,Z517⟩,⟨Z1235,(R (R Z5212 u87 87) u91 91),Z1235,Z1235⟩,⟨Z2002,Z6062,Z2002,Z2002⟩,⟨(R u53 Z2808 53),Z6998,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z690 78),Z4310,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1473,Z5411,Z1473,Z1473⟩,⟨Z2189,Z6309,Z2189,Z2189⟩,⟨Z3158,Z7179,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3498,Z7408,(R u4 Z158 4)⟩,⟨Z890,Z4909,Z890,Z890⟩,⟨(R u1 Z1666 1),(R Z5607 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2443,Z6646,Z2443,Z2443⟩⟩,⟨⟨(R u4 Z347 4),Z3680,Z7586,(R u4 Z347 4)⟩,⟨Z1098,Z5086,Z1098,Z1098⟩,⟨(R u68 Z1864 68),(R Z5813 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2700 124),Z6899,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z563 4),Z3866,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1302,(R Z5247 u87 87),Z1302,Z1302⟩,⟨Z2027,Z6124,Z2027,Z2027⟩,⟨(R u64 Z2874 64),Z7046,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z712,(R Z4425 u96 96),Z712,Z712⟩,⟨Z1507,(R (R Z5441 u91 91) u96 96),Z1507,Z1507⟩,⟨Z2219,Z6361,Z2219,Z2219⟩,⟨(R u64 (R u48 Z3274 48) 64),Z7200,(R u64 (R u48 Z3274 48) 64),(R u64 (R u48 Z3274 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3359,Z7251,(R u1 Z14 1)⟩,⟨Z736,Z4493,Z736,Z736⟩,⟨Z1554,(R Z5509 u96 96),Z1554,Z1554⟩,⟨(R u124 Z2284 124),Z6453,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3563,Z7438,(R u1 Z186 1)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z4962 u91 91) u120 120),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1750,(R (R Z5639 u96 96) u120 120),Z1750,Z1750⟩,⟨Z2507,Z6736,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z415 65),Z3733,Z7667,(R u65 Z415 65)⟩,⟨Z1134,Z5133,Z1134,Z1134⟩,⟨Z1937,Z5972,Z1937,Z1937⟩,⟨(R u117 Z2744 117),Z6930,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z626 78),Z4127,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1347,Z5330,Z1347,Z1347⟩,⟨(R u57 Z2095 57),Z6210,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),Z7093,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,Z7296,(R u65 Z32 65)⟩,⟨Z752,(R Z4608 u120 120),Z752,Z752⟩,⟨Z1570,(R Z5547 u120 120),Z1570,Z1570⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6502,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩⟩,⟨⟨(R u78 Z262 78),Z3594,Z7469,(R u78 Z262 78)⟩,⟨(R u68 Z999 68),(R Z4989 u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1803,(R Z5694 u120 120),Z1803,Z1803⟩,⟨Z2598,Z6780,Z2598,Z2598⟩⟩,⟨⟨(R Z465 u14 14),Z3787,Z7756,(R Z465 u14 14)⟩,⟨Z1197,(R Z5188 u120 120),Z1197,Z1197⟩,⟨(R u110 Z1970 110),Z6030,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u53 Z2761 53),Z6973,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z651,(R Z4248 u87 87),Z651,Z651⟩,⟨(R Z1419 u60 60),Z5362,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R Z2159 u46 46),Z6266,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z7150,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3467,Z7347,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u65 Z845 65),Z4708,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1617,(R Z5590 u96 96),Z1617,Z1617⟩,⟨(R u48 Z2410 48),Z6574,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z328 u87 87),Z3641,Z7533,(R Z328 u87 87)⟩,⟨(R u117 Z1058 117),(R (R Z5060 u87 87) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1836 4),(R Z5757 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2661 u123 123),Z6833,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z541,Z3826,Z541,Z541⟩,⟨(R u57 Z1248 57),(R (R Z5221 u87 87) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2007,Z6077,Z2007,Z2007⟩,⟨(R u53 Z2818 53),Z7014,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z4355 u91 91) u120 120),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1485,(R Z5421 u91 91),Z1485,Z1485⟩,⟨Z2195,Z6320,Z2195,Z2195⟩,⟨(R (R Z3206 u122 122) u128 128),Z7185,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3505,Z7413,(R u68 Z163 68)⟩,⟨Z901,Z4919,Z901,Z901⟩,⟨(R u65 Z1698 65),(R Z5612 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2447,Z6661,Z2447,Z2447⟩⟩,⟨⟨(R u68 Z361 68),Z3686,Z7620,(R u68 Z361 68)⟩,⟨Z1107,(R (R Z5098 u91 91) u120 120),Z1107,Z1107⟩,⟨(R u53 Z1881 53),(R Z5833 u120 120),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2715 u120 120),Z6905,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z577 68),Z3875,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1311,(R Z5266 u87 87),Z1311,Z1311⟩,⟨(R u48 Z2032 48),Z6130,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u64 Z2879 64),Z7053,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z716,(R Z4436 u96 96),Z716,Z716⟩,⟨Z1515,(R (R Z5460 u91 91) u120 120),Z1515,Z1515⟩,⟨Z2226,Z6378,Z2226,Z2226⟩,⟨(R u64 (R u48 Z3284 48) 64),Z7220,(R u64 (R u48 Z3284 48) 64),(R u64 (R u48 Z3284 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,Z7266,(R u65 Z20 65)⟩,⟨Z740,Z4510,Z740,Z740⟩,⟨Z1558,(R Z5513 u96 96),Z1558,Z1558⟩,⟨(R Z2318 u46 46),Z6466,(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨(R u65 Z213 65),Z3574,Z7445,(R u65 Z213 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z4969,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1763,(R Z5645 u96 96),Z1763,Z1763⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6746,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z3739,Z7675,(R u65 Z424 65)⟩,⟨Z1150,(R Z5144 u120 120),Z1150,Z1150⟩,⟨(R Z1949 u46 46),Z5986,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2749 117),Z6936,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4169,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1359,(R Z5341 u96 96),Z1359,Z1359⟩,⟨(R u121 Z2119 121),Z6226,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2951 57),Z7110,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3424,Z7301,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u48 Z765 48),Z4646,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1595,(R Z5562 u120 120),Z1595,Z1595⟩,⟨(R u110 (R u78 Z2393 78) 110),Z6534,(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩⟩,⟨⟨(R u78 Z274 78),Z3602,Z7476,(R u78 Z274 78)⟩,⟨(R u68 Z1008 68),(R Z4998 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1814,(R Z5703 u120 120),Z1814,Z1814⟩,⟨(R Z2608 u122 122),Z6786,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u78 Z485 78),Z3793,Z7803,(R u78 Z485 78)⟩,⟨Z1207,(R Z5197 u87 87),Z1207,Z1207⟩,⟨Z1982,Z6042,Z1982,Z1982⟩,⟨(R u117 Z2785 117),Z6977,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4261 u96 96),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5378 u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2166,Z6284,Z2166,Z2166⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7160,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3472,Z7377,(R u4 Z145 4)⟩,⟨Z859,(R Z4716 u120 120),Z859,Z859⟩,⟨(R u64 Z1621 64),(R Z5596 u96 96),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2416,Z6606,Z2416,Z2416⟩⟩,⟨⟨(R Z333 u87 87),Z3647,Z7555,(R Z333 u87 87)⟩,⟨(R Z1070 u87 87),(R (R Z5069 u87 87) u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u68 Z1851 68),(R Z5779 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,Z6854,Z2667,Z2667⟩⟩,⟨⟨Z546,Z3833,Z546,Z546⟩,⟨(R u121 Z1271 121),(R (R Z5235 u87 87) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2012,Z6092,Z2012,Z2012⟩,⟨(R u53 Z2822 53),Z7020,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4368 u91 91),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1497,(R (R Z5431 u91 91) u96 96),Z1497,Z1497⟩,⟨Z2207,Z6326,Z2207,Z2207⟩,⟨Z3257,Z7191,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3530,Z7423,(R u68 Z167 68)⟩,⟨Z913,(R Z4936 u87 87),Z913,Z913⟩,⟨Z1720,(R Z5617 u96 96),Z1720,Z1720⟩,⟨(R Z2451 u112 112),Z6678,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u68 Z371 68),Z3708,Z7634,(R u68 Z371 68)⟩,⟨Z1116,(R Z5115 u96 96),Z1116,Z1116⟩,⟨(R u117 Z1900 117),(R Z5858 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2728 53),Z6909,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3882,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1317,(R (R Z5288 u87 87) u120 120),Z1317,Z1317⟩,⟨(R u48 Z2044 48),Z6162,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2917 57),Z7066,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z720,(R Z4447 u96 96),Z720,Z720⟩,⟨Z1531,(R Z5471 u91 91),Z1531,Z1531⟩,⟨(R Z2236 u123 123),Z6394,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3323,Z7228,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3384,Z7278,(R u65 Z24 65)⟩,⟨Z744,(R Z4540 u120 120),Z744,Z744⟩,⟨Z1562,(R Z5519 u96 96),Z1562,Z1562⟩,⟨(R u110 Z2322 110),Z6472,(R u110 Z2322 110),(R u110 Z2322 110)⟩⟩,⟨⟨Z225,Z3581,Z7451,Z225⟩,⟨(R u4 Z978 4),(R Z4979 u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1773,(R Z5652 u96 96),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6757,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3760,Z7694,(R u65 Z431 65)⟩,⟨Z1155,Z5156,Z1155,Z1155⟩,⟨(R u110 Z1959 110),Z5998,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2753,Z6940,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z635 78),(R Z4192 u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1367,(R Z5346 u96 96),Z1367,Z1367⟩,⟨(R u121 Z2126 121),Z6242,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),Z7116,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3430,Z7308,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z779 u14 14),(R Z4678 u120 120),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R Z5573 u120 120),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨(R u48 Z2402 48),Z6542,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z291,Z3619,Z7495,Z291⟩,⟨(R u68 Z1015 68),Z5021,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1818,(R Z5721 u120 120),Z1818,Z1818⟩,⟨Z2622,Z6800,Z2622,Z2622⟩⟩,⟨⟨Z509,Z3800,Z7820,Z509⟩,⟨(R (R Z1231 u87 87) u120 120),(R Z5203 u87 87),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z1995,Z6054,Z1995,Z1995⟩,⟨(R u117 Z2789 117),Z6986,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z686 78),Z4293,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1469,Z5403,Z1469,Z1469⟩,⟨(R u110 Z2175 110),Z6302,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7170,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3489,Z7386,(R u4 Z154 4)⟩,⟨Z882,Z4905,Z882,Z882⟩,⟨(R u64 Z1625 64),(R Z5602 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2439,Z6624,Z2439,Z2439⟩⟩,⟨⟨(R u4 Z340 4),Z3672,Z7569,(R u4 Z340 4)⟩,⟨Z1087,(R Z5075 u96 96),Z1087,Z1087⟩,⟨(R u68 Z1859 68),(R Z5792 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2690 u60 60),Z6881,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z555 4),Z3840,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1288,(R (R Z5241 u87 87) u96 96),Z1288,Z1288⟩,⟨Z2023,Z6112,Z2023,Z2023⟩,⟨Z2865,Z7034,Z2865,Z2865⟩⟩,⟨⟨Z708,Z4416,Z708,Z708⟩,⟨Z1501,(R (R Z5435 u91 91) u96 96),Z1501,Z1501⟩,⟨Z2214,Z6342,Z2214,Z2214⟩,⟨(R Z3263 u123 123),Z7195,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3539,Z7427,(R u68 Z171 68)⟩,⟨Z917,Z4942,Z917,Z917⟩,⟨Z1729,(R Z5623 u96 96),Z1729,Z1729⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6719,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u68 Z378 68),Z3715,Z7644,(R u68 Z378 68)⟩,⟨Z1121,(R Z5119 u96 96),Z1121,Z1121⟩,⟨(R u117 Z1909 117),Z5868,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),Z6915,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z599,(R Z4056 u87 87),Z599,Z599⟩,⟨Z1325,(R Z5305 u87 87),Z1325,Z1325⟩,⟨(R (R Z2077 u112 112) u120 120),Z6182,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2922 57),Z7076,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z728,(R (R Z4455 u96 96) u120 120),Z728,Z728⟩,⟨Z1535,(R Z5483 u91 91),Z1535,Z1535⟩,⟨(R Z2241 u123 123),Z6410,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3337,Z7232,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3353,Z7242,(R u1 Z11 1)⟩,⟨Z733,(R Z4465 u96 96),Z733,Z733⟩,⟨(R u78 Z1546 78),(R (R Z5504 u91 91) u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u124 Z2276 124),Z6438,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3547,Z7434,(R u1 Z176 1)⟩,⟨Z940,(R Z4952 u91 91),Z940,Z940⟩,⟨Z1738,(R Z5630 u96 96),Z1738,Z1738⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6733,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u1 Z392 1),Z3722,Z7661,(R u1 Z392 1)⟩,⟨Z1127,(R Z5126 u96 96),Z1127,Z1127⟩,⟨Z1919,Z5962,Z1919,Z1919⟩,⟨(R u117 Z2741 117),Z6925,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z619,(R Z4108 u120 120),Z619,Z619⟩,⟨(R Z1339 u122 122),(R Z5317 u91 91),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2083,Z6194,Z2083,Z2083⟩,⟨(R u121 Z2939 121),Z7084,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,Z7293,(R u65 Z29 65)⟩,⟨Z749,(R Z4576 u120 120),Z749,Z749⟩,⟨Z1567,(R Z5538 u120 120),Z1567,Z1567⟩,⟨(R u110 Z2380 110),Z6493,(R u110 Z2380 110),(R u110 Z2380 110)⟩⟩,⟨⟨Z251,Z3589,Z7463,Z251⟩,⟨(R u4 Z987 4),(R Z4985 u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1790,(R Z5668 u120 120),Z1790,Z1790⟩,⟨Z2582,Z6773,Z2582,Z2582⟩⟩,⟨⟨(R Z461 u14 14),Z3780,Z7720,(R Z461 u14 14)⟩,⟨Z1189,Z5171,Z1189,Z1189⟩,⟨(R u110 Z1965 110),Z6018,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2758 53),Z6964,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z641,(R Z4212 u87 87),Z641,Z641⟩,⟨Z1406,Z5352,Z1406,Z1406⟩,⟨Z2156,Z6258,Z2156,Z2156⟩,⟨(R u57 Z3015 57),Z7139,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3463,Z7337,(R u4 (R u1 Z91 1) 4)⟩,⟨Z833,Z4701,Z833,Z833⟩,⟨Z1614,(R Z5587 u96 96),Z1614,Z1614⟩,⟨(R u48 Z2407 48),Z6561,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z306,Z3635,Z7509,Z306⟩,⟨(R u53 Z1036 53),(R Z5047 u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1831 4),(R Z5743 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2645,Z6823,Z2645,Z2645⟩⟩,⟨⟨Z518,Z3808,Z518,Z518⟩,⟨(R u57 Z1239 57),(R (R Z5217 u87 87) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2003,Z6066,Z2003,Z2003⟩,⟨(R u53 Z2809 53),Z6999,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4320 u91 91) u96 96),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1474,(R Z5413 u120 120),Z1474,Z1474⟩,⟨Z2190,Z6310,Z2190,Z2190⟩,⟨(R u64 Z3173 64),Z7180,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3500,Z7409,(R u68 Z160 68)⟩,⟨Z895,Z4911,Z895,Z895⟩,⟨Z1680,(R Z5608 u96 96),Z1680,Z1680⟩,⟨Z2444,Z6648,Z2444,Z2444⟩⟩,⟨⟨(R u4 Z351 4),Z3682,Z7595,(R u4 Z351 4)⟩,⟨Z1101,Z5087,Z1101,Z1101⟩,⟨Z1871,Z5823,Z1871,Z1871⟩,⟨(R u124 Z2701 124),Z6901,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z564 4),Z3868,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1305,(R (R Z5254 u87 87) u120 120),Z1305,Z1305⟩,⟨Z2028,Z6126,Z2028,Z2028⟩,⟨(R u64 Z2876 64),Z7047,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z713,(R Z4428 u96 96),Z713,Z713⟩,⟨Z1509,(R (R Z5442 u91 91) u96 96),Z1509,Z1509⟩,⟨Z2220,Z6362,Z2220,Z2220⟩,⟨(R u64 (R u48 Z3278 48) 64),Z7203,(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,Z7254,(R u1 Z15 1)⟩,⟨Z737,(R Z4498 u120 120),Z737,Z737⟩,⟨Z1555,(R Z5510 u96 96),Z1555,Z1555⟩,⟨(R Z2290 u112 112),Z6454,(R Z2290 u112 112),(R Z2290 u112 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3566,Z7439,(R u65 Z202 65)⟩,⟨(R Z966 u87 87),(R Z4964 u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1760,(R Z5641 u96 96),Z1760,Z1760⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6737,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),Z3735,Z7670,(R u65 Z418 65)⟩,⟨Z1135,(R Z5134 u120 120),Z1135,Z1135⟩,⟨(R Z1945 u46 46),Z5974,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2745 117),Z6933,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z627 78),Z4128,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1348,(R Z5336 u120 120),Z1348,Z1348⟩,⟨(R u57 Z2100 57),Z6211,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2943 121),Z7101,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3418,Z7298,(R u65 Z33 65)⟩,⟨Z753,Z4618,Z753,Z753⟩,⟨Z1571,Z5550,Z1571,Z1571⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6510,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩⟩,⟨⟨(R u78 Z263 78),Z3595,Z7471,(R u78 Z263 78)⟩,⟨(R u68 Z1002 68),(R Z4990 u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1805,Z5696,Z1805,Z1805⟩,⟨Z2599,Z6781,Z2599,Z2599⟩⟩,⟨⟨(R Z466 u14 14),Z3789,Z7757,(R Z466 u14 14)⟩,⟨Z1198,(R Z5189 u120 120),Z1198,Z1198⟩,⟨Z1973,Z6034,Z1973,Z1973⟩,⟨(R u53 Z2762 53),Z6974,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4250 u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1420 u60 60),(R Z5369 u120 120),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R Z2161 u46 46),Z6268,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z7152,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3469,Z7356,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u65 Z849 65),(R Z4713 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1618,(R Z5592 u96 96),Z1618,Z1618⟩,⟨(R u48 Z2411 48),Z6578,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z329,Z3642,Z7540,Z329⟩,⟨(R u117 Z1059 117),(R Z5061 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1837 4),(R Z5764 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2663 u123 123),Z6840,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z543 u91 91),Z3827,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u57 Z1250 57),(R (R Z5222 u87 87) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2008,Z6078,Z2008,Z2008⟩,⟨(R u53 Z2819 53),Z7016,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4356 u91 91) u120 120),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1487,(R Z5422 u91 91),Z1487,Z1487⟩,⟨Z2196,Z6322,Z2196,Z2196⟩,⟨Z3211,Z7186,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3506,Z7417,(R u68 Z164 68)⟩,⟨Z903,(R (R Z4924 u87 87) u96 96),Z903,Z903⟩,⟨(R u65 Z1700 65),(R (R Z5613 u96 96) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2448 u112 112),Z6662,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u68 Z365 68),Z3688,Z7621,(R u68 Z365 68)⟩,⟨Z1108,(R Z5102 u96 96),Z1108,Z1108⟩,⟨(R u53 Z1885 53),(R Z5834 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2722 53),Z6906,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3876,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1313,(R (R Z5273 u87 87) u120 120),Z1313,Z1313⟩,⟨Z2033,Z6138,Z2033,Z2033⟩,⟨Z2882,Z7056,Z2882,Z2882⟩⟩,⟨⟨Z717,(R Z4437 u96 96),Z717,Z717⟩,⟨Z1518,(R Z5463 u91 91),Z1518,Z1518⟩,⟨Z2228,Z6380,Z2228,Z2228⟩,⟨Z3317,Z7221,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z7267,(R u65 Z21 65)⟩,⟨Z741,Z4511,Z741,Z741⟩,⟨Z1559,(R Z5515 u96 96),Z1559,Z1559⟩,⟨(R Z2319 u46 46),Z6468,(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨(R u65 Z214 65),Z3575,Z7447,(R u65 Z214 65)⟩,⟨Z970,(R Z4975 u120 120),Z970,Z970⟩,⟨Z1764,(R Z5646 u96 96),Z1764,Z1764⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6749,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3741,Z7676,(R u65 Z427 65)⟩,⟨Z1151,Z5148,Z1151,Z1151⟩,⟨(R Z1950 u46 46),Z5989,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2750 117),Z6937,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4174 u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1363,(R Z5342 u96 96),Z1363,Z1363⟩,⟨(R u121 Z2121 121),Z6234,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2952 57),Z7111,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3425,Z7302,(R u4 (R u1 Z38 1) 4)⟩,⟨Z766,Z4673,Z766,Z766⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),Z5564,(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6537,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩⟩,⟨⟨Z277,Z3603,Z7477,Z277⟩,⟨(R u68 Z1010 68),Z5007,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1815,(R Z5704 u120 120),Z1815,Z1815⟩,⟨(R Z2610 u122 122),Z6787,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z490,Z3794,Z7805,Z490⟩,⟨Z1208,(R Z5199 u87 87),Z1208,Z1208⟩,⟨Z1984,Z6044,Z1984,Z1984⟩,⟨(R u117 Z2786 117),Z6979,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4262 u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1447,Z5381,Z1447,Z1447⟩,⟨(R u110 Z2167 110),Z6294,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7161,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3477,Z7380,(R u4 Z149 4)⟩,⟨Z864,(R Z4718 u120 120),Z864,Z864⟩,⟨(R u64 Z1622 64),(R Z5597 u96 96),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2417,Z6610,Z2417,Z2417⟩⟩,⟨⟨Z334,Z3649,Z7564,Z334⟩,⟨Z1076,(R Z5071 u87 87),Z1076,Z1076⟩,⟨(R u68 Z1853 68),(R Z5784 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2669,Z6857,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z548 4),Z3835,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1279 121),(R (R Z5236 u87 87) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2013,Z6094,Z2013,Z2013⟩,⟨(R u117 Z2843 117),Z7024,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z705,(R Z4372 u96 96),Z705,Z705⟩,⟨Z1498,(R (R Z5432 u91 91) u96 96),Z1498,Z1498⟩,⟨Z2208,Z6328,Z2208,Z2208⟩,⟨(R (R Z3258 u123 123) u128 128),Z7192,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3531,Z7424,(R u68 Z168 68)⟩,⟨Z914,Z4938,Z914,Z914⟩,⟨Z1723,(R Z5619 u96 96),Z1723,Z1723⟩,⟨(R u48 Z2459 48),Z6702,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u68 Z372 68),Z3710,Z7637,(R u68 Z372 68)⟩,⟨Z1117,(R Z5116 u96 96),Z1117,Z1117⟩,⟨(R u117 Z1903 117),(R Z5859 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),Z6910,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3884,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1319,(R Z5290 u87 87),Z1319,Z1319⟩,⟨(R u48 Z2047 48),Z6164,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2918 57),Z7069,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z722,(R Z4452 u96 96),Z722,Z722⟩,⟨(R u78 Z1532 78),(R Z5472 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2238 u123 123),Z6402,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3325,Z7229,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,Z7280,(R u65 Z25 65)⟩,⟨Z745,Z4550,Z745,Z745⟩,⟨Z1563,(R Z5520 u96 96),Z1563,Z1563⟩,⟨(R u110 Z2325 110),Z6474,(R u110 Z2325 110),(R u110 Z2325 110)⟩⟩,⟨⟨Z228,Z3582,Z7455,Z228⟩,⟨(R u4 Z980 4),(R Z4980 u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1782,Z5655,Z1782,Z1782⟩,⟨Z2560,Z6758,Z2560,Z2560⟩⟩,⟨⟨Z436,Z3761,Z7699,Z436⟩,⟨Z1182,(R Z5161 u120 120),Z1182,Z1182⟩,⟨(R u110 Z1961 110),Z6002,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u53 Z2754 53),Z6943,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z637,(R (R Z4196 u87 87) u91 91),Z637,Z637⟩,⟨Z1394,(R Z5347 u96 96),Z1394,Z1394⟩,⟨(R u121 Z2128 121),Z6248,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2956 57),Z7122,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3441,Z7314,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u78 Z785 78),(R Z4680 u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1609,Z5575,Z1609,Z1609⟩,⟨(R u48 Z2403 48),Z6545,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z301,Z3620,Z7501,Z301⟩,⟨(R u68 Z1016 68),(R Z5025 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),Z5723,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2623,Z6812,Z2623,Z2623⟩⟩,⟨⟨Z512,Z3801,Z7830,Z512⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R Z5204 u87 87) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z1998,Z6056,Z1998,Z1998⟩,⟨(R Z2805 u120 120),Z6989,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4298 u120 120),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1470,(R Z5404 u120 120),Z1470,Z1470⟩,⟨Z2177,Z6304,Z2177,Z2177⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7173,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3491,Z7395,(R u4 Z155 4)⟩,⟨Z885,(R Z4906 u91 91),Z885,Z885⟩,⟨(R u64 Z1626 64),(R Z5603 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2440,Z6629,Z2440,Z2440⟩⟩,⟨⟨(R u4 Z341 4),Z3674,Z7572,(R u4 Z341 4)⟩,⟨Z1088,Z5076,Z1088,Z1088⟩,⟨(R u68 Z1860 68),Z5802,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2691 u60 60),Z6889,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u4 Z557 4),Z3841,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1296,(R (R (R Z5243 u87 87) u96 96) u120 120),Z1296,Z1296⟩,⟨Z2024,Z6114,Z2024,Z2024⟩,⟨(R u64 Z2867 64),Z7038,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨Z709,(R Z4421 u96 96),Z709,Z709⟩,⟨Z1502,(R (R Z5437 u91 91) u96 96),Z1502,Z1502⟩,⟨Z2215,Z6350,Z2215,Z2215⟩,⟨(R u64 Z3266 64),Z7196,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3540,Z7428,(R u68 Z172 68)⟩,⟨Z922,Z4944,Z922,Z922⟩,⟨Z1734,(R Z5624 u96 96),Z1734,Z1734⟩,⟨(R u48 Z2463 48),Z6721,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u68 Z379 68),Z3716,Z7646,(R u68 Z379 68)⟩,⟨Z1123,(R Z5121 u96 96),Z1123,Z1123⟩,⟨(R u117 Z1911 117),(R Z5871 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2736 53),Z6917,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z612,(R Z4064 u91 91),Z612,Z612⟩,⟨Z1328,(R Z5306 u87 87),Z1328,Z1328⟩,⟨(R Z2078 u112 112),Z6185,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2926 57),Z7077,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z729,(R (R Z4456 u96 96) u120 120),Z729,Z729⟩,⟨(R u78 Z1536 78),(R (R Z5484 u91 91) u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2242,Z6414,Z2242,Z2242⟩,⟨Z3339,Z7233,Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33639 ok33639)
