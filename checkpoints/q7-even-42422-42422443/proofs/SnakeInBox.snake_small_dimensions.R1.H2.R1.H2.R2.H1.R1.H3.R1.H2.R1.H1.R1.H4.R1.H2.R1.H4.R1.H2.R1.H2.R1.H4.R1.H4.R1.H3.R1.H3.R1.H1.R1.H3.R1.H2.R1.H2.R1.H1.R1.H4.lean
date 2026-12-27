import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s32583 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136905775325369) (lf 7231916392896497319958) (lf 90117)) (node (lf 95119098552483) (lf 1026922978548154426) (lf 95119098552483) (lf 95119098552483)) (node (lf 11806195463340117327904) (lf 9372080991117006307372) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 69825364451407) (lf 1022413882368851988) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1646761) (lf 3293463) (lf 8560172045895129923620) (lf 1646761)) (node (lf 90673421238057828838834188) (lf 1135024762163740677) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638077641) (lf 1135009369000984634) (lf 15638077641) (lf 15638077641)) (node (lf 1892455) (lf 15235055652) (lf 1892455) (lf 1892455))) (node (node (lf 10403111059) (lf 3342685) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 98962086723612) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192783) (lf 9372081009808703979598) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859755) (lf 5903597691702104670220) (lf 1859755) (lf 1859755))) (node (node (lf 33537051025421) (lf 113258757996572) (lf 33537051025421) (lf 33537051025421)) (node (lf 1116994424494424216) (lf 139646433181724) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076798002144061571270) (lf 1117024657037197402) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958515) (lf 101164599672846) (lf 958515) (lf 958515)))) (node (node (node (lf 1597575) (lf 2072827) (lf 6936696432321592819738) (lf 1597575)) (node (lf 1368227) (lf 1026932874152804428) (lf 1368227) (lf 1368227)) (node (lf 55531042021443) (lf 963869282075836468) (lf 55531042021443) (lf 55531042021443)) (node (lf 139652943757518) (lf 1022431474689376278) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 1155085) (lf 3309873) (lf 103366441533496) (lf 1155085)) (node (lf 130304812884109) (lf 139646903238746) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436448837) (lf 1080976068271833164) (lf 5436448837) (lf 5436448837)) (node (lf 66528037642343) (lf 1022439173015715888) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 98966248267908) (lf 3359083) (lf 98966248267908) (lf 98966248267908)) (node (lf 93091568025196665124454420) (lf 1080966172666970140) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132505178579089) (lf 1080987063388209236) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177957) (lf 6936696424625011425292) (lf 16175177957) (lf 16175177957))) (node (node (lf 4228128791) (lf 126452897726492) (lf 4228128791) (lf 4228128791)) (node (lf 1548349) (lf 1117024657037197340) (lf 1548349) (lf 1548349)) (node (lf 123709622509769) (lf 9371981942711529554020) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056419) (lf 5903651739295679725588) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1613957) (lf 1148555360443678942) (lf 8191210137324945391642) (lf 1613957)) (node (lf 12416524455) (lf 1026933973798649934) (lf 12416524455) (lf 12416524455)) (node (lf 98530627489893313900199942) (lf 1135006070466101300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709622460577) (lf 1022421579353014298) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 113809185431691) (lf 3522881) (lf 114361960628286) (lf 113809185431691)) (node (lf 11476983951) (lf 1135032459483644004) (lf 11476983951) (lf 11476983951)) (node (lf 1062962225558880396) (lf 8486529206778466173004) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905372803301) (lf 1130531062436134972) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5972959257) (lf 3375481) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 963883575726948380) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972369477) (lf 1135043453861691476) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523735119) (lf 118756651761676) (lf 8523735119) (lf 8523735119))) (node (node (lf 10551960982613844508686) (lf 94566926204972) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 8389107741) (lf 918828887621337132) (lf 8389107741) (lf 8389107741)) (node (lf 8389402715) (lf 1022405085738827788) (lf 8389402715) (lf 8389402715)) (node (lf 7852564533) (lf 7231862348601457147924) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 598057) (lf 3195149) (lf 107762877497376) (lf 598057)) (node (lf 11611234443) (lf 131948912214023) (lf 11611234443) (lf 11611234443)) (node (lf 5973286983) (lf 9371864826031473524794) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280644) (lf 1022424878290599968) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11879456911) (lf 3211601) (lf 11879456911) (lf 11879456911)) (node (lf 7583703057) (lf 837764092583575580) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967695) (lf 963883575995449422) (lf 131405666967695) (lf 131405666967695)) (node (lf 909411) (lf 16845946950) (lf 909411) (lf 909411))) (node (node (lf 50031738724379) (lf 3408255) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989974287270038) (lf 138546787287068) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 103367511432038389123694614) (lf 9298194958719975735382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312604388730732592) (lf 7010456380421731205134) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 123156108083344) (lf 98961684070407) (lf 123156108083344) (lf 123156108083344)) (node (lf 1040447) (lf 9371909854331165917228) (lf 1040447) (lf 1040447)) (node (lf 8389304349) (lf 1022407284896333838) (lf 8389304349) (lf 8389304349)) (node (lf 16712130791) (lf 118757188632596) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 155659) (lf 136904835801273) (lf 8191201127926667378710) (lf 155659)) (node (lf 125906229502117) (lf 1135009369605242938) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441185969377509408) (lf 8412553066105004310580) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 6376054863) (lf 1022431474555158548) (lf 6376054863) (lf 6376054863))) (node (node (lf 1812045835) (lf 3195173) (lf 101166210285606) (lf 1812045835)) (node (lf 97318390292621) (lf 123154362794074) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107537483) (lf 9371954898024021098554) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563297027211302) (lf 1022424878693253158) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14161240211) (lf 3375461) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 1080962874132037660) (lf 1466515) (lf 1466515)) (node (lf 101553310987325458780586000) (lf 1117010363385823316) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224444023323630321834) (lf 6493920523659648335884) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 33537319477269) (lf 9060384796) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550600218) (lf 1117015860944044060) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002144061472918) (lf 1144050653250650202) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 811059) (lf 107761669537806) (lf 811059) (lf 811059)))) (node (node (node (lf 1335443) (lf 14020088513050675347516) (lf 7969714100451206758426) (lf 1335443)) (node (lf 2751782949) (lf 1080976069681348684) (lf 2751782949) (lf 2751782949)) (node (lf 97926681079912863791333380) (lf 1080962874132299828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338081) (lf 1044959918186889238) (lf 6510338081) (lf 6510338081))) (node (node (lf 81000833945388945089052676) (lf 3277113) (lf 114361557975096) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 1135030260460388448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 963882476483821644) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66527500754985) (lf 11812167728) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429659287) (lf 3375473) (lf 14429659287) (lf 14429659287)) (node (lf 103916265447589) (lf 927853678659469340) (lf 103916265447589) (lf 103916265447589)) (node (lf 8265082710607389065360) (lf 1035953265466703956) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16980484325) (lf 7231916387398939181068) (lf 16980484325) (lf 16980484325))) (node (node (lf 6375858209) (lf 138546786828293) (lf 6375858209) (lf 6375858209)) (node (lf 8389107771) (lf 1144050653250650140) (lf 8389107771) (lf 8389107771)) (node (lf 136903762043033) (lf 9372063007504822370404) (lf 136903762043033) (lf 136903762043033)) (node (lf 1859763) (lf 8191048004439824875540) (lf 1859763) (lf 1859763)))) (node (node (node (lf 319495) (lf 3162371) (lf 114359544709146) (lf 319495)) (node (lf 15637749925) (lf 1144027564110495822) (lf 15637749925) (lf 15637749925)) (node (lf 127008023060679) (lf 9298185932829023305780) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709957996704) (lf 1022435873004388378) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1140973581) (lf 3227973) (lf 118760409858116) (lf 1140973581)) (node (lf 16040583311) (lf 1080990363466727526) (lf 16040583311) (lf 16040583311)) (node (lf 44535523106831) (lf 9150621000632472748108) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905372803241) (lf 1022439173955239998) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12416393367) (lf 3473785) (lf 12416393367) (lf 12416393367)) (node (lf 12819308695) (lf 1035941170838618140) (lf 12819308695) (lf 12819308695)) (node (lf 5973385285) (lf 1026938369496268886) (lf 5973385285) (lf 5973385285)) (node (lf 1974511) (lf 5682263785514463297550) (lf 1974511) (lf 1974511))) (node (node (lf 6509830173) (lf 1035922479140667399) (lf 6509830173) (lf 6509830173)) (node (lf 103916399665325) (lf 9371864818334892130348) (lf 103916399665325) (lf 103916399665325)) (node (lf 6107602973) (lf 1022420478901846028) (lf 6107602973) (lf 6107602973)) (node (lf 16712114357) (lf 96766955749396) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1253511) (lf 3326221) (lf 114359947362336) (lf 1253511)) (node (lf 12550758563) (lf 138546787287045) (lf 12550758563) (lf 12550758563)) (node (lf 7047028805) (lf 1008908577555513402) (lf 7047028805) (lf 7047028805)) (node (lf 130307766132933) (lf 1022439171941974048) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14026940557) (lf 3359063) (lf 14026940557) (lf 14026940557)) (node (lf 16174686381) (lf 963864884028997660) (lf 16174686381) (lf 16174686381)) (node (lf 122609439662223) (lf 9371909873022863589454) (lf 122609439662223) (lf 122609439662223)) (node (lf 614443) (lf 15235416144) (lf 614443) (lf 614443))) (node (node (lf 102264984453258) (lf 3539327) (lf 102264984453258) (lf 102264984453258)) (node (lf 1515577) (lf 1026938369496236060) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 1026943867054456922) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057856721) (lf 6936696425724523053070) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476967587) (lf 1026919680013271092) (lf 11476967587) (lf 11476967587)) (node (lf 17114325179) (lf 1135001672419590188) (lf 17114325179) (lf 17114325179)) (node (lf 53332690034775) (lf 1130507969604599822) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114783959) (lf 6936669408524805292054) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 548883) (lf 9187586568371679461560) (lf 8191237156723686408214) (lf 548883)) (node (lf 8412526040113556504708) (lf 927853682484691020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277955) (lf 918833285667848244) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862871) (lf 15234924564) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 11476770955) (lf 3227943) (lf 104465416306736) (lf 11476770955)) (node (lf 103915728511141) (lf 131950321729626) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893214411) (lf 927853679062138956) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266394310) (lf 15235072038) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 83417800140907063963435012) (lf 3539301) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638579237) (lf 918836583665713180) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178595533) (lf 125351037190228) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584194637) (lf 6493929530858903093260) (lf 7584194637) (lf 7584194637))) (node (node (lf 1946329101) (lf 6040027141) (lf 1946329101) (lf 1946329101)) (node (lf 105016045559963) (lf 1080989262411497500) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882133) (lf 9298185957018279116896) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056437) (lf 8560289127390813863950) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1089541) (lf 139105000063164) (lf 90170288537626) (lf 1089541)) (node (lf 3288670245) (lf 1144026464598868044) (lf 3288670245) (lf 3288670245)) (node (lf 8412634141899923931268) (lf 963869282344288308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510288977) (lf 1130491477735243802) (lf 6510288977) (lf 6510288977))) (node (node (lf 112711552868493) (lf 3440955) (lf 107764756545596) (lf 112711552868493)) (node (lf 12819243179) (lf 1035953267547095140) (lf 12819243179) (lf 12819243179)) (node (lf 130306155323589) (lf 1035940071327088716) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500738601) (lf 12348842040) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1677910037) (lf 3482023) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025301) (lf 1008918473160097820) (lf 134702591025301) (lf 134702591025301)) (node (lf 8855446076609772716176) (lf 1144039658134208596) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16980484269) (lf 103363488743436) (lf 16980484269) (lf 16980484269))) (node (node (lf 4228079631) (lf 139646903238684) (lf 4228079631) (lf 4228079631)) (node (lf 33539064438813) (lf 810742496564248620) (lf 33539064438813) (lf 33539064438813)) (node (lf 1008925627905540248) (lf 9298276032309361573990) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389599349) (lf 6936696429023057936404) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1368199) (lf 3383707) (lf 6936714450018637217824) (lf 1368199)) (node (lf 1400875) (lf 123151745449991) (lf 1400875) (lf 1400875)) (node (lf 7896134315035445444742) (lf 9372062981116543303732) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 843875) (lf 15234973722) (lf 843875) (lf 843875))) (node (node (lf 2214731789) (lf 3211591) (lf 118761215164496) (lf 2214731789)) (node (lf 1071961176731369614) (lf 1144040758115811430) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100949364644899552838074382) (lf 9298276018015710412876) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150634525732254580904) (lf 1022425980218163268) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14563877013) (lf 3375485) (lf 14563877013) (lf 14563877013)) (node (lf 16577405079) (lf 1144027563506122780) (lf 16577405079) (lf 16577405079)) (node (lf 7852433429) (lf 1135024762163773526) (lf 7852433429) (lf 7852433429)) (node (lf 17114718415) (lf 5682272792713718054926) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214830105) (lf 1144008872278605868) (lf 2214830105) (lf 2214830105)) (node (lf 103916332548268) (lf 94564040474668) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510256205) (lf 1022439170599796748) (lf 6510256205) (lf 6510256205)) (node (lf 1135043461982748852) (lf 101165002326036) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 1253509) (lf 3178773) (lf 127554087092256) (lf 1253509)) (node (lf 33538124898317) (lf 139646903238740) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490512069) (lf 1116994970223018042) (lf 13490512069) (lf 13490512069)) (node (lf 128108474179749) (lf 16845635616) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1204243) (lf 3211609) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 1116987273641295900) (lf 132503030833297) (lf 132503030833297)) (node (lf 8191291231262545068174) (lf 1117005965339344974) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056429) (lf 15235481688) (lf 2056429) (lf 2056429))) (node (node (lf 102264984453258) (lf 98959536390149) (lf 102264984453258) (lf 102264984453258)) (node (lf 8120639513) (lf 1135024762163740700) (lf 8120639513) (lf 8120639513)) (node (lf 119311441649815) (lf 1135030259721961562) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587536) (lf 87970459942926) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 55528357437477) (lf 1116991671687872519) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228358177) (lf 9298185928430976794668) (lf 4228358177) (lf 4228358177)) (node (lf 69825498701911) (lf 1044959917650018318) (lf 69825498701911) (lf 69825498701911)) (node (lf 2023639) (lf 84672461881366) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 1204357) (lf 1024123) (lf 8560289131788860375062) (lf 1204357)) (node (lf 10847144904496058220550) (lf 963882479503720524) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14161600707) (lf 8855355988668131672116) (lf 14161600707) (lf 14161600707)) (node (lf 123160269340878) (lf 1022405086409916438) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 13624270987) (lf 3440941) (lf 114361021104176) (lf 13624270987)) (node (lf 130304812916909) (lf 138546787336197) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 112156226519116) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243941) (lf 1022424879364341808) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 810731505810817156) (lf 3457383) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 102260621656092) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 138546787336276) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315693613) (lf 6936669403027247153164) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214813711) (lf 125353251864604) (lf 2214813711) (lf 2214813711)) (node (lf 9224227824150620029098) (lf 1080990361923141660) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103971162662587912732344344) (lf 9371981940512506298464) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056439) (lf 5903633724897170210836) (lf 2056439) (lf 2056439)))) (node (node (node (lf 565253) (lf 14093884496544902529086) (lf 8191183115727181119514) (lf 565253)) (node (lf 7046832169) (lf 113255738097671) (lf 7046832169) (lf 7046832169)) (node (lf 1630279) (lf 1026919677798596660) (lf 1630279) (lf 1630279)) (node (lf 12986944728738332016672) (lf 1022418280818081818) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 918828891447050372) (lf 3375425) (lf 122058407919676) (lf 918828891447050372)) (node (lf 16040468647) (lf 1117018060839911524) (lf 16040468647) (lf 16040468647)) (node (lf 1062963875027697860) (lf 1144026463994593356) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506789404901) (lf 1130512370738184252) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 2214797333) (lf 3424627) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 1117004865827602460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107619411) (lf 1144040757645852756) (lf 6107619411) (lf 6107619411)) (node (lf 8523751535) (lf 8191246158425383026700) (lf 8523751535) (lf 8523751535))) (node (node (lf 6375530511) (lf 837764097751072812) (lf 6375530511) (lf 6375530511)) (node (lf 4094074909) (lf 837764094328520748) (lf 4094074909) (lf 4094074909)) (node (lf 6376087579) (lf 9372081032898448162936) (lf 6376087579) (lf 6376087579)) (node (lf 8389566565) (lf 8560009907512451268628) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 204817) (lf 3260681) (lf 8191201133424225517600) (lf 204817)) (node (lf 3959775243) (lf 126452763508820) (lf 3959775243) (lf 3959775243)) (node (lf 8486466157489704943750) (lf 8265060181606887161914) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859747) (lf 1022413883174158368) (lf 1859747) (lf 1859747))) (node (node (lf 5436088337) (lf 3375437) (lf 5436088337) (lf 5436088337)) (node (lf 3288703017) (lf 1144050653720461432) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967751) (lf 113255738146894) (lf 131405666967751) (lf 131405666967751)) (node (lf 893027) (lf 1022435875957178438) (lf 893027) (lf 893027))) (node (node (lf 7969822190145161576596) (lf 3473789) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16577454231) (lf 125351037141020) (lf 16577454231) (lf 16577454231)) (node (lf 52232775720983) (lf 9371954913417183887446) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129454063665) (lf 8191029986742780477454) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 123156108083344) (lf 837768495797583924) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150149804) (lf 1135001672419541036) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510190621) (lf 1022399588314824718) (lf 6510190621) (lf 6510190621)) (node (lf 8523800679) (lf 8191237155624174780436) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1384593) (lf 3293461) (lf 101166076067876) (lf 1384593)) (node (lf 33538124849165) (lf 117656804606038) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399365) (lf 1008908577555562554) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041039229092) (lf 1130506871569350692) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10134659219) (lf 3359067) (lf 10134659219) (lf 10134659219)) (node (lf 3959840803) (lf 918833285130780700) (lf 3959840803) (lf 3959840803)) (node (lf 8781650092016033906830) (lf 9371954909019137376334) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056431) (lf 16846143582) (lf 2056431) (lf 2056431))) (node (node (lf 2214830107) (lf 102263507337244) (lf 2214830107) (lf 2214830107)) (node (lf 16711622837) (lf 126450683035676) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 1144039658134208602) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367650955440) (lf 8191147080333092323342) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88255274378863047984037892) (lf 1144013270459334708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094107697) (lf 9371981911925203976236) (lf 4094107697) (lf 4094107697)) (node (lf 8523620447) (lf 1022401787740766228) (lf 8523620447) (lf 8523620447)) (node (lf 13872496543863466164280) (lf 8191075027137100775446) (lf 13872496543863466164280) (lf 13872496543863466164280)))))) (node (node (node (node (node (lf 90119) (lf 136905641238745) (lf 8191147084731138834454) (lf 90119)) (node (lf 125905692565667) (lf 1026922978682372154) (lf 125905692565667) (lf 125905692565667)) (node (lf 1441185969646010416) (lf 7527109350565335220276) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 6376087631) (lf 1022418280415428628) (lf 6376087631) (lf 6376087631))) (node (node (lf 7379454317793767374980) (lf 3326231) (lf 8560262117887677497380) (lf 7379454317793767374980)) (node (lf 90673421238059478307602444) (lf 1135024762768031830) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638143177) (lf 1144016568389943354) (lf 15638143177) (lf 15638143177)) (node (lf 57731273252903) (lf 16845668388) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013723795) (lf 3318163) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 1008905279020367900) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 117653784674388) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056395) (lf 78074720927756) (lf 2056395) (lf 2056395))) (node (node (lf 1946378253) (lf 5637373957) (lf 1946378253) (lf 1946378253)) (node (lf 1531963) (lf 1026943867054456860) (lf 1531963) (lf 1531963)) (node (lf 8191327264458147414166) (lf 1135039055815114842) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974947) (lf 103363622961166) (lf 974947) (lf 974947)))) (node (node (node (lf 1204363) (lf 2089211) (lf 7010483408616565243930) (lf 1204363)) (node (lf 15503515811) (lf 1026932874287022156) (lf 15503515811) (lf 15503515811)) (node (lf 55531042054213) (lf 98962086985780) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843297) (lf 1022435872735952918) (lf 1843297) (lf 1843297))) (node (node (lf 42333143965709) (lf 3375413) (lf 104465953177656) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 139647037456474) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 1117004865827668044) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243913) (lf 1044959919931719728) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1237015) (lf 3391851) (lf 1237015) (lf 1237015)) (node (lf 103916265447603) (lf 1116994970222805020) (lf 103916265447603) (lf 103916265447603)) (node (lf 132506252353737) (lf 1117015860944044116) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980517101) (lf 8191075021639542636556) (lf 16980517101) (lf 16980517101))) (node (node (lf 6375612439) (lf 131950321729564) (lf 6375612439) (lf 6375612439)) (node (lf 4094124085) (lf 1135039055815114780) (lf 4094124085) (lf 4094124085)) (node (lf 136904298930391) (lf 9298240002412830916708) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056403) (lf 6493947549655459119124) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1105927) (lf 1148555360443678910) (lf 104463939911706) (lf 1105927)) (node (lf 15637749927) (lf 1135020364721520718) (lf 15637749927) (lf 15637749927)) (node (lf 98531217785703672605851654) (lf 1144013269855060020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709958062288) (lf 1130507970409906202) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 13892722831) (lf 3547567) (lf 122058542137406) (lf 13892722831)) (node (lf 12819193999) (lf 1144039658604183652) (lf 12819193999) (lf 12819193999)) (node (lf 1062963875027648652) (lf 9150611993433217990732) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136904835899593) (lf 15235252284) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5973155865) (lf 3408249) (lf 5973155865) (lf 5973155865)) (node (lf 12819308723) (lf 113255738097692) (lf 12819308723) (lf 12819308723)) (node (lf 48933972369429) (lf 1144050653250650196) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194343) (lf 122055186694156) (lf 16175194343) (lf 16175194343))) (node (node (lf 10551960982613441822734) (lf 1008900883457245228) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 33538661785629) (lf 918828888023990316) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510305309) (lf 1022407284762116108) (lf 6510305309) (lf 6510305309)) (node (lf 7852433461) (lf 7305649324896429572116) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 79791760605869320014184452) (lf 3244301) (lf 8191246169420499304480) (lf 79791760605869320014184452)) (node (lf 1400995) (lf 136348368306260) (lf 1400995) (lf 1400995)) (node (lf 7047028807) (lf 927843783860142138) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076773038304280612) (lf 1022425977802244128) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14026940559) (lf 3244369) (lf 14026940559) (lf 14026940559)) (node (lf 11216124826914660876304) (lf 918828887084204060) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609439695047) (lf 8265105228598277226574) (lf 122609439695047) (lf 122609439695047)) (node (lf 909387) (lf 1022435876628267088) (lf 909387) (lf 909387))) (node (node (lf 3959644179) (lf 3441023) (lf 3959644179) (lf 3959644179)) (node (lf 1107986675349635222) (lf 139646433132572) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610110882003) (lf 9372026971011221946454) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507192074449) (lf 7674539167076483022862) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1335331) (lf 98962086723589) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 1026915279752085548) (lf 8523341883) (lf 8523341883)) (node (lf 8389238813) (lf 1022408384407977998) (lf 8389238813) (lf 8389238813)) (node (lf 16712130775) (lf 122055723565076) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 286731) (lf 1121531563521933528) (lf 103364159832086) (lf 286731)) (node (lf 6641602578041397330052) (lf 1135009369739460666) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441184869865881632) (lf 8855274923874838855732) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 8523604055) (lf 1022435872601735188) (lf 8523604055) (lf 8523604055))) (node (node (lf 5033271307) (lf 3260709) (lf 103365233573926) (lf 5033271307)) (node (lf 103915460059301) (lf 125353251864666) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214723) (lf 9298185936127558189114) (lf 5302214723) (lf 5302214723)) (node (lf 131407277777095) (lf 1022431475763118118) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7748434236364146507923) (lf 3391845) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 1116991671687872540) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461298454544) (lf 1135024762163740756) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1941613) (lf 6936642381429482881036) (lf 1941613) (lf 1941613))) (node (node (lf 2214830101) (lf 117653515763717) (lf 2214830101) (lf 2214830101)) (node (lf 94905178115550791936065562) (lf 1135030259721961500) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798001593970114710) (lf 1144052852273938522) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 679987) (lf 108861181181966) (lf 679987) (lf 679987)))) (node (node (node (lf 1597587) (lf 139105000128748) (lf 8191075029336124031002) (lf 1597587)) (node (lf 3288670247) (lf 1117004866834595916) (lf 3288670247) (lf 3288670247)) (node (lf 97926681115941660810297348) (lf 1116991671688134708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690018385) (lf 15234940950) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000834017446539126980612) (lf 3309881) (lf 118759604551736) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 1144037459580928096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 8486466156383682871372) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642341) (lf 16845766704) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14429642899) (lf 3408241) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447573) (lf 112155823800348) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855378520966094717072) (lf 1080989262411497556) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 15906676941) (lf 7674638245168773726220) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127759) (lf 138547391594524) (lf 1812127759) (lf 1812127759)) (node (lf 33539064504365) (lf 1144052852273938460) (lf 33539064504365) (lf 33539064504365)) (node (lf 136904298930377) (lf 9372081021903331885156) (lf 136904298930377) (lf 136904298930377)) (node (lf 1728691) (lf 84672327663636) (lf 1728691) (lf 1728691)))) (node (node (node (lf 581639) (lf 3416479) (lf 118757591285786) (lf 581639)) (node (lf 12416589993) (lf 117656804573268) (lf 12416589993) (lf 12416589993)) (node (lf 118211393151171) (lf 9371972909123995729972) (lf 118211393151171) (lf 118211393151171)) (node (lf 1013431976446263456) (lf 1022439171539320858) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 2214731791) (lf 3260741) (lf 122058944790596) (lf 2214731791)) (node (lf 855780697633505422) (lf 1117019160485757030) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 52232238784527) (lf 9150666036628746534988) (lf 52232238784527) (lf 52232238784527)) (node (lf 9150666052579048063176) (lf 1130525565012131902) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14563877015) (lf 3539321) (lf 14563877015) (lf 14563877015)) (node (lf 16577454265) (lf 1080977167783411740) (lf 16577454265) (lf 16577454265)) (node (lf 5973385237) (lf 1035945568885227606) (lf 5973385237) (lf 5973385237)) (node (lf 17114718439) (lf 5903624714399380570126) (lf 17114718439) (lf 17114718439))) (node (node (lf 270361) (lf 1080958477495304236) (lf 270361) (lf 270361)) (node (lf 139100906021045) (lf 927836086876094508) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389353549) (lf 1022421578413490188) (lf 8389353549) (lf 8389353549)) (node (lf 16980549861) (lf 7231952420594004721684) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1384583) (lf 3162383) (lf 8191327234213792120864) (lf 1384583)) (node (lf 12550758539) (lf 138547391594580) (lf 12550758539) (lf 12550758539)) (node (lf 5973352521) (lf 1026922976333430842) (lf 5973352521) (lf 5973352521)) (node (lf 130307766132901) (lf 1130525562998865952) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11879587985) (lf 3424599) (lf 11879587985) (lf 11879587985)) (node (lf 16174686377) (lf 94564040146972) (lf 16174686377) (lf 16174686377)) (node (lf 131405532684431) (lf 1008919572671840334) (lf 131405532684431) (lf 131405532684431)) (node (lf 109412288176133264657432618) (lf 16846028880) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403070090) (lf 126452763508743) (lf 10403070090) (lf 10403070090)) (node (lf 3825639465) (lf 1035945568885194780) (lf 3825639465) (lf 3825639465)) (node (lf 135804653084887) (lf 1035951066443415642) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507057856689) (lf 7010483402019495477262) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013838499) (lf 1026919677798285319) (lf 12013838499) (lf 12013838499)) (node (lf 2089151) (lf 1144008871808548908) (lf 2089151) (lf 2089151)) (node (lf 53332690034767) (lf 1022431474152505358) (lf 53332690034767) (lf 53332690034767)) (node (lf 2089207) (lf 7010456384819777716246) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 548899) (lf 1121531562716496056) (lf 8191246163922941165590) (lf 548899)) (node (lf 8412526040113757855876) (lf 112155823800325) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13624713411) (lf 918833286070501428) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862863) (lf 16845537300) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 13624254603) (lf 3309863) (lf 7674728336952530599984) (lf 13624254603)) (node (lf 97318390243469) (lf 131950455947354) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 927853679464792140) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394278) (lf 16845684774) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 83418980732527781374738436) (lf 3359079) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 29140480991253) (lf 927843783054671900) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353743) (lf 126450683035732) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194605) (lf 8191029985643268849676) (lf 7584194605) (lf 7584194605))) (node (node (lf 4093878293) (lf 8926216220) (lf 4093878293) (lf 4093878293)) (node (lf 103916399648923) (lf 1117018059967332380) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769431) (lf 9371972933313251541088) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007267) (lf 122055320911886) (lf 2007267) (lf 2007267)))) (node (node (node (lf 106501) (lf 1139548161054703804) (lf 91269800181786) (lf 106501)) (node (lf 3825541157) (lf 963883579015348302) (lf 3825541157) (lf 3825541157)) (node (lf 1026930679425286276) (lf 8265105214304626065460) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6510288929) (lf 1022407285701640218) (lf 6510288929) (lf 6510288929))) (node (node (lf 774698310208405636) (lf 3473723) (lf 108864268189756) (lf 774698310208405636)) (node (lf 11879669903) (lf 1035953267681312868) (lf 11879669903) (lf 11879669903)) (node (lf 114912724033677) (lf 1080976068271882316) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642313) (lf 15235219512) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214797335) (lf 3539313) (lf 2214797335) (lf 2214797335)) (node (lf 103915996881045) (lf 1026932871938015260) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 1080990361923141716) (lf 1728595) (lf 1728595)) (node (lf 15906480301) (lf 104463000387596) (lf 15906480301) (lf 15906480301))) (node (node (lf 6375563279) (lf 139647037456412) (lf 6375563279) (lf 6375563279)) (node (lf 68723570860077) (lf 810742496966901804) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117015867454570648) (lf 9372063008604333998182) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121131109) (lf 7231844334202947633172) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1630343) (lf 3178761) (lf 96767761055776) (lf 1630343)) (node (lf 3959791659) (lf 123154362794068) (lf 3959791659) (lf 3959791659)) (node (lf 8486430125394151096454) (lf 9372080995515052818484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876195) (lf 16845586458) (lf 1876195) (lf 1876195))) (node (node (lf 3288473613) (lf 3227975) (lf 122059750096976) (lf 3288473613)) (node (lf 1071961176731336846) (lf 1144040758250029158) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 122609573945547) (lf 9372062994310682837068) (lf 122609573945547) (lf 122609573945547)) (node (lf 9150666052579047833768) (lf 15235317828) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12416458905) (lf 3391869) (lf 12416458905) (lf 12416458905)) (node (lf 12819259543) (lf 117653516222492) (lf 12819259543) (lf 12819259543)) (node (lf 1761367) (lf 1144031961552732246) (lf 1761367) (lf 1761367)) (node (lf 2089199) (lf 5903633721598635327502) (lf 2089199) (lf 2089199))) (node (node (lf 6509830173) (lf 1144008871808172039) (lf 6509830173) (lf 6509830173)) (node (lf 1135011022429913260) (lf 1008900880974118956) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8389402709) (lf 1044959917515800588) (lf 8389402709) (lf 8389402709)) (node (lf 8523817079) (lf 7969840197942238478356) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1384581) (lf 3195157) (lf 96768029491236) (lf 1384581)) (node (lf 33538393350181) (lf 139646433132551) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399367) (lf 1135009369000935482) (lf 14027399367) (lf 14027399367)) (node (lf 130307497435301) (lf 1022408385884373028) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1543675923) (lf 3227993) (lf 1543675923) (lf 1543675923)) (node (lf 1080961228892078224) (lf 1135001672419213340) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8781587041621250719886) (lf 1135020364117262414) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941707) (lf 16846094424) (lf 1941707) (lf 1941707))) (node (node (lf 102264984453258) (lf 98964972404764) (lf 102264984453258) (lf 102264984453258)) (node (lf 11511308765289616048152) (lf 1144031961552699420) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804250415255) (lf 1144037459110920282) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919587504) (lf 6936714440123032567822) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 55528894308389) (lf 1135006071070359604) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228325425) (lf 9371972904725949218860) (lf 4228325425) (lf 4228325425)) (node (lf 6510338135) (lf 15234875406) (lf 6510338135) (lf 6510338135)) (node (lf 2039929) (lf 6936696430122569564182) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1597573) (lf 1040507) (lf 122055857782806) (lf 1597573)) (node (lf 1324114368224616454) (lf 112156226453509) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 14161633475) (lf 9371864822732938641460) (lf 14161633475) (lf 14161633475)) (node (lf 139653010940118) (lf 1022413882503069718) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 11476885643) (lf 3457325) (lf 118759067680816) (lf 11476885643)) (node (lf 130304007577741) (lf 138547391594586) (lf 130304007577741) (lf 130304007577741)) (node (lf 927853687049044106) (lf 1008918473160163404) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66527500755045) (lf 1022425978875985968) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 83572884127876) (lf 3506535) (lf 83572884127876) (lf 83572884127876)) (node (lf 33538661720085) (lf 1008908577555300380) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579145) (lf 139646433181780) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389501005) (lf 8191048000041778364428) (lf 8389501005) (lf 8389501005))) (node (node (lf 4228128795) (lf 125353386082332) (lf 4228128795) (lf 4228128795)) (node (lf 9224227824150620029082) (lf 1117019159478976540) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103972048106303450790821912) (lf 9372026976508780085344) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2023651) (lf 6493929535256949604372) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1155205) (lf 14093884496544902398014) (lf 101165404979226) (lf 1155205)) (node (lf 7046897705) (lf 113258758094926) (lf 7046897705) (lf 7046897705)) (node (lf 56630151028807) (lf 1035926877187555380) (lf 56630151028807) (lf 56630151028807)) (node (lf 123710025179345) (lf 1130504671874973722) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 918828891648401540) (lf 3408193) (lf 127555966140476) (lf 918828891648401540)) (node (lf 12819243151) (lf 1117018059967332359) (lf 12819243151) (lf 12819243151)) (node (lf 936861435992506508) (lf 8412724216084984234060) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136904835916005) (lf 1022431477239513148) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3825410069) (lf 3473779) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 1135019264605519900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134467) (lf 1117024657037197396) (lf 14430134467) (lf 14430134467)) (node (lf 7584211023) (lf 108861046964236) (lf 7584211023) (lf 7584211023))) (node (node (lf 6375858199) (lf 918828890909671468) (lf 6375858199) (lf 6375858199)) (node (lf 8389107765) (lf 8412553061706957799468) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825607806998102042) (lf 1022395190134030348) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389566549) (lf 87970862596116) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 335889) (lf 3293449) (lf 103364830920736) (lf 335889)) (node (lf 1417387) (lf 126452897726548) (lf 1417387) (lf 1417387)) (node (lf 1646665) (lf 8412634134196832010298) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 1022418281220735008) (lf 1876069) (lf 1876069))) (node (node (lf 5436219409) (lf 3440975) (lf 5436219409) (lf 5436219409)) (node (lf 3288702993) (lf 1144052852743716988) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 1117005965339295822) (lf 114912858267791) (lf 114912858267791)) (node (lf 1007725) (lf 1022439174492110918) (lf 1007725) (lf 1007725))) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (node (lf 16577257623) (lf 126450682986524) (lf 16577257623) (lf 16577257623)) (node (lf 48934106488855) (lf 8486529212276024311894) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992464) (lf 82472901722126) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15033704600) (lf 918833288956182580) (lf 15033704600) (lf 15033704600)) (node (lf 1564735) (lf 1144008871808499756) (lf 1564735) (lf 1564735)) (node (lf 8389402653) (lf 1022401787338113038) (lf 8389402653) (lf 8389402653)) (node (lf 8523800663) (lf 107762072190996) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1646737) (lf 3326229) (lf 103365099356196) (lf 1646737)) (node (lf 90671650296583557193433100) (lf 1008923973335646294) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270277) (lf 1035930175722438714) (lf 14564270277) (lf 14564270277)) (node (lf 8707908163813707907236) (lf 1022424878559035428) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10403094675) (lf 3391835) (lf 10403094675) (lf 10403094675)) (node (lf 3959840787) (lf 927840484519739420) (lf 3959840787) (lf 3959840787)) (node (lf 1712209) (lf 9371972923417646891086) (lf 1712209) (lf 1712209)) (node (lf 1958091) (lf 15571116136) (lf 1958091) (lf 1958091))) (node (node (lf 15944730714125) (lf 112155286536197) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622825) (lf 131948912263196) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068487) (lf 1080990361923141722) (lf 135804653068487) (lf 135804653068487)) (node (lf 1085497268139327664) (lf 96766553096206) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 88255274414891845003001860) (lf 918836587491065914) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094107681) (lf 9298239971626505338924) (lf 4094107681) (lf 4094107681)) (node (lf 52232909938767) (lf 1022405086275698708) (lf 52232909938767) (lf 52232909938767)) (node (lf 13872496543863466033208) (lf 87970996813846) (lf 13872496543863466033208) (lf 13872496543863466033208)))))) (node (node (node (node (node (lf 155655) (lf 136905641238713) (lf 96767089967126) (lf 155655)) (node (lf 99517413531813) (lf 1035930177937129530) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441185969646010400) (lf 837768492375031860) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 8523604059) (lf 1022420479438716948) (lf 8523604059) (lf 8523604059))) (node (node (lf 1138699) (lf 3490079) (lf 122056797306916) (lf 1138699)) (node (lf 97318390292645) (lf 1135024762902249558) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 8855446063959214129210) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 1022413883576811558) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14161207443) (lf 3375457) (lf 14161207443) (lf 14161207443)) (node (lf 1532083) (lf 1026919677798285340) (lf 1532083) (lf 1532083)) (node (lf 62128917192781) (lf 1026938369496236116) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056363) (lf 5903624713299868942348) (lf 2056363) (lf 2056363))) (node (node (lf 4093878299) (lf 8926167068) (lf 4093878299) (lf 4093878299)) (node (lf 94905178124558541550665770) (lf 1035951066443415580) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061571222) (lf 1144046255204073562) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974931) (lf 8191210130727875624974) (lf 974931) (lf 974931)))) (node (node (node (lf 1335435) (lf 2056379) (lf 7231844337501482516506) (lf 1335435)) (node (lf 1892519) (lf 1035940073407561804) (lf 1892519) (lf 1892519)) (node (lf 55531042086981) (lf 1008905279020630068) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338137) (lf 1022439171270885398) (lf 6510338137) (lf 6510338137))) (node (node (lf 42334217805837) (lf 3424565) (lf 7969876246530466807864) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 1035951068658057312) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448781) (lf 1135019264605585484) (lf 5436448781) (lf 5436448781)) (node (lf 62129454243881) (lf 11811971120) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10256777027746147745798) (lf 3457387) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973740181) (lf 1135009369000722460) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353681) (lf 1135030259721961556) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177933) (lf 87970325725196) (lf 16175177933) (lf 16175177933))) (node (node (lf 4228128783) (lf 136348368306204) (lf 4228128783) (lf 4228128783)) (node (lf 4094124077) (lf 1144046255204073500) (lf 4094124077) (lf 4094124077)) (node (lf 123709622509721) (lf 9372026978707803340900) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056371) (lf 6936669407425293664276) (lf 2056371) (lf 2056371)))) (node (node (node (lf 122887) (lf 1148555360443547838) (lf 8191237158922709663770) (lf 122887)) (node (lf 11879653541) (lf 1135020364855738446) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821732469624815622) (lf 9371954894725486215220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976446263456) (lf 1022425977399590938) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 927820697673220230) (lf 3178821) (lf 8191291225207982391364) (lf 927820697673220230)) (node (lf 12819161231) (lf 1144039658738401380) (lf 12819161231) (lf 12819161231)) (node (lf 1695823) (lf 9371972922318135263308) (lf 1695823) (lf 1695823)) (node (lf 136904835899561) (lf 16845865020) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268893333) (lf 3424633) (lf 10268893333) (lf 10268893333)) (node (lf 12416606359) (lf 1008919572671741980) (lf 12416606359) (lf 12416606359)) (node (lf 5704933445) (lf 1144052852273938516) (lf 5704933445) (lf 5704933445)) (node (lf 17114734831) (lf 127552744914956) (lf 17114734831) (lf 17114734831))) (node (node (lf 1318945) (lf 1026915281966759980) (lf 1318945) (lf 1318945)) (node (lf 68723570810925) (lf 9150503889449974857772) (lf 68723570810925) (lf 68723570810925)) (node (lf 6107603021) (lf 1022408384273760268) (lf 6107603021) (lf 6107603021)) (node (lf 16980582645) (lf 8560027921910960783380) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1106053) (lf 3260685) (lf 7969930276531855818784) (lf 1106053)) (node (lf 1532075) (lf 136347495596039) (lf 1532075) (lf 1532075)) (node (lf 5436416069) (lf 9371873833230728282170) (lf 5436416069) (lf 5436416069)) (node (lf 107598678058756990325784612) (lf 1022431475360464928) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10805715085) (lf 3260753) (lf 10805715085) (lf 10805715085)) (node (lf 11879686313) (lf 927836086473162780) (lf 11879686313) (lf 11879686313)) (node (lf 113813078204559) (lf 8412679181188222074958) (lf 113813078204559) (lf 113813078204559)) (node (lf 909355) (lf 1022439175163199568) (lf 909355) (lf 909355))) (node (node (lf 3959644171) (lf 3473791) (lf 3959644171) (lf 3959644171)) (node (lf 1107989974287171734) (lf 117653784674332) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 119311441748167) (lf 9298276023513268551766) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192074417) (lf 8191048001141289992206) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2617548835) (lf 98964972716084) (lf 2617548835) (lf 2617548835)) (node (lf 1564859) (lf 1035922479141044268) (lf 1564859) (lf 1564859)) (node (lf 12839366270349736509468) (lf 1022413881966198798) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 2040055) (lf 127553281785876) (lf 2040055) (lf 2040055))))) (node (node (node (node (lf 548875) (lf 1121531563521933496) (lf 8191210135125922136086) (lf 548875)) (node (lf 8412490009117514285188) (lf 1144016568860000314) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1597507) (lf 9297996781644673400884) (lf 1597507) (lf 1597507)) (node (lf 8523604047) (lf 1022439171136667668) (lf 8523604047) (lf 8523604047))) (node (node (lf 9597722763) (lf 3309861) (lf 101166881374256) (lf 9597722763)) (node (lf 95119232770189) (lf 125353386082394) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107553867) (lf 9372062984415078187066) (lf 6107553867) (lf 6107553867)) (node (lf 131407277777063) (lf 1022435873809694758) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 46732801155093) (lf 3424613) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824083) (lf 1135006070465789980) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461164236816) (lf 1144031961552699476) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584194661) (lf 8191020978444014092300) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214830093) (lf 117653515763719) (lf 2214830093) (lf 2214830093)) (node (lf 94905178124557991190806554) (lf 1144037459110920220) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777753) (lf 8486529217773582450784) (lf 1777753) (lf 1777753)) (node (lf 111830139851395718072385586) (lf 114358739402766) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1597603) (lf 1139548161054703804) (lf 87971265249306) (lf 1597603)) (node (lf 3825541159) (lf 1135019265209892940) (lf 3825541159) (lf 3825541159)) (node (lf 97926681115943860034904068) (lf 1135006070466052148) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690018337) (lf 16845553686) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000834017453136398098436) (lf 3359035) (lf 122058139484216) (lf 81000834017453136398098436)) (node (lf 8707709976289488437388) (lf 1144037459110920199) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 1008918473160212556) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454227497) (lf 1022420481854636088) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 963853893275631750) (lf 3441009) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 134702859493557) (lf 963882476215304220) (lf 134702859493557) (lf 134702859493557)) (node (lf 8855446076609906966672) (lf 1117018059967332436) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 15906676909) (lf 96766418878476) (lf 15906676909) (lf 15906676909))) (node (node (lf 4228079639) (lf 138546786828295) (lf 4228079639) (lf 4228079639)) (node (lf 33539064504349) (lf 6862999537914772619308) (lf 33539064504349) (lf 33539064504349)) (node (lf 136904298930329) (lf 9298240003512342544486) (lf 136904298930329) (lf 136904298930329)) (node (lf 9224480056518695862450) (lf 6493974571253223391252) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1171591) (lf 3514795) (lf 122056126218266) (lf 1171591)) (node (lf 15637815465) (lf 8926216276) (lf 15637815465) (lf 15637815465)) (node (lf 127008023044291) (lf 9371981916323250487348) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709555343520) (lf 1130525562596212762) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 3288473615) (lf 3342661) (lf 127556503011396) (lf 3288473615)) (node (lf 1071961176731369638) (lf 1135033558861054054) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 52232104501263) (lf 9298239989218691383372) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150666052579048063144) (lf 15235268670) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10805780629) (lf 3187075) (lf 10805780629) (lf 10805780629)) (node (lf 12416508055) (lf 1117005965339246620) (lf 12416508055) (lf 12416508055)) (node (lf 48933972254741) (lf 1080981565830021206) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911055) (lf 6936642382528994508814) (lf 16040911055) (lf 16040911055))) (node (node (lf 270353) (lf 1135001673023848492) (lf 270353) (lf 270353)) (node (lf 139100906021037) (lf 927836087278747692) (lf 139100906021037) (lf 139100906021037)) (node (lf 6107537437) (lf 1022425976460066828) (lf 6107537437) (lf 6107537437)) (node (lf 16980549813) (lf 7969822183543728963604) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1646727) (lf 3211535) (lf 118757993938976) (lf 1646727)) (node (lf 1417261) (lf 138546787287047) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 1035930175722389562) (lf 7047094345) (lf 7047094345)) (node (lf 134705812644037) (lf 1044959918857977888) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14027071633) (lf 3490135) (lf 14027071633) (lf 14027071633)) (node (lf 16174686353) (lf 1026915279751708700) (lf 16174686353) (lf 16174686353)) (node (lf 131406606491791) (lf 1026933971449757774) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958125) (lf 1022439175700070488) (lf 1958125) (lf 1958125))) (node (node (lf 12483518610) (lf 138547391594503) (lf 12483518610) (lf 12483518610)) (node (lf 8120639541) (lf 1080981565829988380) (lf 8120639541) (lf 8120639541)) (node (lf 122610110881943) (lf 1080987063388209242) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507057660081) (lf 7674566188674247294990) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8338730055520019054755) (lf 1035926879268028468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228358201) (lf 9298167914032467279916) (lf 4228358201) (lf 4228358201)) (node (lf 69825498701915) (lf 1022435872199081998) (lf 69825498701915) (lf 69825498701915)) (node (lf 16577781975) (lf 7674539171474529533974) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1121530463204868280) (lf 8191291199919214952470) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 112159112200268) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 8265060178308352278580) (lf 14161584323) (lf 14161584323)) (node (lf 140202699579599) (lf 1022401787874983958) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 10403045515) (lf 3375405) (lf 107763951239216) (lf 10403045515)) (node (lf 130304007577765) (lf 136348368306266) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 8412643151291691417676) (lf 13758980235) (lf 13758980235)) (node (lf 9076870067985174806694) (lf 1022418282294476848) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 83418980840614172431630340) (lf 3408231) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286629) (lf 102260219002908) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085573265) (lf 131948912263252) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389501029) (lf 82472767504396) (lf 8389501029) (lf 8389501029))) (node (node (lf 4093878285) (lf 6040027143) (lf 4093878285) (lf 4093878285)) (node (lf 103916399583387) (lf 1135032458745249820) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769429) (lf 8855473106447699329120) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007251) (lf 127552879132686) (lf 2007251) (lf 2007251)))) (node (node (node (lf 172037) (lf 2089087) (lf 7231916395095520575514) (lf 172037)) (node (lf 7046766629) (lf 113255738097669) (lf 7046766629) (lf 7046766629)) (node (lf 1026932878448541828) (lf 9150548929844295155764) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510223393) (lf 1022408385213284378) (lf 6510223393) (lf 6510223393))) (node (node (lf 918813498284261508) (lf 3522875) (lf 114361826410556) (lf 918813498284261508)) (node (lf 12819243175) (lf 1080989263820882020) (lf 12819243175) (lf 12819243175)) (node (lf 130306155323533) (lf 1117004865827717196) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642281) (lf 16845832248) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3825410071) (lf 3359091) (lf 3825410071) (lf 3825410071)) (node (lf 134702322458773) (lf 1035940071326973980) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 1117019159478976596) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007367613317292) (lf 8191237151226128269324) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6375858203) (lf 810742499852582956) (lf 6375858203) (lf 6375858203)) (node (lf 68723570860061) (lf 9297969755648862617644) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117012018962432152) (lf 9372081023002843512934) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121131093) (lf 7969714097152671875092) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 139271) (lf 3211529) (lf 8191183119025716002848) (lf 139271)) (node (lf 3020251147) (lf 125353251864660) (lf 3020251147) (lf 3020251147)) (node (lf 8486466154191170060422) (lf 918836584202731578) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892579) (lf 1022407286104293408) (lf 1892579) (lf 1892579))) (node (node (lf 5435957261) (lf 3293511) (lf 122060286967896) (lf 5435957261)) (node (lf 1071961176328683662) (lf 1135039056419192944) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114912858300559) (lf 9372081008709192351820) (lf 114912858300559) (lf 114912858300559)) (node (lf 9150666052578913616040) (lf 16845930564) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14563942553) (lf 3416479) (lf 14563942553) (lf 14563942553)) (node (lf 12013854871) (lf 6040485916) (lf 12013854871) (lf 12013854871)) (node (lf 48934106587207) (lf 8486511197877514797142) (lf 48934106587207) (lf 48934106587207)) (node (lf 1958095) (lf 6936651389728249266190) (lf 1958095) (lf 1958095))) (node (node (lf 6509830169) (lf 1144008872412823596) (lf 6509830169) (lf 6509830169)) (node (lf 138551150198964) (lf 1026915279752036396) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510256157) (lf 15234859020) (lf 6510256157) (lf 6510256157)) (node (lf 8121147495) (lf 103364025614356) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1646725) (lf 3227925) (lf 6936804524210208047140) (lf 1646725)) (node (lf 26941055082509) (lf 139647037456468) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270279) (lf 1144016568389894202) (lf 14564270279) (lf 14564270279)) (node (lf 134705543946405) (lf 1022418281489170468) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1812111379) (lf 3277145) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 1144008871808172060) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 1144027563506221134) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941675) (lf 1044959923018727518) (lf 1941675) (lf 1941675))) (node (node (lf 18143888236565) (lf 98959536390151) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 123151745499164) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631495) (lf 1117018059967332442) (lf 122609976631495) (lf 122609976631495)) (node (lf 8892402629997261095088) (lf 90169483231246) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 55528894341157) (lf 1135006071204577332) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228325409) (lf 8855473077860397006892) (lf 4228325409) (lf 4228325409)) (node (lf 69825498701903) (lf 16845488142) (lf 69825498701903) (lf 69825498701903)) (node (lf 66527500640313) (lf 7010483406417541988374) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 1138823) (lf 1007707) (lf 127553416003606) (lf 1138823)) (node (lf 11342766243) (lf 112159112249420) (lf 11342766243) (lf 11342766243)) (node (lf 8338874188302428700867) (lf 927840485325258804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 139653010940110) (lf 1130507970141470742) (lf 139653010940110) (lf 139653010940110))) (node (node (lf 13624369291) (lf 3522861) (lf 122057602613296) (lf 13624369291)) (node (lf 103915460010125) (lf 138546787336199) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 1026932871938080844) (lf 1679437) (lf 1679437)) (node (lf 57731273498697) (lf 1022431476434206768) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 810731505810817156) (lf 3211625) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 1026922976333217820) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353741) (lf 1026943867054456916) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389500973) (lf 84671790792716) (lf 8389500973) (lf 8389500973))) (node (node (lf 6375612443) (lf 126452763508764) (lf 6375612443) (lf 6375612443)) (node (lf 9224218816401005428890) (lf 1135033558256893980) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103972048137830297584074776) (lf 9372081019704308629600) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023635) (lf 6789077440436839301140) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1220741) (lf 14093884496544365527102) (lf 103364428267546) (lf 1220741)) (node (lf 11342766245) (lf 1008919575289135182) (lf 11342766245) (lf 11342766245)) (node (lf 56630151012419) (lf 1080962874132348980) (lf 56630151012419) (lf 56630151012419)) (node (lf 123710025179297) (lf 1022420479841370138) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1171471) (lf 3440961) (lf 107764890763326) (lf 1171471)) (node (lf 16040583345) (lf 1117018060974129252) (lf 16040583345) (lf 16040583345)) (node (lf 8707800064226900869260) (lf 8855446073854818779212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108608659625) (lf 1130525564877914172) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5972893717) (lf 3539315) (lf 5972893717) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 1144026463994478620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 1135039055815114836) (lf 14430134419) (lf 14430134419)) (node (lf 8523735143) (lf 8191291194421656813580) (lf 8523735143) (lf 8523735143))) (node (node (lf 6375858191) (lf 94566926155820) (lf 6375858191) (lf 6375858191)) (node (lf 4094009373) (lf 9297996777246626889772) (lf 4094009373) (lf 4094009373)) (node (lf 6510305365) (lf 1022399588180606988) (lf 6510305365) (lf 6510305365)) (node (lf 8389566517) (lf 6125057704176870785044) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 598033) (lf 3326217) (lf 8191210140623480274976) (lf 598033)) (node (lf 11611234467) (lf 131948912214021) (lf 11611234467) (lf 11611234467)) (node (lf 4899528773) (lf 8855355991966666555450) (lf 4899528773) (lf 4899528773)) (node (lf 57731139018789) (lf 1022420480244023328) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9731956877) (lf 3457359) (lf 9731956877) (lf 9731956877)) (node (lf 7583703085) (lf 1144052852877934716) (lf 7583703085) (lf 7583703085)) (node (lf 131406606508239) (lf 1135020364117213262) (lf 131406606508239) (lf 131406606508239)) (node (lf 893003) (lf 1044959921408114758) (lf 893003) (lf 893003))) (node (node (lf 3959660571) (lf 3359103) (lf 3959660571) (lf 3959660571)) (node (lf 855785096216887446) (lf 131948912214044) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 52232641372183) (lf 9298185951520720978006) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488510992432) (lf 5903651735997144842254) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 15033704592) (lf 98961684070405) (lf 15033704592) (lf 15033704592)) (node (lf 516155) (lf 963864884297777196) (lf 516155) (lf 516155)) (node (lf 8389304397) (lf 1130488178395004942) (lf 8389304397) (lf 8389304397)) (node (lf 7986798679) (lf 108861583835156) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1384601) (lf 3162391) (lf 7231979450987862016036) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 1026938371845161046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 1080966172667232314) (lf 15638012101) (lf 15638012101)) (node (lf 9003056068993060733092) (lf 1022425978070679588) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 12013707411) (lf 3490139) (lf 12013707411) (lf 12013707411)) (node (lf 1482931) (lf 98961684070428) (lf 1482931) (lf 1482931)) (node (lf 53331750412365) (lf 9150621001731984375886) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958059) (lf 16846225512) (lf 1958059) (lf 1958059))) (node (node (lf 33537051025429) (lf 112155286536199) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622809) (lf 136347495645212) (lf 16711622809) (lf 16711622809)) (node (lf 122609976533143) (lf 1117019159478976602) (lf 122609976533143) (lf 122609976533143)) (node (lf 974965) (lf 6936804512115580141582) (lf 974965) (lf 974965))) (node (node (lf 88255274414894044026257412) (lf 102263507550266) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094042145) (lf 9372026947921477763116) (lf 4094042145) (lf 4094042145)) (node (lf 69825364451415) (lf 1022407285298987028) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905775456473) (lf 8191093041535610290198) (lf 136905775456473) (lf 136905775456473)))))) (node (node (node (node (node (lf 548871) (lf 136905641107641) (lf 8191183113528157863958) (lf 548871)) (node (lf 125905692598437) (lf 1080966174076698682) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441185969645944864) (lf 837768492777685044) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 69825364418639) (lf 1022425976996937748) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1006739467) (lf 3178789) (lf 96768163708966) (lf 1006739467)) (node (lf 103915728511147) (lf 123154228576346) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302231115) (lf 9298167921729048674362) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563847118798886) (lf 1130506871703568422) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013756563) (lf 3514795) (lf 12013756563) (lf 12013756563)) (node (lf 1466531) (lf 1035926877187244060) (lf 1466531) (lf 1466531)) (node (lf 62127843418129) (lf 1035945568885194836) (lf 62127843418129) (lf 62127843418129)) (node (lf 1663147) (lf 6051198665889813790732) (lf 1663147) (lf 1663147))) (node (node (lf 18143888187405) (lf 5637373959) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665754) (lf 1080987063388209180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076770979996205891734) (lf 1135043453861691482) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974899) (lf 104463134605326) (lf 974899) (lf 974899)))) (node (node (node (lf 1597579) (lf 2072701) (lf 7674566195271317061658) (lf 1597579)) (node (lf 1384489) (lf 1035940073541779532) (lf 1384489) (lf 1384489)) (node (lf 97926090784102505085681668) (lf 1026919677798547508) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338129) (lf 1130525562327777302) (lf 6510338129) (lf 6510338129))) (node (node (lf 80999653353768227677749252) (lf 3473717) (lf 107764488110136) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 1135030260326170720) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5167947789) (lf 1144026463994544204) (lf 5167947789) (lf 5167947789)) (node (lf 66527500755017) (lf 15235153968) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 118207768879251) (lf 3285391) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996995749) (lf 1144016568389681180) (lf 103915996995749) (lf 103915996995749)) (node (lf 8855446076609906966728) (lf 1144037459110920276) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175177901) (lf 90169349013516) (lf 16175177901) (lf 16175177901))) (node (node (lf 6375612431) (lf 136347495137287) (lf 6375612431) (lf 6375612431)) (node (lf 4094124061) (lf 1135043453861691420) (lf 4094124061) (lf 4094124061)) (node (lf 136903762043081) (lf 9298276031209849946212) (lf 136903762043081) (lf 136903762043081)) (node (lf 1859795) (lf 7010456383720266088468) (lf 1859795) (lf 1859795)))) (node (node (node (lf 188423) (lf 9408965512754617893054) (lf 107762474844186) (lf 188423)) (node (lf 12416524453) (lf 1144027563976278094) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821735768226848774) (lf 9150611980239078457396) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709958062240) (lf 1022431474957811738) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1187857) (lf 3195205) (lf 114362363281476) (lf 1187857)) (node (lf 16040386703) (lf 1080990363332509798) (lf 16040386703) (lf 16040386703)) (node (lf 52232238784583) (lf 8855473095452583051340) (lf 52232238784583) (lf 52232238784583)) (node (lf 136905372803273) (lf 1022431477373730878) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10805780631) (lf 3449251) (lf 10805780631) (lf 10805780631)) (node (lf 12819308711) (lf 1026933971449659420) (lf 12819308711) (lf 12819308711)) (node (lf 46734814781461) (lf 1008923970718351446) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194319) (lf 5534689832924518449166) (lf 16175194319) (lf 16175194319))) (node (node (lf 270365) (lf 1035922481221517356) (lf 270365) (lf 270365)) (node (lf 68723570810909) (lf 9298077842039919706156) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389353557) (lf 1022413881831981068) (lf 8389353557) (lf 8389353557)) (node (lf 16712114405) (lf 90169885884436) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1187975) (lf 3293453) (lf 8191291205416773091360) (lf 1187975)) (node (lf 1400971) (lf 136348502523988) (lf 1400971) (lf 1400971)) (node (lf 5973286981) (lf 102260621869114) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076771388835266596) (lf 1022435873407041568) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11879456909) (lf 3342673) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 94563637493788) (lf 11879686289) (lf 11879686289)) (node (lf 122609439694991) (lf 9298122896727891165262) (lf 122609439694991) (lf 122609439694991)) (node (lf 811051) (lf 1044959922079203408) (lf 811051) (lf 811051))) (node (node (lf 6107389979) (lf 3506559) (lf 6107389979) (lf 6107389979)) (node (lf 1107989973884518550) (lf 1008923970718318620) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 119311441748119) (lf 9372081014206750490710) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507191877809) (lf 84671925010446) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11208532131) (lf 98962086723591) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 1116987273641672748) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 1022420479036063758) (lf 1826911) (lf 1826911)) (node (lf 17114783975) (lf 5903651740395191353366) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 286739) (lf 1121531563521802424) (lf 104463671476246) (lf 286739)) (node (lf 8412526037914533249156) (lf 1144016568994218042) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4765294659) (lf 9371783757939645825076) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 1044959918052671508) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 10403029131) (lf 3162407) (lf 103365904662576) (lf 10403029131)) (node (lf 103915460059277) (lf 126452763508826) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214667) (lf 9372080998813587701818) (lf 5302214667) (lf 5302214667)) (node (lf 128108608413863) (lf 1044959919260631078) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46732801187861) (lf 3457381) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1144013269854748700) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 123151745499220) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389533805) (lf 81373255860236) (lf 8389533805) (lf 8389533805))) (node (node (lf 4093911069) (lf 117656804573212) (lf 4093911069) (lf 4093911069)) (node (lf 105016045559987) (lf 1035953265466703900) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332287348821) (lf 8855464099248444571744) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023669) (lf 118756785979406) (lf 2023669) (lf 2023669)))) (node (node (node (lf 7158066364012550996100) (lf 139105000128700) (lf 8191093043734633545754) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 1144026464464650316) (lf 7046766631) (lf 7046766631)) (node (lf 918844288368394372) (lf 1144013269855010868) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332689952801) (lf 1022405086678351898) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552835723) (lf 3391803) (lf 104466221613116) (lf 112711552835723)) (node (lf 11879669927) (lf 1144037459715145824) (lf 11879669927) (lf 11879669927)) (node (lf 112713566560397) (lf 1026932871938129996) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500738633) (lf 1044959920468590648) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1253401) (lf 3457393) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 112156226453532) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855446076609906933904) (lf 1135032458745249876) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16980484301) (lf 101164465455116) (lf 16980484301) (lf 16980484301))) (node (node (lf 6375563287) (lf 138547525812252) (lf 6375563287) (lf 6375563287)) (node (lf 68723570860085) (lf 7527082324569524437036) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117015867454570696) (lf 9372026979807314968678) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2007157) (lf 6789122476433113088020) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1237127) (lf 3547567) (lf 127553684439066) (lf 1237127)) (node (lf 15637881001) (lf 9060434004) (lf 15637881001) (lf 15637881001)) (node (lf 127008023109831) (lf 9372026952319524274228) (lf 127008023109831) (lf 127008023109831)) (node (lf 827491) (lf 1044959918455324698) (lf 827491) (lf 827491))) (node (node (lf 5435957263) (lf 3162439) (lf 122059079008326) (lf 5435957263)) (node (lf 1071953479747289230) (lf 1135033558995271782) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100949364644900102929465414) (lf 9372026965513663807564) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855486620552901755048) (lf 16845881406) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12416393365) (lf 3219847) (lf 12416393365) (lf 12416393365)) (node (lf 16577405095) (lf 1135020364117164060) (lf 16577405095) (lf 16577405095)) (node (lf 5704818709) (lf 1117010363385856086) (lf 5704818709) (lf 5704818709)) (node (lf 1958119) (lf 81373390077966) (lf 1958119) (lf 1958119))) (node (node (lf 794657) (lf 1135001673158066220) (lf 794657) (lf 794657)) (node (lf 139100905971885) (lf 9298086849239174463532) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389353501) (lf 1022431474018287628) (lf 8389353501) (lf 8389353501)) (node (lf 16443547829) (lf 8560117993903508357140) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1187973) (lf 3244303) (lf 122056528871456) (lf 1187973)) (node (lf 26941055131685) (lf 138547525812308) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047159881) (lf 1080966172667183162) (lf 7047159881) (lf 7047159881)) (node (lf 134705812644005) (lf 15235022880) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14027202705) (lf 3178841) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 1035922479140667420) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297862) (lf 1035941170838716494) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941731) (lf 1044959922616074328) (lf 1941731) (lf 1941731))) (node (node (lf 12483518602) (lf 139646903238663) (lf 12483518602) (lf 12483518602)) (node (lf 8120639529) (lf 1117010363385823260) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 1117015860944044122) (lf 135804250415303) (lf 135804250415303)) (node (lf 132506789224625) (lf 8191075022739054264334) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1351717) (lf 1080962875541815348) (lf 1351717) (lf 1351717)) (node (lf 4228358193) (lf 9371954890327439704108) (lf 4228358193) (lf 4228358193)) (node (lf 6510338139) (lf 1130525561790906382) (lf 6510338139) (lf 6510338139)) (node (lf 2023655) (lf 8191048005539336503318) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1138821) (lf 2056315) (lf 114359276273686) (lf 1138821)) (node (lf 1324080283297005574) (lf 112155823800327) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 13624729795) (lf 8412634130898297126964) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621446862) (lf 1130488178931875862) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 11476787339) (lf 3391789) (lf 108863462883376) (lf 11476787339)) (node (lf 103915728511117) (lf 136348502523994) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198019) (lf 963882476215369804) (lf 13893198019) (lf 13893198019)) (node (lf 1908841) (lf 1022420481317765168) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840616371656237060) (lf 3424615) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538930286613) (lf 963872580610506780) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178595473) (lf 136347495645268) (lf 132505178595473) (lf 132505178595473)) (node (lf 7315693645) (lf 5903651734897633214476) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214813719) (lf 123154362794012) (lf 2214813719) (lf 2214813719)) (node (lf 105015911211163) (lf 1144039658134208540) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865737) (lf 9298194964217533874272) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007219) (lf 5682272796012252938260) (lf 2007219) (lf 2007219)))) (node (node (node (lf 303109) (lf 14093884496544902529118) (lf 96767358402586) (lf 303109)) (node (lf 3825606697) (lf 113258623877198) (lf 3825606697) (lf 3825606697)) (node (lf 1026932878649892996) (lf 1008905279020679220) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332287299617) (lf 1022413882771505178) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7527046280383705464964) (lf 3350935) (lf 118759872987196) (lf 7527046280383705464964)) (node (lf 11879637135) (lf 1080989263955099748) (lf 11879637135) (lf 11879637135)) (node (lf 130305886822541) (lf 1135019264605634636) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751456828358694338600) (lf 1022424880169648188) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5972893719) (lf 3391859) (lf 5972893719) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 1080976068271767580) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107603027) (lf 1135033558256894036) (lf 6107603027) (lf 6107603027)) (node (lf 7584211047) (lf 107761535320076) (lf 7584211047) (lf 7584211047))) (node (node (lf 4228046863) (lf 837764097616855084) (lf 4228046863) (lf 4228046863)) (node (lf 4094074925) (lf 7527109346167288709164) (lf 4094074925) (lf 4094074925)) (node (lf 1117015867454455960) (lf 9298276037806919712880) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121131061) (lf 8191075026037589147668) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 335879) (lf 3227913) (lf 101165807632416) (lf 335879)) (node (lf 3959775267) (lf 125353386082388) (lf 3959775267) (lf 3959775267)) (node (lf 8486466157489772093574) (lf 918836584605384762) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859779) (lf 1022408385615937568) (lf 1859779) (lf 1859779))) (node (node (lf 3288604689) (lf 3342663) (lf 127558247841886) (lf 3288604689)) (node (lf 1450033) (lf 1135043454465704056) (lf 1450033) (lf 1450033)) (node (lf 122609573945543) (lf 963883575726997582) (lf 122609573945543) (lf 122609573945543)) (node (lf 909421) (lf 1022431477910601798) (lf 909421) (lf 909421))) (node (node (lf 14564139161) (lf 3441021) (lf 14564139161) (lf 14564139161)) (node (lf 12819161239) (lf 123151745450012) (lf 12819161239) (lf 12819161239)) (node (lf 52232775721031) (lf 9298167937122211463254) (lf 52232775721031) (lf 52232775721031)) (node (lf 1974385) (lf 7010438366023221690382) (lf 1974385) (lf 1974385))) (node (node (lf 10805772432) (lf 837768495663366196) (lf 10805772432) (lf 10805772432)) (node (lf 138551150198956) (lf 1116987273641623596) (lf 138551150198956) (lf 138551150198956)) (node (lf 8389402701) (lf 16845471756) (lf 8389402701) (lf 8389402701)) (node (lf 8121147479) (lf 104463537258516) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1253521) (lf 3277077) (lf 8560118002699601379364) (lf 1253521)) (node (lf 33538393350157) (lf 117656670388310) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638012103) (lf 963872580879171642) (lf 15638012103) (lf 15638012103)) (node (lf 9003074085041039229124) (lf 1022420480512458788) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1812127763) (lf 3342681) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 837768490630152220) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125265038) (lf 8412724217184495861838) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958115) (lf 15235530846) (lf 1958115) (lf 1958115))) (node (node (lf 18143888236557) (lf 98965106622492) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 125351037190172) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631447) (lf 1135032458745249882) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367919390896) (lf 91268994875406) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88253503491431971867082756) (lf 1144013270325116980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228259873) (lf 9298194935630231552044) (lf 4228259873) (lf 4228259873)) (node (lf 6510338127) (lf 1022399588717477908) (lf 6510338127) (lf 6510338127)) (node (lf 13872496543863466164312) (lf 7674566193072293806102) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1204359) (lf 1007675) (lf 6493974574551758274586) (lf 1204359)) (node (lf 1384615) (lf 112156226453511) (lf 1384615) (lf 1384615)) (node (lf 1613893) (lf 9371873829932193398836) (lf 1613893) (lf 1613893)) (node (lf 1144037465621446862) (lf 1022425977131155478) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 7453250302387237781643) (lf 3211569) (lf 127555160834096) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 138547525812314) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388921869) (lf 1035940071327039564) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731273498665) (lf 1022435874480783408) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 98966046916740) (lf 3260777) (lf 98966046916740) (lf 98966046916740)) (node (lf 93091568025198314593337364) (lf 1035930175722176540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556881) (lf 1035951066443415636) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315497005) (lf 6051252709085342334988) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214780943) (lf 126450682527751) (lf 2214780943) (lf 2214780943)) (node (lf 9224227823600260169882) (lf 1144040757645852700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048137830297449857048) (lf 9298194966416557129828) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023603) (lf 82473304375316) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1351813) (lf 115457101795695841518534718) (lf 7231979445490303877146) (lf 1351813)) (node (lf 11879653543) (lf 1026933973664432206) (lf 11879653543) (lf 11879653543)) (node (lf 56630687948871) (lf 1116991671688183860) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025113761) (lf 1130506870898262042) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9961593089371192508422) (lf 3473729) (lf 108864402407486) (lf 9961593089371192508422)) (node (lf 16040468623) (lf 1135032459349426276) (lf 16040468623) (lf 16040468623)) (node (lf 1062963875027697804) (lf 9298167931624653324364) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905372803303) (lf 1044959920737026108) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3825475609) (lf 3252619) (lf 3825475609) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 113255335444508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117661905731730) (lf 1144046255204073556) (lf 117661905731730) (lf 117661905731730)) (node (lf 7449927759) (lf 114358605185036) (lf 7449927759) (lf 7449927759))) (node (node (lf 10551960982613844508694) (lf 94563637493767) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 8389107757) (lf 9371783753541599313964) (lf 8389107757) (lf 8389107757)) (node (lf 6510305357) (lf 1022401787203895308) (lf 6510305357) (lf 6510305357)) (node (lf 7852564565) (lf 6936714443421567451156) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 598041) (lf 3178765) (lf 104464342564896) (lf 598041)) (node (lf 12550774955) (lf 131950321729620) (lf 12550774955) (lf 12550774955)) (node (lf 5436416071) (lf 9150503897146556252218) (lf 5436416071) (lf 5436416071)) (node (lf 59930162274341) (lf 1130506871300915232) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 10805715087) (lf 3490127) (lf 10805715087) (lf 10805715087)) (node (lf 7583703081) (lf 810742494416699420) (lf 7583703081) (lf 7583703081)) (node (lf 122609573945487) (lf 1144027563506171982) (lf 122609573945487) (lf 122609573945487)) (node (lf 892971) (lf 15235334214) (lf 892971) (lf 892971))) (node (node (lf 6107144219) (lf 3383707) (lf 6107144219) (lf 6107144219)) (node (lf 1107989974287270054) (lf 136347495596060) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103367511432038939215151174) (lf 9371972927815693402198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510795824) (lf 6936669404126758780942) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 123156108083344) (lf 98964972666932) (lf 123156108083344) (lf 123156108083344)) (node (lf 8523341883) (lf 9298122878036193493036) (lf 8523341883) (lf 8523341883)) (node (lf 5704884253) (lf 1022405085873045518) (lf 5704884253) (lf 5704884253)) (node (lf 17114800375) (lf 114359142055956) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1646745) (lf 3211543) (lf 104464611000356) (lf 1646745)) (node (lf 90673421238059478307651596) (lf 1080981567373705302) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564335817) (lf 1116994970223067194) (lf 14564335817) (lf 14564335817)) (node (lf 9003074083391570215076) (lf 1044959919126413348) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14161191059) (lf 3539291) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 963869282075574300) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434573) (lf 9372062995410194464846) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859787) (lf 5460875833932270125068) (lf 1859787) (lf 1859787))) (node (node (lf 1946378261) (lf 112159246352412) (lf 1946378261) (lf 1946378261)) (node (lf 136901614280857) (lf 138546787336220) (lf 136901614280857) (lf 136901614280857)) (node (lf 135804116066455) (lf 1135033558256894042) (lf 135804116066455) (lf 135804116066455)) (node (lf 958547) (lf 8191183109130111352846) (lf 958547) (lf 958547))) (node (node (lf 88255274414894044227608580) (lf 102263507599418) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 3825606689) (lf 9372062976718496792620) (lf 3825606689) (lf 3825606689)) (node (lf 6376087639) (lf 1022408384810631188) (lf 6376087639) (lf 6376087639)) (node (lf 136905775456441) (lf 8191102048734865047574) (lf 136905775456441) (lf 136905775456441)))))))
set_option maxRecDepth 524288 in
private def p32583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2032662c7990f2233144078ce52396055473851cb99ca1e443cc8cc5101a1b1c36491cb23a639c48f18a409ad3474477c4a418e061be43bb8eeb23ca03ac041911f009a3b842798df509922902672c7910f32331440686bf0d8e1b2440791cb23a61be467291f10eee3bac8fa85a31ad147d68f287030df247d4041911f009a2acc53e8ee109e610fc52051f581ce375c7758703097e129465785c7193947c636386c923c7478c2e385d323e247d2672d1f70f221e64662880d0d7e1b1c40791cb23a601c403485ad0b52052c0a88e2d1c2647e46728511086e3b542a791e299cb208c30b84571df23b84672855d1a9147e67758d698c6a35a42e38d1ca3ef1e643c88cc5101e472c8e988231af247dc2d685c11b2547de3c88799198a20348e588231d6a1b1c36491dd07fe0bb475551f5951a2a2c0414ce58bfa180467251f3911221528f8c5210a4a32ec2e58d68998b472c8e986f9198a1ddc8f891e39a2217048f151f18bc247be2e38b76a3db167c42cc06310b223d28f1cd111a3a172c28e8c9c998b20948e691cb23c61dbc8f282d70d7e1b1c1b483a10e06331425f8436a3d347a442b51eb91e647a649f88e2a3cf0bc40414cc59bae3bac4118703104a12f476a84a31982316c66283df23b245e28f2ceeb0e06010401d84bd1daa375c2518a20a3c71be43b982e923c320941eb51df8e0a1be41208083009a0b528eecac3158a020a8e5c7a10df220943c886c123961dcc33c829107a5476e10a8362a3b3437420151d792ca46fc8d551d582ae020a8e9cd77104a322c5ca81611ca605be412816d82de008c0b651d18a22185a8e7c60119cd473614b83d6a3971e843cc87c90d8220341948678a393094c1d98388a38f0ba43a482d0916b0e2445a85baa38b0d9c1af8101029204b28acc23103ed0fa6411875307d122d645a88c311fd095e129825703ed24864a388ea8dd71bac3ad91591241237e48388dea387055c12580ef0105470646188b4a37f24c448c51bd92ba22b441cc81b10721e1c1c251bb8a5a25428dcc75d05ae0b328dbc0ef0a6246d604082f2a3670f7486f51538e26454a8d8c825079a20c28a5c651229546be3ec873d106d46b607080c4a35710fc34251a982f2062c7d351a78d9a46961258380a34715f41b351a18a2213ca8cfc4910971467623e8082a337216403148ab920622aa8ccc68f0da121464288894a32f1c943b851958e7220da8c9c7490eed249649286eaa3231d14420518f8fd221024a9c8190fb620ea425c84b12a5463627f875ea317099438451899172101a47cc95f11f120f640d883ca30f01ec03f81d8a30b113c0ee51838e8220f28c0c1db20dd45fe4a98955117543b641290ec8b6702f40e045af8b5e01fc2d94589904a0f9c42345838b121e742c1517d8e8e1c2224cc499092e00ba8bdd14d22f3206c3ec873d10711a263288688a2ef19543a6844f0fda1a528bac491224d45ce3dd8c2a87d30fa4421517187d6210a8b7c243047a19e247ec85112421baa426c84d11f9451e8a38c3ea2db255447d516b892a124c0175169805605aa20dc09d08360424017516785ba1d728b2c6990d0d458e48b8962a2c3195c32c802ea2bf1cbc418515d92a62554495515ba1b624a28acc95f1251449e3999126a2af1ce48aac81b1071454e16e875ea2a3194c3e587290cf1453e82f8fd7030e3cca8a6d14512b9245e4a389169247248c375514b887e1a228a4c5350abd20de40d8836a28f2c2c2e48c2aa28b257c4a84859924e21628a1c3090f5a04141b051418822114a1a0c03f047a079c1074337866e1e5c1a0513f81d60782059c03b052e02ca07ec0ff01fa1eb289ec2ff073144ee3f8812ca2731d2405d80b30e4a44de04982670e1144d617e8360a26700f43e4812083bb1fbc0ee51318ac615ac3d6512f807a053c041512d83ce0832895c053082e124422844e389c6105c22850d9a1b244a422b845509ae104425c512988e211cc25c50d989c64362893c82504be1c22892c74d09221c22890c25b2241000600680010a9e109a120c0510482020a08cc0fb023115ee07d814f023115d62bd85750f59448e0a981d6a2431d3c167511f80a611dc041511da0e21d64834511b852e0bca88cc29d2221445e07d832f023144561c88168a22703940eb5111807602ca444c94f1111443e0a981de919f2534467510d8a32020a885c0e7016920b641087290f9620b2884c4810105441e4a88851115a24d41c286e70f191b6636c86df0f1a0e1449c89471161441607c811ea2071d5427c452d92be22b2293c52700f614b2875c64f0f821c64875510185fe0cfa87fc6530ced43f63f887aca1f7206c1f1815d0762094c1c448c192d2101c427c84f118143e623d880aa1ef059c1c650f5860a1eb21e2c7bd0e3a0f1441450ef904a0c141cc48af903643bc428895121ce22bc4258961107620f43be86d71051439e1c3878121cd43ce4b090f192aa22ba877c81b115a25741c38787107543b61828265073120ce4108832a1d707d433350e986da1012873c3890dbe20a2872c47d0da5248e4aa89228e371ec438d8828a1c71edc1b687faa1c3104423887c70865437e40e81670711437645c90db92be25720eec6550e9e089434a41db83b601dc0ee50d9882e1162423c7eb108d1b3603b807d05e51b2e36580810d99) (ReplayFast.packedGroup 6 0x14843bb837f0a2e246474986bf0d2e205c3d287571ce223cc40482ed010605447168eb50df21ddc1748e129d07018c8f981f69c5b1ee438a864f067a0cec0f783a10cc620a4486894712ad384e41283d307f63b12479ceeb0f221e647498e7101b21fcc4078ef308d6050431b850b11c624fc479859f0b3a154c71684550056104476a854d1c26053c08d4e2d8aa6208c38186f91dc2156c2ab8e2d1df2052404180e109e6188222bc7910f322fc44dc86c90df214843bb89191d261afc3ab87f3098a3bac73880d91d72203c77981410c6e3b0422b8e8301c23a1a760ceeb1de611ac26287a30f32154c2ce88f3127e238c2868ec11d06161c0708ecf8292020a760c49d08a645040138ed50946442c6eb4eb99dd63ae42d4808301c237d474184cb0ad23be275cceeb098a208c22b8e831dc2038426380831df216b430b4e93940a280c4074ce591de21f64a6887c946716b40414a0382a6280a48cc6f90e06013402984f3123220246728e83146524de4aa89370f193a0e7758ee1099237d2519c7a3009e014c3cc858714663bcc2ad8ee099cb013c716452193722fc429087990f223394407876f0d923a0c743c37d01053a0e38286f91cf3013402882ce9aaf23c4439c94f10e514865f8837f1372339407480ed0a4a14846ab4d9788ce167a6abc65b1de639c46ab8dd69ad3218442a4d57886e3b542a484a70c66326a672c76f1012355c0768eb519ca3aaa4fac5c113e9355e404876f0d923ad4755891901060554672c3ff1ce12ed668785dd195927d62e585c719352466028804f0f321e941b1451793721afc3648bf110461e943cc86f90f2224643bb89f5101e273c6728517176a020c2d48d6913b12ed629089d993b22ed465f85c51a492ed62de85bf1949145e3cc8791101e33945da808301c6145a5dac5a91aad145e38286f90a2e0b3a4eccd71196e174468c45178bce1e643c8880f19ca2ed441187030df20d5c4ec851709f2365c041844b1aaf05546ab49d98bce1e643d1882513b2162c2298027005605cc6fa81b31ca5355e6ab86291ce1355e4118d9d1ae217f46ab4d9799ca145c04185a90c36115427c4ce58b5a322e2928082976b1e643c8880f1d9e1e943cc83db176a3394645808299cb0f6c38286f9198927d637c89190eee26e43648bf10e0a27d41ed8bb506fa020c662c0e305a12ed61ed87a50f32282e027805106cd27d64dc86bf0d920dfc5f88a0b06fa27d2542c3b9077a2ed2505c6f912321ddc07187051d9e0d1c16749f59012193c41188170f461e644128083223e013c54f8add14162b3c2c3873d0fb22a142fe853906f220fc4fa896305ee321e3e08939928e24e43c64aa9927e23ca522c94d10d5276641189d91b1634042fd8d6693b327648e78d5093b317f43038cf2923326e41bf8bf10f321e4448c880f06fa2762520c7d90e7a161c2c285e7087220fc8b1868493b31b2435f87990f22203c4ec876f0d2e193c40b87a30e061be417691df0106447c1ed82bb009e2b3c2c384f30e7a1f645208a451509276632d8823104a323c56e837d01060bc460083a506f20f4c1098c5303ea39e248cc91913b2208c6c58d450b7a36724eccbf113721b24411891915ba1dbc2d680831a8a039c4118d8b0e0612fc2e28cd4923326e4404876f0d7e1b2434b837f0cb6193c5f887030df21d5c48c86230b5a168c5208aa9190e1f6c40b87030df201340288053159e2764279873d148b20fc8eb8a44990f281404180c701ce038425f84371dd639c46eb8df51daa00cc2528087031a119428680a915a72384430c94f10c12aa65428cc49483179c52085fd0c022a14673808301c213d2520c5e7153e3544041860701c213d46794919923235c454f8ad2923326e440486bf0d921a5c1bf864f17e2205c3d28799104a29046438d970e7a1f6455485a90296355c2fe83df107e2594498891923b61a1a554caa9198b0bb40414a41937220243b786c917e21e943cc89cf1481322e0a5836095a72fc44dc876f0d9229065028eeb0c6a39c2502c155140703ac04149d98f4a1e641ed835e939f013c028836293730dfc5f887a10f321be43c887730ee22034672824b01de273c4ec80830482014c34989b9159d273e4e789d9807e010477e8e830cba3b524e7c0ef0f221e64406824b05ae339404182410df21e843cc869300a61ee438a8791101a0da44118817104a26e45028ad307520f7c201917f105126e677e8e930d063b821bfcbf10f421e6437c8791198a0dfc50186c10ee61dc433b880d0cf2092c0778041010609044e788251d8a0efc1dd83a9137208244ec49cf8df21e843cc869300a620945678a0b14820e941d189cf041227d2520cec11d0e1a0c75c4a0397e21be45208a0304961b243b94bf18f321be43c886c70ee22eee23f880a94070dfc66287050df220945dd87771406322c55f8ac1010603a41548bf0940720947628eab07520ff45018a011ce2472e076808297770dfc662882523963b141df83a91776280c50091e6a3970dfc662882519162afc560808305e22fc65f883a51d8929061bf8cc50f321e4440686c90d8e3b1475a83fb07f239c4755876f14810dfe6628799104a1e446728ec506fe203c75a815507f639c21bfc6c106fe472c64583a31891472e1bf86c118130eec1d48c0899cb1e643c8880b02ae)) (q (ReplayFast.packedGroup 6 0x2084418482b904220aa26ac04d09a9438640c91f297e31c845f84eb58e4e3ad2424c04121c109ce13b82731e4d0056424801488af117c22b409981321c2220cc4550cae10643d652038e0209ac13487ad240314ec29e802ea3ff416c85a8637216d47f682d90a107fe423a24dc02b0046126a8fdc73d0d0d135607184d523ed47e63c9879b101547de04c80c4a3eb09941f282d09f8719541128fc2a3e7207440f8c80a3e31f1c360880aa3d31c640fa827ca3cf17e43028d70a3cb1964380820f054d474e85683ff20dd43e63ec87db1ac120561be91d28cef1f1c87c86769027204c3c78814a3c728cc32651df82aa0782519c5ab146545268a48b3b194a172465b51db8296052440751d78e8e124427a51d386f6020a8e8c18b031a3c328e7c7e50d920dec40651bd803a007c0b55149a292177c2e68d18a2932d842e28b7ea0eb071c0e78b8a9f7f1d1c28887769e0f436c48448ad90323c1a428c85111593b563ca8567101d3b0632789091146198c18e869706d220324aec7b90e2a20a640c882880373b540208bf100362a9c4f4401b80363ad4760907510321c543dc882912a2257c553895d00363efc75a8ec120ea3b544eb83d307be42bc3f291489f7f3b541bf8aa71f7d41d61df83a9136d3efe3a489f70fbe45c2760caa70fca006c1bf8ed51f723efc1329075103201045f889e90f721c54414895112be257475a9149060a3b028a4c3db22f227b432a91489f7f2a9c4fb4fb98fbe0fa276ac30f1d6a006c1dd8fb91daa0f4c7614fb980360c3c75a837f1daa0f4c1dd8eb50e9201045f887e522e23efc7dc8ac314020f7c8574fb9877600fc7dc907b215e07d41ef89b6a2f7229c44dc93111353efe1dd87bd1d6a01045f883db22923efc1dd87bd007e1c547dc891320f607d44e34fb9807e3ee44e84fbf95863efc4e251498e921afc34982b51e3d451683d8fd50632428276ac265061e3ad41bf8ed4a21700ec020851d0985420e0e78e6ea103071c6fd8dc102f638ba83ac03b007e0e841df9075055626d283ec63d03bd41de21f8edaa0eb00f401f87c92201414686e84049f8b3eec0bd8f249f871afc3f08a429f830a1c3844fbf8e3a244c5584fbd838e3eec792817b20593ee60fa907a9f671d1c28987769e3f1afc3a187729e0f20a48a291bc91bb24c446e4efd9362173c5504ef387c2244a775c5fd106d3b860e7905a9ad3256c4278402922720648bd882890d715943d6401b803601045f88abf1d6a27343c9803f10d627cc0fa83b707b239da018c2f70639006e018801a921f0c7444cc90f1262229a00dcd691d6a1d2400d86bf159a01045f88abf00de005c032837f11320b5c3bb891304ca0f9438482d109aa0312489c9cd007e28241d2891310d60f4c83d49138f9220141e9905107fe41d244cc9cd0e321a5c327891310d627cc3e083b70cc624344a3889904fa09441298a091dab0c141f28ec187b20e62489c7e50e321a5c32787970f5e1f24402866313e6242448683b712be251c489889904fa1b941298a0907d20f9456d835f0fb208543434d699d6a27340208bf1157e07d46b44eb987ae0cfa75ac03b007e0ba412d82a69c2724344a388989ad327cc553c7c910d52a0e37e877693730f54155496d8c1e192a435c03d007e0bf41bc833c8037006c01f8e81003601045f88abf1da6197477d485784523a3a267cd6900c5006e018801a84ab018c6b480ac821b1d1c2898770806301c403781d680370434018801b099e1f244f98a6b0f5e1e3c0208bf1157e193c1bf87490ee61dc416b82e9139a1c641db825504fa22644a3890d0cce1094516851d137245c456d410d80822fc455f84cf0f9227cc0fa89cd05d20432018ca83159a133c3e489f314d601045f88abf007a00fc34f81f31f8a42042a69083100e0dac83b401b80622a0c56684cf0f9227cc535804117e22afc01e8065003600fc03a89ab021e215c7e08e13084a114c51687470a221dc242bc9ab007a01040e38fb30cba3ee2086c03b007e1dcc37e82a680632a0c56684cf0f9227cc535878f00822fc455f803b007e0dfc3a487730ee20ad415b82e91086273456d83b703ea2a9c42b8f750062032c0648f1e80631f244f98a6b00822fc455f896d0062043242bc03d007e043c1ec8fbe821b01045f88abf12da00fc05f84c507c23ad483e851d084a28b2018c03d007600c401f804110de21ac49f894d10ae217c031810d1e0e3f0421280a8954f00fc020869d08464202541c4cf0f1e0894521c7430d25133e1bf84cf15b61f7c3a2917091d714b445c44cf899e290c3a387710a2614445168aa70ba229aa267c4cf0bea181c5538a8311b71f8c2d1880a899f1d2475c8aa70e821dc427d851d145a121c76084cf11b6251c4758ed50fca202a76ac58d0b462a0c53587db22913b0621c8ed510161a442d18ec09dab1f843f18ec1959a10fc5414eb9898a188c3a487711d6b01bc03a89b90a51384e01e803f1f8a3f0c3418fbc97e3194c5f849b9954e144452185f5106a26e25f8c7c70d8219da4dccaa700e201bc0ef88178c3a1e960e7906e86ff0dfc01d80410e06130440b87a512332a6c2e28a6a8f4b17743d248f39262243a40bca2d143a171c3d2ca150b962932290c73d0d09145e49f885700c5115e28591e900c50dfe22b87910f322fc44dc86c90df2) (ReplayFast.packedGroup 6 0x4b1e1df83a907762eb2962c3b908094b0e21c8560a57f097c95f929ea1fb209418290fca58305448f952bf8f2e0e72953c305254d4af61f09182a5770c341ce52b987f2415a95bc0e501754ad63a682230d294ace047816aa56302540b552af83563daa956c7cd07960bfc41986f507394a3e18283e7251e4a42955c86510ed4aa617b83a3070d4a9e1f28265073d4a8e8cd92a299cb33942cd52a58fa620ea29fc1090a7e009c0b552a391ea166a950c7c510154a7e39883cd106549f63f2927ca53b08941b3529b81aa143456980aaa5330404096521986f24862946c16707ba4a3294bc3a717454a560ed816d20594a4e3a892918fd60f9c421528f8dfa0e7a946c3a9129d4a2e3988832a4fb1f2493e438d91fe21348e0896707194a260f78662a50f1d343f6844f0d214a160fa87c10cc50e361f1883d10761b943c3838ca4330bf490c52838f9a20ca49dc7eb0ea624ea940c7c5101d49fe3ea8938a4fb0de4407527b84b60aa293cc25b05a149de3e787aca4eb096c384527384120cfa938c3930f5949be82f83912059486e3e7921aa4db480c1ce526b8a1e1244921c74d248549a63ef8844a4cf02340175265841219e2931c70705514986395820ca4bf05542db807b03bd497637485baa4b701dc2985259a0b241748159257872205b214fc29f0e11489629a9224a4ab21cc42a525384124946396867ea49f1cac219524d874a094c1c4524b8eaa1c221ccc25f0731492617f87aca48f0f74918524587c220ea048c0912221490e22784eea4831054217523f8fce1d2c420523d8e3a0efc414523b9186238a91cc69708721a42874c1c721d148de2c687f6a46b453441441eb83d6082a919c41108a148c641491bb070d48be34a869104861b52916c197201d48ae080913aa45315347f15227884e233403152258b22157a361c7290f9620aa33bc6c30ced488e4258942a443055c2da521f8056114a48dc1570b6d245612786ce91db1ecc34d87f891bf123429c8915123645b446f88ed0b7613440d58560a43b053c08e50f78e2e43da90dc209067148663e4833aa42f049443e8852a42b1cbc4155213812a0312908c10102d1483e04680c4a41b143c24884eea4171f7c42052098ea6463a903c1c720d947ee3978832a3cb1d448c751c98b2643528e2c0ed03b146ae3a88613108145c67b881a11eb545661228212a2731f14406511b849a1b3a88bc7b50b2a1fda87bc4250cc1439e3a8884089e31bec27850d98822115276ac01510a53b062c887f69c5b1f047604a419036290222bc04b08ad095601982549407206471648b5903e22d24afc65323c9255650591c48db700ec89c46d98db61b624a7c81921cd19de3298676929b1f748d5494780a643624a2c81f21ed24fe32891fa927b1e7476a493b904645c2290c6510a4124c61258a0284af00dc12b492f903e4722493c03722b1048601d8120923f053c88b490b81ce446a1c4c81f071119863278660822300d408846858ca21a120fec03703f907e601b81f883f700dc0fd41f7806e07da214c0390851109e01c8426885700e421540ab806602aa053c033014d02a601980a8815b00cc0564125808e049208ac035022902fe02280be8433012410c42178092085a08bc035022d10b601c842c83ff00dc0ff421b8092086a089c0350225110e0258442888b012c222444180961102223c04b088d20ee40d883a8d0f1944343489792aa225a483c955121521764af885c91d3257c47448cb924e232a445c92711152196493886491cb249c48f48d3924e2392464c93f1191224649f889090eb24fc43a48c3927e234a44ec8c3113923b648388ec910b241c442492592622492486c931125d240e4a38944914b251c4524901928e243245bc8b71201233645b88cc91ef22dc47b48e7916e239a46bc8b711ad228648188a09127240c449488d92062232463c94f118d00564a68014911f2534447478d927a1e3249ac93b0f19217649a878c80c72174031485b90b6018a42ac85500c5214e4298062a2cb1cdc328916491f718141f18167070e1e2c40d83890dd21e1c372883f12c2255447d85baa307206c8c14385903e0e121c6c81f07190e1e40f83868717207c1c5471b90321c6a41fc81b107d16ee40e85ba8cc7193c33146658c9e1992333c64f0ccd47de02691f6a35b01348d64a438caa290a8ebc51123ad3efe3928fbea2171c94885437f90420dfa8e3c25b238d46464119190a40b1d4c2c4518f9046463a89dc04f227502ce07380b2a2df194c8b7514180a645028afc82122bd44f6412913c89c7014c271512d847a44b22bdc03d0af5046601e811888ab014c22a445980a61162229c05308a511460298450908b208c42248439046210a420c8231081211e4118846841b00fc106439f904a0e7a417c821105d02e601d80b8816b00ec05a41ed8cb207b220ec6570839047e01e811e823700f408d46958caa1a52882c03d220904b6027812c818b013406240b7807602da05dc03b0175047601e811ca3e700f409046798ca619e233ec6530cf91a4e32a86928d231954348420b807e082a109c03f0425083e01f820e842300fc1084431808210c2217c041085d10d60208434886701042194437808210da1ccc82507310e6e412839a873b20941ce43c590320f1233dc6530cf519fe329867e9063))) (q (q (ReplayFast.packedGroup 6 0x34c469f86991a714fe64b090f1070d4fde7bb8810a7eb3abc1ff8ea2a7e7194c32b93f188f610ca707c1791c1d4fbe074852897771b1c3b84abb8f361e4c2408bba954b1e6c37b86ff0f4e1954027804d00a62a942c584f914f62aec51e53ed848e083a9f5d1f31c21499672d8e55063237ea8ccce6f1d660ffc7534f8f9db63bb42ad8e249f17057c63c4e0f9c9e062c0c68e0f1ba63e0607d808f22c13dde32986551eeb01fc03e86ce92bf01e407580e512bd33960ae92a89577181c83b4a6581de14ba475c8eb080d27ae39c87d322a921663e792648cdb0e043f98ce502490cd602383351eb515fe42c859886ab1bb437a82d0866b01247bb804b1f160d541a68f810afe1f243e7866d1f1e27ac23b84711f2a0cd47c449eb8f9e1f240248f7700963e2c6fa8f8923323e5419ac7f5157629947ba854d066a3d3a336c14b0ae211d42da457f80923ddc1a68f8106aa012c7c591051e9e19b47c7814b0ae211d42da88490f8e200c7c483410afe3e52336d1051e9e01247bb834d1f020d540258f8b13d615347c484710cd927ae0248f7713c20c647ba83410cde1f1c7ca87f514c919b68828f4f06aa012c7c58849082237d433689eb1f294666121919895771fd432e8aba9beb104421949f1919623d24f5c35500923ddc1a68f810fea29944f8854d06323e247ba8675086515fe7ba83190cba27aa1aad3eb1ee2051c0248f7700963e2c6fa8df306ae0d6c1aa834d228615fc09653eb80923ddc1ab834d1f0e0fd47c0457f8af215fc3d65311a2764c429f4c1e704154f9e0739110a7cb19fc12490fea7c71ccc15553e182a204629c1c7b327054f7e07380ef09791db63b687670e114f7607591dea7b714e42dd52bd8c1a4af29ecc60d106d4f5e248851124854dde9bb8940a7ab1f1441553d38f8a4a7a9e8c7430d7e1dc29e7c941279b436c9e5c3e125494f2639193c787964a0a9e2c7e506c11dee91a88368ef31dec3768778a7871c9428e8770929b19444a652938c324a4c30d53c18e8a4a428f2c1470259185630a91e4a77f212c99453bda47a45748b353bb889e1fb42c04eeb8fb63baa9dcc7e521e94ede35587f6a76b0f8441e53b38ff6250486d9244a24b19548925229a19648a486a50f5904a43d29d8d1c112d245529ccc36927314e1638c836d03ea4e1244fc6990e6e459a171c2e310c2227a9d7d1550dca0e122a1c8a5120624e418f85430ff54eb63fc93ab920624b29d4c2dd04f900c61b68030a74f0f6c87751678e26459a9d2c72310554e8e35c93a18e861dc29cfc745231d250e1b682f7126e250c3fc539da48210bc2088580a737092410953998fca44e29cbc73907be4bea9cac2dd08054e4e39c87110a0a1d6a9c8c25307094db639c87d30d564db48aa519f8a1e467a9c7c79f06714dee9bd8964a71b071c1f088c122a94e2e17f91010672053c08d538984121cb41524907920e24aa974d2e912c54e1e35593858cc64e043fc53838d5619829c0c90712854a264799288a6ff05548e2537d8d3219829bdc90d0eb94de63f2837922694dde86d8836a6eb1ef41d78828a6e7456c41b52658e5a49929b6d15b0eb54dae9b6814b025a159c1a9936aa6e31b2400d8082a6df149c29880e309f14db6081810526d7200c3fe87ac824f00a4011812725ad4da608281030f594d9e04680dd222202d4980936589221d5499b53638e9e0b329b0c0df03ad4c5e0a59316a6bf03cc08a535d8dda1bec25e44c389861bcc25d535b861609a41ce535988ba103c0899335084d4d5e0a6811aa6ab1a0c10c53538e5a19e29a8c00301514d3e44782168cd319a42588430a69b1bd438384be8ed3054c06f919c8ec7120429887690ec61c229a5c861118e02ac216826d0cb6084a9a4c0f502ea044a9a3c32f02394d1639086d091af1f3c33f488391ae220a27bc54d081e109a278c4f109ed4d0e02580472025228642d88a105c54d0631b90d4a67f109c4668868a67b03bc298533b896a14c299cc6ed0df612fa99bc73324e94cd6466887aa667188c0ed53318a5a4cbe45c8404a1af1d6486b532d810201e4297532b81f2046a994c70f0f7a0eec41452f185fa4bc2993c7ef0e9e089434953258e624a0a25ac4ad096a1c221b2c233006e011c09a919a86bb0d943cf835c8727041c047839302e124d68df8934a647041c3d6532181e6044a98fc2fd0f594c76337820ea63719c436a487980be017403081f7111a21e443393198222002405353178ae204b298ac0fb02354c4e1a883450f594c461aa87aca61f4aac089530d8ce210ca985c0f502f6044a984c4d70afa1142983c08f01694c1604d816aa6070c2401740bf810e02fa980c08d01ba031241cd0db0a5a20e297fc8bb117243c486d8838a5fb1ea43cd8362a5f7207c3c189251166259441c47838f061e2497cd15525ef43cc1c252f5848a083a979c24704194bc63f2835ea5df03ac887519d80824672976c671086d4bae0469110a5d3240c3fc52e78f7e1f043d98c2aa5cb1b5c8aa52e38f0e0e12970c14f06560e0296fc46b1dcd3a3676c8e8d0d063bba96ec54b02254b6e38e87bb10514b663da87b7185d4b5e90085848a431f648bc91630a414b563d58584a1b311c486c52d38fb245e447692d19206258a967c1e503ed4b36149820ca597383c18d8e7ea5930e8c1db83b915c1) (ReplayFast.packedGroup 6 0x14a2a97c747092254b63928708a397051c8e5552b88ca152425094e5a9ca109a924c825249154a639284910566475a8aec2dd247a45743af55278f8a4852a92c7950f3a203a49ec5830fc624f42c0552388e6114a674d52319d2180c6a955238c1217fc67a42d3829a075a165c2d30dfa0b2aa90c6bb264d5436a8684b8aa3f080c0f6524fa49e12fa25dc4bb097e1cac6fa466792b223cc333537d8e1a4df2a8ec0df2425546e0729519811e4442a85d50b0b7a170c2e08b60aa2f2dd468785e11ae154563879374aa271ec43bd5511aa1e2d5c2ee8b30aa1f178c2f08c9aaa1b1ccc88884c2aa17542c5c585c716ad542e2e785c91a494c860989320a63315f409648c3a632131c4615509a33623d42ce550789e24364a6a912b0e9a13d2a82c42f29aa104c27755038e4219e2a80c5b916c952a6184810aa6471144a5484548213042499154ff894a0644a7ec087019202a20fcc72b0cf1004e00981f8a9f7079410b54f9803e00640a894f788fe020a0ecc63f03b153d623984db08a153ce2749300a9e312cc05a54ef89be038c06254ed88ea05542b4863d0b61133e0bd808901aa133ca6842ad89b60312151c2a30dea0ab2441c12511061112a75c02b261953a60aa949aa9cf008c88854e593e21662a71c157297553860bd94b6a9bf11f421954dd88ee1152a6dc1571012120c2da54d981ca02d2a6bc0e5222149de17e9276888300ac206812d0aa61102a6ac41108e210baa69c47b0b61534606a84a3015152de04480a89187238c47088c310c252dc22f8440a99f093c04154cd82aa037c0ef54cb8d821c843b954c9a6d204b2a63c35306b21eb2a62c47508a1530e04680dd0169530607c812ca97f0d2c1a187aca97b092488f54bb849e0e02a5cc4a7031a109ca5bc00d0151521607d9484a96b006400f8082a967005c00e808286630cc408d54b181fa046a98cc45f098e1422008c861263100260088009094e4cfc05454af894e02a2a56c07700f616daa55c413086144ce08e8331a26603f2192c11d064a0cc43d654a98e9a1a4a90ec32b24394d2609c93488af70cac2bd54a78ada527aa52c47f029615b42d854a38ce210c2986c47d26194fa611e93e8a8d700d4a3554a1806a04f4235946a8887103c3418442a82f1c9ca0b549f82964a62a4ec0dd2221526e01d80e50105234622e840f0882109c46388d0a93312443aa84eea92f1ec4414483987be094c41c5325879e4c924ecc9f513b12ed6390810c93b327645da85d30bae32624fac9f513b145268a484eb89d652542f085dd165d52562758b550bc63262275c5cf0b8e172c59542bf89ca13ac38442b385660afc384549381ea05fca48c54f26b14c6e07a831902210a0e03e807f0d1e1b4a13dc27b0dbe0a0a337c47d26350d063378340a91f052c2b6812c8433224c10c548d81ea05fca45c13d0a96355e0898d570b3152262bb81050259521e27391f6a90b054408d548389d211420fdc22903ca07eaa40c24f048e19e2a3fc4e9242551f623884e9246544260779108a8f700e4233919aa8f30cc4a0054778f9a1f2c1075475854a0aac07380b4a8e7156c714547186f2500273ac3a31621380e04a9160862b0c5473a8ead0636380aa37c0cb1bd551761bc93eca88b1a846944ccb862e04ec0884cc78caa331ca2284251996332634c8cc8998f1aac34d8cc7084a34ca42bd45d10ae39faa36c1410272382aa35d19b10ee044aa34c03f00760aaa74bc089014d3a5674b8ead07fa3a5274bc3fb07fe3a5a97ac6530cb24bd2a33c1510b6d519608d833aa65705149954e05829a078218ad4651c0a0c546fe5465862e0c6473b546381ca0782a30c07d040a47caa2fce5b1cba0fe472c545d846a08bc7394e7b807200dc73d4e8383ca3a0aa2dc14f2629516606880d91b9d50d6a1a8b88a8af145c42a8863263321cc98c54558046046aa29c34724f1504600e806701690cbe19793ec9d1f074ca024e859d0a3a8c1158e8e9d0b08e41178e849ddb11d4a08462f8c5e399c734862b1cc918be3178ee30c5a3b92317c6370c5e3bb2a28ce070ab637daa27c07900ee0e02a26c07f01020e02a25c1791c954db6386936ca80b194c32a9404a893051c0eb495f80de257aa23c14d23e5511632986551a76510e69686991a69508e6518c9f0d363272a02d40528462e3e35086ab171d51063c9882aa87f4b04733543d81f6047aa1dc11900d23e02a1cc479282950de3298655049e1b4403f8380a7db194c32c93eca86b194c32a8b850d362e0a6cad4351b1a1aac6ca54358d361a846c7543385ee062c0bc831f2552228e29688a2a863008c05a542f8cba3982a16c04b008e387a683c1492855341632986551a0e1a6c682542b8f361e9c32a86570b0e161426b8452a8533beca13cef10fea3acaa12c4830da1508e329865517332e6434d8b90a84318d43198ee2a83f194c32c8249041d5076769854d1de1506e730854d1ccd506626f9300a82f0bc43bb54158ca6195c21954138ca6195448a911b2331504632a86570ad211524bbc0e90eed25ce4b989770105503e7788ee90c6e39baa06c6991df5502e3c994098e6220aaa03c15d18fd273e3cd87a9139d3e0601e8f80a80b194c32a940397262e8434c8b9aa803053c8f953ff8ca619545ae8b5b0d322d629fecb1f0d322c729fdc6530caa)) (q (ReplayFast.packedGroup 6 0x574e1d090ecaba3535433d4a438fda290aae7d44f2245573607380b6ab971c7c49250a58a9641aa7e6c54b0a9e42927e5cfcb0a923f32ae4c25f05fe0f241ce518d8a6e180c24685ba9b6f1cec8c64db18d421d726d6c50f09e9368e6db8da30d3636b22c4c6ab1b6112de1f3839f0dfa1622257c4af096e1c227d7c1c71f5d4e1e3869386ab8f071c5cb55c5a26e02d2a3ad475011e0aaaae1c70d0d564c24ae0c9070eb9104e2098708ab7f039c05d55bd8dda1bec25c5581ab020e72ad8c4130869407ead8818b203d56ee3f08692a1db0f9487655b9ab16564c2175169804e45a2adbc06311ce1422adac07b2b6701fc0eb501fab6205fc80f55b19f4605e47d655af8fae16443fd55ad81d25462ad5d32b067956a63868699113e241c94255a789f6130aad2c215059a553416555a3829604b2ad0c6cd2b3f03ac0eb5363844a4d8a94ec7ef253956763508da0ab37027404784beab3303bc1795597859a46b416a5595804e031233cc6d30cf14f969f286d321fd564eac5808108fa082c33c427f8e2609faac8c4c3097e01048b54325894a0c92ac7c81d0a6e24da872c67921ca19fa9d5d3ab0fed563607082f2ab1719fc9f2820aab131f4c3ed8d0892a70f843058952ab0f1c943a3849123ae13bc9198df5097956161f086051075560e1f0860510795606a7292f2a8cb023c05c48fda2ce23f449452898d561c34479889b121a4c2413f84a30ec10a9635587b30e1a4dec4f582d712ca4a24152538b874a0e9c57352f385fe4e2c07d910125e60cea9c5c2ff2716083403e824728c955fe12784770da955f63938776a71f1e3c9c7557b844a1fbc993835f2af31a5c1b487f8aaef099489e52098c224822abac263044207b2ab9c7150f72198aab8c177080d4b963e987b1117622e442590db25ca20a2ab7c22303d9296e32a8a5b22c155a612f87272ad20aa40f786630d2e54fc28e8525260d443628f910caadb1c3435588f3121a4c24250875aaad74dec3e983f92ac155a6393825f0549559ea72935aaac31aacaa8d2e913d5550612786d4a6f71ce438689eb0d564dea451c3a303ea4e44451803090a30e8c386953310a24e42a9ec3b9076e2b9aa9ac7df108554ce0fa8253275146e63a79327044a1a5c8dc465f92a21b9432f551384be43ba45ac25b0e4e1c22371c60502ce20f441d86e50dc61e1445a445188ee1142a72c025005205aa9d6d3ad0eb9530696889eaa94b204c3208778a46b48d48aa4c8b8a46322aa51c6051a294e4617b83ab272151163559444a67703a499d53718d8e4dc2936c82524d929063288a409187119ca72432581aa230a0a7c14f06494e163e0938491bf180c46f5203904a480a20cc053083127c623089f0a2bb1c3c8ae4839874a20e23c1c7d32a25049e03881268dc31b843c1549d826e5542a19c46f2a794ec623c9534a397013c8e5531b82764c6a221c469088549de32992768ed3093c3b444f788c213da9aac22f26a923b63ea88eca7470924aa04669890219a226cc47709b119ce23c8672a63b092498e5383828a53029a3c63b294919be124866ea66f11f4a5152cf84524b3a4afc6ef12bd4c263869382a5e3053c9a352cd86f24bc24a6c73f12994afe39093a2a56b11cc9845283879a4afa93dc7ef256902fe06480bea4a70914966493f8fb224fa090c14d0241247e01e891e9217092c4855233811a52728a0c14d26290cd602283349beb11c46fa512d8f9e494a874c47124650dfe378837ea04b11c48a04d1d807e44b2181c3032a6500c63db803088031004690870f1a4a1c343618d1c9aaf4cdc25782a6993704f46ab46d785d249ea32fc52d070910069d393b118d22d5c20081611a1d1006ab387cb1a3a4a0c61287af276231a43e28d232ac22d5c36b8d2721d21b7c17b87450f1e210c1ed838511622294018865f06da0c7c29688b90e2e326c38594330322100416b81db02da1ddc81284b31e2d559e385882aa507558438593c11a4a0f3c94153c1904e4e9a9d8c6d72782349a36bcb572ac21b5c874c3c1077234949928c248daf2d5c36b86df21d231a4ab387872762343aab3c3df25f21f4c3ec8d231f86347aab2d4d50d2143a65ab90e9274f542c68750e9aac2097c36b83cd27a6348c9d387d322aa25a4427932521d23092ab1c1c708094ec61ef816127620e22ab0cbd30e32347438e86c31a49557e1ed955d8fd6210a97cc6d70dbe4be2aadc4830b6d468e0ee82252345475612591d4aab310c401380b6aaaf093436a49f1826e103c2ad842b13e2166aa3cc14f28f154ae318952a83f310bc0fc8432aaab03a405d555388fe16d2a3cd479296155462ad80f70249553e3aa9300aa9b1d54909554b808e04dc28b5549810201ec3a482f284cf1f1c33c409984ce0b1c04c554781c6137c90955458de613d2aa1c5a30b054bb623e92ecaa8319c410752dd81ea04f40bf92dcaa7f1c9c3ba553d82861fd42cf40078072232428b8007084d54ee0739518aa731bf438384f880bf2184a7e4011849219c4008826d041a00b4986401190c20924338805f00ba116c00880ad061e1274107802d294554de209842eaa6b010407484b3010600842185109aa162dd45aa85d316fd1a2e12691088137027404d870889b31a2c26c8452a9e303a4a785533860200ba339c4b10ce610c2a98c4df01c6) (ReplayFast.packedGroup 6 0xe0c1e8568b889e162ab44c7410c0220fab43c7410c0e20fab42c25b059d5a0e37986fb0ee50a5632395530c910a1614282950e115a0628e8648a4d7183c935567f8b8e2c62b13c7f70eb61634b13567da5f248d2225c75524e91076225841cacf716dc2c3567992c620fa9c4c25b271146ee12983b325b646ec1c2513d879644f437a93c6ab97207c12984872b9546563e99194ab0f1444ac356778caa1b2c77d4e139c2647a2a6cc08f29b122660fa928511320c82b3ac74102ba0f8c30693f9107d59ce1f193909273026c0b4454182ba0f8c9fc915486231aac38687d30f6a25944b1854111e6240c33183110ff11506355864f0fa6206c3da896512c623cc4818541127159c605e82d4908b14b4484475189f61de230cc7eb108621143a88618acdf1bf4154566d85ee1e32b35c727054d4ebe86d852d275d564e1af821524714f663a093d8a4731a6c49f46898e7a1a226c6c6ab1b19157e3eb85910a6a2484481855f24723b0296dc3b325b519e610595930cf159a606f80c4a6070c1c98148af87be22bab33d0b721761fd48505653aaaa56fc3bb4b8390722252497cb31084a2e0a491d1bb125d1c7e38f9652864f0c9c3d64789a1e21e2449156658bbe2e2ab30c0a51e61597e01f803d067d594e3a0848725f558f63e6931e83ef1d0c0fb55658f9a20ba87fc9eb1e0e57da0fbc6b92aca43fa00ac2fb05f2005444381f69a8f182c6a34c33986658f29ebc4790ee1481e072910e9aab1d1c28887748f1b206c3c64c378872077249bc81f21e224da619cc370f6a4f5cb308c330b22076c3e987f30b5e0f84305883b12c6240cad7836d240e2c0a619c7d318662d9c1b683b907c2071c20288bd1172240c86d87f922f21a5c9938d54aac70db41dc9562ac8f1ce43879234a86b15243fb52c586da4b126b5c1c720b532260878fba986f24ecb23872f191230dc9e3965f2cce35ac1f0836d0fa61ed4aa886970d4217249938b849ad70db45ba83b907c2071c82889ea986f5984b2a83e127ae3224b23872f127630dcb32836d10424a9c0ad85370fa61ed43f986052b0a258c4b0890322da1fe42dd85c9090a50d48c54c37986e2dd41b683b9038e101445c90db1ad54f5e64496532c8d3226b238c8927ae1b9cb319667986e59962e48b02acc71cbcb284c8992763222373c3df0fa6206c373564f9162593a3c6c6e10f1a24e48e0964f92c64eba373c36d05ee0e8cb2785430dc31b9c370564f87460db41ef88b1117a258c9548405033a4a929ebd64f18f135ae95291790bce33e49eb8d6aac9b071c0ae9022991305b40ed8c892c9a2e32b30c93b2cbf35cc2e48b8c99f333e4306860519d533e66b9860319f159760b3838d2c05596e7c181a720b5462e3a4918aacb342dc858854d1fa9595e04380c9015522d63a488b4ac9716142c1853b08a5591eb259646aa5354a47df56559ada17245c356538e5e4f1ab28c7cd1055593e2e48b1aac9b071c0ae902cac97209c2f09108ac9342e47c181b92015591ea858d70ac5758ac1cf5645872a1c2249bc789126d590e1ee8388abaf1c9428895d6ac83144424884bcac7f11e421b5513879a544aa3cc33928f20cfa1ccc3cd073158f6b1e8b750bbe32b2b1ec5c50b922cc2ac0c3cb105a4c943e683cb05fe20cc37a9580a70f0db49c355ebaab6120caf5563b8e961a4293ac731281649d2b1cc47b086d4eae39b86a10faa4eaab1bc041007e19fa9c3c3b7270d3b5623e939c9237513448d44238fee152433042db825614f408541f183e2108421182db06e23b52b1ac6b9264d49fe328927eac670b5c15456318d722162b17c87511c546960a491a4abb712fcaed84c0ac5b11bca84562b84be0f62b14c6bb250d1e2637387890709219e1b988670151589e27d864490bf005442f562582ce05745c05623a6564de2b10c7e50f920de440844298cba10a2ac5c7c72b15587e0e38af4ac3b171c2f08b80ac37043c4fb56198eaa13d2433c8ab10cd2fe65f9869917f115063fb8541261155c612982dd249a55c413f56178d2e4c9ab0ac05100a61a526d8c7371b61584e1a48584ac23171c2f08b7aac1f1f3c924560d82b64a9a569cad30a111a1e39b86a10faa1a1a9cac8f32bed45fe91e917f2729582e396867aac130f04ab1560781ea0442b02c6a10faa1fe225bc305096d4e561df9394ac030574b00560382ce4632b00c3dd255157fe07e811eaaeb0c1caba55c18f7e1c44ae090f6abfb1c6433055fb8ca21cfc49241598b4a0562760c7b51d814eae9d59166aaf70f6cabd55f987ba100aad7c7b52b5d57de212930880630e8c01855f5811e05c2af9c433098557c6112835eabdf1fbc1128362abd31aacaf4557fa64e55fc0ee4ec18fae3b02af6c07f2bd701f436a55e98e26198c4888901113a24b413e86e50eb94e1e38981f50d564e1c3318787121d579e1a59478abcb13fc3ad55e38e761aac386842509fe4c24483c9070eb557663a587e70d253f362e48b249aaf1d446ab45438f6a150a7e5c47b085d237e21f88df129936b67e68fca9aaf12446d6441384b6104c399825b0ca644b41048d568827194c396912d08265762af0c2dd080d211e3a983eb108d577e0ae816716fd127e24f875eabbb0e9c1d28af2abb7146421955d9a25a216423e842eabaf124425f52738f9e49caaeac3c921d9)))) (q (q (q (ReplayFast.packedGroup 6 0x95e12b81c31a821f4c2e396f30e2a1ebc12c83e1107625944b188f31206108c34d8b7884b317840e142578386171c00a96fb0bc22c6200acd410fa65bcc12b87c91a821f4c0e187cd04ae0cb412c89012de64c9c34b890307be0c3c3d792a50ff225841b7916d21e2577c1c483870dbe1ba43c586610b7600e42108a9d002909664468d4103861e543e693bb1866095c19689030f5e1f4cb79869b0fee163448b873d0d0a10e4760890107be20ec4b090f10f1e09642c0860f247223b4116873d0d361f4c34296f9061e23ec54c8cf3087a577c00ad643249a00541c3425991f6354200ac6df04b20054331488d9a821f4c3e683df10762584878825711f635fa196c3df12c64a9212bc3a907be1ebc3e696f31a82070c12b832d277630cc3e792a5074a25944b188f31206223487b8ec1178e2f7c5f495c3179e183cac3488d8d2e1a6c9938bf6865b0f7cab583a517f5095e6a096f30f9a1ebc1d4825707be55ac94b425787520e846a096f30f9a1e4c3c8872707be4a941d38965237e0ba412d874905524d9c1678215044a48e45ce41c39a821f4cb7981c304ae1f240e183a904af070c196825707822c523e4c95d12a2436cb7a42579a825bcc38a87d30f5e1e5c4ae877b12ae254439e890321b655ecb6a41c3865a1f3463981c30f9a35041f18bd90fa620ec4b090f121f62d820e1c7cd065a31cc1f18d4114d229b43e996f30f9e1f2418787af04da070c69e96ef232a1c34b80937b2ac24db44b28961028611ac11b80db11e643c442d8663111a095c1fc892705f20e120e1c7cd1a820cb463983e30fa65bcc0e18225148234dc48b873d2cf1070e12d87cd1a820cb463982e90f221e4c45a87490e4e0f8c3e987af0f2e1e3c16780bd09aa1dd4952869712c6259c48188850ff20da41b181232dfe070a520c215044a48e469b432d94825bf44b291bf1a825bcc3e687970f1e43b4b7d83e5065a564c69b4a419a825bcc38a93bb0f5e1e4c3c896fd12ca258c4b088f3120645b4425895d07420f84a4a9567247a0f04ab58ae716ae2d544c2898916ba572412f87330a3a056c8b4952f2b3600bc59f8101091a16ec29c8b5314822d6c3a182e92ad129066a087d32de61ebc3ca878f0d361fdc2c68a40a7774eecb8297078b82176c5aa5705a7761f34311950b1a315c063e9919525a24eda9ddc5d50c464eeab7fc15d16c15bf69e58d40adeb0f7c41d568b8bf2219e1ef8866acbb1f6c5b753bb8f9a44228a6d14d10794b8e0b6930704be0aa293dd6f52df948c6227968b248649ec095849890cf20f441d86e525c5075606881d510cd35066a087c92776345a3c3c3b502ba48d43c39230a7771f246a096ff1a821f243e68d86a45f24a486d95828e9b1d343e787c90f2a1e3c30793bb089e168491755c38c0259726a0c7c90f9a570cb808d40ab87171cae157038e7220f2b80c5cf16bd5bfe2f08b7c99a3350466885c51b0d5bf665185cb1a2d5bd62ee85e116715bce3e796f52de634442e78b58adf70f94876832d25b555eeabd883aabe311dc12486d4a5b71e5c3c795f09247248c96d476b8ed61c22b7cc04b00921a22b7bc72523155bd6b7987cf2dea17845bb56f58b8e5bce3e687cf1a5e2e542e48d76ade31d043008836a88b1c343559444ab8717245d352e98fa64ba48ca54458eba570c496854912064eda699cd2b1a761a6c6995443a88a510ab77cd3d1a821aac6974da78d421a646d34c7b80fe01f4367881298db0c448ca4b1f98f631b42e48b1eadab5b5463656ed8e72560a908c0952421532e23a845484c7088413182cca3870db482846778e421b04a6591f10cee1dc48e1880ca0a30f8482892a4add703ac17956e9a5564c82b73c09502e55b9639c82dd077a4e32b71c60d23055b8628e84c2a99f1204a6756df8c0a057c82656dd86da1edc3fc56db85ba36dab6cc7d3106d5b5e34b9284adab171c63d56d387c22c9a741c2291d055b4614b953aad9f426c7e4854d21295b360a68118a1470fdc85156cb90ee04522b7c56f09e109ae05c946504d60e728cbc5110e8e465a925c26524955b0639296c0ad9303cca35448989122492371c3e30dc559de3299676a31720948c5563d904258f2214c469085157761d495dc824f01a409356878fb65a1ab07c6532c1d1a263ec8688ac831c94b205275904249d287bc7bf21ed55be183956ea50b1c649424769809a1da2336c1370cd95b1e03c86d4921f1c6494281f5121d5b163928772a7031c6434d9285270223b2b1dc13928d547468e88fb703223c8a209c74905d2104a8c7c611231d1f9e3f3963aad87147425f84c32672124ca6f93c2ad8314743bb56bf89f612fab5ed6bd0b8a177c58056bd9826172457c56bb9aa217245b856b9975617246c5452b80fe14aab1bc7292c6d3f6e2a48fdaad6f0e849c4452b80ee14aab5ac73b0a021d6ab59c6ab172d4e7e308939e9b6f1c446db56b1874e0ea45d556af95ea4c94587568b8fda5a2ab56c2e92a7d5aae3918830ad530e9c1d18afcad4f0e8c18e56a5874e0e8c58056a3874e0e8c58656a18a021d7ab4fc5050e221d7ab4ec7390eb54ede3d993b6ad37240cb274c958a02141464a444b9042112ab4cc60f0c8549e63aa92788dc723ec87986e2ad2f182c6a8569584b61d2417482ccad271a844a6569185d25a3e3918fb2ad1b) (ReplayFast.packedGroup 6 0x257c329962b281636ac2e993faac575674a2e8e810cba589e9f98ed2a81f443ca074ef78f36194c32a87932c4e1b2c7bb962b2d2a203c2418ef703be504a759ce811d660c647084ef78caa195c32986cb0f361e4c40785a329ba5ac437b86ff233218f42778ce91ded5ac632986550d961e6c3c9880f09061904a0956958ca61954b3ec07b00f21b3ab3cc737277959c6329865729bd58ae32a86532c4e1b2c3cd87932b85589e4af879b0f262034af2d6772b3b1954ace4bf98ca619545fc53f5a7ea39b2aced59d0d561a646d9559d8ca61954ace8da8ab271d64753545f81ca0b4a8f4c7a90f260cf432986551df63a047598e110632312a74ac79b0f520aec15b835e9b5f3a54a2f4c4f8ca61964148824504192ff67618eb307f639ba4afd1e912be313c3298da50caa36bc1bc95e492bf0c3c8f493ed17fa2e940e38e6f12be448a5fec6531b4a2ff40fa8e80a3d3194c3cd86550f26564c3658f7723d2203aac9c6531b4a19546d7879b0f26564a8f4c4830d9e504c03c81d6a2f70bdc3e0825303ea47a48bd831cac371bfc32986ef0cae11e4b0cc4bf086957965d0869b2ced570e40784832235380e0808e02ab2720345d0869b1df5561e24186ceaaf752b423f852e98a3586c4d84c4d890223fa625cc5118961a6c626557397522e5c34d8b9ea543168c950556998a62eac0878d44aa8b2e7c5d486a1174953063a491f4a97b52f481681831e4952f60bc818d1e3951e6a3c8fbb031a3c3aa3cc18b28f1458e842909d04ea3d0a344d1af22c61a22211c4232a1644242ea8d18a92b30cc5c4547983223c92a2dc71d292d0e6eb15839a844700b41118452a88b1bb4aa253bb87b243b297cc1f525ef043c7e352bb8e5a1aec13350d18c6a18cc868529784ae1fea939c78f0f2a486a91cc50f09e148de03680690b6146863a38053009a12448d04a698e825b6221ec06900da16d21f6c7b10e1e1ce43e98a69087a0fb41f793ac887b29a43d8870f0e721f4c4f59551087a2592534c70f0f6229a4a4b44178e9e089420b9274a46b00fca5e52318f8a4ee290dc04f00a6162a8f3c36d2c1147063dd8ef2a37702d405d8727226d46c61fe83f7215d468e0e7906aa2970854b384fcda89e443a6c0c305044a4a9c94e91a306be34ee0a49298974334ec6c085c917411e163c285ba9aff1cc48d84d7b83323e126b7c4912c3135068bc9163127d34de3be91549a472294b2741c38386259267ac47308a920fe3ed860b107d2fa63ee8be8996314d43ed878c91fb1c4c47e48ff8caa194c36848ad84a60ecc1ef88ad11fe1e0497b48ffa2aa1df4456484d8e1e20a234ac84d12ce23fc8e08866882f1a54349841708a131ce124820c97f744dc0594b89971235ba5fbd00b17bf067c7c14b8997be2e225f4c73f22952f7e2e48d2297b30f344164bcf823e50f495d4bcd8792572417f927328b6486a5e3c08f005d2a761f1860d107d2a663c587850efe0ea41ef865fa5f259f432f882894735ac459383c1191d28d600a803f007a0cf23a5c01528f107c63a581f0924f5c1c9e047cd82ba2d5200ac93b00291d363c585ba802b00543a68d1b002a1d343e689239a8a173c5b1488d86d223b23e4c73b124d1b5e39386d68e9b1f3400a96b9002a5872374c7d7244917de2fb8cf483e318444204165a64e2c7a0b1c7d31531005600a8605002a179c6a087d32de61f343d787950f1e058c8f38a9b153e182c30683e11aa233cc3a6888d1afd058eb7987151a821ba400a87d30f5e18341f08bc70e7a2a743e48a35147233bc5e696fb264e0efc91e8c630d2e4b944ac8957124646ec479890302c605940ce82f92ae619843fc81f1080d1f266a086e9002a182c3d796f314da179c5e791851a9a1f245ec4bcf978e1cf46a086e9002a1ebcb798a6d0bce35ec3e485dd19612a765e3873d0dd2005430687930f222f3c9b28a9c97b317746544bcf8bc22d0a5e3cd4107c21ebcb7987150fa648d41d083a9078243b458c4a9d802a183430286e9153a17746494a9d8dd2005430586050bba32a48c28cb08e9b1e543a6851324612a66a6093b694db1c543e987390d5629a44ae944507de55aa534c7390fa625644ab8951121a240c86d875d0ff20fcc4f54a419292589a493c6ab2bc91ba63e686e92291223634d852122f210e44b18581120648da3e7c6050c16340a374c0150f9a1ba43028d188dd300542f38d410fa65bcc3d787150dd20ea41ef92350e721d04a5187c90c0a33623e4c7cf0f261e449b295868dd300543c983e10dd21ce43a094a30e4a18146338cd90922462a374d6f30e2a00546a087d30f5e48d41e0860516a919961e08b54887b24341fc875c8847176c88444218502034c13e4389844a5a521b7c7d307521f22196c5d50ba22cea12bc5951865070e47990f6802b095c0e18015065a46bc1b785c90f9a5bec5ce432d92c6240c4b291bf11e6005412b8d4103861f4cb7987cd0f5e1e5c3c7832d07121a6c47692390fee108c1b482150a921c641b18665265607bc19b83c917d10e26196801504ae0dbe3e696fb1afd0cb64b0916d12c6240c4b288f3002a095c0e18d410fa65bcc3e687af0a6e17241b78b9d0d360cb21b7d6fb002b095c00a81c30f9a3f34640432d88461b7438c85bb02b6572457942598e2a1f4c34d91af12ca258c47989030845)) (q (ReplayFast.packedGroup 6 0xde41be86c712be0b5c073881523ba0ba44fc89d5141e2efc8bd495f840a0bb401d84f70dee1c04377877701d239e440a4515849e1bdc3d486530dde19643c99437189a0cfc929877685db1964329820514160bb428a837512be083419486d709ed257e1028a0b05da14541ba801b0dfe194c377865512be2b149708bf30da2313423e84bd17fe30046478cd5074a372475b84a31d752ffe7618bbf87520efc5df4bf39ba639fc75f827918020ea45df4ac592be282c17685150f521e4c75c4abb88fa1b424afc95f09ed26e6a0e8e108a2b081400d87010dde4fb4a1b89b907a62aec28a42ed9416081400d84f70ca61bbca2e837b06f20df41768ac504da0f4c28a83bf1d7e39dc3638ad123ba07d44fc4ac5941608141bc86ef0e02517427b82ed137208141bc801b09ee1bbc4ea83d318022b4455dd2c71d7d0bb638086ef15760bb415383d318024b1c7614abb84da0f4c28a83bf1d85282e505820509ee1c0437790ed1576587c17483c927da0a9a55dc26d21da0e8410283690caa0f641bc8abb0e32071c5d58b9f1752525c91188ec9417081427b879b0f520f9495390ed141615ec5629123040a006c27b86ff0ca61bbc32a8e6d1b8237ec1278ad10da211f424184811cc212f4a0d8e650946329a568c37d26e12b1637b86ef05da5304071877685d7054cacf420585d608148cc49cf9c2a376c0cf8e2e862b38a40cb8e4e840b081462289cf0f261ea419c9105062a2c3c62983c11d85273e27b82e9188a08143d487932b560f6228ac6531802314c64783a50a2a39da175c2eb188a0fe60a3959e85d7273c27b879b0dee1ea4377877701da0baca24836285d71bbc37b87730eee12043cd86530caa1e4c175824302aa203c36842eb8dee194c37786550eee1dcc24080ed04864dc4368420589ee081497a941f1585081627b86530cb2081412282e90419081610282eb003613dc1fc8249158a36ba1fcceaf1d460fe475f420589ee1bdc32986ef0cb2313c1028c730ee5081662782eb003613dc1028ac527ea081462786f70dde23fc2408776958b2b0cada88fe85d70bac27b879b0f26203401f89cf0f361bdc32986ef0cb21e4c36386c918e6505c3bb808323b63112175c69d05d61e86320937e8d3b1e6c3c9880e85d713dc3cd8793101a1dbc8cc401b8f361e4c34b801b101a0baa333c4b30861102e739865d1d110bae34b84f715860bac56886530cce006c6d48cfb0cb208343d083d919f6006c32986671b521964568820d158a1ec45f9923d0d3a31143d48793067a102c0a287f51576075c7334ad185d213da562c2ed09ed1a76329866709ee1a5c00d8c4502960bac34e82ed23b91a7637b86ef08fe1dc2175c2eb09ed199e27b8ac505d619543338db309ee1a5c00d8ad1158a33ec4e78c450d3a1bdc377877123d2509c077814529ed1e863d486530caa1e4c19c8c4b06da0eec756469d8caa194c62787a11d85199e00d8ac5188a19545688cfb0f721c544e784f70eae1ea432986590f261a74683862317fe357c97a8c4f24a6091419d820d01f20514136916119160214ab983c11b923aec4ae929b0946199a6afcbff0caa33ec00d87a90ca61e4c6af83391cee0eec6254d5f80362b1462284f71abe19543298c4b2ae60f6488281c705e235a25ffc01b158a1a6c62284f703de357c0f786550ca6312c0fa8bff05e255cc88281c71ad351249324d5f988a1ea43c995aa9a0f1a6c5c4801b158a311468381cf028e39ba683d13f21052b1656284f695a32b4434d8ad8958b1a5c561c6ef0dee1dca00dc69709ee1bdc377801b0ee510661e29375177d006e00d8cfb083213dc34b86ef0dee1dc45628ac31d852b166278e810cba50e47694ac38ca619543d0c3c12ae5106627b86970dde1bdc3b886530caa368420c8edf0d063a441a3834d056e3b3471581b71be510663298ac5158603bc125879b0f521e8432a879308e647748ea8d070831102e32982d712b6213c20583c1172d102e2058abb8ca6571a00dc2d706d233ec27b86ef06f2357c00d8aba9abf1e6c3d4865313f22b1450583bb07b635a44ae4abb89ee1a5c37b86ef0ee22aec077881499f71a5c27b879b0dee194c37786550f2636ac56e8adb1b6a1a6c6dc87710ee6473c4068abb01de3a1a622c79b0f520d8415a92fc955b50bc72a495f8e021bbc17482a68a2b36ac0fa8c0089ef257c32986551dee2ab431185150d963ddc48a88090fe60de4a2e845b090211dc23e8e7b188a3a047788ee91dbe3b4c02591f31c2204f42a68d97185e23c447a81f3118e466c28384f6988b145477b86530caa245423e86cb06f220247bb86531a623bc4769854d27d5145677b8c45155a257c3cd87930a2a202cb158efa8a2b0dec3cd86f70dfe1ea43d086530caa1e4c5618ac51b4247e42d585a3146610646af8edf087e33ec28a80c309e53116af2895e97f30bdc1d7831c97df38042a68e98955b3bdc329865517f21b2c48a88092d2a1204a078ef70caa194c5fc86cb28ba245423e8e7b08ee116c1bc87f32d2a202434b895f1b262ab46cc8c450e1a1cdc7788e811dbe56a40f98bef281636749948959121a1d7417093fb221e39ba9fdc14107ee5424766855b069238aa5fcc95f0ca619545fc8d93281a36625fccef712be3becace837b23f24fec5fc82dd1d4e0bcc0759082a7f7) (ReplayFast.packedGroup 6 0x171c5b24da1ace23b4a683c3df163d1dbe15b879b0f520d9a218c4310ede39ba671c24f225d1dbe7698df319ce4d8222dcd07171110d603381e088633b4c37b86530caa195c22d8431098a40943b79415086a537c9f9847919de338c9e191f9280933be77384c91db91dbe32a84c5204a398c264876e8863116c2188ed32872194c32b8ed329be02f437b86ff1b4213cc76e86f70ca61bbc32a8cee9b672194053443188b602f476986f70dfe194c3778655087210c4b38943909e63b9c677cb4919de2d1a6d5c0ed03ad366609896c899db051c0ef49f98f36194c32a87930a3a19043658915101d199e32986550ccd1dbea1c8e648ccf1dbc88d44318872117c22d8ed30cce33b437f84390dee02f427d84f31da6194c37786550cae2d1c5a489f9097e10c4594847d094a374c677c6990ee22d2a4fcced30dfe10e437b80bd09f613cc4fc8b430caa2d243298b470cae10d4a6f8b3f1c9e171c34d8b4f2a4e2d324fcc0e50dfe10e437b80bd09e63b4c3cd87a72a363674983940b169e589cb388587167e2d042e98b4513f24f0c2ad91f9280a3bba676c6ff0dee02f427d84f31c5e33b44c08f8127e633ba6cac7570d9d33be6fd8e670a962cfa676c0cf09f61bfc32986ef0cae12fc6e08431010e1294054847b10d2399c47386310a11199e37f84390dee02f427d84f31686199c2de86ff08721bdc05e84fb09e62cfa333c6ff08721bdc05e84fb09e6199c252849d19d6194c32b843100fe01ec5a7940b0176075c6e04ceb8b962d0a333c43908be033c28488e310ea1bfc37b80bd09f613cc9f986ff0dde199c25f8b288ccf199c05e8a0f1cce4b749958dfa8c5f0394317445b817a3b4c37b86ff0ca6195422d8d951c5e36642668e65030a05fc72e8dfb27e6399c3188dab09e6398c26481b31cd206c40ae815f141e318c6758ced19de44149c183cb0c22006c6798daf8e2a1ee44894dab817a1bdc37f8655204a436427a857d141d366671781831b8136567698d991b2936a677d95931dd136863298df49b33199c7694ce780fe5052333c0e52b665052317c15503ad1336329865708f2199a22dc0bd1da61bdc37f865508b618bc6cc808f29e213d481284cd0f3636646ce87a70caa3b4c37b86ff017a023ca7884f5204a162ca8d940b19ce1954769902527e6155a673c6f70dfe02f427a8ce10b9e339a6ccced31b2b586ca0a44cd899a3b942648eda99c7194c7698657230e10ca2abcf8f19c6155c2ac8e1e99c73b642ae8e228c97051c94c462f88b6365405e8ed30f361bdc37f87a70caa39a46fd8d9909ea399481284cb1cc64fcc733862f0b02155c3258ce29b3b013c0808bc69b33194c32b8479086212cc6cc445b9da650e422d4d998322370222dced30caa39bc22d902521b2183c0ed445b88b627e6a0a806d2c362f1c0808e2a88b71bfc37b80bd09e61e6c3d386530cae048ca0a843527e6116c8c3849d0b0e188c4fc8edf1dd2033c264850911c62aa477881370ab616642f08ce69b2b3b4c07d8d93a82a01fc08d44cd8996133476b4d698f361e9c02780530b0d357e02692669a0f194c32a8d94996f03e48b045db80464d5a2ecc5d90bb632da67dd4552221282e0268a0a99eb195432b8cf4978f196432b803b178d323e04480d3014d312e07291229803037c8914bff849e20246264bf5809208bc42a4bf3811a02ca5f7c22d042d2efe460917895bb032c06b8de495a31ce439e8bf4958b090c6264ac38d361a645d04a0f941e065c0cc8dd895771e6c32986550f26570c4064aad80fa075a51cc0df05a5283e70c81ab1bbd282e01e86590cae025407d802e93f3194c32b8793242a10d24bbc9771dad257e4af8e6293ab2754237846d1dc5275696f8eee92ef3b9c3418e8a92bf395c3418e6c8d8f1b1c77d48459da2197473e46c79d221a0c76f45158656500227bcefb1da6197474043d3955a39b21becbef1d3d0dee942884527210cfe3779440840b120c10242ed849e3132102c24d11fd006e3779441040a006c77d420586f60cfc17682050ca6195412786d112be120c1be89b91a890df656e8f8125c21ea4380839d14723b0a1bdc33f15ba0bb410284f70dee1bbc1bd8ad101ce25da1bdc33f040a0de4629945d05da006c27b86f70dde0dec96586c71d7d0dee19f820506f2314c1be837b15ba0bb400d84f70dee1bbc7c08515243a0f4c01187750a3603a4a5a451b80f6146c05a45158e021ea475f839d0746323a19fc20509ee006c176833f28e2194c32a89d5049e1b44970806d0a2a3b0a4eac6f70dde2754125877293ab4b8475f83c11366145638087a91f020e7451c433f840a13dc28a833f12be275437b86ef27ad2756a0a851492bf194c32a824f15750cfe28a82ed040a13dc329865706f60de41be93b112be0f4ca6f833e92bf1bdc37787768d8f1dcc1e9c2972da24a9c1e945158a2a0cfc17684f715860a5cb6892a707ad0cfe176801b09ee1bdc3d486530dde19643c98ebf07760f04587833f24a61dca28ac51521da145410282ed09ee1bdc377895f0d8e20244ea87772da24a9a4eac20505da00ec0748815137229d24afc515040a093c17686530caa50dc36883c900f654649534515840a093c17684f70dee1bbc28a895f189a47343bb495f8a2a08141bc83d48a2b081412782ed00760da427b86530a2a))) (q (q (ReplayFast.packedGroup 6 0x377c72c82bb0edd0df600780c706fa5464a05840b062a107c3d486530f26199c07d8dfb0a9e220c6978b610326397414e83d317fe0cf49328c2c8ccf102c32a8bc7014601b40288053159e377c4af80cd0cce39621bec00f081638bc1be88458146283a22cc4d71bc50df61be840b1c5e003c0638315083e1e9c3d4802302164444a058845110611fc22c83d30cce2ffc8cc4883862a399c56e854919ea342c2ad8e62908b102c01180c72222502c18a829d28c23974a7c81851cce15245b044598ca62e546bb85c30b72364431d8e6886fb102c00787a70f52194c32c82199cca033c06d8ddf1cb2028c9199253021609b410c840b1caa0adc72b81e500b60c3c42292ce8433500462240a38076196432b8d5e801f37540698459141632ac56e8cf5001e3a6c70d80d31d3e156c2058e59018e381406980c91bca031c18a841f1c020df45a9817b014638dc46884c52425003e62284591baa032420580c7001e0adc8878dde801f31146558dd914162b7467a84590816016402e805b018e0c54673910f1cce395c4af8e63081e156c222888311aa003c10c4ce7988a116420580c7221e386256ec79b0f4e2b742c34cab88b2375406980d50816031c7328e9d221e3112505c459018e477c2058e6e88b3375406980c901aa102c18a841f0dfe1bbc32a84591416339c3208cf50c7638646ef8e591cc639a46ec82b70aba129c4af84c11955339e06a8ee894173ba43cd87a70c8218ec6ef84430b1511666ea80d50f361e9c22c85870b0a183c6f18ee888b3375406980c908160c5422c8ce71b7a36fc6ad8a0b1c3136fe18a86551cce37b474f863f1bb20adc2ab8e8d094e32aa6dec315083e36ee37f86ef0981356e31180d30192102c02c805d062a194c32a8dbb1bbe39647318dd9056e103c2ad895f088a32ac6ad88cf084a23bc2cc4dbb862a282e31f85571415339e22c8dd501aa0c5420f86ff0dde12f47108ed71dc6156c77183151417129c2a48c9688b3375406480d5062a195432b8cf529ba11647108deb1dc63b9c2748ee50ab206bc7238a0b1c1215346734bf38c8233d456ec4732855102e06880cb081651646dd8add1b7a2fcc0cb8dbe97e7551c0d18dd095bb03442058add28b237646e980cb1b760adc6e284431b9a1a0c6e1804d1c062fca6e1c3150ca6195401f8ab10cba370a5f9c0d108162b740658dbb1b7e066c15d8dca88172b7406c840b1c722fcc75d82bb07e23b1a422d34f110d102e0658df30816110e26d8de288171bbc56e8dc72da21e4c4198315009a3e043d395471b3a056c01d808d22c203c415b8dd90cb2194c92980cb0f3619542c58de7098a37242058df71c1a37f46ff8e070cba1a0c2ae8d5a8817016402e83150ca6153c0c5811310e221dc46788cb0816344469785cb0859102e18a841f108a110c2054dc99c52068c6e44de795ba02348d64dc7811a2b746e391ac9bc7195432b95229b8f2b746ec84df1b8e378c0ce8e4e9bc7196456e865324a6131426f84db1b8e067415b83151c6a38cc722844303ca235444993549b8f2b746e38e4a9bb312043334dc783360aec7644add81ae2b746e380d91d3a37640d1930109be3a826ecce1b1b3a506471b819d1d4137267278df12a8e3bd26d0c0d126924aac6624d6188be466a18aced327e60c5242bc6530cb23a1492988569a0b21544308cc582ee52da4bbc175099b03d4a3543159da650e418a44318dee1c04120834701de331218aced30ca6195c37783150dfe586218ac4311da6133418a80d901ae38e474e808d01663aec0c79671099a48cca0582b70ca619546fa89771ab90c5618a8ed3086213340e2864d1a0935765ce8b5b0b8e2de2682c6ef0f2620ac8844a8196b247bc5ca49d596a62d6c21f8b3e862b3b4c18a941500f601b43298df51b42133421880411c1e27540bc818b1bf12756682946d0f4e2754a10879b0ca619546ce95190b0e50b4a058dc919ce17846ae8d6115021a7c34d95089b9334140c594509a0b062c7054ce78f361e4c682880b1a110c5667393150629204632986550d561a84559431599ce47cc408843106560c546c9c1791cfd0c56377879310220cac419830f065e3b4c2668da113aa10c418a8dc91b264cac7114d938dee1bbc76984cd0eea1ea4380832b073a1e4c419830f065e10c47308dd91b26378617492329b2737846f18d931bcd376615b834d032e37626e4c7a90e020e747248e331c7a05046c98e35068e0fc47204d93806e372218acda1062a364c7274dc980923a0c1df83a516490c566d083151b275884a024cb7809e32da18aced30082196432b8315009e03e4730802f011a37c2408ced31b4210c4020879b0cb2195c3c988111d0e37246c98e7d280a013c07c8e4f005e02340cc8df09b273b4c26686f70f52194c37786590f26364a6e4ce871b423b4c26686f70f52194c37786590f2637246c9c77524a6364c19c4dc9886205e4218879b1b421e4c4088ed3099a393c7238dc9031e2e8471e87591c6e364e05980231b253a1e67391f29cff063c71e4e7da80a0c5618a843099cf339c7694e7b88d614248f585989b8f035c0688dc69c4705040998e229cef156c2bf4e7387c236ba730c199086138e606c946e9c3f31bc3718d149c2b1e6c3d482c506c1376e77794731db937267248e4f0fea38e26e0d6bb0bc2) (ReplayFast.packedGroup 6 0x3dbc0d78f528d133dc47fd81ab2059199e1d496a28033408c9578ff4802f24ec00b801914e226c42ef9527145d0b063e39250857f1ccc1534171892214ba00bc2c112760afc00b80199dfa2b6a00bd32513a226c4506803b0032005cb318a2f154205c405281611e390afe039807112762b6415f8a708b030e041b68547807a01047e8854f214d110e1eb83d288534c9c52c440b86d20db44ef82fd14690b0620582c085c70f3417144239282151c42e440b8ea64a42160d0ed14e226c416083cb0bc22b6a160cad914e201c403982bf93ee0e04628836d136201c4037803d03ae3eba055d2850756384a04cc099010652d4a5982bf02e602ac160803d0082179c4238605141a29c40b383dd207e153c7d343ef8f9658da160c5e7108e2a84160838307c605cc4c981d72c990b064ff82bf82d64a9a055c099010601042f3884707b60f9405582bf13fe2a84305860d0bf229dc51b8a87230a2a3c3ec873d05822a6c1d48daf22aa2a2c4b0884b07de2a545538bf113ca545454843ef8f621c6c4268a1d22162a42160c7f107b6208452682c1152a1b9c8bc89e512c60bf493b8a351206223454542c18b460b021e9c01505fa597a15fc0990106181415f42e384b61cc4a3442c18f8a584c40742bf8bce211c2f786031556291c5388847007601042e28a2f0a1e130a055c0990106179c423879501560afc53882c1242a171451742c18b8e2b6a15fc09901061814055c79507ca00fc02085e7108e27fc550860b0c1a29dc51b9185149a2a3c0558a8b0cfa19fc34b872d0e421ca44e08a9115361eecb3c40ab8fb229341ed87bf057e0da4055837925a62a52055c7d9149a1efc29980aa857f1eac2998a35015727941d1966c8133179c423804d00a602ac04c8a49220612445518a310b8a29d204cc5e7108e0264055c0ab016f18143068a3a8157014c0ee8051009a013c2f3875522061244a9c8e790de60b5416b83db01561fc42c592410bce49cc029804d09e2013c30285f91512144caa193e515262a5c9bd8a8c8157182c3028a788133180c5514055a9fa132456940138cba004c2144043808a3d640218f1301ba0152021c04304da0f4c0228f5900923ffc162900d056e400c13a8ffd27d20ca41f9900680ab010c136804525d63d62021c3d3013201147ac80431e26037404682a1058202da021c0491ffe087c1128847008a3d64162900d056e400c9a1800300aa015c02183f707e63fe480380df02a6102c041911f08e60fbc80c901501560afc171440b8092012c4b7868912d50fbe2398471202a128c80843d380923ffc0228f59058a403415b900307de4022160c0491ffe0894423809900961ccc4e98689139102660228f590132037c7fc80e1200601247ff82c1068e0ffc80342c1808a3d6404c80df1ff2038480183f720190afe1e98759200502660228f5900923ffc9a18e271c4a0b0404c82bf01890f4e0248fff008a0adc7ac437da5820054a584219904220941ea41f1a92a2d5a02ccb1500b22c6c2de8b1880b3005457b87af04322c8c1b680590fa607c42f380a3164a1f2c58a8b1d06fa2c5c3078b13163229a42e2840b06222c4447687f916421cbc28e8b1f0d2e4e821bec7d306da56bc4a090db11d246bc9128c37163d07c60f883d3162e086459180590fa6005457b836d0f5e1e543c787cb162a2c741be87fb11da1fe42c68b1f0d2e1aac2c08585164237d48828a43069a36b21bec7d306f9102e4a090db2b090f4e10c8b2300b21f4c00a8af706da2c54ad7837d9282436cac28b1884331f140f8cb25014759fc58a4059964e028c3a28b1903e22c543f980150f261e442e287d116221c8c02c915e83e31f2c59285c71629028e00a8af706da2c9c3d7878f1642028c58e87cb164a2c54994895712065814ad78b1f03e22c5a051cb21002a2bdc3d7938715c21aac32d87f3164e1e3c3e891ab16262c6439d80a30c222c5c3eb88df082e2c7a051c78f0ea6210202cd6c117f65b0a007ce2b0dde1e4c02c800f014608645f9863f105619042ab837d090227e48a4437d8f261e9c3cd880f0b0e50a46e08d088433076c02c41e58846542ca8b40a383ca0162007c0590146003a0f2c0c72245028e18a841f0dfe1bbc25c92b72816452202cc00f08161e9c3d486530cb2016410c840b00b238bc1be8827001e031c3d387a90146007c011810b2222199c72c80cd1bbe21141e9848119c6102c007837d00b238bc05187a70f52042c06380232222209c3338e59019a377c4228e55003e0f4c4418e5703ca110c731826d00b6396c5f7934f1126221c44092cf293a0c3ca1f43d388160c5420f83d30edd220e2408243225e3852422c443053a39740c294191cc61e6c3d38e690b161574a80476f8ca61dbc2f085cf1a211dbe41386531501199e0118e2f062a107c329865924a6376405983d31cba061454040a38816003c4228e2e80b3003c2058315083e194c32a86590cce399402c8bc7014601440298ddf019a39649298dd907a6257c55940598816199c732800f0ca6196407d80591bbe033472c92530edd016618a840b001e199c73280fb1bf6153c3d380f1018e4c1c24e837d00b21e6c22195471cc639a42c593590aba173c681476f862a37ec2a7841f0ca65b446ec8e5d07a6064c5ac46678816199a1bec40b06fa3994333c0cf01b6)) (q (ReplayFast.packedGroup 6 0x46bc4f642c187a61efc91e8959121a005c39c889f277a585c4f640a587a6096400b803f008202944f483ef17e21f1c33e82c113e627bc34b89b50f761ce49de40a5802e01c4037807300ea02941d989c50a9a096c39c840b157e0b8c4cc8a0107be026441e896121e25802205c0170e7201c4037807300ea4ca4387895912a2243486d8099235e20f42a38ab087670f4c3e18259002e01c4037803f008201cc03a83ef17e21f1c33e867f0d760b0438589c7139a2b443ec83bb0e2d029612c8017007e010439a83b31252436c05283ef0f8e19f435d8acd0fb219ea052c73507a62afc20580a514410ece39a83b3157e1e0c2058a208f071cd41d983d3014b266401e803b021e029478743b384b2005c01f804107de1f1c33e83b30d2e1dea39ac259007e01041e28959121a1e0c42287c70cfe1cac39a48458f060f144a890db12b2243400b807100de01cc03a8ab50ef61a5c4434735904e09b41e98259002e00fc02087350f8e19f42ee86970ef628a23c1c3c512a2436c12c801700e201bc020807300ea2fc404c8fc311191dee39c91668e2f02643bd42c1807e0104160467b80e601c403780750132096400b91af106e2b3439c8fc315a910a63f2932703ba0894404931706c50f4e1e98259154e01cc038806f00ea026400b89df14d610a44de83c512b2254447990db235e2964a9093272dae2952214c3d314d610a412c8aa713be1ef4039807100de01d404c801704b63ad452f87390e1e20a43bd895912a21f6448690db14b2110e2a3883c8853096455389df07420ebc87689fc87a701cc038806f00ea026400b803b007e0f4c2058a150e2e110c4de825b1d6a1cc417182a714be27f416b873907be20f44b2890d0eba1a5c34c842888870f4c12c8aa713be07d42058a15007600fc4c280a51e4d102ea93825887a70fbc52a43b380822afc5f88ad48627011c6cc425984b219ec4b983b312ae240c205896a84b319ec00b844312e61ec4038806f00e601d404c82590b8e0c4c34b9327151d0c4e00b844312e61f4c1d9895712062564479867b0f620c4ca1a95fc8767110c189871d12e61ec441483a121da0f4c1d9467b862609b400b844312e61ec43e9807100de00f4020807300ea48f44ab89511206436c04c9195235e4a9453483db07be19ec34b87f90fee0db41f9840b0b1a21143c182f32d9d1e0e3908782908b280455888d1147d1e0e01f80412c6a235c4f6467b807e01049938ac715621c8433d43138626211422185c71381108e99389c6862721142218eb50f060c4c39985dd14510c4e75a8783002e110c12d884512e61ec43e9881b00e201bc039807528d20e84189854d0daa25744a890db01324c9c8d78ac6862701c401e803f008201cc33d912d0d2e0e044f7836d1fa21fe475890a720f20c4c211478384b6005c221897300e201bc03980750e721c3c441946907421e0a441ceb5108a005c22189730f6201cc03a872d0daa29b400b844312e6220c1f6484592e6110c00b803f008226f475a8a5f07da1a5c355960b14a91e0e04c87828b031ce4387877a8a9b21144e2454787b646e2221c97311be110c2a688ed0b0201cc038838106da25bc17184430a8e26f24b7c54d07de237c22188ed0b0225bc1b6807300e20e0401e8075140226dc4fe8eb5140e1b544bc86ab021e3f3a4b7c0170dce25bc52a458187de005c01d803f13d226d44ed825b1d6a1ccc15382e313de0b5c2c089d691db15341f7844311be0f4c1e583cf136e26f44dd89d11389153622188df002e00ec01f804115ae28b44e6825b1d6a4f8c39982a715aa0b5c2a689f3225a0f2455f8a090b030f7c9bd454d95ae29ac0388073061e1602221c01711da2b5c535826d0a9a2824373844313e5153600b88ed15ae29ac038806f008201cc03a89a513e60bfc04c83e5146a0da44d8854d07c242f24d8c03d07c23f5a2a6c7d30f6a15349d949a591da09b418793ba91db237c4e489a500e601c4476830f070207d401f836d20f1269647681f5007a00fc53192f7134923b6476897394c626942e48a9491db23b41e9897321da275a4b9c0170fa601c4037807300ea0f7c04c883b12c243c492689e502c225ca476c7b3002e1f4c038806f00e601d44e989db079627ec1ef809905fa20ec51a896306d2240c3fc88ed1361274e4e989f72cc601d4037807100e625cc2e489e493ef277c1e589fc93a709b4b46896f13a30bf451a8369002e0f7c039807100de01d404c87b3002e1f4c41d956112c6240c3fc87fb11da1a5c12b932722162b1a4e4c3ef002e01c4037807300ea2ae43e989c913d20f4c1d083cb1332280404c82fd07be28d441d836912c225a4878884f249a05e420249c987de2ae452a807100e60c3c1b6838107de00f44cc810f1fa126c634b8919a64e289246fc8df1231264e12d8731054d23a650382e31395237e46f8a6307de2954474896f13f925ae3d980170fa625aa4b7c7b3002e1f4c039807100de01d404c840b07be20ec4b1890312d71fe44768697085123a64c2807300e201bc03a8099002e43b41d0840b038e414246fc5df0b8a264a1d9c3c510520ecc4eb48d5808e485a468d2a7060a461411287ef12a9220e3508882910f0264443488da35e2ac2443d1af11074c9c558417182e2130242ec64f190d211675a8ab48edf06cc0d58ff88e37) (q (ReplayFast.packedGroup 6 0x4e1a4b7c713275125ae3d9956a92b31f4caa849578fa6558248cccc70629244600b8483049a281212cc0f30221000e251800710c602a4001800d04b1243ea449310868300541a048ed852654ea474c0d91ac1237e46f905f20de06f47b848df91be430c0d28f9291bf06a40d38f86914f416c1fa90a08ec30f043b0489da4fa4ab41e59485243110d63979124816f013402980b709e210d430d45bba32a3c1c9844435886a2a2452985c9132d10d621a85bb0b8216f453745bb949e174c54f4435816e013402981df00d2013c03693d510561e3c3ca967a83bf1bb437984f282e7050409f87fa816f187444e80b703be2a2451e8aa5091a10d445388df230625848b6817300a6013c0cf9013099240520b9ca89003e0074026804f1eb2065c7b285bb02e614cc29c8a7b24e643f246fc04d009e235e0d281a11eb110d6034843483bf02dc034806703be235c46f8a3a91af02dc46b88df839e229a46bc5c31301229e029804d20ce3dbc2649062913f18c4833489d955e2a8c2e189b29133143c90684f12a9e4ce2448d1971f7e144424887470cae195418a94dd083e13cc6f0964089df005c8cb8fbf049a14443a3849123ae13bca9480e108ee447c3c987a70f3623fc2d491db0b0922362888725092212e420f83152315221e27684e70e11220e0be8cca867b005419e452982925224989427788ce1524003418184ee0604647409789aa03142978529012e1d24a96486f802e533a422c0331a091e0e93d8cd08ec30eec1df8ade8857103c22e842a8e6b00cc06488528e2f071c1b681168e17054408e801525e211ec2da94db100207e420a814e8c33186430d46bbaaaa02d414d9136899b01ec03c86d288431f4c3ec8d7c88331ec43dd8d1687171ec43de917287130344662437d82a20df21bdc3eb07110c8607682d2863b050c06d857e850334c40fa87c10e320bdc12983ab063a4a1444c8909122214b444e838b050205ec5b1431d8756094c69881f50e321a5c190831d114e226c13e953305ae34fc39187490ee50c7617b8d310f8200c418e93991a850c86698871904da35141c18a7308320eac12982f703ea1f0438c895912ae2544479889b114a14b4875827d08420a045fc8321071611a411b817b02761332055c7c10756094c055890f07e60dea33fcfd5030e3cc233ec67d20be0fcc82b467d87fe428a33dc73304c202bc153454d87ca1d242a3c2650599110e15182a903d2083a211c01701064754126880c87a7005c077868b23aa2032179c7210d82099a171c017009e3b3a160c17b263509e611884cb017e21bc44894fa84b300e42518465244d070e38384bc814b4e440fa852d1c5902668478f2d04f241ca03ac30506cd01cea0483d080e31294849406f802a4402032c72300831f14419403fadf21ada01ec52d21b65a2a00bc259154e005a01dd1d91079005e01e83d30386005c2ee8442802f029401e81c300de019400b89cb0d32108a00bc0a503861c5401e83d30f7e005c01d803f0082096c03982c100e20eec39984c310520a9c27d895905ae243403a87390ebd01d617183d280e7070c2ee83d280e301bc0328a290d322462037c0650e2a0f4c3df801700e201bc03980750bba0b041dd882912b2254448690db0886151c179873301324c9c8d78a248a8f00ec02089bb1396130c27d969c88870f4c75a89bb2216270c2de89c080cb1c5441383d30f7e196c12c801700e201bc032803b00821a5c2ee82c1077620a44ac8951121a436c22189bb098613ecb4e89cb0e4a4dc2221c697002e01c4037807300ea096c75a86cf05e61ccc51487390132110a179ceb504b60f4c00b803b007e0a9c16b854505e628a22a2c7390eb90bce01d8041098613ec3b082e38b8e2a42160c3d30b8e27920e1c2e3007a0b0405283d3002e01c4037807300ea070c56a873901324c9c34b82f312ca4ed2179c70d00760104479890d21ee1d6cad38a2c838709641f785450d2e0b8c01e82c107a6029412c801700e201bc039807505e6272c04c840b136e0f7ca939703038626ea2a2d32705c700f412c82e3138e0fbc56642e3807a096417189b513e60fbe39893d485c70b8c1f783a3077225e21f7c2e3002e1f6401e82c107a602943df83ef15aa2824386869907be0bdc3c6964f1202151433043ef802e1cf43ec803d014a0f4c038806f007600fc020807300ea02648d7896512c223cc48683ef0e1a1a6487b875b0eba13ec16b84c3132626ea1f7c3d30f7e193c47482f72b1e2a42171c03d0582099400b873d0fb202941e9807100de00ec020807300ea02641f291af12ca23cc8df890d05c62b54386869922ca1d743ad90f7042a0b5c27d8a2d26ba0b32171c01700e601c40378075013246bc4b291bf07ca4a9c13283830fb200f405282e311d20bccad291648583096475a83b3139900f605282c107de00f42a389ab04b23f0c039807100de01d404c8017078a254486d91af1339151e1d98258807b0f4c01e803f25f10fbe16080a503ea0fbc1e981f5007a00fc97b89a2881709941f2936287df09b4037803f00e61d5c16e82f320e50b0613680a504b201bc03982c113e60fbc17989ef05ba102ca9389da88170f4c020842521290fbe12c82c113e60ece39193d4858302941e987bf247a254486d82c113de096400b807100de01cc03a80991f86) (ReplayFast.packedGroup 6 0x129c003417188fe05c224bc09509e90066563801888ab13d4278849708a9006600c8abf1eba06dc7f34a45832e06840d19040800f001c52280390a2e218c25394af001a489a522c86326a11cd639a8a45017d32de7d68fa3032e3e6a658cf7b206e06ac8024caba53240da647d0531ef6067c8024c51a0a6065c80249b393663e1c82f819f201d000e25194d10006218c35688c908592f566288bd4986f30dc5c44a0988ca2822645ceab1d4e1eb2643c87710ca538253dc04d14f531466288199032e3d1a628cf9903563d2a563cabf158e06940d08f508bcb16e42f24a438fca290a06ec04d01ba020a623c635218130de3508d8c84970914125833c985b18d484c4bff835e42720b8c1710a612fe63788703097d2fbe16b8bef23f92fce8249069032e405a5f7c3fd25712f8e85483ff20d12f567a48fa1033e3e5a10bc4b3266d078e0f18216978f014c2388082976b3d8c0cf8fec970703cc09242a9808e0aa258dd01d033e3e52581c0e90a612bb62f885e917012b6e01c922695b30554a6947998f461e640a381550b0917de2f785f695af1284a4944cf88ca133a56ac8230c352b4e232840f141112f637786ff09792b46844822b21192b3e99a842a959b3da481081ab1fe52b2e9648af7074a2b7a563cfeb2046067c7b04abf957e06c40cd81ad1ea52afe00c8199032e3d5a3b7c71b0ede065c0ce8f588e372afc3b7871a957f3d747f381b920552ae60e781c716052ad68008f110fbe3e6a053d6e9014d1f7e2a784a703222caa1f3c1db0fbe1f14415882f0dda1cc4a9a88410c7a203c1bc83e695632ac425284a11e6d0f9e1f383d09563431c2538f3e955f3dec264909684eb08cc11b907284e711940014099813209cc13a4aab8bda2d92553c1951e492a960bf8fba91f3059c47c852d24ba437a33bc7c70ced25b62d1896c9547005432a87ef263d1afe3f086be954327048934a9f879a457a437c15301da21ba396c25b0ca61cb43844327802a0c9a54ec74f24e92a6e07d92b2862f04dc2ad859c83ff04d40798317022907f612c887710ca222c0ff81fd00b6002c05340018942119406a850911c623844648861000252ba54bc6ff0dee13ca54ac03528ad2a4e06f948309d25652548c1e70572014423e86711a3a0a144e094aa951f4da48f24a8d82aa16c23b7c1990edd2a2e67290f3107d0eae96083aa951340e47d48319205d2a1e5b385fd16e92a06235859e94f703840414a6d94da3e2c58d4a6d82ba059c5ba4891912229b46ac85ff1ae529e682b90ab0c6e42a253bc671273529d653a8f0d02fe3c6a53ac18303223ea2539c04f00a20d72121c0510486020a538c7e1101d0eaeaff940123e61f8463d40a585ee0eac0524a6f8f8a20ba536c6051a8d29ae302860d168529a62fe86011681298e9a090d289fb141427e8b4a94bf2e1c59884ff1689296e3df866294b3011c079921694ab40dc8248a4f8eb2413a140cc2f17b60a0463a48918bf217cc2f78d5285870b0c26a870889df13bc4489528949b17e4b814a49a59a3474342430186020832523d3312551290e00a8379101928fe80d8349215928f65768be30b922f5248bc2390afd1a1617e8379067902ae17b80aa8aab1f5c48b890324fe1a142aa87f694771ed494b43398f66240448186630ff207bc1b48338946f2b0c483937c893f1ce412982dd07be0e9441c89ff25f624a424f4a358f860bdc6584a338e9e09941f28225254e14ecacb809505a928c603f925a945f0924127833c945b030c173968494535854565485d85ee217249fc215127d28961ef915521e64aa2510d2e7188e1f0c6964a1d84ba547a50ac0df28fd283606a94e0906f1f4c2f6883694171ce4775956d12c92826a6884a3267d281e32987c70f59099e3968266940b0bf419c4a038ada4e0a500c7c710191afe3e286bf1e3e4f44b0a9139101611fc0ab83d2870f1e2c1c349ff84a61ce416e8b8304fd207641087430e461c22244c81d091109ee019803705ba09ea4fecf151e82156c79d49fb8a4a0bc43bc49f98fca0de417e820906c627de995833c93eb1b045da49f390ee0962218c9f50bb235c200bc017086127be00b8cb68cef005c33b49ed802e4c0a4f4c0172219279600b8a5a93bf005c64549db802e472a181c01706051a2e00b868a93af005c70749d3802e49b24e8c01725ad273600b92009397005c901441b802e106a4e4c01723c5205600b8814938f005c51949c5802e3a4a4e1c017140924c600b89308933005c24c49c1802e45aa120c017048126f600b911e805f005c0174083802e020a154c1371ced01c615484a700e10aa679584a11e510986154826104be05a213acf3104ea41ea4ddc39107a926de8a6884c936b51dc41949b3a2e206dc0d28ffa91d304dc2ad84c91cf508d602588e8802708d400944178fde105a3e4c70d0f9126c6b0e96b89357209492545d98b8617624d2c74115390cb62e9832c92af1ecc4ab425982620962441c0f511050ab607182ac91a30efca2d453b87ca234220ec22929f50c2629d841c85b70c2416d49a3802a492219cc01506710cee00a833a8fa300543e84043808e010a3c8c0152639053e3c887930f2a1e3c0a743b1876255c24cec01525e5266639296c2932f1eccaf4499381a252e24c2c015140525e617b96a683ef1c840fb49738f6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0e7388e53033a3be2038c1e500e2201ca93833f1042202418683030c5e530c184876f0a5236f2181c071061a1f8c1818be2861b1f8c03888072a4e4f5437986ed067e20842d38757061a1eb419193b900e50c362b1856526dd01c63f1807103ca0c0e410833f06f901c603883031bc20c26a3282a11bf90c0e6f089d91bc201c431787e310420cfc9ea9139298636f49b5835483bf297c5da4071864e01c44ec40c1968a05b2038c3030fc61d5c9ea91390d861bcc03880c109f2490ca66967d1c65030603887c527aa0cfc41083030fc6158c2b481df018204245a296e681834f5403883030ad2077ca668821067e1f148988615016e33743798309154a1b3c186830b005e030471546cf85fa01ca038c8210f8a0cfc3f18303064e01c4367810903b605b40b58b45072202542b389b28d9f4f5437687e31082076c5528e3680e31f8c9ea87310dda1f141818cdd067e2084193856d0c3a44c41f38843071e05b403845f799f217e42fb4327aa4e0c0c2618bf91afa1f8c2d38ddf0d9e0f643d5832706790c0e0f285a70eae2084361833f2a4e4f543e29639160614c429386f30dea0c2403380e309f244c4182807302da027c1814e398fc6159cb1e4e2f87ba5b4a616d5270b8a2cc25f1c80903ca3374a938e2e83e307c431a8be3185938de52f85eb21a538d61e792329c6751e47154e2f8fbe37423b1c0ed0a5d13e63f1882122721b0c9ea95270dda1bbc37986f509ea13e43b1844f2cf90fd633e83f5212121ae278886b1c5b1bfc37b84f4968b209493845f59e0206447a545eb968a17ac5a885ed168517ae2f585f517012d165c68b450c022dd26e8d0cd1ba24252715c1e50d864f5439787312c7202ec5588b2b166216f45974c8781aa321a705d0d321ae427266ec6c308f6379cb1c47df996e1f7c6e44cc99c1633742f085cf19b129a665b81911b91241e48386628bf717ec5348b430c0e2d922fdcb73170217ec5a84b8f971e3322712d301298648cc711c491089538868ab915b0a89385670c8aab1c2a4d9a6f5cdeb1e6a128479e4deb894a129c86242cd8dda1bd41664aed8272044a555caab02f2063478d4aaba056060c79142e585ce0b940414a87950e2e345768b72950f2a1c5768aaa9b3338846f58d99030a3e82710cdeb1b323ec270dce1b205605fc7db4e1b82f2062c7d44e19a89639a270ace6b02f23932709cd4706fa1bc438184b893af063c0bc8e3e84270914109426793ae39b2103c20704cd383e9b9875e86031c343898a3c84270c041094dcd82fe37326ffcdff205a3fec0d7906e9bff37fc0cb819d2035383679284a720c133266648cc29b8750c49ab4dbf9b92060c52a476f9b3e29546e18dbf0eb21dba6fcc3d707aa0a7419e4df79bee37e47dd4df7831637da66ece0b19ba17246794e0b967e2d3c2e38b429c13033c06d8f7a9c0f32dc0bf8a549c0b009c2194e039ef642740de90909a13055468481d69403034c06a90988cff19fc82d407380e60f52193c327082a4fc49868a009c03190499c476f833a06647c8471b8e361dbc6ffcff1034641326fed3d522912fde5fb905a96372c6c8384dfba00a06848484df9831e3f526fbc19320b537ce0ab85b09bdb0c2c0174deb832636640bf90209ba31d648634aa59ba22a940bc8faa9bcf130c39786c3097e124c2194de59b822d4a6f1d5dd15c20efc5924de1aa4e07926e5cdcb213d0fd682983f52119377e3998a0fa7aa07924e7ca0f139d374e73781791ca137460c58aa5954a40b26e6c19103263c620bec17b02fa3cc26e5d0870d06425a5d6d2c9077a2eb25f7cf8d209206ac80b43fb97de47f482983fb2119108e073842297e7367c52a819717e631443ac901c9b8f371c8168ffb035a417a6e4cf2d1e8a1d6479f4dc79b8e410c0d08ff09b8f066c9164cb79f923f943ac8fde97ab06647c34ab58dde4f544ec46899f92153c84a40718d1236f49808bd500e22ac416e8ae280e301c455a8cb71656065c2a7903497ab3c947dd87df20c11a26a3c93010d12062c5ea4dc5852e56fa6e1cd9f14aa06647c64dbf94aa06647bd4dbd8d1236f47b3819f1fe1369e3a99274976b369c5da8dbd8332065c7ad4dad81c2108a6d3cff71eda06ac81346cf8eae0f641eb960f13460bfc32a86ce98a3314481b46cf9b5228bc3674d9fa23a414a6ccc18b031e05e47d24d91a9ca46f424bc16b0932125a6c6c3d90739070e37a81c29afb4fcc6a34d778986009c24a924e9ae3125404f4d61838e0a7a135c2ff04d533d60c78cf49abf06140ca8f16977b0e9c1e083bd1779356e0c6818b1e113566993829e9a8f1bbc37f84b886030c0419d4d2f8ec22bcc1db8b0c86030c0419b4d0b87220f5a2ecc2fd067510c62ec950f08613416181833a810302046824d0980f601dc2da4d0580fa16d20fcc47b082a07e20b8c171098533de14c8fc099eb06340bc8f1894f7093453d4ce79cba06147174ce39dda2a5a057c0af0162543265dc333054d0a6e144829b0e11325664a8cf7192a13fc65d4cd1aa1a02d2665c6f324c5331e376966e9983331c6608193032a3c12663c18f0cfd330679081911f612e3e35586a119810a7e3ab829e94bf1d5c52f84fd0a022ca214fcb8f28050a2e145829e998b1ccc25f4ac785fa0cf22c4cda70b12367a4bbc13912ed2afe9969598800f) (ReplayFast.packedGroup 6 0xa0c121459380fe01dc297458f8b2616542c78c348b2730842c98c2a9bc7378c6f081ad1eb106060c0909c8c5b40b4316904c9bc706c46f041819e863f8c85c90ad11064aac0c04aa7900a2a9a6f0cf85208206ac8064ddf826e04f40a18f9c9b870ab401394f49af7370c0cd8d7a9b8741040d28f64900b370c5228fef03523faa3ffc8050ffe1eb26e8c1af036a3fd26e7d02d1ee206c482f43f1a362423c1f890909b87066c0cb900c9b5b06640cb8f54840308040f64d9fa186068480d4d9b9f0a40340cf905c9b1f3c840c190209b03063482d4cbfaa2232fcb328d249aaf153c7f04d558b1e2dba671cce316bd084e149821299f303bc67c4ce38b262d4a074c0e919c6555267cc6bb0536338e04884b4954f40ac0d68ff894bf1d5416844fd94be13f20b8c69702e1063e0c78aa6999b03a49834cbd80f65b1a64ac7e5140d322600a931e946f1cdc51b451b8a364fba642c7d326ee1fe261bc7b30ff1302e77886331cdd2ef61dc91c2970f1cc44184b83aa7a2bf249bc2f7074624da42ec81f10b92d163dd884c915b1c3c39c88ac96631c74456489f977a378a313c627113d24e607d893894c74344836863120d1227e531889f20d518a65988b448c4f1894314862720c92d16837863321a92cc6312862920d9175e7b781b71ff1174e393917c817302e42e985d7194102e666685d11a79024e91980b92aaa024c27a4abba3a2546470d4ab396be16f45be486b896a1dda367d04d02f241ba27ec4fd166d15be2b7886a8d8f0c5425384a11b9d16a63e983df05ee5a6c8714075860a01d41b0409781c6025a03ac157289e513412080748b4f430c1f990ac88d311fca98445d862a11a422e8edc814b079419f80a48ad7363c2128cbc8ac720248cc450585de0f62178c1cf07c24172177c2ef05e2020a25ec3e1039e00f48c4438f87be430a052c93b01490a6637986fb0eed0a1e3718d0e814b02941d981e483e31ef461240b78e4a3552052c0a50fc60794410837d0032076c05b83cb03e22e1c14c8d2083e3073c7dd81f116ba170c68a41f183e2043c2e18c3c83e316f45bd40b783b61f8c410837d00320e8414393251c7202dc0b681cf205a07c47e282bda46636f2143c3a11c3e076c1439654853317246b6428782da073c7dd902d03e2043c60586e3187907c6590816716f5029600c8d9b014a34fa0efc1c7191102de64286e31ad902962de8d8480e31c64052401980e200649ee80b70ca619543ab96771cde3a3c61b40b7816e006418a841f00e2313c3ab81df1576242c25e41df8ca619543ab8ee903be1414b3b41df9dd20c5420f879b0ca619543c987570b4e16a45c7911b0d9e13dc64a40b780e2006462787a11bb20c5420f86530caa3bec27b8e6f016e30dc0e98b44816f376432986550f262e0c67180530d8e2aca00cc1df0c2a077c0f28821057a01c43ab858d27ba00645f986c3052e0f3c9b2963925822ac4a3c8b31167a2ccc59c85e72e01006603893dd03ca208415e85a70fc616a43e28cf90ac615b489880c1016e0e3c5c7801883bf355c6c0856b0ada079441082bd00e21d5c1be93dd03e237146cf94ad17e60a6414383cd0ea61c240b6948703bd367e03881f11b8a07946ab856b27ba20841be856d0ac60af42d385a90f8a2e3c06081dfa8f2077a0f8c07103ca360441082bd0e5e1d4c5fd81f0871f58f41c74d818c3a355e0f282bd00e21d5c9ee8cf917e60a5c1e792c103e22cc267cc7e303ca20841be807127ba0af46f08dc5166333745984a65a3ee0aca1c7c38f05ca0f4225fca65097d2e3e0268dac96632ac431a94791661141661b8505171d2fce36694ad236a16da532c4932be518d631a90690c52434a31ac6270c6a41ba15ec0710eae11fc99e8a6509220794410872f05661d5c038847f14ca4cf424881e519f2208415e84dd19ee56640358bf2857b1d5c038847f14ca4cf424881e519f20af45f9c47f17e6338c2db42bd80a6440a158c2b1057a1c2267cc44b0d99338e3f185a906612fce3e285b697c71e5c1af4bb583663daa5c1c47f0f361e4c2d4801710192d1632986550eae0a7cb3b4b03837606f47ad487d90fa2c0c0d681b11eb52c0e7b381b71fe121f67c3900f0356410a222c40f08ba1112348c17b14a914c6995947882e31a4414f407180e205c42b6814b0a6221f24dbc101256521f692f955b1b3e382c3148b891866071c5ab453180e205c40a5847f0b6d07c666e84c282e307c40b881db00e2054498a955b17e507c60f8853113b11f7e99088710d8b21f4362453183e205c40ed80710d861d5ca5696392bd637443ef930717e507c603881db02e207943ab86c32cc657ac48d8d9f196e062c0f8417180e2079423f8b0328ce1b0c23f81db0eae52b4abd95eb0a624a1c39789b722d205b421995132b5a05c2581c47f28ce1b0c0ed87572af657ac9439257136f2a9414f8dff09be2c6a422c9ed06c121064208b8d0c0a2dd2420c5ef0bf22e02139c0d504e5207639c89b68e174fcc385405588be015218bc461062d1afe39186be893f1c4424f47ab87ca36023c3c13126bd1dbe0728dc28d9f338c71646138c26355a362c1311705159640494e289f3195440e43d38fc64a82103c6c5040d0cc623f83d2864f0f8c3c3432382a20cc2186c0d11089015606a80548613424481b81b52139)) (q (ReplayFast.packedGroup 6 0x134e0c38e1b0037061c18a841f0dee1bbc90593d509a6006a32cd4131b51134e8a4919f0c1a332222dc79b0f26203c62582d4830f0c5420f86ef030e18ec195d3d505db351c8a44187830e0b5637793d50f361bdc32986550f26202c326880f0902376448a96c12291061e31e91f90f261e6c40781530c7e1bdc37791232b3e061a0c4c1530dee1bbcacf81d7030f1ddcb4a417593ae38c40c28e5e80db076c0c4845b02ea062437b87010f5204640f2806d189e061c71a932b067a0d241a682d4830f0f2c37f870102da420419589ef1d2a027a036c18902ea04640f2940b0dee1ea432986ef0cb201b43b98c7313ed05d60c4817508b501b637b86ef09a61dca035c06d00d623fa0bac18902320bb437e832b1cde38440ba81871ca25b446ea46fd83123114176c1890dee1bbc3b98777158a0bb497e44d385da1dda218cf411cc63f820c4c1db03110af695f8eba8313062415e882123c10e4e273874709be0acc3bb42bd83120e4c55282bd29790e4e218839302320cac99584d30fd2495c89a44d38232134c37e861c88630464269861b03120e4c98a81190656342c21887448dfb0e4c98a8119065606241eb8d0b0dfa22343a2c6cd07e91bf60c483d7072a342c1c980fb013a4c54a428119065632fc5318a310eda0fd2218c18907260f5c07d809d0e8a39f4392843089a70f2c0b64393a4ae062408c801528f248ccb6883f50a5226ca15ed32b05790a863b2876a83c31bf438286f51271062608c83cf03120f2415080e5240e07840a682fd1bf10a860c482a10726134c453ce5302f239c2269d32b26ce36f21c9c119054206241e48eb08543062408c83cf154a023c1e4801502de05a49b38393020204246fc834b136506260ed94bd02320f240b6411989a60a8408c88a70f521c041ce943b03b639bc76181891c2124de18a841f28ca56b46a3411989a60cfc1ec88a709a60a5c14e81db0dee1bbc22d87770ee639bca1b8c4d157201f475981191ba516562ca8ad089a724dc0ed88a7054220949b38a55126e134a536cdcf034a066c7b34a55a20a36f249bcec903b6229c04782a1104a4d9c1c889b3020205aa0bbcdd51cde05dc72848a78bea076ca5e445b8ca619543658efb1cde074c22d486b831e229a04ec09d02d517d60ed851ba87a51e20c6c18d0be90a86150851b07a205b40ed85939d0e366228dc2a107a221aa150c16d03b60a8428d940b181a38f472e81d314d9146e52a89370b263894882851a94ab24dc1508593220a30340ed8ec520b6402c9b38bde90d705b4435493782da0a84435c1db19e9164e150816d03b6366228dc16d03b636f2150c3d5281608640b681db0d860a8428d92c123e601fcaf694bd1d5e0a3c2c98a6314da2e2452a89368b274cec26e85928a3705b4269c1db15490a861ea821902da076ca5e873128160a5c1478ead054255f489b886b09a6146a764c1db287a37da763d0b70c6242d275fd1a920bd067e7f4819f1ebd3aee3bc93450eed1d8e26e87629d7300941054dcd9b9a3c2c0c18fa49d6f1de475ac7430da13ac607d95f49d5f0a5c7434ead8e8a1d1c30e4ea78fe20d8a751d12908a53a864e5839e9cb7396c68b482f80e620ba74fc7e30b464a0274ec7e30f8a0104052880e908b1fc44224e9b9fa206447974e939d2606560ca81931e1d3a46748818503263eaa74cc25f01213a4e79881911fa93a4681e817f1fa93a3e1168e8b826a2352744cfc90316414a541c6f515053a1e8f9811f00ee539a0c6c18d03163bfa742c7e3024d3a0e8a884329cff050c09d8fd29cfb2094b2242a1851e0a8438449d18b06014c4e84d8f8f1e1e542c240af8986270405745938b2647ca6afccc1287a33d667a8d5f1b1d1fd63fa962c8d1f1d64286428385061a3c2664e79854a305a73bd0dd22a939b601a80391fb12a163b08a849cd750048f992c127ee57fa663d40b198d30361dc8c0c824f47cc08f92c1024d2eb61d38bac9cd316bc8364cc784be1cc46638ccb0e11110e39984429ccf05348994c0d874e0f046064e658fa60db417b83df275e4cba731c17b20951afe2e185d51a2d1ade3a186be8cbb197435b4e618bce4652483c70d120d396e2ef8cb49b03177c65945a78b4e42725f4c3051b011eae3f787aa91bb588c34244d1887e23748df84d122962fa272cc2e91caf1d24b604e5581aa56da727c3d122bd392ea3c93e1297938ae38982dd0ef636c434b816482c31d040b045358fb60f7cb43853512c11a563e28e2a82c3058424686010d2939269cb875f01421214b5f4e47840655d2722d32b1f7938ce79981911fad368e1a483fa8b1316246d14d8183ba38cc94e4695874e1a543a68d809c83104c5e04e3f8d2e290a71cc7e524fa0df490c4e3784124aea4a1c7b712851e7e3cf880e9c67048c9614e2d8d564a123e1d0b72016156485c43b1925624cc8788897109e0ec229ac5350f8538ae0398a6e9c3f07bc52d49379866348249ac535126907c63dd81f08f871f0c49b4dfd8e920ba4abe4d8187be4fe441e48a79b023cc239ac8a7215d0c2e0878cb684d309a418581ec8abb15748594045808a1cd26e4c305278930d637c870309e92a9e1aa91928d2332dc3488dc8900b2a9c402905c9857374481181bb1fcd30865398844910700d492a88828b2b08b411b908683d307a43c8428388ee) (ReplayFast.packedGroup 6 0xe4c27945058a0a194a1dacd850bfe358a193c3b5064e1df43c085408d8f057caef8c808d7f4af45a6469d8ff2245c3fd468f8e421dd232ec60502be496232cc0d51cf5195e9e689508cab1c9c12d82e919761b5a329cd670bfe362a2d4d25706c116463058ce0892f539424b458b81f64ac22c4ce3107fe38ea2b5c56316e617fc5c045638c0a182c5b24557858a0d8a28ac00f01c22992282c6052d2d13de1ab9684855320141548c2b148a3faa269c7d32cb9133e0d48c2a8983130426781b5035206f47ae44cf898235ec81581b11edd130626084cf176a408a267c19d034e3d82260cd7b20b9120e10a8d4088d31eecb23445d801e531a22dc00f2771116639c8741169510f63cb879e88475aa458a43fd87b629b21b3c46d0d1d0cfe539884486630e8c732432d8be24722195c15b1bc50bc62fc82f0862b1afc55942ed8c7e1d8a16ace9f1d390aa60ce8dd084cf0ea44574205874616a20fccbad1595061e1d289fe82ef18ec234411b8f2a07e2001c4650005027e01a84ce80d704e438b4053819e23a200dc461055100060c88000802f0f8c545400f89a6005c0078315083e351c320851d02ed005e19f9148801f003c269401383a62d7a007c0130f361e9c00d809f001e18ec90d843c801f004c0358053009e188c18a86530f2635a4007851d030e0cac6ed80170bba10949d28ac0802f007c00e80130ca62794533869b14ad003e009806b00a601440278315083e1e6c37b82ed05aa36ec42b800f002e20442a48e8d1451003e22e800f062a00e47778e2902363b7204fc01b062a107c6a3809f040a504436342058026194c32a8a2b144e1a6c511418780a6013c009806b1ad20cac6ed80510caa28ac51383310b223a3204fc04d00a62a5c18a841f1a8e004c0358ee71be212846778a1080370cfc102809f065a0c5420f86ff0dde195432b8187233e3a8c31d879b00260c543d3801b0a9e38440a882672aa5081610286f70dde1dc418a841f1a8e061e00981872ced0816009809f0dee195432986cb0dde08143bb43318026194c32a9422865f12842864189993a36bc64f41878026194c32a8589002e24642ee85c7195d05de18a81890037004c00d409f813e0cb4326409f82ee191c32684590dfe194c3778657013e1844197932b2292108caed8f81030d027e04f932b15ba0cc48a441778c8e19343cd86f707fa18448d5884324ae0cbc28a932b065a191c326845908460d9c4e781770a3e483a211c0130ca61954365940508b6376c6e043fd8c8e1934197851526562b7419883670a2618821b3c0130ca6195436594290f050cc618a841f0dde467c310432f8c9a027c196c51d22910bb60278053002601ac6b4832b1bb6194c16a881112322af216acd69002601ac029804f0ca6195453f8ab715922b0c6ed4267a656162a05cd1a506cd027e0098315083e26e400dd677002f004c32986552886004c32986551a65004e00980b90035004e04f8d6900a6013c00d8013062a107c4c78557002e18fc6a38266813f006c04f80b98f4202e20c4c5491de1046e2a482a881731bbc9ea8315083e0bb204fd1f90036027c3cd879310de203a04fd1f90f361e4c40781890037027c00d8bfc813f1c0400d87a905aa027ca42839d065e1bbc3c988331012004c18a841f0ca63b0c27b865c813f0de416a8809013e4bd400d90ed0dde1e4c4198315083e194c7618e111d0213dc604831b1891027e00d8e6f0f261e6c3d387a91d860ff4645401b85aa0c5420f86ff0dde02e41968151013e36ec9ef801a813f2ad4196879b0f26046c16a832d02a21e6c3c980b90b562e3c21194850e021bfc04f89ef10123112196c0b905aa029418a841f0f361e4c1968d7d1b763764406847f1be61474485432d81720b5405280130f361bbc3c993d5090648dc260880d02ae0cc419644c189061bbc9ea80b900263764196c4c11b8a0cb43638b2a89070b5405c85ab0b5a1bbc9ea8c4f00261e6c37b87a90f26099c19884830a0a1dc4404833c8907004c2414267862a194c1334483862a194c32a911b1df61a7470844238b5616b43cd8793052e108c00e95cc81730b5405c847f0cb202943cd8793090637cc40644838ac60b5205cc6ef0dee120c3ba8315083e351c32c93d51b5202e42b58d208907196416a80a50dee1bbc24187771eee16c232cc2d50cb21bdc31d920b0dde4f5432a8657014a532c0098655229235746f2850f0bf641dc664469d8a9e4ffa32cc6ef05aa16ac0098315083e1bdc3bb8d470cb20c543298b5d1722109459b40a58b4602922b5c3150ca615aa16ac2d50d3919765ca83a916390b56a3882d488b72d4c9ff8dda85ab0b54605845a89a70cfc0f244c1862a194c4978b5688b7004c18a841f13722d5a195c3150ca62864525842514f9099e4cd8989084a25fa0e8d0ed02d9061e6c98ce682371454406401b852e33ea009c013002f1bbc507401380260c5420f86ff0dde13043c9882b2291004e18a841f0dfe116c2d680130236008c00b80e50c82334200bc45b0026061ca42801b1c31004e22d832b09a624dc13686550cae168ca658d9d285a003c0c385ab0b5a1fcc18a80390f361e4c3248ccd237a1274b4089e9044e504c406845d04ce005c1238e810026247442a865d03a2257a009c889118e004a195c45b062a107c37786410655))) (q (q (ReplayFast.packedGroup 6 0x20498080c5298a3cb407190972132117c252830c810300d475584ed09be13a42739099212e117c11a888310ee423c98d90730516082c1088a07010123e606380d9018a137c84c48af8e4a42443b0909d033a40dc080909d034e3dec0ce9037108f02540e2911507f51d86392834921211c960cd81a9206e529c84e41339d56050409f81330272426c84690051f92053e07c938306a20d140a785670e2d0dfe755877483ff051c8028f7b03fe426431f81b9213907fe03e8623028e40140aa909b029a3f240a9812f01ca3dec0ff90971962536424e837e83ff426c7e4854b08d6382401a908d200a0cd420a907303fe1c9424e9307196107fe3c381ff061e423c88c829d1d711c96235908d10ee21ec469919b11ee14342ca823b15021d5c84f87f305051056079836506325b2a189c13101e60c4c089822710ee21ec4de8bc7119623dc84f9095085a1ac46cb437f8a96014a179c72310ad07ae59c85d51945008617986c117e21f1c028837f23e23f2c20a91cf0042271c4fd81ea8deb30441dd81888db7144cb4c46c9877a0edc3b08b0c85370ecc028914880d31c9424887471f7e1eb414d93e680cf01a403381d680a3014442386c11331014636d851d0c9a1b248d08051003e008402786db0fca211c36086970a3a1bd4a93837f0b46536c1be93f106c60bd418290e12bea23e428e87252b7a366445796c091f326bc4c789a1133626244c087b90ca11b26423851d0db61b244e480e71cad1b6e072837f1cb21b6a46ac9c500d2567a423c51d0e4a1e7e3a487708cbb1e7c40392208a43152c2cc443bac4a320a200cb89186607c21f1d1db126d05ce0b98371080906fe1ef87d313c6279c5d98b012d4a071c0ae8843183a1d049ec860d2cea4e344b2896720a20bd417d8237237e22141b48371037e070409180cd2bde30ec1f188a12d2623521f1c43b0d4e14821e3c60b279e56ba143c0f30a9e044a0f8c28718d210041f18c25108e349c5ab865d1a4a07c41e38a331de6347a32eca511a421c8c1438c6910ae2d5c1f188f9038e211c69383e103b60e8452992a729ca343c20d865d12720462528c28718d223e41e68bd316ae211c69396e50fb228cc68f48f9850e43b46344847850e31a41f18b57108e3ee408c43e3850e31a4ac093a6850f23e4612893b1a4e2ae41f18ab31a4229441439703156e34944b2896112d24c9444d890d21e2213c5e98abd893e29fa55cc6051a1d2ade1f18ab31a4223e461282872e0634944b29325121a1dec5e94ab3a7822aca143c3a9050d2ad6052927c956723e46128d2515431c8cb2848f9874624ec1438d26870f14b40b383dd070e23e254bc3a910992a461d48b44951f0b74547893b17912a3e16e8ae305ba2a3c5db83a70dc62f0a547d14905ba2b8c1f292a72b022f04a1e8baf07c2043c7eb4a8b817a47d253fc7390e260e94129818705ba49344b784030ebe101c119846d027e0c3253ec7b10fa6591a20ac7e517e2281c8f884151f95299e1f09646949b293486e8a6694e70ef45334a6d992e2cb42e48ca894cf073caf0494da42a1474b6087cb133256f43bc874329be11f401386d100f2444249ac7d3254a4b4488b47dd8e46208490a915f2d821f2c45789988ca319443ee893512991bae32786ab0dd529961ef8cb893af2dec5d286e316411f5e2698b730fae2ea2258c9d71c3512ae25884ab0e11295e301860519fd2016b128b2702be320a1dac805076929564038dc8900b18143058d4c899f430c82f81a3201d11563a384548553201426782a8949714fc060459199d216443028ce8948b37f4515c81109aa471a514c5ff0c06335a513d3cb076e0db44b189691206213c42b96dd08061a5c16b968294471f2c0fb4a19838e2ef2508d16929ca56e20fbc7ef03ed283e2e28b6293ff47644f549f78fa65b924f2c3cd13c926761e59567133927be1ed951293cb559c398825f250651d44da8079048a4b8a4cec82d133a4ab232ac3d50caa0f5a2c8c60d0b21275e9c1871a93a30b2416149cf907a26e64f5860d16990a860719212801f003c15041e1801e07824d5c00f1ccd268e0078e388fff003c3ff42b1801e0ac24bfc00f19f10a6e007829a81d3003c07445d3801e174a4afc00f191124e600792308183003c0604937801e5322497c00f2b8924760078cf68517003c1454919801e2a82161c00f0585245e0078a8e8757003c1d54915801e2a42487c00f121d14a60078528895f003c25746bb801e1aea191c00f0645221e00788869217003c4d548ff801e5bda142c00f0509025e007809691d3003c989437d801e0df245ac00f237522be0078bfa8e97003c3a54889801e45d242bc00f2315026e007809a908b003caf34843801e4d92408c00f1169202e007952e8ff7003c4d147ad801e44da159c00f05651ea600791328213003c08447a7801e52c23cfc00f297d1db6007876c8f37003c9b44793801e4c423c0c00f21e91dd600793668ed7003c9b544b5801e12d207ec00f01f91b6e00786da8ecb003c8a14763801e449a2bac00f0ae91d1600791308e13003c3844717801e1eb2383cfbd0e034cac6ff46ff8256274237ec01505fe3a8237bcd111ce6344a37ac72527a11bbe16b86d7838e0f041f092e5080d194e3028b788727003c3a386f50e0e0e4a125c24b2b1913ce3a496ac8727) (ReplayFast.packedGroup 6 0x3aac02e85210aa6192c81b817f007242643ba8e088073188c31f909d0bca1274a618038810b02040019005005a414c0a38daa810321ec47b887710ca163400190050c464264326846b094a051c2908a0d0aa632aa02ad32b000640143259037213a3aac7e4808100aa3cb2040c003200a192c81b817b213a24ec2b540558eea00e60d98f7a801b0204001c0e30136426475580031c12280404640038c46026c01c81fd2136190c07b8fc90006003484a909908d6053481b8149212e021408881ff02423cb40198183011201540548f7b10c621a402680df1552552c4738317044e143435a919d213d04860a680e5024233ec9928dc083ff1274252876f1e59021609b903702463aac6588085094a0232042c46b0b3223c44308e7b098a4c04b348f2d010a060c05441498c46026c01c81fd2136190c07b8fc90006003484a903702220842006d09908d604dc81b81230a9254ac2cc800d081e32c4478909729e621847968a01030652ba001d09908d604dc81b85530ab6425c0a48f2d1402060c04484a5015221a447382110a12143484a84c50a922824001840d08a2427a0a4c55b212e048ca798cb081ef00e481b80f70a96052484d40f7807240dc0bf813101ee026c84c8623022621dc43281fd2136190c2358c9b0aa6156c84b8211212a12845068f2d01ca53cc70481ff06250846a3e81ab1ef507f601c9037029318f45ff4039807245047e440398136426401c8f7b029204c407982108073052404d90990c463aac06f87752a3a3cb426282d314023f2409880f30072425c22f84a503221424b17811280733aac3ba951d09ca00e484a8471013612eca6a41498072425404d8eab22823f242a5909b0c7a11ec0a487752a3a1d54a828491097622620a4d1411f92152c84d863d213a06e47bd4039883e450434491411f9203cc098809b2132188c755822f00721dd40008f2c8073026c84c91411f9204c4079822f0292119401c80470c46382428495b711c62384113887511921e1c2168427061e07cc0069073269607f2117c4c52a3a3dec108c1e303fb3cb40ff911283c7064498794fe82931274251812c8137188c31f80ed0c82427484d809b212a119c0a4412da9b23cb204dc63f213a190484d86231d56078c20881fd1f9206bc096903708de427c33484d9013606e41568f7a83fb18fc84e9141035e40da0f1c0ed0c7e427431186412136425c2308149825a0b4c7e4412d8ab23aac2a580f3193606e40c8808d1ef50446040802d20a6450481b8123035e32c484e860f0bb659a2071c02d20a502b626b90e881034cac802402d838a3aac0168c51191e02043ba858b1ab502060e781491e5a04b41b481c5005a314464780e3200a068c84e95472132020404a88f90342011c6fd8133094a07f47e481e301e602b428b919b2c7656dc12a88e310ee152c2a8850d04b2426c39d917f061e0edc66e893b007655a2056c02d038a31446fd9257005a37ec0e28c8f025a08bc802813318a2011c0d1909d012a23e40e7814903fa3f240798f2d2a8e426425280811d523a948478111015a21dc57641fd9e5a551c84c84a5010203ec2bd891f20e607f412a92f1013107f61148262822308bc84f908f1f9203cc7968ea91d4a08440888877015a12742518287212a41cc04c847d086e196c0fe40ad90ca234c05685090a1a02a4138873b011623f2143c49d09464bb484a4211844e084484f822f845e098e1a390868423423c7e4831b20e60c3c2b296cf0ce229dc22192ec83c73f240e2802d191e40140d1909d18a2551c84c808102664254344828710ee21944658992829300b40e2837f191d04b601681c518a2078c6fd40e39d5600cc046c7751e590206235845f08ca426c84b9095005f13a42b490e8805b00b484e81a7033a06a47bd9037212204041a48846805b073c040909b005a154c2be909726563f2401a808d08c2012c099802f018b152c2bf408d81b2034406590991e5a50647bd402f805a15dc0718eab005e42342ca823b04ea427c1a081290f2500be01685771d560524294834d068a0054843822f213e1ffca5d402d8102426c9c18fc9005a4264017808d09be370c84b81dd0a962752046c0e3025a0524062402f838a3a22016c0e3025a0524040802f004e00b404680c59ef606640d2903703c64242046d09b0c6e03640a493831f9200d403b8133038a521c0628755098a13a4046835707e9023684b804b03ba426c235807d00fe3aac843859510b6115c4498757043610746e590731eea1b4c338866b0e5a49f4ac5402f81c604b403b804f011a42440cd81a5206e3dec04a954d04c600ba046c081213611ac06c80e3025a052484693831f9200d403e804f02660d5c84385950092216c28b919b1126218c43b808d1ef6066481b81e3838a495c1fd408d9f9204cc0f18025011a02547968d5b206e3a5c160960704da41cc187820a83c7078c01740e38102426c0e28101206e06640cd8f7b2122038c26f90990c6e0d241ac864d01f200ac755879b03e21004b6787c729be204a071c101206e06647bd81c501f23f2401180812136031407190990c6e11ac10882358aa65232108c93b0c9a187a040c133038a3aac0a587250ec222bc848908d294e523c2b69489206e00ac0148023020603e41ac835712be06647e4901f210e16547bd804911f2)) (q (ReplayFast.packedGroup 6 0x8be68d822f17a214b463383df16aa15444b090f121f508be010852d18ce0f3c5aa8c23038e0cc2010c0211a3208bc5c38bd0845f008468c8a6f1a2e08bcb558d14845f008468c822f0e5e326416e852d18ce094c1d2882d1a22265c4b9928903de308c45f8a0506d257e2117c0211a3220b468880411066345c00a8973184500862968c6700422f4449d8d1b166208bc39e8cd91a26461426b40219276346c1e28c23004214b463383a905d24e2426c40218a5a319c1d48d1509da24ec68d83df14fa008468b44ed9a2a14b46338bd1115a346c27685292412340a2a8c7d3254a45548bc87411a2633648c287ce8a930a6c0f8452d8a222d548768a331a261f641f0852d1a2a5b945e89157079a57544b08d19277e308a296cb55038e0f845198d130fb21cf495394e50a5a3464ac082f318460c4c49c8d171cee4b12296ca33254e539487683a1104a1bdc26b87210fe2215c18983c512be308a294c93b1a36154c26b45119276346a278c2f707be0e8c691897889db209c0f243c587761ef41f084ed17a21c741e28ef312a2344c86d852d2dc659cc66c853b18cd13b61f083bb0042345c1b692e52c122d5226bc3e11a06254c4b089691096213c2888c230cca340c4a9896110960f8426b8d1109e213b468b88d114fa2f44b188d1489e30f84689917912d2213c4b0884b09e2308c288c3c517a200845aa91e71a2d13c61f0917912c2212c87884f11a2e23445e88bcd18ce0ea43e6894e89e30f848bc8965121a00845e88a430d2e1b043bd8d1489db00845e883bf09ae5484688402187c21f9441384e518461ef41dd84d71a2207940108d150e1e2074489860d0f9e344cb148cd889af0f8432d84d689cb0f84241866509b334441f084d78dee25744a890db2dc6254c66c91851a05120e42c8e3713f21a5c2418d1289771cf43a08b5b250e2cfa258c38b109912860f7896e8933292c953449789f6436c730864283fb0f2c41641079016144403481fd0385007600e810688fb007437e4471803a21ba057c01d015d0bbe00e82ee85cb00741724457803a5642221c01d1a0910ee00e8918886f007433b4427803a53a220ec01d1221106e00e89ec872700744f4437f803a277a1adc01d29350d4e00e868a868b00744e9431b803a273218bc01d13950c4e00e841a861b007440a4309803a271a166c01d13850b0600e8930855b007424c4287803a2702041c01d010509d625a862684e33a649a64263988e417a033c1b71fdd0076033801c8493068c7b54243879a0e72046c7391c1d013e17b87d30cbd013686084c9217d007e41c89290ef5007600f801d009a013c046422f8e822cc20b4c73b2d41041e0838ded02d108a630686031b15067682f9043033a430a10dc6b92bb1084612b8d5483ff199c0ff8c0d164907fe60683bb07522bda0fecdf5072507ee2fc918083d31ce438982dd04a620e41d28187125239220c5c4a31ca905ee1d08d8919e20f840e392bd12c225a4878884f080e0b745f383cd264a31fcb008c3e829f08dc11d875c82932a3c9c6413382be10ea096d05f17aa410a090c1f1080230b45ba4111822210049348b8d07c2210486141118982389472282a881ef385425840e3911a1872054c73907be2af48b3409b959e044a046c16b1b790216079818b2c7502065978167162100b65358b810c062d42001c02d0006414a02dc151270603e4882913b0ace257a02ac4df012d00e63f1880f109224f2001c00303b5003607c9356800700e4001909b027a00347e4400380720154829813f211a000c80281391f923aac0a7405580aa18f41848039000640141a980812706016a040c0390006401475585730ace1c5c00a910500b73f2409d83492119015601c8003200a015402d905322823f2409e813b21364234a5385710c820d24040951d1c05016e099803880ab000c802864b01c500e607180392136190484c863d213a000c80280550ae2425c263845f0096188c02d903722823f2401a80812a3a3824701834906ae165404295b68103040402784f101be553424b405b82b6000c8028039213601542b890970ace16842b985530c7a427432090990c463aac18481b306a63dec38b8015220a3f240bf8ad7212a0c9479693012a9e5264a8240558072426c31e800300aa4012024cc310c16310a01cc003200a00e49958fc88073038c01c858d0092190c07691228093000c80280390a9600d43118eab0c7e14a484c846b011a40dc0bf92dd01ea523443888730102154c4478f2d06924794014834d210e012402d946b17ea08a484f879120e5016e8438eab00b63824166930129e6107410d888720e607a46e5408d8c7e426400190050072152c69d808d0c1e02a201cc54b0b1a000c802803925ba40dc071864b013618fc307808d213202a6a8e8e088137190c076800328924012046c003200a192c2a981470202188c31f93190c1e4264a8e8aaf1cf6021624e84a5025900e6071908d010a3cb42a5862310f623dca19909f10ee222c0019005028e039401c808d0902276c12182270492421c8398049063207eca3d92cf0cb6425413684b32ab1023601c8003200a42340428f2d0a96188c43d88f72866427c43b80351d56426423585210aa647941bf83352336165413a835706820d6c3b24039810a3cb400190050a96188c43d88f7116e) (q (ReplayFast.packedGroup 6 0x4a949688a3a86e31fc44af433d828e47120b0c01302c2062449d8d4325b230bc1b683b909ae071c63a8a331a721cdc35096051292252c486884f22ce4b144f78bda83f70bd40b6815f2075062649d8b6282c3598c0274071838e0574b2183dd11d5004e027872f0e7201c40f8801302c2005499293c710660bd42f6883712ca25844b4889b121a43c4427818903a601b48c0418995ce261c0548b1482c3004c0b082f50fa607c439c85ed106e258c4528903031207dc57e96dd0d2e1aac5ac87cb22a24a7c0f78031162907de08c81d3230106265d88a1915cd058600987d30eae07c4136871305ba000c3668bf3234e44fc17a85ed011a13ec53c862706da046457e401383e2004c5eb932503e22d7c08c81d303f5004e39c80ab18e20f7c41c83a51172004caf040718e72013cb318071228e0dec54f8bd716be0b740fb4071809e1b0cb31872f00e20b740f489f7067a0dec6024071809e457c1d086c30e72058454f818900e1058602786c32cc6188c1bd8c0513c2277461383df26f6255c9b6816305c20b7c1b8846b15fa56dc0b082f486f7013c397837b18e207a45eb88211086336c17a816116bd0dee1f089eb12d2213cab1836d0f6e25643508697264e2d6a19ec72f278e2bf43db836d0fa61ce46bf8301275a1aac5ac41f787720f840e3938d080e2efcac488b91a6a49ac86d92bd19b5062616e872f278e06246bf8ae683130b741f081c713d625a442792c51762309c12d83cd054905261f081c713d6437496240ab96be28cc69a87d92dc901c65738bd70fa64e32027c4eb194a02ac49d8ca70292013c3898bc1031201c462a4189815605240278713178213ac6bf8ca4829313ac65280ab1276329c4998189109e31548768b2b07420f340e38a8f07c2101a027c04f18aa43b41d08148809f02ac49d8ca709d632941d6804f003e07da0a4c4eb194a02ac49d8ca70e72099418283e507322cac8dc81490fb2327a10dc5a30c8907de1f78bc0815732840558c970762304419e8ca505ea24ec65385fd165628641d98ca28157328405581f70536086a0fbc0ab194207dc62a83ad194e4e7c10dcaa113b107de0558ca127920cf465240ab815624ec65340ab98220f840558c9f0e7a1f642a98ca10e9207dc14d81f10bf2073c8bc8967110a086c62a82f707461504595421b87c243b495383a102b62efc0e082d7151507de1f087d91426285c65183ad0f6e0db462a917921da258c4b483a11206213cb6e8173080a100c35381cf039a1a72055cca103ee0ec40558ca7075a28cc62a40ab81564e7c3f681f72322046459540ab8156104c1bd8ca68157104c6538c111782086c64e81f7194628cc21c80ab18a9086e35c872104361f9c9f495d08827304464b81f71946182c50c8b2a8763328419e8aa119490cf61d882f483ef1adc652829b124d0626027801f17821ce41d683df125624a442590db22aa1df41f78a971949007e39c801e80e30fbc1d6404f87be285c34b9617193e1f6439e804f19421a648ab8c9d12ca25844b4889b121a43c44278a7f178221640fb404fac2e327c39e87d9075a013c0c48ca500ca01c45e083cf03ef0cf45954071875a013c64e81f70d2e0f7c3f28a4300e230420c4c3df075206221d6c413075a1a5c20c8413075a328c34d86a1193a013c65044138906104a1d6cca30fa60f7c48196dd18220eb465187d31942455c1f68965194a24343bd932517810eb61d68483874e2caa21cc6970d3610669938c9e8827328c3e983df1162258c433917922aa327c3a08225192245dc3058c96875b285c5098757009e3274651820518220bf43d987d307be240c3fc8369075a32940c48985265657ba1d6cca3009e32743d987d312061fe41b4892107be285c5098757040a30441d6878b05fa20842098c9f15460774af784390af2048c64b860b0ac1104e1ef917912c243c41e2c8fb05e90eb63d987d31036197cb27878d194a14cc410895f15461fc464f8c970e7a1a6c2aa42058f661f4c1ef83a305ee08120fbc04f193a1d5c1ef8a13142e1ebc00a8c1107460bdc0fb87c519461f4c102c36d0662081445193af09e2050445c894103e6100cb6e80d70d5e22820fbc015009e0f7c65287d11f861bd2027c3df03ee1ebc00a87cb0f8e30446528ca30746013a0fbc3ad03ee327a1d6c2f507be45e41d68ca50763173c59543ad92c243c41d68c112c022caa1d6ca23193e0f7c8bc896121e22cac1d383df142e0eb46508739264a2f0412983b10ef620e497f889514fd0eb641090fb1c810cf660882f7075a150217ac5590a2208bc68c82f51a2a14b46338739067a254486d8b3107be0f145e889eb1846139468b433d845e346417a8d1500420e842968c670e722134a8a895d0832308c6888b3107be120c5e842f5853624ec68d822f1a320bd45e8871d00420e842968c671a2e1064414895107be436c2a842f5845e346417a8d1b273e14a468142f5845e346401083a10a5a319c14d8d1708321f4c54c83df078a1e3461182f500422d541178d19074214b463383df25ca1b5c0ae84d92c1205b41048369067a104c32a945f0b1108be1178d170ab213b414d8d1489db08bc68b9527193224ec68d80210a5a319c24f84ec8ab307c45aa81d30a5a319c0ae929489db2f441e78694845f24ec11744d786da0f740e393312c01) (ReplayFast.packedGroup 6 0x10d20a7c7390e1a48bc39c93930eba5ad4027872f05ba2f2c055c4911215004e117818d01561ecc0098605029d063632d8757045e20843e29527009e26741d5818d05ba1734573418d8cb61d5c00186cd22b256fc0c68ae715fa0f940fa83e120fd0636acf9478815702ac5eb414f94161aac386864f0e724654b8085bb25d22594233814311e6243424485990cc61d6c2a2814f11ea141c13789bf28f5041e083861c831711940c540498c0a01220bdc7b50f6e1ecc61341618d821a3a0acc5bf0b8a07c2086c73f2bf6094426840f78e465a3c086824d0d861b6c8c29424815f06340de91d080832a7c24e8041015e179c992952702c203dc112826d037d03de8a383e100265c0c4b090f119ca172463f40af80824c94a93849d02c207ac0578b0b16fa1afc4b090f1153e2c8c1d188fa815f179c0f58731232a25848b680af079a097ca89928317b20f6c0ad8013054a2ddc8c68b46815f179c8ca896121e245b44b189030fa6004c0578c6d01ee20b41d082e72dba1b9c34b9327056103de5bb8b472c062c72057cb0115f6580c57b4041a2be0f340b6825b015e010499287f1024e0b6c07b817b2a4e12740f587570e6220843848493092a0a1c20d819d0a3207b41c985a50252363c2c181592c96080c11195410d2507b610e8200833b01040bd8648815f12740f5804102f6058499280f7015e17ec0f686491042067412d85192a4e127439888210e1212ac895906f1fc60a3c822854f00250a3e86580f50272153ca488da11e7107b69608646833b0a3c25a40af879a4c94410816d015e06742c88aab051e12d49608644815f1fc4093947905b602c414e828f096a12bc32280af0b42169418381ed043a020a07bc3cd02f64c9407b87f1059205b41c142c98df60f341d093252a4e12740b08739103607ac71789cf12c6258448190f1153a0b9c15886e30dc20bd45808b7d08420bdc2a142b195ee2c8c58f87b72c0906760b685911c3503de0bd849d03d60e3c2c880f7093a07ac2c8838f079a0e840bd93252a4e058439888210fae38bc8ab904d033a0e1c82e419d8332067437d82b105921c6c7bc834907fe3dfa1c7c3cd02d9080e1018a1d2ade0874872417b82f6457a112c5c9002505ee1e69325044a05b4a93849d02c207ac136817b2dbe06fe4108149037e301a0bdc17b02be295c8264225879a0e840e293252a4e12740b081eb044a0f6c1c389b92e050e1e1ed896112d243c4427840505cf0b9c47d8af706da2c8a173cb0106da2df2112c49d02c20f340f5921500b200b41c74041893a07ac0b0804105ce04840ed822485cf12740f5861d0082544c0b6849d03d6076c2fb8e1b264a076c02091050551010624e81eb05ce01040ed85f70c3a05b4367404187b612740b081eb0bd65c0c4b090f105ce4c940208423078a2c52020c49d03d605843ab932505ce17ac0908731104216f45a18b01163214d43738b65062a1fc43e280411cd6076c30e81cf003242947db42e7893a07ac0b083cd2516076c3e284010bf2205a112c61d05e105860f58d7f05ce549c9928225026605b4a23838702c2043c7d54387985e1724621422583d608941c343a7a6560df48f9811f0b0e01fc90f438785ce35fca93813302da1d5c41086c3154a40b4a5e86cb265635843ba8b1a8707049c552422583d60e0c17393252a4e2a7c6468c65181e320c09981c70f6e0db4246860304b608949938a9d0e9e1a5c24a959707b64b1445e88bb120645b43c287f8870707ac1d8838305ce4c9460f8c430c0605b41d383dd038e0e1c20b81dd044a2a7445c844d092a106c202840706d20b5caf791210afa59a470a432d83b60cb21d8c1eb0eae549c90a86c30f2e0ec431081dd2afe15f4af743b18eae0c3ca9386c3070605b43f783b10b22049c16d825b03ba4c9c54e95f12ade0a1a1d8d625070605b418787ef082e0774993957f024e57c4544432d870617dc30e816d2c4a40aa173c3ef16c6457c1e68b27103e0f3c58782f717521d5c17392150d861e5c5c08b970a6e193c35589430faa2e7cabf81dd264e2a74af7874f25b6112465e91f72aae13da173cba90f6a2d4420b8b73173e551432842118802084467141eb9c46005e99289e5002e2cf457c8b1108721b8c5974017802e1cc441081eb0eea1d5449782e728a60b520f5c01728021d540b681eb1f790b563aa8a2c83d7054c891959f01be514cb42401787de005c311932508321cc441883cd03d60b5408c81db02da0ec45368891065a4b0470d43b18c46006431442d583d61f4c39c8b1115f2020451240178832005c09087390e624c9460a83b903b6071c0a4905b17120f3416a848318b1005e20c8017264a1cc40278af907c209b441093d50d86451c26c8c17180617241d844d98e620f3412f8bd91cf1005e4f2801708730ee473a401788321ce421c801716222ce41ef804f1d3e28d459640178e62005c9ea8c5e802f1b8c00b8a6d1d3e32d2241c01714d910e60a48b110dce013a20ccb3d07de334c9928c1b07720db420c83cd09ae318220ccb3d264a306c1dc90a088270ab4225431d98b61b9c60b41f38f661aac38687d312ca258c479890d1206217498486632d3a15149db8c370a72119c0f9831c87630f7c37390ff037e304a1d6c6e718f90e6652e8a61185234ac1028c6e843f087cb42437b8fa6))))) (q (q (q (ReplayFast.packedGroup 6 0xac459281fd043658849dd421ba93e4a9a0fec3e51b9103de1df846880fb0a0434b807d148607f403e81690f8a09b441680f707a107f603e83e105021a5c16e81fd2732100a0fec3a500fa0edc0fe82fd07420a0434b826d043643b49fe421b90421f843a795bb1a3a1d2a0fec2810d2e2c1434c81bfa64e2c1a03ec07d0f9606fa03ec2810d2e01f46ac41bf8502585c14f407d81ce0f8439c816909a645544b2890d134e226c4b090f101522c8c13687570e5201f20b4c2810d2e039c16e826d0e721d5c0b483e104361a0434c917912ca25844b4889b237e2434878884f2df2454c05484fb054a0a1c147829f164607f40df428f85ba039c140869702d20f8410d869922f225a4427873912ca24348a984fb054a0a1c3f1828f039e10241b49138850f2e9c5a78b950f8e0a1c1b48409038a25b483a42a58e720f8410d917912ca24348a991bf2df225a4427889b05021a8c35281690d2e039c38982dd104e0efc7798bbf04f60b9c20187af039607341b495b7050e12743c1421b87c205a4140869701ce0b7439c82c905b24a1c16d82a5077e0b9c5c2860f05e2101c20181c506d2086c14384fb0f5e4572178c739117622e442590db1a6e48f2173c3e114990b6e140869705b24a1c073816905920a3c5ad85bd16f10b660b48b492c2e0a02164cb4d250e2e6a152cb4f250e2e720b4c2a505021a5c993871305ba0f8495e896512c225a4486884b109e05a414782b1050e1ebc3e3923d172a1a645ce42b184da0da41bc86c908050a961408697264e039c3898b9b054a2e9c1df91c116bd0a961408697264e0a7c39487cb01ce269c1368757257a25944b0896911362434878884f01522c8c03ed58100f90a3e1e98120850f1f8c40642818e260b742a2892921b64af41f0871305ba151449490db003e3884b8191790fb607a413e8b1314662d2213ed1850ca507a60f48b410a762daa13ac1211715039e07387f30d2e09d413e83a1105a356213ec6970fe6356413a86a10d2e1f4c38982dd0e7245440f78287050245544b2889b121a09f41298e2a850f09d434b86a105ba07f49938b0706da0f844ff427584ea09b43508697113e0a0453e932717390a069938d0684eb09b41f282810d9209d2140d577074209d63508697264e2e741f08a7c81cf1f4c38982dd07c23882059d327166902466e2872f0166125401380e7052e02443b6800f1d0612e2005c04704660c6454a825910f221dc0058db284df2e5c0ce8b80845f089449d8b72844b08bc5b781e916da37943918b17131626341128833105a00545b4820515fd08961128de503d22db455083d0845f2c5c1128ae903d22db46f2822f0e8e208435b806516d60f4439e883912121f9493e8a43086e0c8c34b8b690d0a2d4c38c8e1e844b07a45b68b171bca08bcb48822483d307a457f8b1707461b8c5b2426b8f6e0f7c1b68958845f2d04117966314da09ac9928ae884d70f7c12983a50e3d08be57f822f07662dba117c6e716a508965b28b670b7a2d4a0f4c1e916e22c5c1d483df106a2d4c3dd82118ad620720f4cb17264a2ba424f8a6d0e5e07a20fbc16f100a394a0f8c2e904b659aa0cec211033a07c408380e303ee16f409042238a3a014475b96c0843b4b04a23864c83e3041c4d881f12a4e038a0f8c107136207c4071819d174a01045d28ba912e62bd2108c9b1020d07c608385c9161d06762e4810781c6196c0ce828118ea07c45b18d45020e010469f41079042071c72c810709de0cb20f8c19d18ea30bc1d7871505ee1f040b39246833b00ec491418d96c6171459e414f8b9a172465340e3829e17142e48b3c816f25cc6c2403bab02004e009893b007634fc61494a3016e2e8450c8b5c816f004c01d822f2a4e08745ae403b833a0ecc49d803b016e186c0c685af03b607c410891a2816f07dc027822f0b9a038c1f08d7f076600ecac4819d0e462bf45af8a2715cd00ee0ce83b301c6154c1118afd130e260c1f08b5f27960db43db87d312c625a4481884f2dba438c34b846f097602dc3118d7f15ce2e0c202803b02e6073416c857e816f0ecc1118b5f01c61f4c57e819d2796258c48190e30b1a5b7434b8969109e0db41f0893b045e20840f881db039e414420483a12a7a0b5c12f8cc7016e056402740b7839e02dc30e82f120aa09d4a26834906961d0cb254223833a0ecc0c68d7f076608bc36196ab0b9a013c3ee894d0a3a2664aa495bd1c0a02ca10ec5cd009d080eb40864923a2333470d420183ae01fc094964a833b038c302822e81ef1f9424c40e3927608bc5b181c702be03dc0ce85cd194e01440ed80e3205653941798313127106762f7854881ef24ec117819d0bde180c2ff81f119be03dc686419d96c61734653819d03ef1d243ee419d96c606360fb81f0802735fc49d899d031a004c0ce8757037f1ca43e5807d860a4a9c1f28a3329ca19e403e916f29020d74915835e833b34b451e8d3113ee2d620c6c99d0026063451e8d31184e0b741db8b5914660f840e38bbf1a51063695387290f8a2674a938a10802708bc009893b17b6063400a83cb23f6329c5ed8b6304d60ef4b30418d985e25cc6a19527029f013c2e68b62802708bc009814f0d321c34b76896512d2213c0ce83e114e606320cec5c315cd0636486873910422b9c5ad82dd02d25a7c59f804f04ca) (ReplayFast.packedGroup 6 0x664a4782511f05036682d811b294e40f406c90a10332066c7c190af05760ffc00140d98236529c06c411b800a4e0c85b846120b6012c00280cb00d603be69d903d033603ba004d0a104660022035d0b71faa152c82d80352142050408d919b23da21dc035411ba14208b484583570e69002608d907a800b00240a2856d216e15f4859905b019604dc31990a11faa42dc230905b0282154c0024009801205dc4db903c82ef05dc0a28fd50ada42dc2be90b308c208d20bbc56d216e18cc82d40d981b203be1a490ae801304dc82d80cb0aa615b42be90b3009642dc23081450011036682d819b207900267988fd5006a416c85b81410c66152c64d857f02420024113864d069242c407783f08197036406880cb216a3cc4a0c8f82828b15dc762813986e2441207cc14501f23b14116823b0466422c85d907b0682243a09bd32b1b3226dc660412388d609f495a90b480c704dc2ad90b12176118c01980470272423c091842b13e2231446688cf088a1a0c354908b02ee018a091c047217642c42ad81370272423c2c6840f08c600cc0bc88cf11de166cb3386b110a60344091905a82f304e4847846300661114341869b0d3e422c9518177856e03247c1413988c600cc069823910aa214c95188c7119e10ac34d8444824704dc85892ef0c46129c461411d9faa188c749948a81af3b1406c80d7019642d48478f83298648cc39984ad0565046e8508ec5045a08dc11d908b211e42eca75891481c3012c19a947d216500de23d80e1023600da070c0e10c7642d4236845f217642cc2b494da81c3055c2d885b70ad220248598463217500de01b8df71d2618f49034037a01604742a981571faa00dc23d812320b605dc09c82270462020c84780e117ed04e6805813114b1048e09880f3008e055c0f7863d058216dc001946314de08c479882a30132034c12a946b0bba17445f6411b83de11ec762814b294e15b42da903d050e416c0bb817902463f5409c828f29b6201c08d88e8851f3f5401b81ef2142451419b8233263625d492a41238ada03e4882870b140904760f7847b050e416c7628123051e05442da8197207a03ec385811d002a4e3c40683fb14f62fda147c47b050e37dc23d828720b607bc0bb8ec5051e536c08d81a10cba42ba147cfd503de42848a2836513e505de06c80d1019642d47988f83096605da143c63d15190a1626284c92a3a3e0a140c34d211509f6230846721661044858426d86823b1413e826d21420d1c857834f02121e6c81e81ad201509f607c80fb056e0ad443e426d883a42dc0a1836908ce008c01581e70572107c1228ec5088659649f4820f04da0a4c142865b1e6209f485a84a7085a2324431965709aa3e0a13ecf311faa128c13d81d1207909ee643930a822f1f843f685b4800b00d42a58521193623c447a800510e6466c1b5811681df11e407782e284eb16e417a42518056520a10dcde1042308440d981af1ead08467b081b91fd506fe995837d0b0905a632b88d08243048413a8b750b8e4e9a083c1071a6102862e38ae6806300c424e9148806324ec0b4827b006208440df80a116bd072e01f8af0814320b45c9864f1752206c243873b0e2210940e584a9014200fc0548af112ca1cc448689250ebe0944b1941cb839623620dfc1690062086c39d882d01522594ab681be843720b413e4169927605a20dfcb590b8a2dda0b4c169006208440df87cb043609f65cb95e316c5086e3e58015007e02a410d896500b224341e687c91479086e1ef936d16b21b9c58241bf82d21f2c3d7827b00621cec10887110eae2e4c5af8ba9084a02a451b896504362e6a0b4c82700fa09d42e885bf05e901f61d0827b00621cec03e8169175220ac3618b7d0dda1cc45c98af10c9e06fc9488b22837f094cae588b3236505a601f940915e101f61d080310e760844388827d050202a44b28963237e24344528db70eb60b7c17086970d421acc03e8169264a06fc3e987b706da0bdc19886e7144a25dc18f416981522594486803f02d22bba140c4870e761c4441586c30e620a0449d8af48503207c12986eb12762e5a13ec031042209f4140893b164d0a0641586ed0d86121c1e582812db624ac8b68287172e4824947920516ee2da40ad85e727b50a1e4b99291161d0a0641587310dda4a4457a427d8e761c4401f80a912ca24346db875b05ae1a5c350827d15c2102c577427da53e059213dc7c5105624ec39881e9141e00fc2e28ae683d32bac01f8b80806309ec6758b4f00622d3401f83ef15c900c649d8b5103d224ec6758b4f16a24c940188afa84f724ec5a8421b921a05a20e6c1cd265100c63e9803f01522b944b188a512065b7434b86ab168e1f2c9a981ef00624a7c589421189fe2d0c2e28b3e83d3039c57241cd92a2072e86d80a882d3585c3ad40f7a30a2de2054c73907c24af4ac1883f16ca2d0c39c83e1107a45e413e407dadf24c9c4cf403f82d21ce41f0803f1172436c95e9179107e07a201fc3e102d220d403e803f16e20efc054877d042102a60b480f716a500fe1f08739107e0a0407380a907c21ce441f8961109625948df889b0e260b743ed860b011a11b41df932912ba101c201827b0396073411d83731152239401f919a815325848788965121a226c03e83e102d20a0434b80e705ba09b44d68ba70152)) (q (ReplayFast.packedGroup 6 0x3ac9778bc70c7e42c419790b4806f054c002900b00423f54079813108e211dc85a8a9306b63e0c0f18f30805f0714002900b17ee068402b90ae8017000485b80210a963f52000c0870002416c0068623000a402c0108fd5026200d40238bf7032e06840d1809f207a42bc85c8039057642d400180ad00160ffc28b919b010a428447188770a9e055c12c90b1061e11ec01b856520f642ec123836701ba1294798400b8002416c002900b032e40f401c90b5034642e45fb845f08ca42cc01790b08003021c3118005201600847ea8131006a011c76281550c8218f485a90b92c9206bc0dd80df207a42bc3ba951d05760b147988e93098a000c84580d5094a000411595b72162117c23690b321761da491a90a120f6026400540ad845608dc84583472141027e0108ec501371dd433f408783b6416c02fc1c7039e048201cd05b000a402c5fb81a32a8e42e2010c039010e00e401090b501da0534002900b035e076485c402180720014805809b207a008406f809e804302b401c814d20fa42e404d903d0b72017c01c814d000a402c7629357288e0df417a802b2aca00842ae8dc0815b02b485b846b1e62035425284fb1d8e026c81e8183296e21a44738509098a032c81e405785760b1402b8002819700e4002900b26ae008c0d596691f0502b604d903d000a402c7628775013f06ac7c1409ba28200e2043d1412079017e01c8ec526ae03fc1b8944680b702b4858403980be35ac02d90b720b600e431981208073001401c805b0c9a551c5fb405fa07a416c00281972015016e82d8005201652140cb903c80730014805905b034642e2010c475022e532a006c0d101ae3cc2002c00d20b6001485c965b035242bc15d8da2801b003404d90b5000a42e401c8f830996008201cc0391faa3b143ba809f009705f481e4021804242dc7ea813d013642d4235814703ae567c06f80e500063e0c7988045046e08ac14090a08073001485c8087207a3b1401c8f310eea017a01cc02100b6154c85b809b216a11ac00290b90c563f54043903d01ea326cb2c813d006a035406c94b7093a5354859804b098e032c0da88e3215e142c1a48757214200e414780090fea41ec33790ba81b3218c065c021216e026c85a846b00b6154c00290b90c563f5409e8aa90b3a021c81e88752c0e06d4857834906da4282043c021000a026c85b8fd5027a00d485a846b217218ac02d8553028e040491592b31e62035404f83351f06021c0de8863215e2aa428b83490b320024b2c409fa1da4842043c09b216a035401090b7027a00d42358005217218ac02d8553066a3e0c04381bd29fa5344857849d21620d2400495091daa599a04dc33d00b6154c01090b7028e001404d903d228204049158fd5256600d409e854b1e623a4c04f804f094e42c423c939c813f188c24e83930a1e1464113951d066a3e0ca7e80c910c609dc2bf90b108de118413e8433217642cc35e84528137001485c8021216e03e42a5827480b7192c81e80052172016c02fc1b31f05016e9c18fd50c9640f400290b91d8a24ec2b5877502f9015e115908a8043001485c80570c9640f42dc814723ca4e0c0158103020a3f5476280210a9e42c423d93f1192a16d202bc1db0c8242d43118147000a42e476285530b4215c4859845f098e015c160800301b6016c02f80e506b60904127908b21761d64341850b2476111a02bc12b000a42e40ed86230c8242d42a9857121663b1402d805f00ae42bc95981b52079015e85085712166076c2d085530c8242d43118147000a42e4762805b1faa04ec095805f25660d6c02b903c80bf3cc4749832480af089c762805b1faa00d400290b9098e2b5c858805701b6033c84782bb1f05015e22f804b10a656dc467849d08823f2a002c00501964284077903d00ae18f42b68a03291e3f5409d94ed2166012c9a390b50136017c79880e519d9026e850822d046e08ec11980092116423c85d907b04da42c202fc09f15b242c202bc00500ae017c79880d5216a18fc19e405f80ae03bc06c8005028e3b1408d87750c7e3e0c06790b480af42dc02b8f3126563f542a580ef207a3f5407a80cb2142050c06c805f2166012c230946b046e08cc004908f20f642c4109865b0135017e077903d01ea001407280cb2142050c06c814729e6048c19a946b044e08ec4de90ba80af032c85090b7028603bc06c903d000a051c02b90b30afa048c98c9383005603c47ea92b5216a017c13d84a321620384004946a80bf00cc85090b702865964070947d001253547c18855093a017a02bc0ef207a00cc06590a1216e050c002814729123b14025846100ae466c43b813725ba3f5209bc139270503e69958fd480af03bc81e808901b2032c8508005028e08dc11d80f90012423c85d805706a642d2077c005028e192c08092b31e624504077857d21663f5406590a1294e39fc85b85530a96046c311863f216a12941428658823704848e28ec681df04049598e9281b34cac74840cb819600140a38349069a567c16540cb800a01ae0a3936080af42c4b2c8ad2800b3b8482d800501de0364859800520b6032c09b90a1027e046c85b8123028213a4a3e8dc326024e0c8589659216a3cc4035805704e5050606c90b3023642dc091905b000a032c19a938300d5046e06c90b3294e40f423a800520b6) (ReplayFast.packedGroup 6 0x24fc58340c9805e2bec49d8b0f0fa62c040348b0d0f625bc44b0884b2ba62132034c93b161e032c06c8b0101961d243ee80c8805f24ec5878069161200bc57b80cd161a00fc6bf8ade805f01a4584893b161e2c0401780db161a00fc56f85bf127607aa06dcb010b8200be0178af900d22c24580893b161e02a44b090f11096036c8a39527251a2c3206dc93b161e02a44b0884b007e2b7c3f981eb161a199c258402f80d22c24580893b161e036c586803f07be2b7c39893d5005e027c416402f92762c3c8a387d3161202a44b4884f12c6240c580897112ea2c1401787b314164db40b190ff12d60b8416f850302e615fa034c069104a2bdc410821901a9036e2e58b0080d32c040348af90b8a2bf2034c0692bad036658480d7807e010456f40d58cce0002068d527161a033657e85c71601032eb5e8afc819304842de8afc818f2bf404c8b00818b1fcc73440998b7a048203dc07b013252f2048c7dd22b25524048409980f601f454f809880f71cbc4188a9f0d8620841c88395018a1dd4b6895192b5a01ec8b484332b7a0b42062c07d0a350186042804f0e5e20c403e801307a201f4009816d104201848829447015b52f43ba8dbc80c301f4042804f2a4e0bd42e184010026057c0b6872f10621b0c4108aa51f560024ada95cf032207ec78e8775052e0a741ad8f670446000c8188147019a1b5418c8ff1209e30a48a386b300c1026e03e8d5f00fa51942c940999d0e2a9203cc6c307661c8caaa95bf0176594c3bc807b00f23ad203ec0152aca598c1e5882b0e4600dc03e809918ba173463e40998132026cab2809f87421b8a04dc09900fa00dc00a882b0e46598c49d85cd199d026603e8037002a20ac39196631966177c17a407d806e01f4042c5df0b9a0bd203ed663264a2a3c01b801510561c8cab283cb02da000c3668dc52b3e52f201bd663264a026c01b8ae3007e24ec59e40379276021404d9565002a01f499283a107960c3c3618099006e02a401f896515e228f49ca8ae6806f2e5cb578b27175200dc5b1825305ba5704944873712922e7c76081dd089e08ba04cc09b264a1b0c04f80991701027e054803f12ca28f457388f31c7e43da04dc01510561c8cab283a1079624ec4eb4099acc624ec0c64085810a026c1f5809881370bf400a882b0e464c9436188210fca290c93e837d145e561c342820d005210a204cc01510561c8cab2809900da076c17e86ed07420f2c36188210242186c4eb861d0fe215d48c281cf02e21b2c838409983b6026442087a50241026600a882b0dda55941e59663264a076c0b694bd0d9e024c2fb409796722cdc57180e716790216ab283cb02da005441587232cc64c94ab282fd010a46dc6e281db297a04846e382632656092c1fe408583b655940428099012e01b43148110812f026400a882b0e46000c0ed9663104204846e380970c52298c4af8a312911026600a800303b620846e3814b012e257c2b38936812f371c1a8867c810b4c9436188210fca0212043cd832c220bd2042d27d06fa292201cc1530071018e1d184d6809320d40244061826a1052005c7950015017612e81ec80b705ec510405787ca2fa2025c1610579011e3a2856e8073055463d4037ad662ea2017cb09228e2c3c9bd8b0480431e3c5f1400f82be501a006c4e10585002e3ce87a6801301e45564005ab9e1f944d5400180120004006905a800300240638ec500023e0c06780c9019a42d4798908f000a18fc005800f230e0bb2007c0e90d760a2425a400b8ece22d4256897e800b0004002964880033b143ba80091e62017406a90b5000242dc010800520163f540798ec500161f0c08e81da8017137c31f9187012d0026005800517ee4ccc004400b800242dc004800b0c4a42e2005c0090c46000400590b3001e076c8ff400f800242dc002900b0c46008476284df26020154798847909025964031400b8012188c762800b08e60152005c00900023b1a004c001216e0084002900b1d8a003c00487c30ab642cc017800b013600847ea94f3142a012a017c001216e0014805855b21661f0c2a9846b08ce00ba005c00f0012154c00080050f8600e47c190b72016156c859800b00423f540988035008e3b1401b90a1082a41ec0d5903d1d265364a8d88ed093a1ccc1468003128e449411b90e923da42c4b338adb081a114201cc00517ed00de007802118963a4a004c00f000242dc002900b00423f540798131006e002401c8227001616644788873022a0c3c02b8bf702a619b202bc0211d8a1dd47494039801e00dc00090b7000a402c0108fd5026200d402380c48013003c01b8005201600847ea80f3006a42847458001216e001480580211faa04c400496590b321b144774037800242dc002900b00423f54079813100c211ac233846f04fa42d485890bb1bee11c48508125110221fc4558873006e45143c3859706e500de10b8e92801f000485b80211faa003c2a58005201600843ef8fd4801f000485b8005201600847ea80f30262011c2a987c30ab642cc005811310ee003ca50947b005f016c85a400f800a402c0108fd501e604c4005811310f623dc43b88d3000242dc2ad90b30f86154c76280610b3e1fcc017905b006e4284b338237045a11dc847908b09c60a0c157800e806f01841138153006e42ec11c86b5211e))) (q (q (ReplayFast.packedGroup 6 0x48a2021d6ab274a1e543c786c30a3a58fc02180dd00f1054650d8caf1972304c50f8c57040a32d203cc821037e01e4a3c808381062cba06ec647008616941bf85230e4620841778a450e92274410f40438c8e5aac1d9807d0d861474b1f85250a261d5c2c8829502a2052c736804301ba35fc1018b7716022df458c8205170103762c8963f15760ecc03e8b81019601e403e8083009e29b406e8b3906da0f1a041c0790e4601f470683d1010605e42538f03034a066479983911e3905e67c481a5033242f41c8904681df4c9c077417787322e820b9cafd15ce2d645af812f16b905c6723841282cb2cf401f8ae282c72df417a86e7163105860a380d0811b1f6c303808c8093182c302804881b71a5c350816481b31f4c39c86ab1c5a31b448088f30bce24b4520402781e20554a2395b51afe1b0c06d8433004e45a4a6b80d880731f141d986c300fa058400280f100720554538416180fa1f141d988250d860eaca9381df2d7905160b6902b0bf217bc64140eb828a25cc63f40e1879a038400495b501d6568416682d305e654dc06d806081c30f34adf80e0816b0f34ad0807b07960f34ad080b52b7e51e20abc22919e618146804153ab6a0024369414587ba21420a0c1411b3e41ba0a0c1bb03523fea09fc62303b6189a09ec07d0d2904e61d487b1103e1b64883949680cf0cac10d80671ec903fea6b92b7004a49843d640b5a3e6047c03b80ff004650f4960864d026e2084a5e9111016a210c25692151b4e2a743c783a70c4104de96094470c8d04d62b3837082634e6c8ac8772825f1aac39c87b71c5a07d44848497120d04b627e812080632cbc0188b7a8107135442b407f9d4e0dd41bb8082806f00dc5c3807f000104961eb889f0001048e5c0811d8b8e2d8a06ac3d501a9046e1fe812c800f119c0034115a6562a92002c153000901fe87681f880ab01fc08a81ab035e046c79f8f031e8618fc26f80551046187208dc1551e82053408d854b1e1d046e0aa811b022a06bc0d5814d1e063c3c96e887b11ee3d0c0a38155025e01fc23585990aa62a4c4fe411b8c623d0208ac1471e2903c6002959f2b6a00240eb835b00ca47cc089811501e1045e6c2819d1b4903c607695b51bce1b0c0428cbd009e29a40788c1906da3a6a08ac11300ca075c07695b50012567c14c8779150613e436186d0822747ccada800906b60014acf8e9b0222000c74989bb07e638ca088c111030605fc78741119f56064478e4103836606bc7ad40f9842206ec0de81b51ea103463f892d506c1019649d8064814b38048a4406583b600143f2806510421f1474f891703fa1a52032d1f32b3e019400481d72b6a0d6c8a487e501da02940b787c70e560424a728456814b03b400495b501f2539410782bf07b20442032c1d701da037cada800906b600143f281db2b6a029453a86430b461644a838064814b045418288250fca076cada863d2a4a281c0529149269a33146c640a58de612fc8a4400581a2040c0eb80ed01be56d4004835b0702567c05280051d0a208441286f90e06208c10c8c0d09ea164475e40a583b629d40528115096e29d414d86430aca168c34883b4814b0f9c53793d50c865114052859081a3076c08181d701da56d4004835b0702567c8f981131bce034408ac3d5181a3732068c4c3269a379c182928f073a0f640688cc50e660afc3108493097e19d498688da8227452495386948207567c004838103ae03b406f95b506b6040c0b6916929ca044c0b68391022a0f641aa93d4822b130c9e99148822705bc3f2842f0866379c99c87c707b2042421d40e7814a201c0734103801256d41ad810282232a140004103ad9a3a4a07cc1c322d210ca07aca2905e903c65d0830b228d03be14f8b991741039e0b6853f0f0101962618ab114da01942ff8609197246ac64940db809a036a070c07d01bb146ca5e40db9fc206440bf8f412a36412a06cc4310a963c3c0c18faa81af0c7466140719562013a032c60b14d901362a58fda809701347c34029804600a43f886fe809301240328d50809315ac1e0856b1aa6012c1da87390e1e0c9c63b80490fb228cc6a540499aa6012c1da856b14ce354c39c870f064e31dc3de87b9009235245e696e501ad012e2f388910b22144c32487470ad6354c1f080092b6a01c46a489f500961bbc6a740718ad60f042f388910b22144c32481c512ba256c427840705ae3efc2f18a6c80cb354c2c888910bce036c1da968f0e460b5c0328d4f0fa615ac03883a1077220cc00a804880e3071c1f0938d177e1b946a5807101b10196b4785130e8e1c8c3b8824d10424f4403287c50fca2eec52583e308aa235415d82a881b7036c06e80e11afe1a52070c0dd01b6549c53687e51aa61d5c1f0882101ae0b7424f800318ee1b341f287a90ad65684adf914e81bb036ca938a6d1aa64c9444e80d7093e31da06dcd531a9e1f4c06d932501ae5b942b540db9aa601240a4856a81b314ec63b40d781ae18143058bdc81af2fac2ff8be081a3124466280b1061903365bd803f15d5032e57e80c99602171cb5e8b0d018e00bc0648b090a3a5aac6fe83d0819324ec06b8b0e80d301041e8402f805e451c06880ca805f032c0178afb160224ec58787d32de225944b091bf109601a458680c916121d244688adf05d25b1434b840b0a9a) (ReplayFast.packedGroup 6 0x4c94009800d0a7a100408c87f10256049ca54816d0baa00ea00bc5bd00750036992811f0e6201e4041807b001a4f54009804303b601648118ebf00b90036009807b00f2020c992804303b6047c00b83b30802003430e85f72056386c02ec08102b20372006c82110221d24174825b0026076c39881710826461402e8221059e139c006953f284a189a00bc25b0026076c39888211062018c225875502e2104cad8957504420a7414882cf28f2139c00688411bd6005c59b40638026076c30e85f700c501ee021801303b62084421807a810b1f143f187168107097c121407b8c3a17dc83740798e6205b4a72930502d60f340478261055609144da406980be41ba031c5271c3604b483340618ea218e202dc253074a207c39d850105ba454c389892b126643c444b8789109e49341c2827f090e122c247840705f60be442f838880b301641f083dd181d016602083e107ba3232027c2dd26f61c4c39c8253030e007c24f92ff272e214404586ad14e6100c0ea840680831fcc009840100821fcc187801306da073c0308fcd1236016402d906d0026013a02cc01300b2095c17a405980c20c3c00987f31f9a073c00987f3061e246c836404f84ae00ec58a40418392004c0ed87f3061e0464020836d20ae5134a27891b0fd604fc8c890e70a5d0106009830f0fe6013c0ed81d306da415c02c891b2802010417a40598026013c0e981db00c617bc02c803a809f010c027830f0026076c1b690570026076c3f9801300d1018e02787f3061e004c0ed81cf00c2018c034cb631236095c836406380c6004c02781cf03b61fcc1878b27023204cc0a24061839e004c0ed836d20ad016e1d1816707ba291a027c36d009d01663f9830f0232043c12b8fb7258241aa027c5f914320f84027801306f600ec1878422809f17e482880438026017a020c10f04ae3ed201bc2050d5609aa009c93b0025009e1e881f90001004e03d8079006e010c00980411bfa2e82009c043004e01f403c8083006e004c2e486c30396013a021c07d004e01e4041803700261724065915f242a1cbc361805b0dce01641e680910156010a009c08300f201f401386c30c46004c030809a809f02445d0403780d200dc041807900fa009c3618623010a025c02785cd0137032c58a8b5916be260c4c3820503e602a204bc0270b8a0214041807900fa1b0c06b80970b92009a04bc0c9162225ec59c897d01b20812042c6c300fa01e404183cd010a025c0178ae316662ce41b693810fa602cc34b9384812f026c0134085804e171401d4083804e1b0c03e809680f701f401386c3010600ec0428027010600ec03c80b50b8a01ec05b8b3880f7009c03d80830076171403e80b5005e1ebc361836d019a2ccc06c8b370a265aac59483cd0c021d045718c8527021a5c05940d9862202a2066c6c3004e020c03d80b500fa00bc3d780790a1e147454f8043808611641b680cd15ca25cc5a540cd8c02321434b80ee816f147454f81cb174102d601380830137172401d408380f6009c04180590b920182041c6c3004e01f4041873110620e843718097820e02162e4826e810701f404183d12d55020e03e86c3004e01e472784fb0106171427d808301c6035c04b8301010a026c3208c5f180604bc5db4097974231743738c18810b016c07180d70136021203dc07d00f650f488293a5242a04dc8f994470a56137c6de407b80fa01e44158731274a4854013807b0c8202d401d95551c96171404b40b580fa20ba04dc3df01ae4db48a38851178902166018bb701b2317a041c04f020e05dc0418c0518e231ac4b98bb881070f7c24f8a3d26da2f5a03dc6c3242a58fc03d804d809a355c864407b90561cc49d2807900fa009c361810700c205ca03cc07b00f2549c3e2813d253e05941d98b3680f701ec2e2802680f7009c03e807916c6004c21186e300fa01e40098b1480f3549c034c027010a17240274043947a00fc5c8402780fa01a4361809b00860bd40138d7900f2310a013c0cd016e00041e88027019a0f840e3807b13d6360203dc96512d223cc42792c5187230f4afb8c12808701a405b809b0106010c36182f5012201ec05a800080f701ec5c040919042024205bc0b717660ee457540b7877a0edc06540b58e460f4407080b5016e2dda070c3d10e462c0405bc7490fba03843bb40b586da02d41f092d314662f9205ac7d3270a1a5c3cf409b810601a43618821228e2f9c6ba8b7d0136396c048d15f129a02444cc409b87862e8407582dd000202d4001408387660bd4034813d0072045a03dc5df197101a639893d51afe01ec72c806880f735fc99286c300d203743ab807a80871b0c03e80430e6235fc9ea806901ba1d5c28e807b810a0542021c0430c7e179c03e807b0106021404d8cb91826286465a83b319662a3c1e880e10005020e03d80430c7e1b0c0f48b7b2d5658fc041407b808618fc31d807d0d86549c8af851d07a201ec5c080cb16ee2dec575812f16f901e605b8bea8087010c0348d7f00f2045e0668b8080f3010c0348d7f00fa04dc17a8079004f009c03d407980fa5554013947880d301f4361813d00f201a406e8085197232d40a48c1281bb2e040b180ca80d301a48af407985ea045c61e83ad1741010e03e86c30a3a144c17a963f0086190409b93a50a4600244ed8d8f0b22)) (q (ReplayFast.packedGroup 6 0x290c2d585ad0d2e020c12d82e5020e01341038209061202c415341078fca1c343df8a5b0cc21d6c0f7841f09f6384c34240fd814601ec04780a301d7171404140a3927602f441a80a3010a0ea44eb86e301520bd44b0884b1521028e0518085075203ac07e86e3168602141d4811f01fa0f7c53e883513ae047c07e8085075218341b786e316ee004c174874901fa0214306826702b6047c3e989a512c6240c1ef8a9902720bdc06580eb0f62082408381f12602517c8e384f71b7903f649d80bc81d7004c075893b01fa06340fb884281d7047c00980eb024202141d483df14fa0494093c72705d23eca092c83513ad047e042893b17520ea43718b7c81d7188c02040a385360102042c0a30109010e065804301d6000208cc06101021a8404283df1a82085405489631206004c06a82fd0faa0b5404187b5222e3b04b0287f7024208941b4858d0c1e3a9ca248646822f46fc48686871b62085416b854682272bac050808a81232dbc04885cf1a9d043e01880e9000102f605e8b6281c303840218000820f005456395792a0503f65c08059803a0162011c02b004604ac61040f3a09a406c0d58f9281df06e412440eb81c60eec042400d801a055a074c00d1a5d035600680d4810f003404340e3801a199a070c00d03fd037600686c681b3003428240d7801a2a12067c00d1bf103360068de48193003468540c7801a0e6a062c00d137502f600689b0816f00346e040b5801a577a059c00d13b102ae00690f8814b00348a4409b801a41d204cc00d1351025e00683d6812700345d34091801a3592047c00d16fd022e0068af2810b00345924083801a2d82040c00d173901f60068b4e80f7003459d4079801a2e8a038c00d1359018e0068d8680c300345d5405f801a36e202ec00d1b69016e0068cd480b300346c54053801a314a027c00d188101360068b948097003469e4043801a0f52020c00d03c900f6006889e807700ec30a8611247e1fa432180ed040100ee006918f0c5e029201cc04d00e100c600683d8804f0034664401f8b9e00762f082f48017184430786230016007c013863f0c7a00c400e89b700710076018801d004d00e68a08e92803b0004a8e85cd0b92064c00e9141032900768b494e502de154c047951b1536039400e8fe11fbe3e7c7a791231bbe11ac02980cf1fa216647ee88f50aea234c1b2850d1f8e1e441498cb68063009c8b492570062023c4db80e522460cfa018c02724ae173c2e491411c6600341f08d44804f009c0009257007214c4a3c858b1365007e005860f0062007c013800124ae00e42988e4b1366551c3264039a60226dc4d940278742009a00fc00d003e00c43088d8b0016179c31e800d000a31040788a190772051c6c380010fc610f42d44031801a183c00f8cf30c22362c005816d02de056c2f3801505fe15d41f081c7257a259c44281c1017a00c4000925724de18fc025403180160e840e84027831e2a6c6fb401f801605b42f0852c802f08749ab801501f9002e00b860f0aa6009ca5e8111029a007c005837123e5009e3119301066a21f46de863f0c7a03945f79123004e412c81d8ff11ece11ac067945f02863eac01a854b01e615fc747823720660ad4001402782fe517c7cf81ab1e9d005e08a863f002e045200fce530306375a00bc00d028e15dcada800902260d6c8a48bf906e1004e092800d80fa004c00b800d0232009c00f81db0e0d009e00b801f002617d200fc01f001b005c0068027007200ea00fc013002e0464006801f240a009a00fc013002e0464006923303b6010c410906f0bee1d540748d6f0125005e00b800d0026048457585bd001a2b9c00bc0170312005c00682f500762c549c586e2802f005ca93801e802f004c04c8b7d0082032400b8b6500260484018803d163200543da8257132226541ee93a516f64eac02d8b79230a2d0a01ec7e907d100c65be8041019256045be8b8100ba004c090825716320e941ef884100be00f425e8935120a0b5c34b8060803f016400f8b7d008201f4064401f876601645bd805900c601e400b80310ba229b462b861504a60e9465c8a650e72007c41c804f0d2e225465784a122a100c602c803080f3004c6568c791ada127c49d8d7280c73ee41d9805900bb003408b405980260262017c8c11075005e02e80590aa600bc1ed801303b6186400b405d802617cc090402f80b20f6c017805d2aba004c0178553150e186c009800d0d9a44fc034405d80260034366913f0242154c3a987550c2e2afc31a402f8e920ecc01780591c5e557c02c402f80b20f6c00981210aa644f4017804116fa17a4361800d227a00bc0208af10e46004c5c9813103ea4214aae861a80b324ec0098553150e016430d90c280b3016400981210be2154c009883503b6017c30d906e80b3016449d8b8080b301641f583e51009016600981210b7a00ec009805f2529005e861906f07ee000a006c3ef002e00340099325023201648a38b890772076c021805d20b217cc2f78d4e80bb4c9400b80430026076c02c8b89023200341e6816d001e16bc316902880b34c9402080430026076c00684010b1e031200bc013002e010499280c6802f004c18a8120801b00343cb9408801b24ec9928013001a14f402e80590242032c0208ba916fa005c59183a30dc50176410808480b3) (q (ReplayFast.packedGroup 6 0xac72181bb037a385c0358ddc8087209401b402b86060104323804100b6130438d806301c2017c02d84c10e360d241ab835900c6038402092050c9211fc27d83050296568caa9802b020a1dac50381512646029491c80270b221b3c8e980cd017a010c04640638296018a033c14b01c2018e00a813506b224da02fc5a300bb0064038405b8e021dd4a3c92a7006d014e00a845d06ae0352027c167010e3d5c0d38ff4807303e4033402f82e2366a00cc3e5003100a609280a4804326cc3ba92b101f651e200cc02104be43bc1d095d5146600bc1c5801900ba21344a890db0e1e0f8402892bd14fa33f200cc019005e173caea838b1466097c87783a10842299c182825f073e1d54412804f028600a40248038809f006401785cf2baa0e2c519825f21de0e842f3806d084216040518118805f28cc00c830504be0e7c0ad90ef074224ecaea80530bce01b400580ab005e013c50c8062805f179c0ac81c707c25614017896705ae22142d9927880a70064aea805300ba013c0a4806280a7181401cc3e12185008600c893b2baa008401c805300be0db40e3805b001a41bcae790ac80bb20940a2405b9276017caea80530f6e0db4519805d104a210c3aa805b028a58143888117129100e600c893b0047173c02c4021803224ec0ac8059104a210c0a74019810a006409080a112760c1412f839f21de575441280212d9a573c31e863f2b6a00e4399959b02d6008c05a8620807345a4a6c842f007100864d980990202193404e80210c4234ec26e891d07e900864d9810102d6026432687f1025215dc06080a50726025411f8020812b0b2c11e867a810b006409080a1060a097c1cf893b2baa0254a7780b30c42547404240b38142097c41288870e660292051c30504be0e7c95894e5104a041c051888701650286182825f073e45a449d95d50142573c05c809500d60d7419f82b70ad6169a05cc0a12baa573c182893b01720fe493c802d0b4d02e61b087f10ad601d2050c8df060a097c050839e81671bec08388250eea575412f849b0a2a055c15393a3025d028e412812c803324ec182825f073e188c0ed80a30c46076c182825f073e43bc412861b0c3a02e409e80190c46298c26e8763016502e604e84e7020226ca010c78f017200820b8c8d70bad02be057914e82cf021c0d481bd1ea5059652780e882c7051c0784161a18606c47c941598c3a002c3104127830a394a038c07900e1022e01f808a8097049c02541538eae054a0abd6e10095054614d804a828b291402541439456012a0a0cebb009504fe553804a827b174c02541398eae5baa09bc88d009504ce47f804a82631d5c266412fad8a012a096c811009504aea52804a824b202c025411f9f66012a08dd1d7009504668e3804a821f1d2402541098e8e012a083c727009503be289804a81d31de402540d7860a031a03fc2fd00fd01460288ef2810f06ec07740238fe2008a024c835009101e606b80e88097021c02585cf16ba5844025c04b00f103f618c8f7281c7104433940c5802a0312042c7f10c92021432640c58fca4de493e813507c5019600585a300ca191a04cc9b3294e046a03ad0c31f2606dc80d404b810e17242e7804a80e729a4a8c8e0680df076c320815500de01cc17595b500120d6c6658cc5014901ce49d81db00de01cc1e4800500ea097c2d1863d06d2300418280e3018a15ac04c40e39002039c1cf407380ea201c1bc807280eb01bc0aa800925c20e041e480370c5e05b4088406f81c6004c037824702aa0e0419481db0c82075cada80e5104a0bf400a85b50fe2041c1a2406f83b6055407e85a30b421fc403a8343068e004c4128269108a002460095cf06b600543fd806f062e0c6c1c88d71014901d607e801303b61fc42d085a30c82055441283052b9e444c03a8015020f04240b58d77014903f668480e386f2001408740d58df21c141674065800a058403240b5904a43b4421803081632b346d6819e8147237c050c09502d6040404fc141099d02667c9904d035628fa03ac47d018d00a63f88d910a7a040401487fb00e9007600e801f014102162b680748103014400040718062000200ec01d15d501461d090ed078200da026c2fd28be1764a2f80ce80871c3c386804c806f24ec051808500a2024c0308037045e02c4021860b010201c403e83df254a258c48181210fa6026403c8513002613cc1748697011e5b7437196b7019501c61ef92a512c62484038409981021a0404280a300c20f7c0288093006e08bc30592a512ca46fc08c969300f9020604280a300c20f7c0288093006e08bc30592a512c602043f7874f0abe020a038c43f0dd2020a021c06107be024c0268071010245e434d89631206010a038c09300c20f7c30592a512c6240c993869700873b040414037814601440498061010a00dc04786e3007a038c42c82fd009a027c34d9327010100de051805101260184042807101321a5c021804d006e032c17e808f013f1f4c1ef86e32b0a181405a83a112c625841c6833921e21b7c36e874d1289010e00980430412028c021808f05fa1fc4030808501aa027c3a540d5814602140b680b51ca502c6051809b811e16f4041405180a2028c042809b016a4a52028c0a301fa014403c893b00c202a44b2890d11e6004c04280d50e721ccc028807924fa) (ReplayFast.packedGroup 6 0x7402080050002000c0b7800700620324062400783a20016003800b000a18fc9538001012e00f467a8d9924664e0c0584005800a000c00092a701c2025c0ba89a2800b001c00180010c7a49f401880e101e201e41828077029a37341ce82710175000e0008003000e003431f8005001e0534a2f81d72b3e00a400481310f56004a004c003000e003431f8005001e0534acf95b5001224ec0ac8109023e05043f786f1002d003e0018007001a18fc0048001001e044495b94d701ca0094891804d158e209407f820d2b7a19c470380e8801f0bf4175833b254e025a006c003002100160008070800700141f28003001e003400495b5002a0064077951d005d00663218155059a4d8409f4015ab6a00240b7816313b6008c321400d8002192407795ad054202bc995800c8007003c002816f00560f9400186470046027a001c00507ca0004004951b0272000c00a80ed0642448c71983f31d350056002800f1466054c00480010272546c321948514d1003e00283e5000a24ec00782650056056401980150012000409c853b14be030c0a98a3900e50056019816f0c9a008c010400f800a24ec0ac8137014900160098001800200140e84001800a003c0938000801f001495380e11276268c00781db0023229c00840059276001400780050032076c0368014800b00d400281db00362b5401380e102da0bf41bc802d003d009e00280352526006e01a800500360c1400387e50722255400381db11be027c15b8d3b07e9001601b80270c7a49f400287e502c603841828813101e1f1c1b1893b2b6a00240ac81511b2a1a3444480a4804f00dc01a8007004e0e4432583c9000a372201bc0350fca00dc01c80070722191ca4f80e71b9100e601b8305079200d401d80c70072193429f949f14aa116a01dc037104a0e440084037806a1f9407082fd06f205b45528333270623742ab8dbc806b2ad407080410016001c1c88064805b1f941be927c805336fc0744023826a527a00fc0cf1f79007600e8023003e024c0a88121003a026a00fc01d011e007c03e80290106007449d80610fa65a2401b896122da00ea014c01d12760f84030401f806e099401b8825004600a200ec01d03b600d441a801f0c36158c034401d804600dc01f801f006a158c01b802d09a6491400e80430b9625844258963124225941328023021e1c74412881911a248f40488b390efe04cc092805707ca12145a6810d1735010e00f80350ac605a45be402d8046054200fc023003e00dc0218035106a0064089871d16fa1ec40b4805101ee00b2021c0430b820482021c0370046054400c8113006a18142e3816916bd00fe0a88018806b24ec0914023804624ec5c0811d0069008e01180359276018401b808b006a02a44b0916d006e023c03e8083007758348c64035811e209442180eb00f5008e0118080806700e492b863b006605b493e863f007200d45e7839703c100ce31f8df70c7e00040c78033199900e6aa3863f00724cac4d940399276002c01c8ccd0a1e188201cc63f28f100d692b8df68067147c4358eb100325462017c07516063e1c0dc900e80570174070400f803200ac0ac804b005e003c06e815d100a036c1f6402f803205b47298843014900ae00c802782da001a011c037007e073406583c90039006e0ed801582da00aa008c11501590036027802e800f00ac00495b5001a001c0d781b30086010400880150206276c32185a3026a006a00ac007001a24ec00a40118022001a00fc1510081006e07080092b9e006401880791eaa4d6c7be932b02c6082c7a680fd019500562b5804902be0162003c0410056005400381471b5616343214007800e003480d81ad2185001e079802b00861dd451c8a75001a00ac021877501be075c02a8089006600546008a391bbe0aec2c680410c46190c85680031fc6406c4e8823701a6152c05380070036458c86580e3219d005600a802b001256d4021804121aa1e8403783090b460b3406f801f0ffa200c48b80f2803f382c0954015a1aa00ac0aa81d701be56d400482cd00de109c006804302c203cc033932b00c600640188180801b00348264011805628e40218775003e00440888014803f010401580df03ae05543218a3900d6010c3ba803b0b06136c088802c8023008c2b5400d805656d4004800d028e0d6cacf89db00d64cac02086231ece0cd48248fab0006014c78e81bd099600d4821834906ae40ec8198595027609e40c580bf008a40c4823886d02220042006c05b007200acada800d01be24ec013801f0ad5009e01580df127600e4ada8023003f0b1403f400d80b6003400a80a5005a02f401b811b0c0a57240f44015a40a00da006c04300560104052801f001a00ec30980f5004e182405b400d85fa005406c800d0a1e011c321405ba54e038201cc03901ae038201cc02b0072300406f81d702aa03441ae8a391276010c17e85d9158e44d40f392a7058e1e7404b810b05160ab42c84053a0920594001404380be393402d8043104600ac029879900470364024802280a7209407087a32b3e075c06f80531bba06e470b405f80862094411802b100a057c0ae8ef9104a0124306879918c636ac0eb80df1869016e015805b1d9639340d881ad1bde01ac713405b8056016c0da81b3035e38740358de880b7)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32583 : (runProg 6 (evenMask 217) (s32583,get4 s32583 0) p32583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h87 h91 h96 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32583 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3088,Z7230,(R u1 Z4 1)⟩,⟨Z891,Z4398,Z891,Z891⟩,⟨(R u32 Z1627 32),Z5192,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2415,Z6122,Z2415,Z2415⟩⟩,⟨⟨(R u68 Z173 68),Z3428,Z7544,(R u68 Z173 68)⟩,⟨Z1101,Z4613,Z1101,Z1101⟩,⟨(R u68 Z1863 68),(R Z5564 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2613,(R (R Z6398 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z424 65),Z3749,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R (R Z4791 u78 78) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2038,Z5752,Z2038,Z2038⟩,⟨(R u117 Z2748 117),Z6716,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z660,(R Z4008 u78 78),Z660,Z660⟩,⟨(R Z1446 u96 96),(R (R Z4882 u78 78) u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2236,(R Z5832 u109 109),Z2236,Z2236⟩,⟨(R u57 Z2918 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 (R u117 Z3136 117) 121),Z7297,(R u65 Z27 65)⟩,⟨(R u91 (R u87 Z954 87) 91),Z4490,(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨Z1720,(R Z5373 u106 106),Z1720,Z1720⟩,⟨(R (R Z2453 u79 79) u109 109),Z6210,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩⟩,⟨⟨Z228,Z3550,(R (R Z7696 u64 64) u128 128),Z228⟩,⟨Z1122,(R Z4646 u109 109),Z1122,Z1122⟩,⟨(R u46 Z1935 46),(R Z5668 u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2671,Z6482,Z2671,Z2671⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3801,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1313,(R Z4822 u78 78),Z1313,Z1313⟩,⟨Z2072,(R Z5770 u106 106),Z2072,Z2072⟩,⟨(R u117 Z2780 117),Z6783,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4032 u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1500,(R Z4898 u78 78),Z1500,Z1500⟩,⟨Z2273,Z5856,Z2273,Z2273⟩,⟨(R u121 Z2939 121),Z7053,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3258 u128 128),Z7367,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),Z4532,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1787,(R Z5395 u109 109),Z1787,Z1787⟩,⟨Z2498,Z6258,Z2498,Z2498⟩⟩,⟨⟨Z311,Z3619,(R (R Z7786 u64 64) u128 128),Z311⟩,⟨(R u87 Z1167 87),Z4688,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z1975 u110 110),Z5693,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2703,Z6564,Z2703,Z2703⟩⟩,⟨⟨(R u4 Z564 4),Z3858,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1340,(R Z4850 u78 78),Z1340,Z1340⟩,⟨Z2138,(R Z5786 u106 106),Z2138,Z2138⟩,⟨(R u53 Z2820 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4158 u109 109),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u32 Z1516 32),(R Z5128 u106 106),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u46 Z2351 46),Z5970,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 Z2955 57),Z7087,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3373,(R (R Z7467 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u117 Z1059 117),(R Z4575 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1827 4),Z5531,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2581,Z6318,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z366 68),Z3690,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1202 32),(R Z4754 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2013,(R Z5717 u109 109),Z2013,Z2013⟩,⟨(R u53 Z2726 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z609,Z3882,Z609,Z609⟩,⟨(R u91 Z1390 91),(R (R Z4866 u78 78) u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2215,Z5809,Z2215,Z2215⟩,⟨(R Z2885 u64 64),Z6923,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4275 u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5164,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u46 Z2367 46),Z6046,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u121 Z3027 121),(R (R Z7166 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3098,Z7254,(R u1 Z12 1)⟩,⟨Z908,Z4414,Z908,Z908⟩,⟨(R (R u32 Z1631 32) u64 64),Z5334,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u15 Z2419 15),Z6146,(R u15 Z2419 15),(R u15 Z2419 15)⟩⟩,⟨⟨(R u1 Z180 1),Z3489,(R (R Z7587 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1105,(R Z4624 u109 109),Z1105,Z1105⟩,⟨(R u53 Z1879 53),Z5571,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2639,Z6418,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z431 65),Z3775,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4795 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2052,(R Z5758 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2752 117),Z6736,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z664,(R (R Z4012 u78 78) u106 106),Z664,Z664⟩,⟨Z1471,(R Z4886 u78 78),Z1471,Z1471⟩,⟨Z2240,(R Z5836 u109 109),Z2240,Z2240⟩,⟨(R u57 Z2927 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3180 u64 64),Z7302,(R u65 Z31 65)⟩,⟨(R u4 Z973 4),Z4498,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1735,(R Z5378 u106 106),Z1735,Z1735⟩,⟨(R u46 Z2458 46),Z6226,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨Z250,Z3585,(R (R Z7722 u64 64) u128 128),Z250⟩,⟨Z1126,Z4668,Z1126,Z1126⟩,⟨Z1947,(R Z5672 u109 109),Z1947,Z1947⟩,⟨Z2675,(R (R Z6491 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u91 Z529 91),Z3826,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1325,(R Z4838 u78 78),Z1325,Z1325⟩,⟨Z2078,(R Z5774 u106 106),Z2078,Z2078⟩,⟨(R u117 Z2784 117),Z6821,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4041 u78 78),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u32 Z1504 32),(R Z4902 u78 78),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2278,Z5861,Z2278,Z2278⟩,⟨(R u121 Z2943 121),Z7065,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3317,(R (R Z7387 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z4552,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1799,Z5406,Z1799,Z1799⟩,⟨(R (R Z2504 u110 110) u128 128),Z6274,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u4 Z335 4),Z3635,(R (R Z7811 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u87 Z1175 87),Z4696,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1984,Z5699,Z1984,Z1984⟩,⟨Z2710,Z6590,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z580 68),Z3862,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1373 91),(R Z4854 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u46 Z2147 46),(R Z5790 u109 109),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6885,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u15 Z762 15),Z4171,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1531,Z5137,Z1531,Z1531⟩,⟨(R u46 Z2355 46),Z5990,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u121 Z2976 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3380,(R (R Z7478 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R Z4581 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1834 4),(R Z5544 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2598,Z6338,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z373 68),Z3716,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u87 Z1212 87),(R Z4759 u78 78),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2021,Z5724,Z2021,Z2021⟩,⟨(R u53 Z2735 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3886,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1394,(R Z4870 u78 78),Z1394,Z1394⟩,⟨Z2220,(R Z5817 u109 109),Z2220,Z2220⟩,⟨Z2897,Z6936,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z843 65),Z4290,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u87 Z1594 87),(R Z5170 u109 109),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2402,Z6068,Z2402,Z2402⟩,⟨(R u121 Z3037 121),Z7178,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3102,Z7269,(R u1 Z16 1)⟩,⟨Z915,Z4472,Z915,Z915⟩,⟨(R u65 Z1689 65),(R Z5353 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2433,(R (R Z6166 u64 64) u128 128),Z2433,Z2433⟩⟩,⟨⟨(R u65 Z207 65),Z3501,(R (R Z7659 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1113,(R Z4634 u109 109),Z1113,Z1113⟩,⟨(R u117 Z1900 117),(R Z5653 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2660,(R (R Z6446 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z461,Z3783,Z461,Z461⟩,⟨Z1290,(R Z4814 u78 78),Z1290,Z1290⟩,⟨Z2059,(R (R Z5762 u106 106) u109 109),Z2059,Z2059⟩,⟨(R u53 Z2756 53),Z6752,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4017 u78 78) u109 109),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1476,(R Z4890 u78 78),Z1476,Z1476⟩,⟨Z2245,Z5841,Z2245,Z2245⟩,⟨(R u121 Z2931 121),Z7034,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3208 u110 110) u128 128),(R (R Z7319 u64 64) u128 128),Z35⟩,⟨(R u4 Z982 4),Z4512,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1761,(R Z5382 u109 109),Z1761,Z1761⟩,⟨(R u46 Z2465 46),Z6236,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z270,Z3593,(R (R Z7747 u64 64) u128 128),Z270⟩,⟨(R u87 Z1157 87),Z4674,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1962,(R Z5682 u109 109),Z1962,Z1962⟩,⟨Z2681,(R (R Z6529 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z548 4),Z3830,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1330,(R Z4842 u78 78),Z1330,Z1330⟩,⟨Z2082,(R Z5778 u106 106),Z2082,Z2082⟩,⟨(R u117 Z2788 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4046 u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1508,(R Z5078 u106 106),Z1508,Z1508⟩,⟨(R Z2290 u106 106),Z5866,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2947 57),Z7072,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3341,Z7401,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R Z4563 u106 106),Z1023,Z1023⟩,⟨Z1813,Z5416,Z1813,Z1813⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6290 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z3644,(R (R Z7836 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u87 Z1179 87),Z4706,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2003,Z5705,Z2003,Z2003⟩,⟨Z2716,Z6602,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z587 68),Z3873,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1377 91),(R Z4858 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u46 Z2155 46),(R Z5794 u109 109),(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u117 Z2846 117),Z6901,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u32 Z770 32),Z4186,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5149 u106 106) u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u46 Z2359 46),Z6018,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R Z2998 u106 106),(R (R Z7127 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3412,(R (R Z7488 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1084,(R Z4586 u106 106),Z1084,Z1084⟩,⟨(R u68 Z1848 68),(R Z5548 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2602,(R (R Z6348 u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨Z387,Z3726,Z387,Z387⟩,⟨Z1224,(R Z4765 u78 78),Z1224,Z1224⟩,⟨Z2025,(R Z5729 u109 109),Z2025,Z2025⟩,⟨(R u117 Z2739 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z3985 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1413 32),(R Z4874 u78 78),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2224,(R Z5821 u109 109),Z2224,Z2224⟩,⟨(R Z2906 u128 128),(R (R Z6945 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z877,Z4303,Z877,Z877⟩,⟨(R u32 Z1609 32),Z5181,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2407,Z6094,Z2407,Z2407⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7187 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 (R u53 Z3110 53) 57),Z7290,(R u65 Z21 65)⟩,⟨(R Z941 u27 27),Z4480,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1700 65),Z5359,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6174,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩⟩,⟨⟨(R u65 Z214 65),Z3530,(R (R Z7677 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1117,(R Z4641 u109 109),Z1117,Z1117⟩,⟨(R u117 Z1913 117),(R (R Z5664 u106 106) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2667,Z6462,Z2667,Z2667⟩⟩,⟨⟨(R Z487 u78 78),Z3789,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1302,(R (R Z4818 u78 78) u109 109),Z1302,Z1302⟩,⟨Z2067,(R (R Z5766 u106 106) u109 109),Z2067,Z2067⟩,⟨(R u53 Z2760 53),Z6769,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4026 u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1495,(R Z4894 u78 78),Z1495,Z1495⟩,⟨Z2264,Z5846,Z2264,Z2264⟩,⟨(R u121 Z2935 121),Z7038,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3233 u64 64),Z7350,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z4523 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1765,(R Z5391 u109 109),Z1765,Z1765⟩,⟨(R Z2479 u64 64),Z6250,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R Z279 u78 78),Z3614,(R (R Z7767 u64 64) u128 128),(R Z279 u78 78)⟩,⟨(R u87 Z1162 87),Z4682,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z1971 u110 110),(R Z5686 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2693,Z6544,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z557 4),Z3837,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1336,(R Z4846 u78 78),Z1336,Z1336⟩,⟨(R u57 Z2095 57),(R Z5782 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2808 53),Z6866,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z723 15),Z4136,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u32 Z1512 32),(R Z5105 u106 106),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u46 Z2299 46),Z5872,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z2951 57),Z7080,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3355,Z7450,(R u4 Z152 4)⟩,⟨(R u53 Z1043 53),(R Z4570 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1817,Z5525,Z1817,Z1817⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6302,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z3671,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1193 32),Z4726,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2009,(R (R Z5709 u106 106) u109 109),Z2009,Z2009⟩,⟨(R u53 Z2722 53),Z6634,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z595,Z3877,Z595,Z595⟩,⟨(R u91 Z1386 91),(R (R Z4862 u78 78) u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2196,Z5801,Z2196,Z2196⟩,⟨Z2878,Z6914,Z2878,Z2878⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4260,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5155 u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u46 Z2363 46),Z6034,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R u57 Z3010 57),Z7149,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3418,(R (R Z7521 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1093,(R Z4592 u109 109),Z1093,Z1093⟩,⟨(R u68 Z1857 68),(R Z5559 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2608,Z6364,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z415 65),Z3733,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1253 57),(R Z4787 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2029,Z5737,Z2029,Z2029⟩,⟨(R u117 Z2743 117),(R (R Z6708 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u46 Z656 46),(R Z3994 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u91 Z1424 91),(R (R Z4878 u78 78) u109 109),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2230,(R Z5827 u109 109),Z2230,Z2230⟩,⟨(R Z2910 u128 128),Z6979,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z887,Z4312,Z887,Z887⟩,⟨(R u32 Z1617 32),Z5186,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u15 Z2411 15),Z6106,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3074 u64 64),Z7199,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3092,Z7235,(R u1 Z8 1)⟩,⟨Z897,Z4400,Z897,Z897⟩,⟨(R (R u32 Z1628 32) u64 64),Z5328,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u15 Z2416 15),Z6126,(R u15 Z2416 15),(R u15 Z2416 15)⟩⟩,⟨⟨(R u68 Z174 68),Z3430,Z7559,(R u68 Z174 68)⟩,⟨Z1102,Z4614,Z1102,Z1102⟩,⟨(R u68 Z1864 68),(R Z5565 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2623,(R (R Z6400 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z427 65),Z3756,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R Z4792 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2042,(R (R Z5753 u106 106) u109 109),Z2042,Z2042⟩,⟨(R u117 Z2749 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4009 u78 78) u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1447,(R Z4883 u78 78),Z1447,Z1447⟩,⟨Z2237,(R Z5833 u109 109),Z2237,Z2237⟩,⟨(R u57 Z2920 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 (R u117 Z3142 117) 121),Z7298,(R u65 Z28 65)⟩,⟨(R u91 Z958 91),Z4492,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1726,(R (R Z5374 u106 106) u109 109),Z1726,Z1726⟩,⟨Z2454,Z6214,Z2454,Z2454⟩⟩,⟨⟨Z243,Z3563,(R (R Z7704 u64 64) u128 128),Z243⟩,⟨Z1123,(R Z4648 u109 109),Z1123,Z1123⟩,⟨Z1937,(R Z5669 u106 106),Z1937,Z1937⟩,⟨Z2672,Z6486,Z2672,Z2672⟩⟩,⟨⟨Z493,Z3803,Z493,Z493⟩,⟨Z1315,(R Z4823 u78 78),Z1315,Z1315⟩,⟨Z2073,(R Z5771 u106 106),Z2073,Z2073⟩,⟨(R u117 Z2781 117),Z6790,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4034 u78 78),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u32 Z1501 32),(R Z4899 u78 78),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2274,Z5858,Z2274,Z2274⟩,⟨(R u121 Z2940 121),Z7056,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨Z88,(R Z3259 u128 128),(R (R Z7369 u64 64) u128 128),Z88⟩,⟨(R u68 Z1006 68),Z4546,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1788,(R Z5396 u109 109),Z1788,Z1788⟩,⟨(R (R Z2501 u110 110) u128 128),Z6260,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u87 Z317 87),Z3620,(R (R Z7795 u64 64) u128 128),(R u87 Z317 87)⟩,⟨(R u87 Z1169 87),Z4690,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R Z1976 u110 110),Z5695,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2706,(R (R Z6566 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z566 4),Z3859,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1368 91),(R (R Z4851 u78 78) u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2140,(R Z5787 u106 106),Z2140,Z2140⟩,⟨(R u117 Z2833 117),(R (R Z6882 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z731 15),Z4162,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1517,(R Z5130 u109 109),Z1517,Z1517⟩,⟨(R u46 Z2352 46),Z5974,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u57 Z2956 57),Z7088,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3375,Z7471,(R u4 Z158 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4578 u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u4 Z1828 4),(R Z5534 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2582,Z6322,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z367 68),Z3691,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1205 u23 23),(R Z4756 u78 78),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2014,Z5718,Z2014,Z2014⟩,⟨(R u53 Z2728 53),Z6654,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u15 Z611 15),Z3883,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u91 Z1391 91),(R (R Z4867 u78 78) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2216,Z5813,Z2216,Z2216⟩,⟨Z2891,Z6926,Z2891,Z2891⟩⟩,⟨⟨Z811,(R Z4281 u109 109),Z811,Z811⟩,⟨(R u15 Z1569 15),(R Z5166 u109 109),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u46 Z2368 46),Z6050,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u121 Z3028 121),(R (R Z7171 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3099 u128 128),(R (R Z7256 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z911,Z4416,Z911,Z911⟩,⟨(R (R u32 Z1632 32) u64 64),Z5336,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u15 Z2420 15),Z6150,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨(R u1 Z182 1),Z3493,(R (R Z7596 u64 64) u128 128),(R u1 Z182 1)⟩,⟨Z1107,(R Z4626 u109 109),Z1107,Z1107⟩,⟨(R u53 Z1883 53),Z5575,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2645,Z6426,Z2645,Z2645⟩⟩,⟨⟨Z436,Z3776,Z436,Z436⟩,⟨(R u121 Z1279 121),(R Z4796 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2055,(R Z5759 u106 106),Z2055,Z2055⟩,⟨Z2753,Z6738,Z2753,Z2753⟩⟩,⟨⟨(R u46 Z665 46),(R Z4013 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1472,(R Z4887 u78 78),Z1472,Z1472⟩,⟨Z2241,(R Z5837 u109 109),Z2241,Z2241⟩,⟨(R u57 Z2928 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3205 u110 110) u128 128),Z7304,(R u65 Z32 65)⟩,⟨(R u4 Z976 4),Z4504,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1736,(R Z5379 u106 106),Z1736,Z1736⟩,⟨Z2459,(R (R Z6230 u64 64) u128 128),Z2459,Z2459⟩⟩,⟨⟨Z251,Z3586,(R (R Z7726 u64 64) u128 128),Z251⟩,⟨Z1127,Z4670,Z1127,Z1127⟩,⟨Z1951,Z5675,Z1951,Z1951⟩,⟨Z2677,(R (R Z6492 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u91 Z535 91),Z3827,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1326,(R (R Z4839 u78 78) u106 106),Z1326,Z1326⟩,⟨Z2079,(R Z5775 u106 106),Z2079,Z2079⟩,⟨(R u117 Z2785 117),Z6823,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4042 u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1505,(R Z4903 u78 78),Z1505,Z1505⟩,⟨Z2285,Z5862,Z2285,Z2285⟩,⟨(R u121 Z2944 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3331,(R (R Z7391 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4556 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1802,Z5407,Z1802,Z1802⟩,⟨(R Z2505 u128 128),Z6282,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u4 Z339 4),Z3637,(R (R Z7816 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u87 Z1176 87),Z4700,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1986,Z5702,Z1986,Z1986⟩,⟨Z2713,Z6592,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z581 68),Z3864,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1374 91),(R Z4855 u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u46 Z2149 46),(R Z5791 u109 109),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u117 Z2843 117),Z6886,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4174,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1533,(R Z5138 u106 106),Z1533,Z1533⟩,⟨(R u46 Z2356 46),Z5994,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u121 Z2977 121),Z7120,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3382,Z7480,(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R Z4582 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1836 4),(R Z5545 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2599,Z6340,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z377 68),Z3719,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u87 Z1215 87),(R (R Z4760 u78 78) u109 109),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2022,(R Z5725 u109 109),Z2022,Z2022⟩,⟨(R u53 Z2736 53),(R (R Z6672 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z3955,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1405 32),(R Z4871 u78 78),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2221,(R Z5818 u109 109),Z2221,Z2221⟩,⟨Z2898,Z6937,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z845 65),Z4291,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 (R u87 Z1597 87) 91),(R Z5171 u109 109),(R u91 (R u87 Z1597 87) 91),(R u91 (R u87 Z1597 87) 91)⟩,⟨Z2403,Z6078,Z2403,Z2403⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7179,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3103 u128 128),Z7275,(R u1 Z17 1)⟩,⟨Z916,(R Z4473 u106 106),Z916,Z916⟩,⟨(R u65 Z1692 65),(R Z5355 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2435,(R (R Z6168 u64 64) u128 128),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z208 65),Z3505,Z7661,(R u65 Z208 65)⟩,⟨Z1114,(R Z4636 u109 109),Z1114,Z1114⟩,⟨(R u117 Z1903 117),(R Z5655 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2661,(R (R Z6448 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨Z462,Z3784,Z462,Z462⟩,⟨Z1296,(R Z4815 u78 78),Z1296,Z1296⟩,⟨Z2064,(R (R Z5763 u106 106) u109 109),Z2064,Z2064⟩,⟨(R u53 Z2757 53),Z6761,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u46 Z671 46),(R (R Z4018 u78 78) u109 109),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1479,(R Z4891 u78 78),Z1479,Z1479⟩,⟨Z2248,Z5842,Z2248,Z2248⟩,⟨(R u121 Z2932 121),(R (R Z7035 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3209 u110 110),(R (R Z7331 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),Z4520,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1762 u106 106),Z5383,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u46 Z2467 46),Z6238,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R Z275 u78 78),Z3594,(R (R Z7753 u64 64) u128 128),(R Z275 u78 78)⟩,⟨(R u87 Z1158 87),Z4676,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1963,(R Z5683 u109 109),Z1963,Z1963⟩,⟨Z2683,(R (R Z6530 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z551 4),Z3832,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1331,(R Z4843 u78 78),Z1331,Z1331⟩,⟨Z2083,(R Z5779 u106 106),Z2083,Z2083⟩,⟨(R u117 Z2789 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4048 u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1509,(R Z5080 u109 109),Z1509,Z1509⟩,⟨(R Z2291 u106 106),Z5867,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2948 57),Z7074,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3351,(R (R Z7433 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4564 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1814,Z5417,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6292 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),Z3645,(R (R Z7841 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u87 Z1180 87),Z4708,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2005,Z5706,Z2005,Z2005⟩,⟨Z2717,(R (R Z6626 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u68 Z589 68),Z3874,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1379 91),(R (R Z4859 u78 78) u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2189,(R Z5795 u109 109),Z2189,Z2189⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6902,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u32 Z774 32),Z4187,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1548 u96 96),(R Z5150 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u46 Z2360 46),Z6022,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u57 Z3000 57),Z7132,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3413,(R (R Z7511 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1087,(R Z4587 u106 106),Z1087,Z1087⟩,⟨(R u68 Z1851 68),(R Z5549 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2605,Z6350,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z389 1),Z3727,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1234 u96 96),(R Z4766 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2026,(R Z5730 u109 109),Z2026,Z2026⟩,⟨(R u117 Z2740 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z3986 u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1418 u27 27),(R Z4875 u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2225,(R Z5822 u109 109),Z2225,Z2225⟩,⟨(R Z2907 u128 128),Z6949,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z879,Z4306,Z879,Z879⟩,⟨(R u32 Z1611 32),Z5182,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u15 Z2408 15),(R (R Z6098 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3052,Z7192,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 (R u53 Z3116 53) 57),(R (R Z7291 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R (R Z942 u23 23) u27 27),(R Z4481 u109 109),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u65 Z1703 65),Z5362,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6186,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩⟩,⟨⟨(R u65 Z218 65),Z3531,(R (R Z7681 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1118,(R Z4642 u109 109),Z1118,Z1118⟩,⟨(R Z1919 u109 109),(R Z5665 u106 106),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2668,Z6466,Z2668,Z2668⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3791,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1305,(R Z4819 u78 78),Z1305,Z1305⟩,⟨Z2068,(R (R Z5767 u106 106) u109 109),Z2068,Z2068⟩,⟨(R u53 Z2761 53),Z6776,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4028 u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1496,(R Z4895 u78 78),Z1496,Z1496⟩,⟨Z2266,Z5849,Z2266,Z2266⟩,⟨(R u121 Z2936 121),Z7041,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3234 u64 64),(R (R Z7352 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R Z4524 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1771,(R Z5392 u109 109),Z1771,Z1771⟩,⟨Z2485,Z6252,Z2485,Z2485⟩⟩,⟨⟨(R Z280 u78 78),Z3615,(R (R Z7768 u64 64) u128 128),(R Z280 u78 78)⟩,⟨(R u87 Z1163 87),Z4683,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z1972 u110 110),Z5687,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2694,Z6546,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z560 4),Z3839,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1337,(R Z4847 u78 78),Z1337,Z1337⟩,⟨(R u121 Z2123 121),(R Z5783 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2809 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z724 15),Z4142,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u32 Z1513 32),Z5109,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2321,Z5954,Z2321,Z2321⟩,⟨(R u57 Z2952 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3357,(R (R Z7452 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4572 u106 106),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1818,Z5526,Z1818,Z1818⟩,⟨Z2560,Z6306,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z353 4),Z3683,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1196 32),Z4730,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2010,(R Z5714 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2723 53),Z6642,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z599,Z3879,Z599,Z599⟩,⟨(R u91 Z1387 91),(R (R Z4863 u78 78) u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2198,Z5802,Z2198,Z2198⟩,⟨(R Z2880 u64 64),(R (R Z6916 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4266,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1553,(R Z5156 u106 106),Z1553,Z1553⟩,⟨(R u46 Z2364 46),Z6038,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u57 Z3011 57),(R (R Z7151 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3420,(R (R Z7530 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1097,Z4596,Z1097,Z1097⟩,⟨(R u68 Z1859 68),(R Z5561 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2609,Z6370,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z418 65),Z3735,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1254 57),(R Z4788 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2030,Z5742,Z2030,Z2030⟩,⟨(R u117 Z2744 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z657,(R Z4001 u78 78),Z657,Z657⟩,⟨(R u91 Z1429 91),(R (R Z4879 u78 78) u109 109),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2232,(R Z5828 u109 109),Z2232,Z2232⟩,⟨(R Z2911 u128 128),(R (R Z6981 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z888,Z4374,Z888,Z888⟩,⟨(R u32 Z1618 32),Z5188,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2412,Z6110,Z2412,Z2412⟩,⟨(R Z3075 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3093,(R (R Z7237 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z901,Z4404,Z901,Z901⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5330 u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u15 Z2417 15),Z6130,(R u15 Z2417 15),(R u15 Z2417 15)⟩⟩,⟨⟨Z175,Z3465,(R (R Z7565 u64 64) u128 128),Z175⟩,⟨Z1103,Z4616,Z1103,Z1103⟩,⟨Z1871,Z5568,Z1871,Z1871⟩,⟨Z2634,Z6402,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z428 65),Z3758,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4793 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2044,(R Z5755 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2750 117),Z6733,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u46 Z662 46),(R (R Z4010 u78 78) u106 106),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1469,(R Z4884 u78 78),Z1469,Z1469⟩,⟨Z2238,(R Z5834 u109 109),Z2238,Z2238⟩,⟨(R u57 Z2921 57),Z7006,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 (R u117 Z3149 117) 121),Z7299,(R u65 Z29 65)⟩,⟨(R u91 (R u87 Z961 87) 91),Z4494,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨Z1729,(R Z5375 u106 106),Z1729,Z1729⟩,⟨(R u46 Z2455 46),Z6222,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨Z248,Z3566,Z7707,Z248⟩,⟨Z1124,Z4656,Z1124,Z1124⟩,⟨(R u46 Z1939 46),(R Z5670 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2673,(R (R Z6489 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R Z517 u27 27),Z3806,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1317,(R Z4824 u78 78),Z1317,Z1317⟩,⟨Z2076,(R Z5772 u106 106),Z2076,Z2076⟩,⟨(R u117 Z2782 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4038 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u32 Z1502 32),(R Z4900 u78 78),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2275,Z5859,Z2275,Z2275⟩,⟨(R u121 Z2941 121),Z7058,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3260 u128 128),Z7374,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z4548,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1789,Z5402,Z1789,Z1789⟩,⟨(R Z2502 u110 110),Z6266,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R Z329 u79 79),Z3632,Z7805,(R Z329 u79 79)⟩,⟨(R u87 Z1172 87),Z4692,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1977,Z5697,Z1977,Z1977⟩,⟨Z2707,(R (R Z6568 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z574 68),Z3860,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1370 91),(R Z4852 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u46 Z2141 46),(R Z5788 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u117 Z2834 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z758,Z4166,Z758,Z758⟩,⟨Z1518,Z5135,Z1518,Z1518⟩,⟨(R u46 Z2353 46),Z5978,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u121 Z2973 121),Z7093,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3376,Z7474,(R u68 Z159 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4579 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u4 Z1831 4),Z5541,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2584,Z6326,Z2584,Z2584⟩⟩,⟨⟨(R u68 Z371 68),Z3692,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u87 Z1209 87),(R Z4757 u78 78),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2016,Z5719,Z2016,Z2016⟩,⟨(R u53 Z2729 53),Z6662,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u15 Z613 15),Z3884,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u91 Z1392 91),(R (R Z4868 u78 78) u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2217,Z5814,Z2217,Z2217⟩,⟨Z2892,Z6929,Z2892,Z2892⟩⟩,⟨⟨(R u1 Z814 1),(R Z4282 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u91 (R u87 Z1590 87) 91),(R Z5167 u109 109),(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,⟨(R u46 Z2370 46),Z6054,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7172 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3100 u128 128),Z7262,(R u1 Z14 1)⟩,⟨Z913,Z4418,Z913,Z913⟩,⟨Z1659,Z5338,Z1659,Z1659⟩,⟨(R u15 Z2421 15),Z6158,(R u15 Z2421 15),(R u15 Z2421 15)⟩⟩,⟨⟨(R u65 Z202 65),Z3495,(R (R Z7642 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1108,(R Z4628 u109 109),Z1108,Z1108⟩,⟨(R u53 Z1885 53),Z5585,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2646,Z6430,Z2646,Z2646⟩⟩,⟨⟨Z456,Z3778,Z456,Z456⟩,⟨(R u121 Z1280 121),(R Z4797 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2056,(R Z5760 u106 106),Z2056,Z2056⟩,⟨(R u53 Z2754 53),Z6745,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4015 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1473,(R Z4888 u78 78),Z1473,Z1473⟩,⟨Z2242,Z5838,Z2242,Z2242⟩,⟨(R u57 Z2929 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3206 u128 128),(R (R Z7306 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),Z4506,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1738,(R Z5380 u106 106),Z1738,Z1738⟩,⟨Z2461,(R (R Z6232 u64 64) u128 128),Z2461,Z2461⟩⟩,⟨⟨Z254,Z3589,(R (R Z7731 u64 64) u128 128),Z254⟩,⟨Z1128,Z4671,Z1128,Z1128⟩,⟨Z1954,(R Z5680 u109 109),Z1954,Z1954⟩,⟨Z2679,Z6494,Z2679,Z2679⟩⟩,⟨⟨(R Z541 u79 79),Z3828,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1327,(R Z4840 u78 78),Z1327,Z1327⟩,⟨Z2080,(R Z5776 u106 106),Z2080,Z2080⟩,⟨(R u117 Z2786 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4043 u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1506,Z5074,Z1506,Z1506⟩,⟨Z2287,Z5864,Z2287,Z2287⟩,⟨(R u121 Z2945 121),Z7070,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3337,(R (R Z7396 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4558 u106 106) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1805,Z5411,Z1805,Z1805⟩,⟨(R (R Z2506 u110 110) u128 128),Z6284,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u4 Z340 4),Z3641,(R (R Z7817 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u87 Z1177 87),Z4702,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1995,Z5703,Z1995,Z1995⟩,⟨Z2714,(R (R Z6598 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u68 Z583 68),Z3866,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1375 91),(R Z4856 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2151,(R Z5792 u109 109),Z2151,Z2151⟩,⟨(R u117 Z2844 117),Z6891,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4182,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1535,(R Z5140 u109 109),Z1535,Z1535⟩,⟨(R u46 Z2357 46),Z6002,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u121 Z2979 121),Z7123,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3384,(R (R Z7482 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1076,(R Z4583 u106 106),Z1076,Z1076⟩,⟨(R u4 Z1837 4),(R Z5546 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2600,Z6342,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z378 68),Z3722,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u87 Z1218 87),(R Z4762 u78 78),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2023,(R Z5726 u109 109),Z2023,Z2023⟩,⟨(R u117 Z2737 117),Z6678,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z3967,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1407 32),(R Z4872 u78 78),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2222,(R Z5819 u109 109),Z2222,Z2222⟩,⟨Z2901,Z6940,Z2901,Z2901⟩⟩,⟨⟨Z859,Z4294,Z859,Z859⟩,⟨(R u32 Z1607 32),Z5176,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2404,Z6082,Z2404,Z2404⟩,⟨(R u121 Z3039 121),Z7182,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3104 u128 128),Z7280,(R u1 Z18 1)⟩,⟨Z917,(R Z4474 u106 106),Z917,Z917⟩,⟨(R u65 Z1694 65),Z5356,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2444,Z6170,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z212 65),Z3527,(R (R Z7666 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1115,(R Z4638 u109 109),Z1115,Z1115⟩,⟨(R u117 Z1907 117),Z5657,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2665,Z6450,Z2665,Z2665⟩⟩,⟨⟨Z464,Z3786,Z464,Z464⟩,⟨Z1299,(R (R Z4816 u78 78) u106 106),Z1299,Z1299⟩,⟨Z2065,(R (R Z5764 u106 106) u109 109),Z2065,Z2065⟩,⟨(R u53 Z2758 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u46 Z672 46),(R (R Z4019 u78 78) u109 109),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1481,(R Z4892 u78 78),Z1481,Z1481⟩,⟨Z2254,Z5843,Z2254,Z2254⟩,⟨(R u121 Z2933 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3211,Z7335,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R Z4521 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1763 u106 106),Z5387,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u46 Z2469 46),Z6242,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R Z276 u78 78),Z3596,(R (R Z7758 u64 64) u128 128),(R Z276 u78 78)⟩,⟨(R u87 Z1160 87),Z4678,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1966,(R Z5684 u109 109),Z1966,Z1966⟩,⟨Z2684,(R (R Z6532 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z554 4),Z3833,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1334,(R Z4844 u78 78),Z1334,Z1334⟩,⟨(R u57 Z2086 57),(R Z5780 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2805,Z6860,Z2805,Z2805⟩⟩,⟨⟨(R u15 Z721 15),Z4126,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1510,Z5086,Z1510,Z1510⟩,⟨(R Z2292 u106 106),Z5868,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2949 57),Z7077,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3352,Z7441,(R u4 Z144 4)⟩,⟨(R u53 Z1033 53),(R Z4566 u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1815,(R Z5522 u106 106),Z1815,Z1815⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6294,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z3649,(R (R Z7847 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u87 Z1181 87),Z4714,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2007,Z5707,Z2007,Z2007⟩,⟨Z2718,(R (R Z6628 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z590 68),Z3875,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1381 91),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2191,Z5797,Z2191,Z2191⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6907,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u32 Z777 32),Z4188,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5151 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 Z2361 46),(R (R Z6026 u64 64) u128 128),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u57 Z3001 57),(R (R Z7136 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3415,Z7512,(R u68 Z167 68)⟩,⟨Z1088,(R Z4588 u106 106),Z1088,Z1088⟩,⟨(R u68 Z1853 68),(R Z5550 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2606,Z6358,Z2606,Z2606⟩⟩,⟨⟨(R u1 Z392 1),Z3729,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R Z4767 u78 78),Z1235,Z1235⟩,⟨Z2027,(R Z5731 u109 109),Z2027,Z2027⟩,⟨(R u117 Z2741 117),Z6702,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z653,(R Z3987 u78 78),Z653,Z653⟩,⟨(R u91 Z1422 91),(R (R Z4876 u78 78) u109 109),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2226,(R Z5825 u109 109),Z2226,Z2226⟩,⟨Z2908,(R (R Z6958 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z882,Z4308,Z882,Z882⟩,⟨(R u32 Z1612 32),Z5183,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2409,(R (R Z6100 u64 64) u128 128),Z2409,Z2409⟩,⟨Z3072,Z7193,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 (R u53 Z3122 53) 57),(R (R Z7292 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u91 Z945 91),(R Z4482 u109 109),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1706,(R Z5365 u109 109),Z1706,Z1706⟩,⟨(R (R Z2451 u79 79) u109 109),Z6200,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩⟩,⟨⟨(R u65 Z219 65),Z3534,(R (R Z7686 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1119,(R Z4643 u109 109),Z1119,Z1119⟩,⟨Z1924,(R Z5666 u106 106),Z1924,Z1924⟩,⟨Z2669,Z6470,Z2669,Z2669⟩⟩,⟨⟨(R Z490 u106 106),Z3794,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1310,(R Z4820 u78 78),Z1310,Z1310⟩,⟨Z2070,(R Z5768 u106 106),Z2070,Z2070⟩,⟨(R u53 Z2762 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4030 u78 78),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1498,(R Z4896 u78 78),Z1498,Z1498⟩,⟨Z2267,Z5852,Z2267,Z2267⟩,⟨(R u121 Z2937 121),Z7042,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3235 u64 64),(R (R Z7361 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),Z4528,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1777,(R Z5393 u109 109),Z1777,Z1777⟩,⟨Z2487,Z6254,Z2487,Z2487⟩⟩,⟨⟨Z281,Z3616,(R (R Z7775 u64 64) u128 128),Z281⟩,⟨(R u87 Z1164 87),Z4684,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1973,Z5689,Z1973,Z1973⟩,⟨Z2696,Z6560,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z561 4),Z3841,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1338,(R Z4848 u78 78),Z1338,Z1338⟩,⟨(R u121 Z2125 121),(R Z5784 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2817 53),Z6871,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4150 u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 Z1514 32),Z5113,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u46 Z2349 46),Z5962,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 Z2953 57),Z7082,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3359,Z7458,(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),(R Z4573 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1822 4),Z5528,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2576,Z6310,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z361 68),Z3684,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1197 32),Z4732,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2011,(R Z5715 u106 106),Z2011,Z2011⟩,⟨(R u53 Z2724 53),Z6646,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u15 Z602 15),Z3880,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u91 Z1388 91),(R (R Z4864 u78 78) u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2207,Z5805,Z2207,Z2207⟩,⟨(R Z2881 u64 64),Z6917,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4273 u106 106),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5157 u109 109),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u46 Z2365 46),Z6040,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u57 Z3013 57),(R (R Z7157 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3422,Z7531,(R u68 Z171 68)⟩,⟨Z1098,Z4600,Z1098,Z1098⟩,⟨(R u68 Z1860 68),(R Z5562 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2610,Z6374,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z421 65),Z3739,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4789 u78 78) u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2032,Z5744,Z2032,Z2032⟩,⟨(R u117 Z2745 117),(R (R Z6712 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z658,(R Z4003 u78 78),Z658,Z658⟩,⟨(R u91 Z1430 91),(R (R Z4880 u78 78) u109 109),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2233,(R Z5829 u109 109),Z2233,Z2233⟩,⟨(R u57 Z2914 57),Z6982,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z889,(R Z4382 u106 106),Z889,Z889⟩,⟨(R u32 Z1620 32),Z5189,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2413,Z6114,Z2413,Z2413⟩,⟨Z3086,Z7212,Z3086,Z3086⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3094,Z7245,(R u1 Z11 1)⟩,⟨Z903,Z4406,Z903,Z903⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5332 u109 109),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2418,Z6142,Z2418,Z2418⟩⟩,⟨⟨(R u1 Z176 1),Z3488,(R (R Z7577 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1104,(R Z4622 u109 109),Z1104,Z1104⟩,⟨(R u53 Z1874 53),Z5570,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2635,Z6412,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z430 65),Z3763,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4794 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2046,(R Z5756 u106 106),Z2046,Z2046⟩,⟨(R u117 Z2751 117),Z6734,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z663,(R (R Z4011 u78 78) u106 106),Z663,Z663⟩,⟨Z1470,(R Z4885 u78 78),Z1470,Z1470⟩,⟨Z2239,(R Z5835 u109 109),Z2239,Z2239⟩,⟨(R u57 Z2922 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3158,Z7301,(R u65 Z30 65)⟩,⟨Z970,Z4496,Z970,Z970⟩,⟨Z1734,(R Z5376 u106 106),Z1734,Z1734⟩,⟨(R u46 Z2456 46),Z6224,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨Z249,Z3568,(R (R Z7711 u64 64) u128 128),Z249⟩,⟨Z1125,Z4666,Z1125,Z1125⟩,⟨(R u46 Z1942 46),(R Z5671 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2674,(R (R Z6490 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨Z523,Z3823,Z523,Z523⟩,⟨Z1319,(R Z4825 u78 78),Z1319,Z1319⟩,⟨Z2077,(R Z5773 u106 106),Z2077,Z2077⟩,⟨(R u117 Z2783 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4039 u78 78),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u32 Z1503 32),(R Z4901 u78 78),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2276,Z5860,Z2276,Z2276⟩,⟨(R u121 Z2942 121),Z7059,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3263,(R (R Z7376 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z4550,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1790,Z5405,Z1790,Z1790⟩,⟨(R (R Z2503 u110 110) u128 128),Z6270,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z334,Z3633,(R (R Z7807 u64 64) u128 128),Z334⟩,⟨(R u87 Z1174 87),Z4694,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1982,Z5698,Z1982,Z1982⟩,⟨Z2709,Z6578,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z577 68),Z3861,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1372 91),(R Z4853 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2145,(R Z5789 u109 109),Z2145,Z2145⟩,⟨(R u117 Z2835 117),Z6884,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4170,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1519,Z5136,Z1519,Z1519⟩,⟨(R u46 Z2354 46),Z5982,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 Z2974 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3378,Z7476,(R u68 Z160 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4580 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u4 Z1833 4),(R (R Z5543 u106 106) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2585,Z6330,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z372 68),Z3696,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u87 Z1211 87),(R (R Z4758 u78 78) u106 106),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2018,Z5723,Z2018,Z2018⟩,⟨(R u53 Z2732 53),Z6666,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 Z615 15),Z3885,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u91 Z1393 91),(R Z4869 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2219,Z5816,Z2219,Z2219⟩,⟨Z2895,(R (R Z6931 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z840 65),(R Z4283 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 Z1592 91),(R Z5169 u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2401,Z6062,Z2401,Z2401⟩,⟨(R u121 Z3036 121),Z7173,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3101 u128 128),(R (R Z7264 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z914,Z4420,Z914,Z914⟩,⟨(R u1 Z1663 1),Z5339,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,Z6162,Z2432,Z2432⟩⟩,⟨⟨(R u65 Z206 65),Z3498,(R (R Z7651 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1110,(R Z4630 u109 109),Z1110,Z1110⟩,⟨(R u53 Z1887 53),Z5586,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2649,Z6442,Z2649,Z2649⟩⟩,⟨⟨Z459,Z3780,Z459,Z459⟩,⟨Z1288,(R Z4798 u78 78),Z1288,Z1288⟩,⟨Z2058,(R (R Z5761 u106 106) u109 109),Z2058,Z2058⟩,⟨(R u53 Z2755 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u46 Z668 46),(R Z4016 u78 78),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1474,(R Z4889 u78 78),Z1474,Z1474⟩,⟨Z2243,Z5839,Z2243,Z2243⟩,⟨(R u121 Z2930 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3207 u110 110) u128 128),Z7317,(R u65 Z34 65)⟩,⟨(R u4 Z980 4),Z4510,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1760 u106 106),(R Z5381 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2463,Z6234,Z2463,Z2463⟩⟩,⟨⟨Z264,Z3591,(R (R Z7740 u64 64) u128 128),Z264⟩,⟨(R u87 Z1156 87),Z4672,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1957,(R Z5681 u109 109),Z1957,Z1957⟩,⟨Z2680,Z6526,Z2680,Z2680⟩⟩,⟨⟨Z546,Z3829,Z546,Z546⟩,⟨Z1328,(R (R Z4841 u78 78) u109 109),Z1328,Z1328⟩,⟨Z2081,(R Z5777 u106 106),Z2081,Z2081⟩,⟨(R u117 Z2787 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4044 u78 78),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1507,Z5076,Z1507,Z1507⟩,⟨(R Z2289 u106 106),Z5865,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z2946,Z7071,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3339,(R (R Z7397 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4560 u106 106) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1808,Z5414,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6286,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),Z3642,(R (R Z7831 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u87 Z1178 87),Z4704,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1998,Z5704,Z1998,Z1998⟩,⟨Z2715,(R (R Z6600 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z586 68),Z3868,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1376 91),(R Z4857 u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u46 Z2154 46),(R Z5793 u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z6900 u64 64) u128 128),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4184,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1544,Z5146,Z1544,Z1544⟩,⟨(R u46 Z2358 46),Z6006,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u121 Z2981 121),Z7126,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3385,(R (R Z7487 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1077,(R Z4584 u106 106),Z1077,Z1077⟩,⟨(R u4 Z1838 4),(R Z5547 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2601,(R (R Z6346 u64 64) u128 128),Z2601,Z2601⟩⟩,⟨⟨(R u68 Z379 68),Z3725,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1221,(R Z4763 u78 78),Z1221,Z1221⟩,⟨Z2024,(R Z5727 u109 109),Z2024,Z2024⟩,⟨(R u117 Z2738 117),Z6682,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z3971,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1412 32),(R Z4873 u78 78),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2223,(R Z5820 u109 109),Z2223,Z2223⟩,⟨Z2904,Z6943,Z2904,Z2904⟩⟩,⟨⟨Z864,Z4298,Z864,Z864⟩,⟨(R u32 Z1608 32),Z5177,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u15 Z2405 15),Z6092,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7185,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3105,(R (R Z7282 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R (R Z938 u23 23) u27 27),(R Z4475 u106 106),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u65 Z1698 65),Z5357,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2448 u109 109),Z6172,(R Z2448 u109 109),(R Z2448 u109 109)⟩⟩,⟨⟨(R u65 Z213 65),Z3528,(R (R Z7672 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1116,(R Z4640 u109 109),Z1116,Z1116⟩,⟨(R u117 Z1909 117),(R Z5663 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2666,Z6454,Z2666,Z2666⟩⟩,⟨⟨Z466,Z3787,Z466,Z466⟩,⟨Z1300,(R Z4817 u78 78),Z1300,Z1300⟩,⟨Z2066,(R (R Z5765 u106 106) u109 109),Z2066,Z2066⟩,⟨(R u53 Z2759 53),Z6764,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4024 u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1487,(R Z4893 u78 78),Z1487,Z1487⟩,⟨Z2256,Z5845,Z2256,Z2256⟩,⟨(R u121 Z2934 121),Z7037,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3232 u64 64),(R (R Z7342 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z4522 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1764 u106 106),(R Z5390 u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2472,Z6246,Z2472,Z2472⟩⟩,⟨⟨Z277,Z3613,(R (R Z7762 u64 64) u128 128),Z277⟩,⟨(R u87 Z1161 87),Z4680,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1969,(R Z5685 u109 109),Z1969,Z1969⟩,⟨Z2690,Z6538,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z555 4),Z3835,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1335,(R Z4845 u78 78),Z1335,Z1335⟩,⟨(R u57 Z2089 57),(R Z5781 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2807 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z722 15),Z4134,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1511 32),Z5103,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2294 u106 106),Z5869,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2950 57),Z7079,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3353,(R (R Z7443 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u53 Z1041 53),(R Z4568 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1816,(R Z5524 u109 109),Z1816,Z1816⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6298,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z3651,(R (R Z7852 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1182,Z4722,Z1182,Z1182⟩,⟨Z2008,(R Z5708 u106 106),Z2008,Z2008⟩,⟨(R u53 Z2721 53),Z6630,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3876,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1384 91),(R (R Z4861 u78 78) u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2194,Z5800,Z2194,Z2194⟩,⟨Z2859,Z6908,Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4258,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5154 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 Z2362 46),(R (R Z6028 u64 64) u128 128),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u57 Z3002 57),(R (R Z7144 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3417,Z7520,(R u68 Z168 68)⟩,⟨Z1090,(R Z4590 u109 109),Z1090,Z1090⟩,⟨(R u68 Z1854 68),(R Z5551 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2607,Z6362,Z2607,Z2607⟩⟩,⟨⟨(R u1 Z398 1),Z3732,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R Z4785 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2028,Z5732,Z2028,Z2028⟩,⟨(R u117 Z2742 117),(R (R Z6706 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z654,(R Z3988 u78 78),Z654,Z654⟩,⟨(R u91 Z1423 91),(R (R Z4877 u78 78) u109 109),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2228,(R Z5826 u109 109),Z2228,Z2228⟩,⟨(R Z2909 u128 128),(R (R Z6970 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z885,Z4310,Z885,Z885⟩,⟨(R u32 Z1614 32),Z5185,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u15 Z2410 15),Z6102,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3073 u64 64),Z7196,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 (R u53 Z3123 53) 57),Z7295,(R u65 Z25 65)⟩,⟨(R u91 (R u87 Z948 87) 91),(R Z4483 u109 109),(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨Z1712,Z5372,Z1712,Z1712⟩,⟨(R Z2452 u79 79),Z6206,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨Z225,Z3546,(R (R Z7687 u64 64) u128 128),Z225⟩,⟨Z1120,(R Z4644 u109 109),Z1120,Z1120⟩,⟨Z1928,(R Z5667 u106 106),Z1928,Z1928⟩,⟨Z2670,Z6474,Z2670,Z2670⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3797,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1311,(R Z4821 u78 78),Z1311,Z1311⟩,⟨Z2071,(R Z5769 u106 106),Z2071,Z2071⟩,⟨(R u53 Z2763 53),Z6779,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4031 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1499,(R Z4897 u78 78),Z1499,Z1499⟩,⟨Z2268,Z5855,Z2268,Z2268⟩,⟨(R u121 Z2938 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3237,Z7362,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),Z4530,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1782,(R Z5394 u109 109),Z1782,Z1782⟩,⟨Z2489,Z6256,Z2489,Z2489⟩⟩,⟨⟨(R Z304 u23 23),Z3617,(R (R Z7781 u64 64) u128 128),(R Z304 u23 23)⟩,⟨(R u87 Z1165 87),Z4686,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z1974 u110 110),Z5691,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2697,Z6562,Z2697,Z2697⟩⟩,⟨⟨(R u4 Z563 4),Z3854,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1339,(R (R Z4849 u78 78) u106 106),Z1339,Z1339⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5785 u106 106),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u53 Z2818 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4151 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 Z1515 32),Z5114,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 Z2350 46),Z5966,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u57 Z2954 57),Z7085,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3372,(R (R Z7460 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u117 Z1058 117),(R Z4574 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1825 4),Z5529,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2579,Z6312,Z2579,Z2579⟩⟩,⟨⟨(R u68 Z365 68),Z3686,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1200 32),(R Z4752 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2012,(R Z5716 u106 106),Z2012,Z2012⟩,⟨(R u53 Z2725 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u15 Z603 15),Z3881,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u91 Z1389 91),(R (R Z4865 u78 78) u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2210,Z5806,Z2210,Z2210⟩,⟨(R Z2883 u64 64),Z6922,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4274 u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1557 32),Z5163,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2366 46),Z6042,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨(R u121 Z3026 121),(R (R Z7162 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3424,(R (R Z7538 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1100,Z4608,Z1100,Z1100⟩,⟨(R u68 Z1862 68),(R Z5563 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2611,Z6394,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z422 65),Z3741,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R Z4790 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2033,Z5751,Z2033,Z2033⟩,⟨(R u117 Z2747 117),Z6713,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4004 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1436,(R (R Z4881 u78 78) u109 109),Z1436,Z1436⟩,⟨Z2235,(R Z5830 u109 109),Z2235,Z2235⟩,⟨(R u57 Z2917 57),Z6989,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z890,(R Z4390 u109 109),Z890,Z890⟩,⟨(R u32 Z1623 32),Z5191,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u15 Z2414 15),Z6118,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3087,Z7224,Z3087,Z3087⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32583 ok32583)
