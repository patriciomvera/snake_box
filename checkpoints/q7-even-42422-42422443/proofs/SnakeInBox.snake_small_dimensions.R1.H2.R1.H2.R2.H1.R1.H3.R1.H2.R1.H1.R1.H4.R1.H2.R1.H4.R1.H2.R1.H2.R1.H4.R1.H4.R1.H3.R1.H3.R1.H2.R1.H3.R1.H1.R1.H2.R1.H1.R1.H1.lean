import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s32592 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3178765) (lf 124809335472216) (lf 90119)) (node (lf 810742502202318980) (lf 1144016568860000314) (lf 7010609525898806263864) (lf 810742502202318980)) (node (lf 69823216705591) (lf 9150548926545760272430) (lf 69823216705591) (lf 69823216705591)) (node (lf 139653010940122) (lf 138553095651418) (lf 139653010940122) (lf 139653010940122))) (node (node (lf 1646737) (lf 3391803) (lf 8191210130727875624974) (lf 1646737)) (node (lf 130304007577765) (lf 139654889250942) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023044291) (lf 1135043457619787828) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 1130488178797658132) (lf 892971) (lf 892971))) (node (node (lf 1543675923) (lf 3506533) (lf 7674638250666331865110) (lf 1543675923)) (node (lf 3959840787) (lf 16913104972) (lf 3959840787) (lf 3959840787)) (node (lf 62127843418185) (lf 102261292957754) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175145137) (lf 1022439171539320858) (lf 16175145137) (lf 16175145137))) (node (node (lf 12550627475) (lf 17046741118) (lf 1044943975939096608) (lf 12550627475)) (node (lf 1515577) (lf 9150404810258172526636) (lf 1515577) (lf 1515577)) (node (lf 53332287332377) (lf 981902372551442510) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693419988264583224) (lf 1130525564072607792) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1597575) (lf 3293461) (lf 8191020978444014092300) (lf 1597575)) (node (lf 8486322024707362447494) (lf 123151745449991) (lf 1044957171689439288) (lf 8486322024707362447494)) (node (lf 1564861) (lf 8264961099116549947444) (lf 1564861) (lf 1564861)) (node (lf 123710025179297) (lf 1144040757645852772) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 11476787339) (lf 3293509) (lf 990879888884105236) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 112161863598126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638012103) (lf 981884780365332534) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 1130517865612050452) (lf 1958091) (lf 1958091))) (node (node (lf 1220629) (lf 3482023) (lf 990906277297782806) (lf 1220629)) (node (lf 33538930286613) (lf 16107044948) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839167571) (lf 1135030263882711098) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 1022424878290599968) (lf 2007267) (lf 2007267))) (node (node (lf 14832607387) (lf 138550008184837) (lf 7674674287159932289060) (lf 14832607387)) (node (lf 12416622761) (lf 963864884029325356) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867454455960) (lf 139646433263694) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712016057) (lf 127558584041528) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1105927) (lf 3326241) (lf 6789194529629104635916) (lf 1105927)) (node (lf 12416589993) (lf 1144031962022789206) (lf 8191291221909447508030) (lf 12416589993)) (node (lf 4765294659) (lf 9371864822732938641460) (lf 4765294659) (lf 4765294659)) (node (lf 811075) (lf 1022407284762116108) (lf 811075) (lf 811075))) (node (node (lf 13758505101) (lf 3375445) (lf 7969822183543728963604) (lf 13758505101)) (node (lf 8781505959783715618958) (lf 136351522422836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698504387) (lf 8855419040162426601526) (lf 14698504387) (lf 14698504387)) (node (lf 16175177901) (lf 1022420479572934678) (lf 16175177901) (lf 16175177901))) (node (node (lf 819738705199775878) (lf 3416479) (lf 999920073890840602) (lf 819738705199775878)) (node (lf 134702322458773) (lf 16913219674) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 1008918473160163404) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 1022420480512458788) (lf 8121131093) (lf 8121131093))) (node (node (lf 990895282853150860) (lf 1144009971924451374) (lf 999920074561929252) (lf 990895282853150860)) (node (lf 94905178124557991190806554) (lf 9371954890327439704108) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029675210) (lf 1035951066443415636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902398014) (lf 1130525564877914172) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 335889) (lf 3457327) (lf 1044953870201716748) (lf 335889)) (node (lf 11745452171) (lf 139646903238756) (lf 990910679236673616) (lf 11745452171)) (node (lf 97926090784102505085681668) (lf 8265123228703135580212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8781695141208057757862) (lf 127558583681036) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473613) (lf 3391835) (lf 8191048005539336503318) (lf 3288473613)) (node (lf 11879702697) (lf 12482936890) (lf 11879702697) (lf 11879702697)) (node (lf 8707800064226900869260) (lf 918836583800078394) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194287) (lf 1022408385213284378) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268893333) (lf 1106004) (lf 7010591498306157215776) (lf 10268893333)) (node (lf 101717107957911) (lf 16913465464) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 1117004865827799116) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800631) (lf 972868785621631014) (lf 8523800631) (lf 8523800631))) (node (node (lf 11476983971) (lf 1144013270325116980) (lf 1044936280431329328) (lf 11476983971)) (node (lf 139100906021045) (lf 9371765740242601426990) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690034775) (lf 981902373222563926) (lf 53332690034775) (lf 53332690034775)) (node (lf 1974497) (lf 1022439174357893188) (lf 1974497) (lf 1974497))))) (node (node (node (node (lf 155659) (lf 3293453) (lf 127558584303704) (lf 155659)) (node (lf 88858040197222780681601030) (lf 1008918475777507404) (lf 990895284463042616) (lf 88858040197222780681601030)) (node (lf 1432213954964668462) (lf 1135026964542472238) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 53332690018337) (lf 1135039062123348058) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7379454317793767374980) (lf 3178813) (lf 999920073085534222) (lf 7379454317793767374980)) (node (lf 130304812884109) (lf 102266124582956) (lf 130304812884109) (lf 130304812884109)) (node (lf 1035945575462789254) (lf 8264979114614571089974) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909355) (lf 1022408384810631188) (lf 909355) (lf 909355))) (node (node (lf 1812127763) (lf 3424615) (lf 7674674279463350894614) (lf 1812127763)) (node (lf 12148170899) (lf 14630469710) (lf 12148170899) (lf 12148170899)) (node (lf 101553310987325458780586000) (lf 8043744288718243676218) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974965) (lf 1130493677161185312) (lf 974965) (lf 974965))) (node (node (lf 14698373275) (lf 810742494416699399) (lf 990910676015448096) (lf 14698373275)) (node (lf 66524279136281) (lf 837764094328520748) (lf 66524279136281) (lf 66524279136281)) (node (lf 103971162662587912732344344) (lf 1008926169741606990) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130793) (lf 1130507972423172152) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1335443) (lf 3227927) (lf 7674539165976971395084) (lf 1335443)) (node (lf 3288670247) (lf 131950321729620) (lf 7969930291925018607676) (lf 3288670247)) (node (lf 1564849) (lf 837768492375031860) (lf 1564849) (lf 1564849)) (node (lf 15101305049) (lf 9372026979807314968678) (lf 15101305049) (lf 15101305049))) (node (node (lf 7453250302387237781643) (lf 3227975) (lf 7010501419716539875348) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 131953073193006) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564335817) (lf 138550679552054) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 138003474448404) (lf 2056395) (lf 2056395))) (node (node (lf 83418980840614172431630340) (lf 3473779) (lf 1044957169407737878) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337380) (lf 119861129461846) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134467) (lf 1144016568390025274) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 1022435873407041568) (lf 2023651) (lf 2023651))) (node (node (lf 12684894349) (lf 1144008871808172039) (lf 1044936279626022948) (lf 12684894349)) (node (lf 16711622825) (lf 1116987273641623596) (lf 16711622825) (lf 16711622825)) (node (lf 12765696389844703002650) (lf 1144050653250650190) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1040507) (lf 1022424880169648188) (lf 1040507) (lf 1040507)))) (node (node (node (lf 581639) (lf 3260709) (lf 1044931879968833548) (lf 581639)) (node (lf 1400875) (lf 1117012563281772634) (lf 1044953873557159998) (lf 1400875)) (node (lf 13624713411) (lf 138550545334324) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 846753702403866636) (lf 1859747) (lf 1859747))) (node (node (lf 9961593089371192508422) (lf 3490133) (lf 7674692292762348781588) (lf 9961593089371192508422)) (node (lf 62125695688749) (lf 112162400469046) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249124497688531386436) (lf 8855446061760190873654) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211047) (lf 1022431474689376278) (lf 7584211047) (lf 7584211047))) (node (node (lf 963870385950048390) (lf 3441023) (lf 990882088712699936) (lf 963870385950048390)) (node (lf 9002839869819446395028) (lf 136354475212896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 138552155996236) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 1022435873675477028) (lf 7852433461) (lf 7852433461))) (node (node (lf 158336117121048) (lf 918833288956182580) (lf 1044931881713664038) (lf 158336117121048)) (node (lf 9224218816401005428890) (lf 1135039059036340268) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956382669815962) (lf 126450683117652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114587327) (lf 1022431477373730878) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 598057) (lf 3244337) (lf 8191029986742780477454) (lf 598057)) (node (lf 1417261) (lf 1144040758250029158) (lf 127558114476112) (lf 1417261)) (node (lf 109964384813188) (lf 9371927873127721943092) (lf 109964384813188) (lf 109964384813188)) (node (lf 136904835915977) (lf 1022413881966198798) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5436219409) (lf 3162463) (lf 7305631311597431685142) (lf 5436219409)) (node (lf 11879686289) (lf 131953878499386) (lf 11879686289) (lf 11879686289)) (node (lf 52232238784583) (lf 8855355991966666555450) (lf 52232238784583) (lf 52232238784583)) (node (lf 1974385) (lf 846761398985261082) (lf 1974385) (lf 1974385))) (node (node (lf 10805780629) (lf 15033475168) (lf 8191183119025716002848) (lf 10805780629)) (node (lf 135802102669463) (lf 6862972516317008347180) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 9371981929517390020684) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114800375) (lf 1022418282294476848) (lf 17114800375) (lf 17114800375))) (node (node (lf 1351717) (lf 1080963975053443126) (lf 8191201142220318539824) (lf 1351717)) (node (lf 12685058221) (lf 1135009372356165678) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701911) (lf 9371954913417183887446) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227907) (lf 124809335324742) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548883) (lf 3244303) (lf 127558584352862) (lf 548883)) (node (lf 100617059377319) (lf 138552156397644) (lf 1044939579503132728) (lf 100617059377319)) (node (lf 12819292335) (lf 138550142861358) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457315872) (lf 138553498304608) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1812062219) (lf 3309887) (lf 8191029990041315360788) (lf 1812062219)) (node (lf 8707709976289488486540) (lf 11543543852) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436416071) (lf 9371783759039157452854) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 1022420479438716948) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403094675) (lf 3391851) (lf 1044936278686498838) (lf 10403094675)) (node (lf 12550824099) (lf 16107044942) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353681) (lf 9371909862027747311674) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 1130500274231050272) (lf 974931) (lf 974931))) (node (node (lf 10805797013) (lf 918828887084204039) (lf 1044957170078826528) (lf 10805797013)) (node (lf 11511308765289616048152) (lf 8855355984270085161004) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930391) (lf 138553095569486) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775456441) (lf 1130517868027969592) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 106501) (lf 3162395) (lf 7231844329804901122060) (lf 106501)) (node (lf 3825606697) (lf 16912121861) (lf 990910677894496316) (lf 3825606697)) (node (lf 12685025441) (lf 1135009372758818868) (lf 12685025441) (lf 12685025441)) (node (lf 15101272273) (lf 124807724097604) (lf 15101272273) (lf 15101272273))) (node (node (lf 9887797105876965343236) (lf 3375437) (lf 990882087907393556) (lf 9887797105876965343236)) (node (lf 131403519221903) (lf 100067638165556) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302231115) (lf 1080963973643927606) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 138004279754772) (lf 1941613) (lf 1941613))) (node (node (lf 12147957909) (lf 3375481) (lf 1044923084815204378) (lf 12147957909)) (node (lf 101716973740181) (lf 131955757547606) (lf 101716973740181) (lf 101716973740181)) (node (lf 981902380672499858) (lf 9372062984415078187066) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056403) (lf 1022439171941974048) (lf 2056403) (lf 2056403))) (node (node (lf 14832279693) (lf 837765197128482862) (lf 7969840206738331500580) (lf 14832279693)) (node (lf 34638710399027) (lf 9150548925446248644652) (lf 34638710399027) (lf 34638710399027)) (node (lf 122610379350227) (lf 138552827101268) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089211) (lf 1022431477239513148) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1630343) (lf 3227943) (lf 7674692288364302270476) (lf 1630343)) (node (lf 3959808043) (lf 123154362826848) (lf 8191291225207982391364) (lf 3959808043)) (node (lf 14161633475) (lf 1080962874132299828) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 1022424876948422668) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 95667176464518) (lf 3490135) (lf 990906277163565076) (lf 95667176464518)) (node (lf 11215841098488869093392) (lf 123157516910646) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912724082829) (lf 1144014369366769718) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 124809334931478) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410071) (lf 11543814188) (lf 7010510433512864399392) (lf 3825410071)) (node (lf 34638441930803) (lf 16643981412) (lf 34638441930803) (lf 34638441930803)) (node (lf 103367511405016791359471638) (lf 981896875664425036) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 138555110105268) (lf 1022413883576811558) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 1319065) (lf 1008905281503756340) (lf 990895283255083046) (lf 1319065)) (node (lf 1423171021246464044) (lf 6862999539014284247086) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 14832853197) (lf 139646433263700) (lf 14832853197) (lf 14832853197)) (node (lf 2089201) (lf 138003474792510) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1384583) (lf 3473717) (lf 7674593210272011567118) (lf 1384583)) (node (lf 33538124849165) (lf 1144046255673950320) (lf 33538124849165) (lf 33538124849165)) (node (lf 47834058006599) (lf 9371954894725486215220) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621465800) (lf 1022421578547707918) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 14026940559) (lf 3440993) (lf 8191075027137100775446) (lf 14026940559)) (node (lf 8855234388183685070992) (lf 13690847308) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232104501263) (lf 981886979388588090) (lf 52232104501263) (lf 52232104501263)) (node (lf 1657386792527724592) (lf 1022424877887946778) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14563942553) (lf 15436128358) (lf 990895282852429856) (lf 14563942553)) (node (lf 135802505322647) (lf 810742496564248620) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 9372062994310682837068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 1022424879364341808) (lf 17114783975) (lf 17114783975))) (node (node (lf 88255274414891845003001860) (lf 102263507550266) (lf 8191210149419573297200) (lf 88255274414891845003001860)) (node (lf 16980091053) (lf 9371864819434403758126) (lf 16980091053) (lf 16980091053)) (node (lf 69825364451407) (lf 1135043459901489238) (lf 69825364451407) (lf 69825364451407)) (node (lf 3547567) (lf 1022435876628267088) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 6936615359831718608908) (lf 1597573)) (node (lf 127005875364007) (lf 119852807913477) (lf 1044949475107930168) (lf 127005875364007)) (node (lf 140200551833775) (lf 1135033561612337198) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321437) (lf 9372026976508780085344) (lf 15101321437) (lf 15101321437))) (node (node (lf 10403029131) (lf 3178821) (lf 6789122476433113088020) (lf 10403029131)) (node (lf 34637904994343) (lf 139649520484396) (lf 34637904994343) (lf 34637904994343)) (node (lf 5973352521) (lf 8855355989767643299894) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 1022424877485293588) (lf 1941707) (lf 1941707))) (node (node (lf 12013723795) (lf 3375473) (lf 990896381692985366) (lf 12013723795)) (node (lf 33538930286643) (lf 14362001492) (lf 33538930286643) (lf 33538930286643)) (node (lf 1080987069898653840) (lf 9150566947541339553850) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 679987) (lf 1022420480244023328) (lf 679987) (lf 679987))) (node (node (lf 12684845205) (lf 94566926286892) (lf 1044931881579446308) (lf 12684845205)) (node (lf 12416639145) (lf 94563637772332) (lf 12416639145) (lf 12416639145)) (node (lf 1008925627905540248) (lf 138553498271822) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905641238745) (lf 124809335210040) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1155205) (lf 3178785) (lf 8191075021639542636556) (lf 1155205)) (node (lf 15637749927) (lf 1008923973335646294) (lf 1044957171957874748) (lf 15637749927)) (node (lf 1515697) (lf 8265060178308352278580) (lf 1515697) (lf 1515697)) (node (lf 8302034753247350751392) (lf 1022399588180606988) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11610988683) (lf 3244369) (lf 8191147083631627206676) (lf 11610988683)) (node (lf 7010555477762724118670) (lf 119858847760436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107521091) (lf 8486466144289054965814) (lf 6107521091) (lf 6107521091)) (node (lf 7315693645) (lf 1022408384944848918) (lf 7315693645) (lf 7315693645))) (node (node (lf 84023517546404981246148614) (lf 3473785) (lf 8191183115727181119514) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 123159932829786) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 112156897558604) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 1022408385884373028) (lf 1728691) (lf 1728691))) (node (node (lf 990879889287708812) (lf 1116988374025961518) (lf 7674728330355460833316) (lf 990879889287708812)) (node (lf 34638576115739) (lf 9371927868729675431980) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510733373595) (lf 1080983764853276756) (lf 121510733373595) (lf 121510733373595)) (node (lf 9335178535360133824700) (lf 120958896332860) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 335879) (lf 3391789) (lf 7674728317161321299980) (lf 335879)) (node (lf 12550774955) (lf 126452763508836) (lf 999920076709412932) (lf 12550774955)) (node (lf 46734412161093) (lf 8043744285419708792884) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 1022435872064864268) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731791) (lf 3277145) (lf 999920073488187412) (lf 2214731791)) (node (lf 11216124826914660876304) (lf 16912924726) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 130306155323533) (lf 1135039059707428918) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 127558583762966) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972893717) (lf 13691314252) (lf 7969786161343779700768) (lf 5972893717)) (node (lf 34638307581975) (lf 16913317990) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 9371927886321861476428) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 1022421580158320678) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422855203) (lf 1116991672560844852) (lf 6936804530807277813808) (lf 3422855203)) (node (lf 12685107373) (lf 8264961095818015064110) (lf 12685107373) (lf 12685107373)) (node (lf 16980386013) (lf 138555109081172) (lf 16980386013) (lf 16980386013)) (node (lf 2072817) (lf 1022425980218163268) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1384581) (lf 3227961) (lf 990888684574605326) (lf 1384581)) (node (lf 97318390292645) (lf 1144050653720461432) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821735768159698950) (lf 1144013269855141940) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9150666052579047833768) (lf 1022435872199081998) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11879587985) (lf 3375461) (lf 7674593214670058078230) (lf 11879587985)) (node (lf 3557187619) (lf 123158993305676) (lf 3557187619) (lf 3557187619)) (node (lf 53331750412365) (lf 138550947987514) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057856689) (lf 1022435873004388378) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1270046982567772170) (lf 2064389) (lf 990896382364074016) (lf 1270046982567772170)) (node (lf 9076653869361651925142) (lf 9150395803058917769260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 131948912214094) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 1022431476434206768) (lf 16577781943) (lf 16577781943))) (node (node (lf 6641602578041397330052) (lf 1116994971095728186) (lf 8191291214212866113584) (lf 6641602578041397330052)) (node (lf 16980091061) (lf 95664223191086) (lf 16980091061) (lf 16980091061)) (node (lf 140202699612375) (lf 8855446081551400173658) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227913) (lf 1022439175163199568) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155655) (lf 3195149) (lf 138003475005528) (lf 155655)) (node (lf 1368103) (lf 112159112200268) (lf 7231970454783723536440) (lf 1368103)) (node (lf 69823216705583) (lf 981880382990008366) (lf 69823216705583) (lf 69823216705583)) (node (lf 139653010940118) (lf 1144034160576069722) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 1384601) (lf 3440955) (lf 1044943974731137038) (lf 1384601)) (node (lf 103915728511117) (lf 139654889193479) (lf 103915728511117) (lf 103915728511117)) (node (lf 963880284776317062) (lf 9372062981116543303732) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909411) (lf 1022405086275698708) (lf 909411) (lf 909411))) (node (node (lf 1812111379) (lf 3539301) (lf 990888685111476246) (lf 1812111379)) (node (lf 12282405043) (lf 139651667968076) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 1080966172667183162) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 1130525562596212762) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14698111123) (lf 17046757502) (lf 990906277968871456) (lf 14698111123)) (node (lf 31339772813353) (lf 1135007173198659628) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426865737) (lf 1008923970718318670) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496543863466033208) (lf 127558583975984) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1204363) (lf 3326229) (lf 7674521151578461880332) (lf 1204363)) (node (lf 8486322024707295297670) (lf 123154362794068) (lf 7231979464182001549372) (lf 8486322024707295297670)) (node (lf 12819308721) (lf 1135007173735530548) (lf 12819308721) (lf 12819308721)) (node (lf 123710025113761) (lf 1144046255204073572) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 13624270987) (lf 3342661) (lf 8191075026037589147668) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 11677630510) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027399365) (lf 1008906378532208694) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 1022435872601735188) (lf 1958059) (lf 1958059))) (node (node (lf 46732801122323) (lf 3359091) (lf 8191291199919214952470) (lf 46732801122323)) (node (lf 31339638464533) (lf 16643981396) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107603027) (lf 9371954898024021098554) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 1022425977802244128) (lf 2007251) (lf 2007251))) (node (node (lf 10805747853) (lf 138550008913964) (lf 7969822192339821985828) (lf 10805747853)) (node (lf 12416622745) (lf 1008900880974118956) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 138553900974158) (lf 1794139) (lf 1794139)) (node (lf 16711884985) (lf 855787289937690684) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 122887) (lf 3178789) (lf 7674638245168773726220) (lf 122887)) (node (lf 15637815465) (lf 119855693725786) (lf 1044949475510583358) (lf 15637815465)) (node (lf 5570601027) (lf 981883680853704756) (lf 5570601027) (lf 5570601027)) (node (lf 811043) (lf 1022408384273760268) (lf 811043) (lf 811043))) (node (node (lf 13758734477) (lf 3391829) (lf 990893083023835156) (lf 13758734477)) (node (lf 8781505959233624260750) (lf 16912908340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698504331) (lf 9150566945342316298294) (lf 14698504331) (lf 14698504331)) (node (lf 16980484301) (lf 1130506870629826582) (lf 16980484301) (lf 16980484301))) (node (node (lf 963853893275631750) (lf 3359103) (lf 127558114033690) (lf 963853893275631750)) (node (lf 6936804533563976614036) (lf 139652607492186) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775721031) (lf 112156897607756) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131061) (lf 1022421580024102948) (lf 8121131061) (lf 8121131061))) (node (node (lf 1318945) (lf 819754097153851444) (lf 1044957170347261988) (lf 1318945)) (node (lf 9224227824150620029098) (lf 1080958476085919788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675162) (lf 1080987063388209236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544365527102) (lf 127555966099516) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 598033) (lf 3522863) (lf 999920072951316492) (lf 598033)) (node (lf 12550758563) (lf 139647037456484) (lf 8191327260602071187536) (lf 12550758563)) (node (lf 97926681079912863791333380) (lf 981883681524891700) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 1022398488803180558) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957261) (lf 3440987) (lf 6125039690877872898070) (lf 5435957261)) (node (lf 11879702673) (lf 123157785346106) (lf 11879702673) (lf 11879702673)) (node (lf 8707854109071898132620) (lf 8043699252721969889338) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 1022413882771505178) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780631) (lf 14362386518) (lf 7674674284960909033504) (lf 10805780631)) (node (lf 105015777091751) (lf 139654620758136) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631447) (lf 138552156127308) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 124809335062566) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013854883) (lf 1144013270459334708) (lf 7231970450385677025328) (lf 12013854883)) (node (lf 12685107373) (lf 8264979110216524578862) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034767) (lf 9150566962934502342742) (lf 53332690034767) (lf 53332690034767)) (node (lf 1144052860462170336) (lf 127558584139844) (lf 1144052860462170336) (lf 1144052860462170336))))) (node (node (node (node (lf 286731) (lf 3326221) (lf 124809469722718) (lf 286731)) (node (lf 88859811084653856798556166) (lf 112159112331340) (lf 1044938479991488568) (lf 88859811084653856798556166)) (node (lf 12819325111) (lf 9371927869829187059758) (lf 12819325111) (lf 12819325111)) (node (lf 53332689952801) (lf 9372026973210245202010) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1138699) (lf 3244349) (lf 127558113935374) (lf 1138699)) (node (lf 6936768500368374268044) (lf 112161729380396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035945575395639430) (lf 8855274924974350483510) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811083) (lf 1022413882368851988) (lf 811083) (lf 811083))) (node (node (lf 3422773267) (lf 3457383) (lf 7969822184643240591382) (lf 3422773267)) (node (lf 12550856883) (lf 15033172046) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461298454544) (lf 963872581550260282) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958563) (lf 1022408385615937568) (lf 958563) (lf 958563))) (node (node (lf 120409073868947) (lf 819749699107340332) (lf 8191327234213792120864) (lf 120409073868947)) (node (lf 11511025036863824265240) (lf 9371783753541599313964) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103972048106303450790821912) (lf 119853479051342) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712130777) (lf 1022424879901212728) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1597587) (lf 3277079) (lf 8191048000041778364428) (lf 1597587)) (node (lf 3825541159) (lf 131948912214023) (lf 990906279847919676) (lf 3825541159)) (node (lf 1564833) (lf 8264979113515059462196) (lf 1564833) (lf 1564833)) (node (lf 123709890961569) (lf 1144052859253276774) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1155085) (lf 3260743) (lf 7231862348601457147924) (lf 1155085)) (node (lf 97318524477583) (lf 136351119769646) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638077641) (lf 1144014369366589494) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 1022439171136667668) (lf 2056363) (lf 2056363))) (node (node (lf 10182981059645284720644) (lf 3506547) (lf 7674566195271317061658) (lf 10182981059645284720644)) (node (lf 93091568025198314593337364) (lf 123159664394326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1135039059975864378) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 1130522264463933472) (lf 2023635) (lf 2023635))) (node (node (lf 14832377997) (lf 1144008872412823596) (lf 7010609514903689986084) (lf 14832377997)) (node (lf 16711622809) (lf 138550008512556) (lf 16711622809) (lf 16711622809)) (node (lf 12765696389844702937114) (lf 139654889193550) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007707) (lf 1130511271226540092) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1171591) (lf 3309861) (lf 8191183108030599725068) (lf 1171591)) (node (lf 3154485291) (lf 1144034161046044762) (lf 999920076306759742) (lf 3154485291)) (node (lf 14161584323) (lf 1144013269854961716) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418382426180) (lf 1022420478901846028) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 9961593105863934074886) (lf 3359063) (lf 7969840197942238478356) (lf 9961593105863934074886)) (node (lf 62125695688745) (lf 12214452278) (lf 62125695688745) (lf 62125695688745)) (node (lf 12249124497688531386380) (lf 9371954895824997842998) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523751535) (lf 1130517865746268182) (lf 8523751535) (lf 8523751535))) (node (node (lf 1253401) (lf 3473791) (lf 8191093047033168429088) (lf 1253401)) (node (lf 9002857884217955877012) (lf 16913268832) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641372183) (lf 1144026463994544204) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980582645) (lf 124809335046180) (lf 16980582645) (lf 16980582645))) (node (node (lf 158336117121040) (lf 98964972666932) (lf 7674674288259443916838) (lf 158336117121040)) (node (lf 9224227823600260169882) (lf 9372026947921477763116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977997) (lf 131948912345172) (lf 123709890977997) (lf 123709890977997)) (node (lf 9408965512754617893054) (lf 972881979761164350) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605869320014184452) (lf 3260721) (lf 6125039686479826386958) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 138554572144645) (lf 999920078051590232) (lf 33538393350181)) (node (lf 112163408068740) (lf 1008905279289163828) (lf 112163408068740) (lf 112163408068740)) (node (lf 136904835915945) (lf 1130500273023090702) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731956877) (lf 3318163) (lf 7674566193072293806102) (lf 9731956877)) (node (lf 16174686381) (lf 136351925076026) (lf 16174686381) (lf 16174686381)) (node (lf 44535523106831) (lf 9150503897146556252218) (lf 44535523106831) (lf 44535523106831)) (node (lf 1657386792662171728) (lf 1022420479841370138) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12416393365) (lf 15033491552) (lf 1044936279357587488) (lf 12416393365)) (node (lf 105015642841239) (lf 1135002775152082988) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571270) (lf 1135039061183823948) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 1130504673351368752) (lf 16712130791) (lf 16712130791))) (node (node (lf 55528894341157) (lf 1116992772072472630) (lf 1044938479454617648) (lf 55528894341157)) (node (lf 1548469) (lf 9371783754641110941742) (lf 1548469) (lf 1548469)) (node (lf 69825498701903) (lf 138552827215958) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260675) (lf 1022439174492110918) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260687) (lf 138004280361054) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 1144026464598868044) (lf 990899682509619256) (lf 100617059360931)) (node (lf 17114325175) (lf 1144009971320258606) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457250336) (lf 1144037459110953056) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 2885804043) (lf 3350935) (lf 7674539170375017906196) (lf 2885804043)) (node (lf 8707709974640019669132) (lf 131952938975276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973286983) (lf 918834384776822838) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 1130506870495608852) (lf 1958125) (lf 1958125))) (node (node (lf 12013707411) (lf 3457387) (lf 7010609507207108591638) (lf 12013707411)) (node (lf 12550824083) (lf 16643981390) (lf 12550824083) (lf 12550824083)) (node (lf 1080987069898653896) (lf 8265123232001670463546) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 974899) (lf 1022418281220735008) (lf 974899) (lf 974899))) (node (node (lf 10805797005) (lf 94566926155820) (lf 1044926384021225508) (lf 10805797005)) (node (lf 12416639157) (lf 9150503889449974857772) (lf 12416639157) (lf 12416639157)) (node (lf 136903762043081) (lf 1144034160575987790) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114409) (lf 1022435875017654328) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 172037) (lf 3195163) (lf 7674566187574735667212) (lf 172037)) (node (lf 11342766245) (lf 16912523348) (lf 8191327249606954909756) (lf 11342766245)) (node (lf 1548465) (lf 9371783757939645825076) (lf 1548465) (lf 1548465)) (node (lf 123709622460577) (lf 124809066274904) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 81000834017446539126980612) (lf 3457357) (lf 8191093040436098662420) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 102266661453876) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107537483) (lf 1144014369366638646) (lf 6107537483) (lf 6107537483)) (node (lf 7584194661) (lf 1022401787874983958) (lf 7584194661) (lf 7584194661))) (node (node (lf 810731505810817156) (lf 3408249) (lf 8191093043734633545754) (lf 810731505810817156)) (node (lf 99517816152213) (lf 136353804124246) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369477) (lf 1144052856300486714) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056371) (lf 1130525562998865952) (lf 2056371) (lf 2056371))) (node (node (lf 14832607381) (lf 95666437783598) (lf 990895283120865316) (lf 14832607381)) (node (lf 34638710399019) (lf 9371909854331165917228) (lf 34638710399019) (lf 34638710399019)) (node (lf 122610379350219) (lf 1144031961552699476) (lf 122610379350219) (lf 122610379350219)) (node (lf 2056411) (lf 1130517868296405052) (lf 2056411) (lf 2056411)))) (node (node (node (lf 57349) (lf 3260711) (lf 7969840193544191967244) (lf 57349)) (node (lf 3959775267) (lf 138553498271751) (lf 1044949475913236548) (lf 3959775267)) (node (lf 8338874188302428700867) (lf 1116991671688134708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219110) (lf 1022425976460066828) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 95667109314694) (lf 3178841) (lf 8191291198819703324692) (lf 95667109314694)) (node (lf 91882494582086001678942224) (lf 12214632502) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510062301381) (lf 9150620988537844842550) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927759) (lf 138003474464790) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972893719) (lf 12080685108) (lf 7305658338692754096160) (lf 5972893719)) (node (lf 34638441930791) (lf 2064484) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110882003) (lf 8855419052257054507084) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023543) (lf 1022418281623388198) (lf 2023543) (lf 2023543))) (node (node (lf 1319057) (lf 1008905279020367879) (lf 7674701309857208188966) (lf 1319057)) (node (lf 173726931304492) (lf 810743596075876398) (lf 173726931304492) (lf 173726931304492)) (node (lf 16980353243) (lf 1144040757645852756) (lf 16980353243) (lf 16980353243)) (node (lf 2089185) (lf 1130525565012131902) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1646727) (lf 3424567) (lf 7969741115451901263886) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 1144046255204073479) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 56630687948871) (lf 1080962874132430900) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664621465768) (lf 1022424877082640398) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10805715085) (lf 3473761) (lf 1044923084546768918) (lf 10805715085)) (node (lf 1466419) (lf 13690896460) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 1008908577555464250) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194321) (lf 1130512368456482842) (lf 16175194321) (lf 16175194321))) (node (node (lf 14564139161) (lf 15436144742) (lf 8191201133424225517600) (lf 14564139161)) (node (lf 135801968320663) (lf 8264952087519248678956) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 1144052857508446284) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 1130511270421233712) (lf 17114783959) (lf 17114783959))) (node (node (lf 95119098552483) (lf 981886982274367546) (lf 1044942877501194288) (lf 95119098552483)) (node (lf 2072765) (lf 138550142681134) (lf 2072765) (lf 2072765)) (node (lf 69825364418639) (lf 9372062999808240975958) (lf 69825364418639) (lf 69825364418639)) (node (lf 3383707) (lf 1130522267685158992) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3195157) (lf 7674485122781442850828) (lf 1138823)) (node (lf 6715398561535624495238) (lf 119855693643860) (lf 990910677626060856) (lf 6715398561535624495238)) (node (lf 1144019321196298414) (lf 1135039059170557998) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123710025212065) (lf 9372063005305799114848) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 11476770955) (lf 3195205) (lf 7231844334202947633172) (lf 11476770955)) (node (lf 26941189316623) (lf 98967723868206) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512069) (lf 9150503894947532996662) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 1022425976996937748) (lf 1941675) (lf 1941675))) (node (node (lf 14161207443) (lf 3408241) (lf 8191210135125922136086) (lf 14161207443)) (node (lf 31339638579237) (lf 14630469716) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080987069898621072) (lf 9371927876426256826426) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 111830139851395718072385586) (lf 1130506871300915232) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832328853) (lf 1035922479140667399) (lf 6936804524210208047140) (lf 14832328853)) (node (lf 12416639129) (lf 1116987273641574444) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454570648) (lf 1144037459110920270) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905641238713) (lf 120958628094008) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1220741) (lf 3211553) (lf 6789140486433576091660) (lf 1220741)) (node (lf 11879653541) (lf 117656804687958) (lf 8191246185913173721150) (lf 11879653541)) (node (lf 1515681) (lf 8855355988668131672116) (lf 1515681) (lf 1515681)) (node (lf 1859683) (lf 1022401787203895308) (lf 1859683) (lf 1859683))) (node (node (lf 13758472331) (lf 3260753) (lf 7010591491709087449108) (lf 13758472331)) (node (lf 8781505959783715651750) (lf 123157382692916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980291) (lf 9150548930943806783542) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 1022413882503069718) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256777044238889312262) (lf 3506553) (lf 7010609509406131847194) (lf 10256777044238889312262)) (node (lf 134702591025317) (lf 14630551642) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308436063486623812) (lf 1117004865827618892) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9224480056518695862450) (lf 1022413883442593828) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 990895282853200020) (lf 138550143131694) (lf 990899681167441956) (lf 990895282853200020)) (node (lf 34638576050203) (lf 1008900881242652716) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 138553095569492) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 124809335242812) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598023) (lf 3440941) (lf 1044942875085275148) (lf 598023)) (node (lf 11611234443) (lf 126450683117575) (lf 1044957172494745668) (lf 11611234443)) (node (lf 55530505183301) (lf 8265105214304626065460) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 124809334849548) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473615) (lf 3293529) (lf 127558113984532) (lf 3288473615)) (node (lf 11879702701) (lf 139650191573046) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 9372026953419035902006) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 138004279771158) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825475609) (lf 1089614) (lf 990888685782564896) (lf 3825475609)) (node (lf 65425170161703) (lf 136355548954736) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653084887) (lf 1008918473428697164) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147447) (lf 1022424878693253158) (lf 8121147447) (lf 8121147447))) (node (node (lf 11208532131) (lf 138550545121285) (lf 7674674293757002055728) (lf 11208532131)) (node (lf 1548475) (lf 819750796404375598) (lf 1548475) (lf 1548475)) (node (lf 16980353229) (lf 1144050653250650196) (lf 16980353229) (lf 16980353229)) (node (lf 2072801) (lf 1022431477776384068) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1646725) (lf 3277113) (lf 8191147080333092323342) (lf 1646725)) (node (lf 95119232770189) (lf 1144050653250650119) (lf 95119232770189) (lf 95119232770189)) (node (lf 118210990497987) (lf 9371981916323250487348) (lf 118210990497987) (lf 118210990497987)) (node (lf 1117024664621220008) (lf 124809334865934) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 14027071633) (lf 3391845) (lf 990883187553255446) (lf 14027071633)) (node (lf 3959873587) (lf 13691027532) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434573) (lf 1144016568389845050) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177937) (lf 1130522264061280282) (lf 16175177937) (lf 16175177937))) (node (node (lf 1270064574753816586) (lf 2064517) (lf 8191210140623480274976) (lf 1270064574753816586)) (node (lf 9076626847213796245654) (lf 1135006073687015468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882133) (lf 136347495596110) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 1022435874480783408) (lf 16577650871) (lf 16577650871))) (node (node (lf 774711505958748292) (lf 138550947823621) (lf 990910677089189936) (lf 774711505958748292)) (node (lf 16980091053) (lf 1080959575597416494) (lf 16980091053) (lf 16980091053)) (node (lf 1144037465621479638) (lf 1135030266030194778) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260681) (lf 1130525566220091472) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 286727) (lf 3244301) (lf 1022439175700070488) (lf 286727)) (node (lf 30239724216359) (lf 963882479503720524) (lf 7674692312553558081592) (lf 30239724216359)) (node (lf 69823216672815) (lf 8855419035764380090414) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 9150621008329054142554) (lf 1843297) (lf 1843297))) (node (node (lf 1646745) (lf 3473723) (lf 990906276760911886) (lf 1646745)) (node (lf 103915460010125) (lf 139654889267326) (lf 103915460010125) (lf 103915460010125)) (node (lf 1035937878814244998) (lf 1144052855897833524) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1007727) (lf 1130491477332590612) (lf 1007727) (lf 1007727))) (node (node (lf 3422724115) (lf 3359079) (lf 8191147084731138834454) (lf 3422724115)) (node (lf 12550840499) (lf 688206) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192777) (lf 1116994970223018042) (lf 62128917192777) (lf 62128917192777)) (node (lf 16174948529) (lf 127558583795738) (lf 16174948529) (lf 16174948529))) (node (node (lf 12550627467) (lf 783720902088310828) (lf 8191291205416773091360) (lf 12550627467)) (node (lf 66524279136309) (lf 9371765739143089799212) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865689) (lf 1117010363385823310) (lf 66526426865689) (lf 66526426865689)) (node (lf 1693419988264353848) (lf 846777891659677752) (lf 1693419988264353848) (lf 1693419988264353848)))) (node (node (node (lf 1335435) (lf 3162391) (lf 8191029985643268849676) (lf 1335435)) (node (lf 1384489) (lf 8926298196) (lf 7674701321951836094524) (lf 1384489)) (node (lf 12819308705) (lf 9371765743541136310324) (lf 12819308705) (lf 12819308705)) (node (lf 15101321377) (lf 1144050653250650212) (lf 15101321377) (lf 15101321377))) (node (node (lf 11476885643) (lf 3162439) (lf 1044923084412551188) (lf 11476885643)) (node (lf 97318524510375) (lf 119858445107246) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564270277) (lf 1080963973643878454) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 1130522263658627092) (lf 1859787) (lf 1859787))) (node (node (lf 10182836929063844724740) (lf 3391859) (lf 999920073622405142) (lf 10182836929063844724740)) (node (lf 64325255864341) (lf 2064468) (lf 64325255864341) (lf 64325255864341)) (node (lf 6107619411) (lf 1080966172667314234) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 1022431475360464928) (lf 2007219) (lf 2007219))) (node (node (lf 12684894357) (lf 138550008184839) (lf 990893084097576996) (lf 12684894357)) (node (lf 16711622837) (lf 94564711563308) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 138554572144718) (lf 50033349713947) (lf 50033349713947)) (node (lf 136904835801273) (lf 1022421581634715708) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 188423) (lf 3195173) (lf 990888684440387596) (lf 188423)) (node (lf 15637881001) (lf 119855827943514) (lf 990910678028714046) (lf 15637881001)) (node (lf 97322144410151951708749891) (lf 1008905279020580916) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892579) (lf 1022413881831981068) (lf 1892579) (lf 1892579))) (node (node (lf 7527046280383705464964) (lf 3424597) (lf 1044936278552281108) (lf 7527046280383705464964)) (node (lf 1450033) (lf 139650057355316) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 9371927874227233570870) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 1022424877619511318) (lf 16980484269) (lf 16980484269))) (node (node (lf 7896026202252887867526) (lf 3383707) (lf 1044957169676173338) (lf 7896026202252887867526)) (node (lf 9002857885867424759972) (lf 15033204832) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65427317923927) (lf 1080976068271833164) (lf 65427317923927) (lf 65427317923927)) (node (lf 7852564565) (lf 1022424878559035428) (lf 7852564565) (lf 7852564565))) (node (node (lf 158331889188880) (lf 819754097288069172) (lf 990888686185218086) (lf 158331889188880)) (node (lf 9224227824150620029082) (lf 1144008871808630828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 138553498271828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457101795695841518534718) (lf 127558584074300) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 335897) (lf 3178801) (lf 127558113918988) (lf 335897)) (node (lf 12550758539) (lf 138553901228134) (lf 1044953874765119568) (lf 12550758539)) (node (lf 97926681115941660810297348) (lf 8855419039062914973748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803303) (lf 1022405085873045518) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288604689) (lf 3473755) (lf 6789122477532624715798) (lf 3288604689)) (node (lf 16174686383) (lf 12483067962) (lf 16174686383) (lf 16174686383)) (node (lf 8707854107422429315212) (lf 8265060181606887161914) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 1022418280818081818) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393367) (lf 14362402902) (lf 7969822190140798730272) (lf 12416393367)) (node (lf 105015777091735) (lf 17047715966) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 1144026463994675276) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 1130525563401519142) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013887651) (lf 100064484294710) (lf 7674692308155511570480) (lf 12013887651)) (node (lf 139100906021037) (lf 837765194913890350) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701915) (lf 9371927891819419615318) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162371) (lf 1022431477910601798) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548875) (lf 3162383) (lf 138003609256030) (lf 548875)) (node (lf 88859811120682653817520134) (lf 1117004866700378188) (lf 7674701319752812838968) (lf 88859811120682653817520134)) (node (lf 12819325103) (lf 9371954891426951331886) (lf 12819325103) (lf 12819325103)) (node (lf 53332287299617) (lf 9372063002007264231514) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1006739467) (lf 3277117) (lf 5903633724897170210836) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 119858310889516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646665) (lf 9150422830154240180278) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 1022418280415428628) (lf 811051) (lf 811051))) (node (node (lf 5570256915) (lf 3539303) (lf 990893083158052886) (lf 5570256915)) (node (lf 12282388643) (lf 819278) (lf 12282388643) (lf 12282388643)) (node (lf 132505178579145) (lf 9150548933142830039098) (lf 132505178579145) (lf 132505178579145)) (node (lf 958515) (lf 1130494776672829472) (lf 958515) (lf 958515))) (node (node (lf 120409073868939) (lf 837764097616855084) (lf 999920074293493792) (lf 120409073868939)) (node (lf 94300641405253634983526424) (lf 918828887621337132) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103972048137830297584074776) (lf 1080983764853276750) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130745) (lf 1130512370469748792) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1597603) (lf 3293463) (lf 6051252709085342334988) (lf 1597603)) (node (lf 3288670245) (lf 136348368306260) (lf 8191291220809935880252) (lf 3288670245)) (node (lf 12685090993) (lf 837768493448773684) (lf 12685090993) (lf 12685090993)) (node (lf 15101305041) (lf 1144052860461236344) (lf 15101305041) (lf 15101305041))) (node (node (lf 42334217707533) (lf 3293511) (lf 7674584206371291693076) (lf 42334217707533)) (node (lf 131403519221927) (lf 16912859182) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638143177) (lf 1008906378532257846) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 1130525562193559572) (lf 1663147) (lf 1663147))) (node (node (lf 10268876947) (lf 3539315) (lf 7969714100451206758426) (lf 10268876947)) (node (lf 93091568025196665124454420) (lf 14362116182) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569923) (lf 9372026955618059157562) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 124809335013408) (lf 2023603) (lf 2023603))) (node (node (lf 14832607393) (lf 810743599364210734) (lf 7231970443788607258660) (lf 14832607393)) (node (lf 9150418326558640242840) (lf 1144008871808499756) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12765696388194831515674) (lf 1008923970718318676) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007675) (lf 891816086956720188) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1237127) (lf 3162407) (lf 7010609501709550452748) (lf 1237127)) (node (lf 3020251171) (lf 1144034161180262490) (lf 127558114328638) (lf 3020251171)) (node (lf 13624729795) (lf 1008905279020630068) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426148) (lf 1130506869958737932) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 783705509597364358) (lf 3424599) (lf 990895282047123476) (lf 783705509597364358)) (node (lf 62125695688721) (lf 12214501430) (lf 62125695688721) (lf 62125695688721)) (node (lf 12249124496039062568972) (lf 1116992771199893558) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211023) (lf 972859989528608790) (lf 7584211023) (lf 7584211023))) (node (node (lf 1677910037) (lf 3506559) (lf 1044925284241145888) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 139653010145376) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 1135024767532449868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712114357) (lf 1130525563267301412) (lf 16712114357) (lf 16712114357))) (node (node (lf 1297089471455625232) (lf 98961684070407) (lf 990893084231794726) (lf 1297089471455625232)) (node (lf 1548349) (lf 9372062976718496792620) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 136347495727188) (lf 15101305051) (lf 15101305051)) (node (lf 2089213) (lf 1022435875420307518) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1187975) (lf 3309873) (lf 6493974567954688507918) (lf 1187975)) (node (lf 26941055082509) (lf 138554572316784) (lf 1044957173836922968) (lf 26941055082509)) (node (lf 112163609419908) (lf 8855446060660679245876) (lf 112163609419908) (lf 112163609419908)) (node (lf 136905372803273) (lf 846754801915494414) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10805715087) (lf 3375457) (lf 7969714098252183502870) (lf 10805715087)) (node (lf 16174686377) (lf 16912957498) (lf 16174686377) (lf 16174686377)) (node (lf 61029271347279) (lf 9371864826031473524794) (lf 61029271347279) (lf 61029271347279)) (node (lf 1657386792662171696) (lf 1130506870898262042) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14563877013) (lf 1089636) (lf 7674692299359418548256) (lf 14563877013)) (node (lf 100617327796375) (lf 9371729710346070769708) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 9372026965513663807564) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 846773493613166640) (lf 16712130775) (lf 16712130775))) (node (node (lf 88253503491431971867082756) (lf 138550680002614) (lf 7674701315354766327856) (lf 88253503491431971867082756)) (node (lf 16980091061) (lf 9150503890549486485550) (lf 16980091061) (lf 16980091061)) (node (lf 52232909938767) (lf 1144031961552814166) (lf 52232909938767) (lf 52232909938767)) (node (lf 3416479) (lf 1130525565549002822) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 5903597691702104670220) (lf 1138821)) (node (lf 127005338427555) (lf 139647037456462) (lf 1044943977549709368) (lf 127005338427555)) (node (lf 105015911309487) (lf 8855473078959908634670) (lf 105015911309487) (lf 105015911309487)) (node (lf 12986944728738332016672) (lf 8855473106447699329120) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 5033385995) (lf 3547567) (lf 990876590349172756) (lf 5033385995)) (node (lf 8707709976289488437388) (lf 136350985551916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416069) (lf 8043699250522946633782) (lf 5436416069) (lf 5436416069)) (node (lf 1941731) (lf 1022421578950361108) (lf 1941731) (lf 1941731))) (node (node (lf 14161191059) (lf 3506539) (lf 8191201127926667378710) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 2064462) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229187940496) (lf 981886980059775034) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 811091) (lf 1130504672277626912) (lf 811091) (lf 811091))) (node (node (lf 14832378011) (lf 981879285692973100) (lf 6789194542823244169252) (lf 14832378011)) (node (lf 101717107974297) (lf 1135019267826745388) (lf 101717107974297) (lf 101717107974297)) (node (lf 136903762043033) (lf 123152013983822) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712114393) (lf 1130522266074546232) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 303109) (lf 3244315) (lf 7969714092754625363980) (lf 303109)) (node (lf 11879653543) (lf 139646903238740) (lf 1044953873422942268) (lf 11879653543)) (node (lf 1548449) (lf 918833285265195060) (lf 1548449) (lf 1548449)) (node (lf 15101272225) (lf 1022395190134030348) (lf 15101272225) (lf 15101272225))) (node (node (lf 9887797121270128132100) (lf 3490125) (lf 1044925283435839508) (lf 9887797121270128132100)) (node (lf 105015105872015) (lf 112162266251316) (lf 105015105872015) (lf 105015105872015)) (node (lf 5167996939) (lf 8043744286519220420662) (lf 5167996939) (lf 5167996939)) (node (lf 7584194637) (lf 1022405086409916438) (lf 7584194637) (lf 7584194637))) (node (node (lf 10256632912558071889926) (lf 3424633) (lf 8191147086930162090010) (lf 10256632912558071889926)) (node (lf 103916265447589) (lf 16913186902) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369429) (lf 981896874993238092) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859795) (lf 127558583844896) (lf 1859795) (lf 1859795))) (node (node (lf 14832607373) (lf 95666437914670) (lf 8191201135623248773156) (lf 14832607373)) (node (lf 34638710399003) (lf 8265123224305089069100) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350171) (lf 1008926169741606996) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056379) (lf 972880880249536572) (lf 2056379) (lf 2056379)))) (node (node (node (lf 139271) (lf 3309863) (lf 8191201122429109239820) (lf 139271)) (node (lf 11745468587) (lf 1144037459110920199) (lf 990910678431367236) (lf 11745468587)) (node (lf 1613893) (lf 138550545383476) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 1022431474018287628) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1187857) (lf 3211609) (lf 1044949472692011028) (lf 1187857)) (node (lf 11216124826914795126800) (lf 131953610063926) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912724033677) (lf 1135033562149208118) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 1022439171270885398) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214797333) (lf 12214902838) (lf 8191102054232423186464) (lf 2214797333)) (node (lf 34638441930775) (lf 17046683748) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441748167) (lf 9150566957436944203852) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523817079) (lf 846767996055027750) (lf 8523817079) (lf 8523817079))) (node (node (lf 1843361) (lf 98964972798004) (lf 990896382766727206) (lf 1843361)) (node (lf 173726931255340) (lf 8855247898978539700270) (lf 173726931255340) (lf 173726931255340)) (node (lf 139103322218701) (lf 138554572144724) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980582625) (lf 127558584090686) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 1187973) (lf 3522871) (lf 990883187016384526) (lf 1187973)) (node (lf 90673421184014633310388236) (lf 1144046255808168048) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 98530627489893313900199942) (lf 1116991671688265780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992019110232232) (lf 1022425976594284558) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11879456909) (lf 3490145) (lf 7674584207470803320854) (lf 11879456909)) (node (lf 3691421747) (lf 117661435084876) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 1080966172667134010) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194289) (lf 1022431474957811738) (lf 16175194289) (lf 16175194289))) (node (node (lf 7969822190145161576596) (lf 16107217008) (lf 7674701306558673305632) (lf 7969822190145161576596)) (node (lf 7010591510958326464662) (lf 8486313016404165951532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 117653516222542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 1022425978875985968) (lf 17114783927) (lf 17114783927))) (node (node (lf 99517413499043) (lf 102263507681338) (lf 1044943977012838448) (lf 99517413499043)) (node (lf 12685058221) (lf 1144009971320078382) (lf 12685058221) (lf 12685058221)) (node (lf 12913288357932668993614) (lf 1144052858179534934) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3178761) (lf 124809335406672) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3227925) (lf 5903624713299868942348) (lf 1204359)) (node (lf 8486285992611741450374) (lf 119852807913479) (lf 999920075904106552) (lf 8486285992611741450374)) (node (lf 12819341489) (lf 9372062977818008420398) (lf 12819341489) (lf 12819341489)) (node (lf 123710025179345) (lf 1144052858850623584) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624254603) (lf 3227973) (lf 7674566191972782178324) (lf 13624254603)) (node (lf 34637904994319) (lf 100067235512366) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027399367) (lf 9371864823832450269238) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 1130512368053829652) (lf 1958115) (lf 1958115))) (node (node (lf 14161240211) (lf 3441009) (lf 8191237156723686408214) (lf 14161240211)) (node (lf 31339638579221) (lf 15033172052) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609772716176) (lf 1008908577824047162) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023669) (lf 1022421579755667488) (lf 2023669) (lf 2023669))) (node (node (lf 12684845197) (lf 1080958477495304236) (lf 7010591500505180471332) (lf 12684845197)) (node (lf 16711622839) (lf 138550008463404) (lf 16711622839) (lf 16711622839)) (node (lf 1117012018962432152) (lf 136347495727182) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641107641) (lf 138003474743352) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1351813) (lf 3244321) (lf 7674584201973245181964) (lf 1351813)) (node (lf 12416524453) (lf 1080981567373705302) (lf 7969930293024530235454) (lf 12416524453)) (node (lf 1450145) (lf 9150503893848021368884) (lf 1450145) (lf 1450145)) (node (lf 827491) (lf 1022405085738827788) (lf 827491) (lf 827491))) (node (node (lf 112711552835723) (lf 3293521) (lf 7231952420594004721684) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 12080414772) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698520779) (lf 8265123229802647207990) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 1022418280549646358) (lf 7315497005) (lf 7315497005))) (node (node (lf 118209782161559) (lf 3187075) (lf 1044949473094664218) (lf 118209782161559)) (node (lf 134702591025301) (lf 131956025983066) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308436063486623764) (lf 138552155947084) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007157) (lf 1022418281489170468) (lf 2007157) (lf 2007157))) (node (node (lf 990895282853200012) (lf 138550142418951) (lf 1044942876695887908) (lf 990895282853200012)) (node (lf 94905178124558541550665770) (lf 8855446056262632734764) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245001371) (lf 1144034160575987796) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529118) (lf 138003474776124) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 204805) (lf 3457325) (lf 990906276626694156) (lf 204805)) (node (lf 11745452195) (lf 131950321729636) (lf 8191327255104513048646) (lf 11745452195)) (node (lf 55531042054213) (lf 1135024765921837108) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394310) (lf 1022439170599796748) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435957263) (lf 3342681) (lf 1044957169273520148) (lf 5435957263)) (node (lf 97318524526737) (lf 112162668904506) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854109071898132676) (lf 9372062982216054931510) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194343) (lf 1022405086678351898) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972959257) (lf 1105998) (lf 8191147090228696973344) (lf 5972959257)) (node (lf 93696104730988573316399126) (lf 16913399920) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881943) (lf 8855446073854818779212) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 1022425978204897318) (lf 8523800679) (lf 8523800679))) (node (node (lf 11476967587) (lf 138550545784884) (lf 990893084902883376) (lf 11476967587)) (node (lf 16980091067) (lf 9150404811357684154414) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520908) (lf 139654889193556) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2040049) (lf 1022435875822960708) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1253521) (lf 3309881) (lf 7010609502809062080526) (lf 1253521)) (node (lf 103915728511141) (lf 1144050653854679160) (lf 103915728511141) (lf 103915728511141)) (node (lf 127007083520195) (lf 1135039059573211188) (lf 127007083520195) (lf 127007083520195)) (node (lf 893027) (lf 127558583697422) (lf 893027) (lf 893027))) (node (node (lf 14027202705) (lf 3424613) (lf 8191102048734865047574) (lf 14027202705)) (node (lf 3691405347) (lf 131955086458956) (lf 3691405347) (lf 3691405347)) (node (lf 62127843434569) (lf 963872580610719802) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177905) (lf 124809334964250) (lf 16175177905) (lf 16175177905))) (node (node (lf 1270064576834265106) (lf 2064391) (lf 1044939577892519968) (lf 1270064576834265106)) (node (lf 9076653869361651826838) (lf 9371756731943835041836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 16912121934) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 124809335144496) (lf 2039929) (lf 2039929))) (node (node (lf 810740302977712260) (lf 138550948438074) (lf 999920075367235632) (lf 810740302977712260)) (node (lf 1564735) (lf 138550142730286) (lf 1564735) (lf 1564735)) (node (lf 123160269373654) (lf 9371954915616207143002) (lf 123160269373654) (lf 123160269373654)) (node (lf 3293449) (lf 127558584238160) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 548871) (lf 3260685) (lf 1130525566756962392) (lf 548871)) (node (lf 56628540203047) (lf 1008918473160097799) (lf 7969840217733447778360) (lf 56628540203047)) (node (lf 1432179320012849198) (lf 9150566940944269787182) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332690018385) (lf 9371981937213971415130) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1646761) (lf 3522875) (lf 8191327224318187470862) (lf 1646761)) (node (lf 130303739076749) (lf 100067101294636) (lf 130303739076749) (lf 130303739076749)) (node (lf 8486466154191170060422) (lf 7527109351664846848054) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 1022407285298987028) (lf 909387) (lf 909387))) (node (node (lf 5570207763) (lf 3408231) (lf 1044931880639922198) (lf 5570207763)) (node (lf 12148170915) (lf 14362001486) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192721) (lf 1144016568389894202) (lf 62128917192721) (lf 62128917192721)) (node (lf 8892402629997261095088) (lf 1022407286104293408) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14698111115) (lf 810742499852582956) (lf 1044949473497317408) (lf 14698111115)) (node (lf 66524279136297) (lf 7527109346167288709164) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769369) (lf 1144031961552699470) (lf 66526963769369) (lf 66526963769369)) (node (lf 1693419988130136120) (lf 1022420481854636088) (lf 1693419988130136120) (lf 1693419988130136120)))) (node (node (node (lf 1597579) (lf 3211543) (lf 7305604284502109274124) (lf 1597579)) (node (lf 2751782949) (lf 131948912214021) (lf 1044942878306500668) (lf 2751782949)) (node (lf 1564857) (lf 7527109350565335220276) (lf 1564857) (lf 1564857)) (node (lf 123709890961617) (lf 139654889193572) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624369291) (lf 3211591) (lf 6936714443421567451156) (lf 13624369291)) (node (lf 97318524510351) (lf 123156980039726) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638012101) (lf 1116992771199713334) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 124809334915092) (lf 1859755) (lf 1859755))) (node (node (lf 10182981044251920580612) (lf 3424627) (lf 127558114000918) (lf 10182981044251920580612)) (node (lf 33538661720085) (lf 17046683732) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698602707) (lf 1116994970223149114) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 1130517866417356832) (lf 2056439) (lf 2056439))) (node (node (lf 14832378005) (lf 1144008872278605868) (lf 8191183121224739258404) (lf 14832378005)) (node (lf 136901614280873) (lf 1080958476085788716) (lf 136901614280873) (lf 136901614280873)) (node (lf 12765696389844703002698) (lf 138555109081166) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9187586568371679461560) (lf 882808887701962812) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 319495) (lf 3227941) (lf 8191147079233580695564) (lf 319495)) (node (lf 8560118009301034123428) (lf 1080983766262743130) (lf 8191327250706466537534) (lf 8560118009301034123428)) (node (lf 13356277955) (lf 1080962874132250676) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 1022418279878557708) (lf 1859779) (lf 1859779))) (node (node (lf 9961448974183116652550) (lf 3473749) (lf 7010609506107596963860) (lf 9961448974183116652550)) (node (lf 26941189365801) (lf 102266795671606) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535388872717) (lf 1008906378800791606) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 1022425977131155478) (lf 15906480301) (lf 15906480301))) (node (node (lf 963870386017198214) (lf 3408255) (lf 7674584212968361459744) (lf 963870386017198214)) (node (lf 9002857885867424759956) (lf 131956428636256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775720983) (lf 1117004865827668044) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852564533) (lf 1022431475628900388) (lf 7852564533) (lf 7852564533))) (node (node (lf 1297089471455625232) (lf 837768495663366196) (lf 8191147093527231856678) (lf 1297089471455625232)) (node (lf 9224227824150619963546) (lf 9371981911925203976236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224362949183415074970) (lf 1144037459110920276) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114718431) (lf 1022424880303865918) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 598041) (lf 3211569) (lf 1044957168736649228) (lf 598041)) (node (lf 6862972516324592599178) (lf 1144040758115811430) (lf 999920077514719312) (lf 6862972516324592599178)) (node (lf 918844288368394372) (lf 9150566944242804670516) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789404873) (lf 1022408384407977998) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5436088337) (lf 3490139) (lf 7010483406417541988374) (lf 5436088337)) (node (lf 11879686313) (lf 126456320278586) (lf 11879686313) (lf 11879686313)) (node (lf 8707854109071898083468) (lf 918836585276473402) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 1130504671874973722) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563877015) (lf 14630838362) (lf 990893083829141536) (lf 14563877015)) (node (lf 101717107859607) (lf 6715398563727063498796) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 9150621000632472748108) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 127558583894054) (lf 7986667575) (lf 7986667575))) (node (node (lf 8338730055520019054755) (lf 100064484425782) (lf 7969840213335401267248) (lf 8338730055520019054755)) (node (lf 16980091067) (lf 9150422825756193669166) (lf 16980091067) (lf 16980091067)) (node (lf 53332690001999) (lf 1008923970986836054) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195139) (lf 1022435875957178438) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286739) (lf 3211535) (lf 15571116252) (lf 286739)) (node (lf 88859811120685952352403462) (lf 138552155930629) (lf 990896383974686776) (lf 88859811120685952352403462)) (node (lf 17114325179) (lf 1116988373153382446) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457315920) (lf 1080987063388242016) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1812045835) (lf 3309885) (lf 6789077440436839301140) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 123156845821996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899528773) (lf 1135009372893036598) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 846758100450377748) (lf 614443) (lf 614443))) (node (node (lf 10134659219) (lf 3359083) (lf 8191183113528157863958) (lf 10134659219)) (node (lf 12282388627) (lf 15435874382) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 1135024766324490298) (lf 132506252353737) (lf 132506252353737)) (node (lf 974947) (lf 1022413883174158368) (lf 974947) (lf 974947))) (node (node (lf 981886983751221386) (lf 918828890909671468) (lf 127558114082848) (lf 981886983751221386)) (node (lf 11511308765289750265880) (lf 8265060173910305767468) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297449857048) (lf 1117012562409111630) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905775456473) (lf 1022431476971077688) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 6493974566855176880140) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 136348502523988) (lf 1044949475376365628) (lf 3825541157)) (node (lf 1548473) (lf 8855274923874838855732) (lf 1548473) (lf 1548473)) (node (lf 15101304993) (lf 138001326563388) (lf 15101304993) (lf 15101304993))) (node (node (lf 9887652990688889487364) (lf 3342663) (lf 7969732111551181389844) (lf 9887652990688889487364)) (node (lf 105015240155279) (lf 139649654702126) (lf 105015240155279) (lf 105015240155279)) (node (lf 1663051) (lf 100062269702198) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 127558583746580) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12147925139) (lf 3252619) (lf 8191075029336124031002) (lf 12147925139)) (node (lf 101716973740197) (lf 126458199326806) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569875) (lf 1135043458022441018) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 138003474546720) (lf 2056419) (lf 2056419))) (node (node (lf 12684796045) (lf 819750798618968110) (lf 7674692301558441803812) (lf 12684796045)) (node (lf 1531963) (lf 8043744281021662281772) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 117654455763028) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072827) (lf 936852083230507068) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1368199) (lf 3211559) (lf 7231970430594467725324) (lf 1368199)) (node (lf 3959791659) (lf 123154228609120) (lf 990906280384790596) (lf 3959791659)) (node (lf 14161600707) (lf 98962758074420) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 1022421578413490188) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 79174434898054) (lf 3473751) (lf 1044938477575569428) (lf 79174434898054)) (node (lf 62125695672361) (lf 119858981978166) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510062301387) (lf 138550679732278) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584210991) (lf 1022435872735952918) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797335) (lf 3539327) (lf 6789149504627947126816) (lf 2214797335)) (node (lf 1499191) (lf 16107044964) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 8265123241897275113548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 127558583877668) (lf 16980549813) (lf 16980549813))) (node (node (lf 1297089471455625232) (lf 981883683739484212) (lf 1044936279760240678) (lf 1297089471455625232)) (node (lf 33539064504365) (lf 1144052855360962604) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766861) (lf 16912253012) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089209) (lf 124809335259198) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1253511) (lf 3424565) (lf 7674566188674247294990) (lf 1253511)) (node (lf 33538393350157) (lf 138554572333168) (lf 127558248792158) (lf 33538393350157)) (node (lf 1630279) (lf 1135030263480057908) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 1022420479036063758) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11879456911) (lf 3408225) (lf 990879889018322966) (lf 11879456911)) (node (lf 16174686353) (lf 139650460008506) (lf 16174686353) (lf 16174686353)) (node (lf 52232238784527) (lf 102260219166778) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510795824) (lf 1022421579353014298) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416458905) (lf 1106020) (lf 7969840204539308245024) (lf 12416458905)) (node (lf 105015642742935) (lf 7527082324569524437036) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 1135043459230400588) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130743) (lf 1022420481317765168) (lf 16712130743) (lf 16712130743))) (node (node (lf 88255274378863047984037892) (lf 1144014369836744758) (lf 990896383437815856) (lf 88255274378863047984037892)) (node (lf 1548461) (lf 1135019267960963118) (lf 1548461) (lf 1548461)) (node (lf 69825364451415) (lf 1135033564296691798) (lf 69825364451415) (lf 69825364451415)) (node (lf 3514795) (lf 127558584156230) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 6493893502061884063756) (lf 1204357)) (node (lf 127005875298467) (lf 117656804573268) (lf 990906279579484216) (lf 127005875298467)) (node (lf 140200551866543) (lf 9150620984139798331438) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025212121) (lf 1135039062526001248) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 9597722763) (lf 3490115) (lf 8191048004439824875540) (lf 9597722763)) (node (lf 1433647) (lf 16912842796) (lf 1433647) (lf 1433647)) (node (lf 5973286981) (lf 918834386253217846) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 1130507970007253012) (lf 2056429) (lf 2056429))) (node (node (lf 10403111059) (lf 3285391) (lf 7674701301061115166742) (lf 10403111059)) (node (lf 1482805) (lf 17046683726) (lf 1482805) (lf 1482805)) (node (lf 1080978823225868432) (lf 8855419042361449857082) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 811059) (lf 846764697520144416) (lf 811059) (lf 811059))) (node (node (lf 10403094669) (lf 1008900880973791239) (lf 8191147092427720228900) (lf 10403094669)) (node (lf 136901614297269) (lf 9371864818334892130348) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117015867454570696) (lf 1080987063388209230) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712114361) (lf 120958627897400) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 565253) (lf 3277083) (lf 990879888347234316) (lf 565253)) (node (lf 12416524455) (lf 139647037456468) (lf 999920076172542012) (lf 12416524455)) (node (lf 12416589985) (lf 918833285667848244) (lf 12416589985) (lf 12416589985)) (node (lf 15101206689) (lf 1022398488668962828) (lf 15101206689) (lf 15101206689))) (node (node (lf 9887797121270329483268) (lf 3457359) (lf 990888684977258516) (lf 9887797121270329483268)) (node (lf 131403384938639) (lf 12080283700) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107553867) (lf 963870382527004726) (lf 6107553867) (lf 6107553867)) (node (lf 7584194605) (lf 1130491477466808342) (lf 7584194605) (lf 7584194605))) (node (node (lf 10256777027746147745798) (lf 3449251) (lf 990893083426488346) (lf 10256777027746147745798)) (node (lf 103916265447573) (lf 139652339056726) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 1008918473160114252) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 138004279853088) (lf 1859763) (lf 1859763))) (node (node (lf 846764701211852940) (lf 1080959577006932014) (lf 1044938478649311268) (lf 846764701211852940)) (node (lf 34638576115755) (lf 9150566939844758159404) (lf 34638576115755) (lf 34638576115755)) (node (lf 121510733439131) (lf 119853479051348) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980353213) (lf 1022435875286089788) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 204807) (lf 3326247) (lf 1044938477038698508) (lf 204807)) (node (lf 11611234467) (lf 1144037459715145824) (lf 1044953873959813188) (lf 11611234467)) (node (lf 55531042021443) (lf 1144013269855010868) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777063) (lf 1130517865075179532) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1140973581) (lf 3227993) (lf 990910675210141716) (lf 1140973581)) (node (lf 11216124826914795094032) (lf 136351656640566) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510062301325) (lf 9371981917422762115126) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735119) (lf 1130525562327777302) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825410069) (lf 12483338298) (lf 7674638256163890004000) (lf 3825410069)) (node (lf 31339772698647) (lf 136354877866086) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 1135026966555738188) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 1022420480646676518) (lf 8121147495) (lf 8121147495))) (node (node (lf 2617548835) (lf 1080962875541815348) (lf 999920074696146982) (lf 2617548835)) (node (lf 12685107381) (lf 9371756733043346669614) (lf 12685107381) (lf 12685107381)) (node (lf 15101305037) (lf 1144046255204073556) (lf 15101305037) (lf 15101305037)) (node (lf 2072825) (lf 138004280098878) (lf 2072825) (lf 2072825)))) (node (node (node (lf 1253509) (lf 3211577) (lf 8191102044336818536462) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 138555109187704) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217821732469624815622) (lf 138550545514548) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129196200) (lf 1022431474152505358) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14026940557) (lf 3514795) (lf 8191093041535610290198) (lf 14026940557)) (node (lf 3959857203) (lf 119860458373196) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 1116994970222968890) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 1130517866014703642) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269787) (lf 16644087928) (lf 7969849211738563002400) (lf 1269787)) (node (lf 9076653869361651925158) (lf 8855247897879028072492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 123151745450062) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 1130512369932877872) (lf 16577781975) (lf 16577781975))) (node (node (lf 99517413531813) (lf 1080966174076698682) (lf 990906279042613296) (lf 99517413531813)) (node (lf 139100905971885) (lf 963865983540953134) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025195735) (lf 1008926170010091610) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211529) (lf 138003474939984) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 6051198665889813790732) (lf 1335431)) (node (lf 8486322021408760414342) (lf 123154228576340) (lf 127558114279480) (lf 8486322021408760414342)) (node (lf 12819341473) (lf 1144052855495180334) (lf 12819341473) (lf 12819341473)) (node (lf 15101321433) (lf 138553900974180) (lf 15101321433) (lf 15101321433))) (node (node (lf 10403045515) (lf 3260741) (lf 7969714097152671875092) (lf 10403045515)) (node (lf 34637770711055) (lf 102266258800686) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564270279) (lf 100061195911222) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 1022431474555158548) (lf 2056431) (lf 2056431))) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 8191246163922941165590) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 819284) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 8855446063959214129210) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 1130507970812559392) (lf 2056437) (lf 2056437))) (node (node (lf 14832328845) (lf 1116987274514333740) (lf 7231952429390097743908) (lf 14832328845)) (node (lf 136901614297257) (lf 1144008871808450604) (lf 136901614297257) (lf 136901614297257)) (node (lf 9150593986187843141784) (lf 16912253006) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712016089) (lf 1130525564609478712) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1613957) (lf 3277089) (lf 8191093036038052151308) (lf 1613957)) (node (lf 15637749925) (lf 1117010364392734806) (lf 990906279982137406) (lf 15637749925)) (node (lf 855787295642878112) (lf 1135019268363616308) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 843875) (lf 1130491476795719692) (lf 843875) (lf 843875))) (node (node (lf 11611021453) (lf 3342673) (lf 7674674278363839266836) (lf 11611021453)) (node (lf 8781505959783715651726) (lf 131953475846196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980235) (lf 981884781036519478) (lf 13758980235) (lf 13758980235)) (node (lf 16175177933) (lf 846759199962005526) (lf 16175177933) (lf 16175177933))) (node (node (lf 118209782145171) (lf 3219847) (lf 1044953871141240858) (lf 118209782145171)) (node (lf 103915996881045) (lf 136354072559706) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308434414017740820) (lf 1144026463994495052) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131109) (lf 846766896543399972) (lf 8121131109) (lf 8121131109))) (node (node (lf 990895282450497676) (lf 1144009971790233646) (lf 990910676283883556) (lf 990895282450497676)) (node (lf 94905178115550791936065562) (lf 1135030262943186988) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 120410684874907) (lf 123152013983828) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902529086) (lf 999902478013808700) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 204817) (lf 3522861) (lf 990910674673270796) (lf 204817)) (node (lf 12550791339) (lf 136348368306276) (lf 999920076843630662) (lf 12550791339)) (node (lf 55531042086981) (lf 9371909858729212428340) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 1130525561656688652) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731789) (lf 3359067) (lf 7674539171474529533974) (lf 2214731789)) (node (lf 132503030849709) (lf 12482887738) (lf 132503030849709) (lf 132503030849709)) (node (lf 8117504253868195217548) (lf 1144052856032051254) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734831) (lf 1022407285701640218) (lf 17114734831) (lf 17114734831))) (node (node (lf 5973155865) (lf 1089620) (lf 1044931881311010848) (lf 5973155865)) (node (lf 101717107957927) (lf 139654083887216) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 9371954907919625748556) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 1022431475763118118) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013838499) (lf 138550545121287) (lf 8191183127821809025072) (lf 12013838499)) (node (lf 12685107381) (lf 1135007173332877358) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 8265123247394833252438) (lf 1826911) (lf 1826911)) (node (lf 2040033) (lf 124809335308356) (lf 2040033) (lf 2040033)))) (node (node (node (lf 1384593) (lf 3359035) (lf 990896381156114446) (lf 1384593)) (node (lf 97318390243469) (lf 139654889193477) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023060679) (lf 9372026952319524274228) (lf 127008023060679) (lf 127008023060679)) (node (lf 893003) (lf 1022401787740766228) (lf 893003) (lf 893003))) (node (node (lf 1204243) (lf 3457381) (lf 6789194535126662774806) (lf 1204243)) (node (lf 3691405331) (lf 136353133035596) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192783) (lf 1008908577555513402) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175145169) (lf 138003474497562) (lf 16175145169) (lf 16175145169))) (node (node (lf 1270064576834265098) (lf 2064519) (lf 990899680899006496) (lf 1270064576834265098)) (node (lf 9076653868811560468630) (lf 6863008545114027376684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 139646433132622) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988264583256) (lf 1022439173015715888) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 810742502000967812) (lf 138550947823623) (lf 1044957171152568368) (lf 810742502000967812)) (node (lf 34638576148527) (lf 1144009971320127534) (lf 34638576148527) (lf 34638576148527)) (node (lf 1144037465621479638) (lf 1117012562409193562) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326217) (lf 138004280246352) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p32592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aba9d0c06b024a206c3fb444f890e191c227873aa73f1a9c13282630e764e76294852b005d4e6e353939aa567056401b92b2a7371a9405492fca73307040dd809901894e5e3688652a72b03c49c9444d889a12129c9c0a3019d4e46025804f0579199632282190cc937ee35d81eb04e537be3ae875f1bdd36666cc8d918bd617946c84d999b3217c46fd523b893e1294229514ba296428c1919168803f01c400f81fca103420492084eb24754e3e026804f06fd4e361d28342a717250c47c53898c7e1b543b282070ca54e1e0ab92dc90bb248442e5375896e49e2332c6650ed64dd245bc921116d4e162f787bca56714e49595383862a1cea9c0c7ad04a20ffc1de48ff807600f418283df06950ca6194887191fe2484438537f91fa24dc42d537d90c22212493c9370a3e249a9bdc1eb1e814de61138f66a6cf4d9c035537780d64d9c05b53758dba197a46fc8df128a23b43075373916213229b8c92111fd4dbe41f81cc8ff324bc3fc806aa697142c9a5806aa69b01ac9a681eca6db059404442a9855208729b5c8d3104b24f441249259282249438d47fb8ff601aa9b4c1c726af4d5c41452b38b1e049c46a881b927e206a401c80325660b622c7c4970b1d4d9e9aa87f6a6cb20f40e74d87820204da6c1c7b126ca17b62f685e10bc617946c345ed9b06366c2f68de89b0717bc2f88d82a6cb1ecc3d893651bfa377e6c485f31bbd4d963d987b11b024d8e6f285e71b2536062f485eb1b014d860b38140a6bf0714968d2d110051446288808890e724dc439535d926e249e493871a91af24bc46b535b9072203649e880ca6b3071c46b9357925e20f2467c7630a9a233c3285355927e200a9a9c17101f202229a8c0fb01114d3e401893f104d29165228a4301114d3642287f68ff71fec0938917103d4d2e3fc892f1171211e4978846a69303c4044534782e602229a2c2ef05da02229a1c2df26831b8415f533f8a4e113c241533da65a171c357852f0a5a096c12b802ea6770c4c18884baa5ef1eb420088f48fdb1fb446f48cd926e2332487c6910dd64bdc487533981fa0222443c895110d242e490890aa5cb1eb420092e4a66f1bb416282baa66b14942f085a6a6670f6c0c4931aa6630f6c98d532f8eba1b443de532d8d4a1cd42e3532b81de033a994c56706fd4c9e2538088a60f1ed493a83c924ee0c441899306a64b05e441c8831927a20c2991c83f25af4b5c03552758f6a1ab4131826524e94c8641e8879925e21e2976c30b25d921f6475887c8a9f14942a7531f8d961ef2489c9130d214c163da873906220c4c98285c8a63b1ed42e681890b8a170c356873907954c6e3da825f081a0f1a98cc25f0d5d4c5e25d86aea6271b1c989531584b20f8c989c0c305214c464a288de8f871ea43e1530f8dae1f0a948c7b5252123d63b087c08fdf1fbc47a52d980d64b641c8459b822e05222cbc6cb0ec21ef22b9c597010a166a2b6c5730e5615b23dfc6d90f521d8420287bea61b1ea43ae86d10f7d195631f8654a6171914324821c8fe71fcc487869091cf1fbc473530992822382983c4c3260b130401744bb897e12ec01753038f7a146628c88e0823b029c228811d005d4c061f286c505194bfe4848948a5fb191c324802ea5f71d7c2f987bc9167248445952f99286246297bc94512314bd636592f38f521efa431c3790e7215d23f8c7f110c5242649b8908a5e3092c16482a09223244434848cf9216248446752e18f8a4b8415052ef8d2223944908912a5db1a8c34f840b07854bae175828ca5d30fbc14652e781860a4a972c2fb07794b8e12882fb07811ef63d487bc9163237c4a288b090c3248443052e190c224844a552df821e04ca96ec38f25b701ac96cc87b25af245c3fd52d5861e1cec08d83788caf111c24242ad809e195c156821c869b00f411981db03f90d0e1a1872506994b4e40d92d1927e20ea0bfc5270b8505f60bf800902f94b3e06f81c482270454089873aa59b0c141e152cb82821dec0a152c986060de2938c77924e14b1e39687390ad54b162a9855b0e75457e8af823122d54b0e01d816b01114ac632c84a12561196e322865b0d5d4b060ed81faa57f4aec35787b3031d4af611a823305194aee3da82590d5d4ab612a92aca563013c95852b984620e2a95bc5bd0d5d4ad625e86aea56724fc43352b1843e00b424352af8dfe1472956c6e505794aae02884a1011119e625587a10dfe19e2422c93f10894aa6119804f03b6087a84ac1ab0326068c84a52a7809e08d411048a5927a22921d4c3a907560222952c4ab01114a8e45a86910fde2452950c5210af2153243fc94510fd4a7e3d482fb0ec20f0494187bea53b4a1430747ed928a23b228cc7ed128d144e28980810a314a6e27c84b1099549ce93985c8a5331ed412c83d9078d4a5e36283f105214a0631e87470d764a0294ac30506954a4e2bc860ea5230f141e387250d361ee2947c829125e2042946c7b3097a171a945c7a90dae12dc3de87110b4d4a263d786c3097a1ee439185c6a50f0e941a35285928623b2941c94711032504440528183d6193a93fc4f90c1d49f63da83db078549ee2bf83850f0524464a08910a4f31eac29185a6928725144a152778b8e1ce41e452758b8e49ce296852f005d49c632286e50432198a339c7750f9519c633880870ce5) (ReplayFast.packedGroup 6 0x518e07680d0a8c30494a2fc81b104d517616280ab0521516e36c87c4a8b30f74a2bc30b08160f12a2ac6b92869514e403881ea8a3105412f83caa89f12cc266544d8eaa1f021bfc21906fd512e08b8142926b1b6449a54498616102c1e1544783d21932a22c1eb0e8e1932a21c3d928015106186821ca87f0c0c1cb8344a87b0954148543b84aa0afaa1cc0df016d50de29185a8a86b117c3275433987613e4623543187be508aa17c305273e4b3245ec86d117950b69cf83c8a8571ddc39d54298d16169aa13c097005d1dae3b58662982b1b6460a541f881a507aa12c1610281508e18283c4a84309941e3541f84be4fcaa0ec0c30d8e506e12a82db05215066445881d02494c8e99181c4a82f021c04185a0a50f1d3494354158d5a0a42a09c167028d50461828346a78b0f8c9e2540f88521f2aa06c1630281502e40d87f4a81301f42d05407897a4fbaa02c6c507f61ee2a01c8eb1105500612c83c2a7ff12f42e885c6a7fb2314475935d0a7a0c743c153fb8bb61ee29fcc0a101a54fde12c93f2a7eb07d414645cb897a172a9f9c3d725994fc620693bea7df1b1c06184e2a7db1d249ae53eb9286169c34387bca7d3239c2d453e783be07e29f2c18907b64c1a9f1c44709054f8645988c6a7bf1b8c3b886630cba08e433d53dd8472086a9edc11725954f6698485a6a7af1184449806aa7ab232c49853d3924a251a9e8c38106894f3e22f92f0a79b027c06653cb822e4f260b28140a78f05cc2d053c584b20f229e1c3df07914f0615f82c104ba087a9dfc25f07854ef604f80d2a7771fdc43682d6a4f31ae493c52f1a5e224fa9dcc947261224fa9dbc7e7101d4ed604f932aa767027c06742e385c60b8404449178966245a9d8c64b275f14ec9d6c8c912014eae07880d0a75315fc30753a58ab2167a9cbc4b30b4d172e2e585c0a6ef090c33a533d896e169a99ac2e905ce0222978c53b25cf231447152e3822e0502970c74125bb15fc3bf529f8fee21b416c528b8bee149c2e0527988be192a93bc57d0efd49ce12883c09b0f2444483494582b64b724a0c57b0efd24fe2599278927b00c49bb49378f664cf249ac7a925c124be02593a4919f18fc467492d8f6649ca495c7b524ed24a62f8928a9247100494f49218c7e4e5a48fc0451b0d0aa602782a8922f1eac99a49158d9e4bc2482c6c725cd23ee1ff92e291eb1ea447a464b8c7a192a092c0330249194631f865083df00d40f741f1806a07c20f6c03503d9118e01b846288c300dc2304465806e1192059c031016502d601880b4815f00c405740b1806202c205bc031016d04e60228138826f011409b413b808a04ea09ac045026904a60198128818f010c06340c980860322065c0430195082e023820a841b011c1064209808e0822107c047041d04ae019812a824f00cc0934477809211da23ac04908e911e602484788f831ea43e046538c7e194a42cc94110b1230e4a088c291ef250447d47fd928a1ff2465c945120922ee4a288ca8027245c009489f922e227a429c91710a5212648b8848900f245c403486b922e21aa409c917102522ae48b88ba9153245c45547e9925e1fa244ec92f113921464978850905324bc414481d925e207244ac92f115121d644a887490bf225442f444591ee1112468c8f711a1232647b88c8916b23dc45a49139242244a47ec921123d23ae49b893490df24dc43748c5926e2312451c93711f9224e44988a291bb224c46e48bf912622fa457c893115d22464758890911f23ac447486d91d621b242ac8eb10a9212e475884a8fcf24fc3f3489b927e226a419c93f10651f9649e87e491d324f4474484d927a213238dc92d0e35225e495871a8fff24a438d47fd92461c6a348c9150d21111644b844480d71ffc03547f78ffa01aa3fac7f700d51fae3fa806a80271fac00947e98fd2004a3f3c7e700254e9e22f86b90e8a1334055829303d2193a470c947128223842d7530f8f524c3a1dec7ad07790f063d683c0877f1eb41df47c58f521f122d5c7ab0b5516be3d585ae8b4f1eac2d345a98f5616a22d6c7ab0b59193631e864c8c9f18f4327444d80a211329c9c04b272548ee323923aa6c301349b0532b80964caa98ac6c726294cfe028933ea68709549a152cb809a4b2a156c23505594b7e01d92de8caf014432b530184b24c022cdc04d0b354bee36b92fa82ff1ecc0bf52cd8f6a4b32960c23325814ac611c92b08cf3091433c421b809e086a10ec04f0439087e027821e8447013c111448780a2121a245c05109151216028848489070144241448980a212223e5c7b10f9519ce3d886728443013c11041fb807a07ea2e2c7b30b89170e3d985c287971ed41e545c98f6617222e0c7b30b81171e3d985c6a513173c94441e78c92079a229c64708a5034e02580d28cc719143314143809a050a0a2c04d028905260268148828f01340a340d180960342066c04b0199033e02580ce818b00e40624133807604ca0a0c04d0281198632286608cbf191432f465d8c8a19720fcc03d03f1080601e820083fb00f40fe41ff807a07fa233c03f08cd11ae01f846a88d300fc234446d807e11b21e1c7b507850f163da83c4878f1ed41e343c98f6a0f223dcc7af0f714e560259394803f00f400f532d8f664cb2985c04f26151f963f28012a74b033405093a38146)) (q (ReplayFast.packedGroup 6 0xf52af2c6a70e6e19243908291051a5604af2488d9f8a1cdc3248721062e0d141ea9471111a398440395ef81be57b604780aeabd71924a4555e982da1682af3c0e901b639daaf2c34703f93a1eaf28e91063e3a1aaf2c32106463d02744cf5706423a22af1c62d29bd57867d8860d1f6d4d360eb934cabbf131c49e55d9abb21fd2aeec0df01ce3952aedc7f90fea2014a5dc81b2975576640d812aabaf136c23555d5806600dc74c53a180664e82adec7290e6a15ac7418f251e463ca4acf95bd1e61574e19c9584aba33ff430690089ccf011c0218e66ab9f025c06655cd9f0608a47b355cb808e3d9aaccc49f2b315726ae48f291e62181c79255c9ab923fc43048ff8ab9318343059004ab8f3a8c3068e9eab8b05cc24f85a0ab87040c95955c1ab2e20eaadfc29b1cf9546e359951aab7b13a42a18d74ab773a5429c8fc6a6d704dc9b58588ab73203406355b781be023c05795b5a5a2071aad9d4ef1071561632495849dcb3e3c7c584c71c8d39fe7728edf064639faad8c14f026d56be02480451d8d56b6072929eab571ca439a86450c8e12142b855a99e5a569e7fa860d2001569632495a3847e07f29d8c6b908be4ec2ad0c50308be3f6aacfcf210a723ca2acec5e10a4a16a2acdc64708d1566632286470ab2121aacbd355015d565626984a308cd560601d9580ab27128c2345591894603dc26a851cab1f191403980710ce95636322807b00f219d480754df81ee537aac5c34d05754e469c892fcab1303dc28a55878be62c2aac2c23d03f9377e3dd85ed1bbd560e7898f0706463a0a7f5cfeb200a152476a55818222026497e557f8c8a02140418674aafb12ac381957b81fa146aabcc187030600baabbc6cb0eaa4bcaabac7f710fa4ae218ac1e3062955ce0e6883b10360492ab8c237043d52d696594b502814b7e0b092dea7bb076c0fc43118622098c1e151e98cc64f7432e51b58d8e0a4a0c6c18d2841415639f864a8f2f41548da826d23d11e363c687970e7555be382843ea60b06242e89306925b1ce498242658d5a098c132892caa6b117ca9a556d8ec24bcaab5c4bd0b8155a611e8200aacf00a40fe5565902620daab1c9310f0555860b18142a4eb1ce42d885bb24ea0f2aaafc8df267955763f693a8aab717e43e55559aa821baaaabc165028d4c162e484c326094e163af9384aaab16ec98355538ff24d92aa8c3dd2891553e443894f25e555361f48344aa9717dc0bf5549aa2619322e5c5f70b95551e07082d1015e4d544335545aa261dfa328c77f27aa194229ad2f30d120ef2195c86f11d64d7419585350f05550e3c0954191d62472a9fc7770cb954f60f587ff26e21932a9dc9130ffd54e6a3a92f2aa6f4dc447255358c961324a99c8b5120154c618e87fcaa5f08fc100552d894e11b2a95c2f50ff954a623992fb0be6252c45b84f2aa4f0c0c39d55258d961ad4a91c5030dd5548612783bcaa3f0b14376551d83b6086aa8dc6cb0eaa5414979551988aa13929e8c94b12924dc4475864d0f0207a49e855178e5a0d12a86d50d129523de47b891aa46748cc4a455158c9a1e04a89c8f71265511e9b89446aa230c240978346aa1f0a5414881f504b600baa86c8fd0dd9542e39587a6aa134be43de55078a4e4ffaa17c7b5285d541697c86ea90eb4e24103890d10ea0d723ccc11902361e3e3cc878f0e75540e06c81c4aa030c8c0f654ff8236046439d4817915e205aa7ec6e5057552e60b394b8a9f71a4c35084e08ed719d43b5867a89cf139c34c84dea9f30c4413183c8a9ef04941c594f590fa2082a69c48f0882049ca698460a9e7037c01881550256207c40392d7000202c2a78c165046e0d9c1d654ef904a04d2a76c03101c61faaa75c339026553a63d284ad0ced539e457882ea23f0124022911ea9cb1b8c3e542d38fee21b416954e388c2224c40554e181fa1472a6fc4d70a39537607b851aa9b704d40078208a9b3534c09354d78ba2501aa6ac6930d42138a5d8cbb10afe15f45d04bb1975215e45d854d39126208aa4bc103292d5346043807f0a35533e3bc86e50432197aa66c6990d5a0a32a65c6c506fb1d3c3dc437586fa1cb41ba54c98c621472a63c90b0ffd52160759484a98b040409354c383be07f2a60c6270b3152fe11f867aa97b019c031806903da212c41088092977049400480aea95b019c031800b001e52b2a5cc55f028552de1b483610e7552d61b6873aa967212c40454b1900a02baa57c79f0b4152b60579453024d52ae0818126a953206c09354a7820252960938819104a247aa51c1f1294308344268842a93f212c410549d86ae075c106545f824a517c09b549b8dfe146a41ac10902f604dc4148834a933111c2345497811e02bc0bd88311001525604b80eb019d524e39b872906f552463878717291f4bcc94183bca91b09649e283e3060a0c441488293291708ec0fe5489847a07eaa43c76f06ed4c9e01f9326a90b025c06254838a4e15ba919c8eb0f0148a63a287470e7e314a8b7d2332452182c8b754818ffa24c2a3fcfc10c0e3ecaa3ec109026951ee04880c8a8f312647fe5477a8ee320c3a48ddaa8ef1d043a18c56a8eb23ac4a4547383ae07b2a38c27f03f551be75783271e9d51b623484dca8d700fc01c84e0a8d31f0c9428612a8cf09641e3545186165142a32c163028d) (ReplayFast.packedGroup 6 0x1f12b71c7790cc55b8625685a0a65349c410c9328a68f09049a356df847607e2b6ec56102895b6e24c80e90fd55b6636187b8adaf129c33b56d583ae07ba9d1c261056e4e8ab69c0f127655b4601b889d0ff2001c23056cf81de4f32a5ed2d1259d52b6a5694bcad9b0c8c09553dfa7be19c2435c86b107d5b2e3b68574ad3303dcb4c52a584864a92b64c0a7014a1abab63c4c52cd95b1607e82430e060bc2b61c0fb0a395b06183802e888f111caca56bf81e21452b5ec6bf0d5d4d460b19350ad77176c1be52bba78a4aecb5cc18503024bf2497c0ef125d5ade25884c8aa9b0c0caa642c1893a121215cc2c10d460ae2b5ad4430d8a1c943dc52cda59a1d3c34d87b8ad67253c3e156b18b8a171c2938602ad5f0c2c2059442ad4f058cb5381430a5e170226fd49909bd5ab618593bead571acc3254615a63e4a1430a56a981da4ecab53c1632c4e512c2e356a58a4e17e42e056a387264b2292ec2511245421e843926309d64972b50c495088213a4b2b54c5829a5312b4fd2cb2c4e1ceab4ec16506ca0502b4dd3552cc95a6626a80c4ad2f023406b80b084f709ec357569589d2598ab49c037092a4b5ab48d5b501615a3e24f8088ac7b0244b1e568d8062039cb26c14f2c995a2e2629664ad130124aa9568781e2033a3c5c7950f1653fab42c08f2ccd5a0e1918390ad03208443e8390acff18ac14ac1710b410a2e145869b05291166046806326aa206c0588459024d59f6a738476a9531de433b458b8b1652a446a567b8cb2087ab3cc6592cef128424256758942121ab39c1b1052159c60b987a5095a1672241c4a1090556cead981c4acdf596c092566d888e126c233566b89aa1452b34c4a50b31599e07184c70161599604780b0acc7124423a5369829e4da409b5661848a0222b2fc08d01ae0322b2ed4ff02854c860e29321071d596e40d883b0389596641d81ceacaf152c23a5655821e050a4c1c23f255526064c189810111594e07096528677005400d8088865f0cec197873aa9774d54a5d565382ae08c41378321071e53dc43b80092b2d59460ab83212572593ea7a812aac9b011499144498892119ab25c4db08cd5926024844127ad4abe255862d255d591e19781fcac8b091433b433d82660cc419e873aac871354236409d82aa52aa04dc09b013a1abab20c4ef019158fe2538468a7bb08cc9ee563d89d603223fdc0330ff558ee04684c7016558e60b3944aac6f00e40798088a99312a4a645635906e201c05854cb87ee532a158c44b08d50a9e15382b10d5d58ce2a4813689a303dc268809d018902d605a94b328e558c6081832302493e961158fa4889b128432c844cac5f059c2ae8142ac5b21f41c5562b805a07f2b14c14f02124da409a56278ac6046c0a15625822e4d82a53c14d294d588e28d85152c431afc272561f838e4b4c09353e389364f8ab0ec7a30ae54a9607e92a4ac3700dc24b92d6ac33024406356178a923b62b0ad2bd05520de410f56139caa183472c56119f9a18347e4560fa0121824808560d813e4bf2b05cef90c1a3bd2446c6a7111958261cb9584ac0f01340279492aabf148caaf56059f1e18347c956039d0e3cf47c383271d19580606c8e769d671234af195fe911b0a4caf5829091173a0c0ac8f2887a71f5c362872107f61ee4353864704d2176c2ec846b11160f4c4468f211d6606c41488e3d27423c9438285129d67222c1fd888d1e321b1439087b91d0658047598317064e0c8478395851e2558063538645033e0a44afd8f34a743131c07180b69d67222c4468e830d8a1c841fd87b90bb6191c2358f210d4e191476e81b7020602e479a86710dfe57ec792828d1e1e1254afa823f01d23c2c33b8047045212b4794815927412236362872107f61ee435381ab087a0a421e9c88b0d8a1c841fd87b90d4e09a4404888f07a63acc14982912bd610f418b888c9d67067c0d58edc87a7201440e888b0d8a1c841fd87b91d6606ac0d88f191d06040c1e98f132be30c840ab812487a73c64404888f04d2109c1e983b51e393aceaf88809111e222c71e843b1d6557c6404888f0d8a0fec35380ab052210e47594edf829a040409a4eb38d8a1a9c1fd8291052657ac18b87210e6e222c3dc8269068e069c446c3d51e31222e36283fb0d4e222c1498eb32bd61c843dc823b1dbe0ce40cd86452bf609a44464fa586a60e2a446c88d1e093b7e39b872108720d1a445c6450d8a1c841fd8eb32bf61ee40cf81b104fe5804322864904d210e416d82e7085208749bc8fa102aa3a1caf8888b1e823e9476f55f19eae3b847d2c1032be1222ea398845108e21dc445838b07aa0d4c7d256018c8a57ec75755ff9fc612547fe5379a6f23d3aafec32728e557ee38086709d671b1439083fb0f72176c323846b0bb21a9caf9864504d20a44146819f017206c475995d58fb219c2a0cc15d02aa3a8a759d5d51f8a50647d08eaf047a3acaa0cc1551d5d3ace32481fd062e57eca0c810302023acaafdc04d25fa03fca0c55f9904257de44783d4abeb1a9caf987350e6e19143248721009e4af410f834d25fa0d1c1b3811eabab1cdc324872107020d1c0fe801f069a021c041822525fa168407f8fc502b657547c18fe31d5e3d9c80480e50642049402384972815573e07595ceabe700f401c8292abe305547439419a832))) (q (q (ReplayFast.packedGroup 6 0x1ab426084c32be600baac6c5d32995311663684fb18894e3e3d9938f0e76191c324932d2b1a55e2be3c5c103421722be2c5270bf21722be1c6ad0b8d5efe3d985270ef65efabe0c03d00760d2abdfc74f2a4d556e3b9955aaf7b1d044519278aeb75bacbad57bba7721f02bdcc77728594c0e981893ea86b117c63553ad8d724eb4a1a57b791ce24fabdac5f126e95ece2e787b8af634d74a14d30928515ebe36c92f2af5b08cc10e5587ab0e2caabd5d2df06f152461a6828aa67b146499e45359106252429a468d8d1a5242bd4cb4d167217c458540b3811a035c05956f78dc25bdabd3c4a50b415e961f3818925115d8e0c4943087bf0f7c9825623897a17449ff932d0a5a14bcbb186aea8d701ec01f803900ea588ca354417860a0f7c20b546182020534a305401ae3247a21f2c3e5280154660559518aabb13fc2f1955d2f215e8e1f396acaf435cf42724713adc212b43894417882e4efaa95c75b2a550e561818131072a0d1abcfc6e30cb95e763ac979ba9022502951d2a32d6d5e6647e88f28de30b1437857978afe1d04baa979326e21c4449c877eaf2b4b142b948df89f2178c46f893eaf271d0422f93af2ea91fb63f6893ea99353242549408af23178c9ba53cf8a464f3abc7c06d005d5e3629793fea8770954a1d9715292a076c147578b897a138abc4c16b02655e1e09f852b023d5e163bd939eaf07586c41f57818b061614aa9577f8d4a1cea703cc0b0432381abbed6c10e7559560989654ae1b1a3438b83bca90713ec92045918b221db4a41462f8c5e186431291708c5f45cc3179236a66f0c34b86821303ba1a84b8a4215842a4cdabbdc039007606e2a85c7232a154f0e18293c2ab7756ec7e657798e4a1cb43d348538efe14cc82a42098412214c4155777810e0872195c75b06555dd625984ca86570bd4195491596ae081c48a57738d921d5c32941e784ba079abb8c5cd0312552a9add35b038d5a4604780df2d215186a308134aedf040c092557382060554ab9576da5a6071abb5c033006e14fabb4c7570f015d9e22a84af01561392bb2c30d2e194e0e015802d27055d8e130825d005d5d863a2975fa6e249e2a1fc74d287d5d76090853ca89f54cca2756d98c7a5b6244bc8c9112d5d6e9608342aeb3149c39d5757861e00ba4a0c74112815d5622f9054aea712bca8c575184320ddab5dc6c32d755d3e93084c720bd25063ac8940ae9b039c9b44713810619ea139c6b70c9a240c451885f123a09cc34486ec86531adc0f595150c9a1c4c194574b8d661baaba4c89110594eb69d6853eae8f13ec37557458d9a1acc22f84fb2e87415447bc8f70dd55d060888132ae7f525496f81b886571d04195573189665cc2b9ec6990d5a0a4ab9dc03d00720a2ab9cd4e50ce15cde0c7811103811b9e37384190ce55cd622f9728a56b1afc95a573381ea0312b98d2ef2e551af635e8912ae5f07d4149492d83ee0d0a132c265125a0f22b92c74508be5c94b95c5232e555cb69b888b3274d54563599514ae5712cc2d657298d66415447b86ecae4f1ff447c5725aa6e193ab91c4a508d15c863a286b30a46117c259864b2a6e16b2b8fc6cf0dd94e660e080f527315ab620a96acae3b1734aa5571b82da04cab8cc051090200bab8bc237043953f697785ac9197232c48c521382ce050a7cdc21929f90dfe3bc837e9f2f3e6c7cb87fc8a63486c8618539242511462288530ae2b0aec99582c2ae274b1cb88d3610ae95b6649993d98f56148c492538584ca24b41e54525a70a14942f793d9128d17562ea96d8a88f1cfc359950d2aee0b144a594470519545e38e9516a7eb095c9fa570fa6e223f4326826b0dd94cde3729336ae1b097410981e6ae171734b84d7072af2170c2e2852f098600bab83c52d09821702b82c4bd01861b1c2725703860a4f12b80c4c1098655e4017812f03755bfea66828b032e171ab7ec25905195bee91995769bb31cfc6ec550d8d961acca869576adf31b9410c9336adef095436086ae890749c424194cea9171d1cb7845cb8a4e172a8dac6c7236a522c1485543aa861bb2b7ac6bb0e8e5bc4a8994448a231014b7894752aed143e2878510aa430bdc1e79520ade70b6c1758bfaade30e143ad8780a85b1ed4a1656ef8952590a22cc15508b1162e0ac858aac93123cb2440b5844e02d219ec16b0679579634a95e4abeb1a54afa561f82aa587aa7bc15729ed4e7e3da939e889f014422752e58ec24b929b4c10926d1540e0ad9502aa531b5ca9454e9848a53a243ac76510e955562d89554a9231a0ca4852f18a464bc29e7c745279d5ba617d96e8aadb1b2cab656cd82ae5b329a8c04d26a155361c9954cad6b0fecb5a563182ae58c2b1ec0dd2c79590606e9640ac67054cb19563b81ba58eaafec2272bf95bb60aa8126aa0308bca8044458c821112b6ec1672db95b5e11f96d6ad770fe4b5d52cd87c24b32b23c23d2c8d5bae0b09654acf708e4b3d564b894a592aa39c22728e541563599054911b1a5444654eb82d653aaa38c23b28e150761f7941c92431d74490491f829a247a154c235055123ee3d688faab73036c16b95b910c95476119951ca933126ca4c554f894a566aa72c77129c9195e24d8656a58300f496052e58802553c97256e9849e10041de56c186125b02b73c4bd0ba21712b72c5ab0a32) (ReplayFast.packedGroup 6 0xff45ddd38f2aed1c6e1dc83fd0a4e1c6c5de8c6d2aee2eec4a383cd07e62204b748bbe98db357c70997451b352eee2938bbd05f60ee41fe957710a638445dd9807285621c25dece171c322ef41f9980718da0f3c195471b8a4e1d6c1dc83fd097a174468e8e151c3a366c38d8e129c2b174425e82fb0eb60ee41fe9655049e601268ece191c2a2ef245ec5a31a46347c69083f30ba622f468e53fb8292166cbc64d4f8d7e51aa5dad7190cc52d162e993e4877305fc1dc8ad0954f1a4ca6a84e50946146a547c06f02650ee6bfc83b88d1b1b0c9fd43b987722d322d6c07d05e10eee98485230b5a1a2c9ec43b996962a9c1dc868d0bb61f642d1875b15f22d1c36583ba8d1b1a34b5a8a8e87732a9c3468b4b07ba0ee4b5a9291031237dc63096f517692a9e3468b4b0eb65d8ca0f96bb28621f640bb8b45154e33244a3930928052d165a28d4f1bf1500eb958af883170c4c0c583c4968b10145534a8f968a2a3cb7a8aba9b2f16842b84cc9880a5eba65ec1892f860f1a346cb4b0d1a1f345a64ca38a425e6a38dc3f305f65d146af96bb25125f8463881770782500ca45468d82fe365c663817f1b2e2d2c1f997f519921c6c65e868d2a7617c46514d4f9a9e5ea42898601290636226cbcd970d962b8c17d871b0eaa1eec3a08b390a465ea4a474d97afea1d0457187550e3637e429182fb0f5a365cbaa542bafee55da707c5272855308625e85cf06321c8c2e0471b82fe1c6c568468d8d661d540bf874110a60c6c1798c210e9e4f42195c38508020bec3aa87ad0a6a1a34195471bafea2b8c200871b070a1d543a096fb168d1c6e571840105f65fd438d88709abb383cb908d5cb00f1d3c20082fb0eaa174cac687b9300a1a6470ac24f2ca9379eabb930d1c2921c6636980318d51c6e571840105f65fd45a5871b2b1a601238dcb4b0e9e0fb4571840105f61d543d68741049e174c3dc86992caa147c2938de70e3624944438947078221c497b565588020bec2e085c70bbe05dcb2a87c0b00b2ef45dd980390a655dabfac7d916955efe12792e49bcf1df42b9863d1f9615ec6f34cf3af6a33cabd9c1672dc1072e1f583468393072402f81ca842b097410a57b1aa56558abcec0db253d1b6e12886daaeab4bdca4789490d064d72aa2d54520a95cc63d6824f0d7b12c435e57218e8249e2b2ad283078154f61039772aa771d5498f542f8e9e0f84a17548f8f561ef44a497b1128d4dfe3a085212f394b6e35982c9288a33969bf8dfa98570b247c1487182ee177c2e243b783d65114438832c86331b0cbd9427388061b64128948e82ff2d2c0bf9731076e2d1413985db15f25c840bb945915c509ceb988b450d660edc2918b4b30061d541f987411856102cb57830b27e24b345478aa7157607aca9e82c92a2a0c641394c2b82fe2b8a18dc6b30eaa1d0418d43b79696600c0bf973107e60edc6158d130ba622f2615d7dd16712e3e164950c917b344c45e8ce52e8a33ca45ec6b30d961d543a096bb0d8630ac3dc87232fd6177c3de831b92962524429937111d6193418d87808773174c59c43b79bee5f7468e417fb0061d543d4834f0e8205fc59c85232e621b2c5a2863d0d664b6c20183b705ee214c9ae93d92a7a0ee43de891d126617c437686eb0efe1e04074858304620b4445e8508876f0d3cc01817f16725cc45a292db0d6618f436585230eaa1ea43a083b710a64d749ec83b90f7a247449985f10dda1bac3bf878101d2057c2c18b8f25710edec01834f02fe2ce4b988b4525b61acc36587a916960edc55d96bb15f14b6e3aa87412aee5beca86951b129625244a38853046203a49b888eb26120bdc82a97550efe125c0af838b2f6a2e3e43d88ab0a110eeebd49302877312cc291953b26ba0eecbfa417fb0061d541a7874102fe0ff4b989577129625249b888eb07722d14b7d950d2a36214c82a877f046203a417b8037092e057c1c589d325b50ee65a585d307e6252447598030eaa1d04a6583032d761d3c1be8b8f0d2a5efc9e889411bcd05fe5a585d330061d54b9886cb07722aec17b9655300a100c5a288530f7a177c4b4896b154e05fcac3580585ee1b2cabb894b10a623f46ad86b52e8e3652b2ac2f70ba60fcc36587550d861ee439197eb0bbe1ef49c7c85316890ee63ec938f2ca90df61fc837c876f1c5c1db83b8971f1adc35a8b8eae632d2c3ec8b4691c74d7447185a69b2f17c46cb52e78a7a4b9c2d348538c7a1d543d48741129625249b888eb10a64d72a9ec7550f5218f4a9e43b987725cc2bcdc7590e825e6ac01d7f9169959561f9830307261d3cac68347068a5954c00d2c106e95ffe1df97fd90fe23e29c7c5270ef6174c181874f271d5fee181839306ed5fe63e68b4aaf3718f4bcd57f7928e2204a9046db8db612c43f957f591c65caabf9c30b07b64fc2bf8d35702755fbe0e78013107d5fb63518290afd71744ab557e98d820a3abf3c21306ed5f960c384c30b9105fe293817f0b825c240c39336afc7084cb8a57cb85d61b049a182552f955f86128824f181a50745e046558da21952befc3ef05b610fabeec18928af0f6ca2b57db91d62502becc5d12e095f5e12a82db1f355f563598912afa706ec0e08099031d5f4639092c1068931166228c38af9f17e43735757861a5d5abe6d49505795f2ea4a8290af93)) (q (ReplayFast.packedGroup 6 0x31ce1c38b5298130e1c6048c6d8e7e1d046e74c09870e31b470083871812355c1c48c73070e2524bde8dba98e7364497b4c098eb60e1c1c4941d181225244758c6d25ba36ea636c38917f30e1c5fc8b2498134bdc66485e51811311e3ad877e988721ac0e24c3b8bd6310a5e1c15326d50d76023804506b92e960ed95a2971b18f435c8bc29433100468f92f28b772d742d2c7e102fd0e261c383af19e62c941c3c5bb171a2fe42f28401143255dc4a388810eb60bec61d8ba5163e546c28294c70e7e1004a8d950d01d255dc4a5937120aa1acc31e89490eb60bec3d696fb26ba0e241c396d110d216945e182d0974b1004a158ba5189e5aec6a14c3baaee30de4a588fd2a492e9639f84012aee251c440894b0d961adca9f4b8d8fb65b9250cc5bb171a179497b894911d62e945fc8a190e7e1f646a296bb2de231425fdc6a109c92fe63ad87410b892e962dd8b8d0bca4bdc4a39309129622cc200875b09665eec9cb871514321ae45d287d9174e2f0c5fd96f304aa4a5c6bc80ab25352f0e3d686d904a2244a5d2c5bb0bca10043ad97bb267a1f646bc4b8d8fb21f6c9564a198fb2372a2ddc5bb17f228645c64a1d9c2234d250cc4012aee252447582fb174a2f0cc018a19143a110a5e1c75b1b6e2f0c3a0927a9787318cb5d8d50974b55dc4a687ef0a06546c6db857f174a183a5c6cbf90b761d6c61b873f178615fc61d8c47070a1e0c49889430fb22e325e1c5bb178530ee2dd875b0fb230ec4a48b8c988f1f6463296bb1aa530eebde8db8986f16ec59d4bf98b761f6c00d8db497ab1f6c0bf4bc38fb236e25d2c5eb1b152e362008cf491071c542d287ad049e1adc4894443880255dc4a5937112921d6c17d87ad0c7a1cfca8696fb2a3641549ae80e907120e1c282844327ad171617d87ad0bca148cbaa45bb865610043ad87db0ba61f642e286c318424a24b5d84bd0bbe16ecb2a92f704920944127894911d6220c5c68bc329065074a238bf8971b006c65148838656171461085df25ee2524475875b0ba64a242dd84bd2caa093c12883190e7a5aec3ec87db255a249c2bf8783070a2ddca0e8bd48b8b1f643ed840111061b2cabb96e5129630ec0bb85c5186e1ac43628b8d174a535458f4c37aaee252447585d306fa30dca458b1e8b8b174c99684012aee252447596e50f5e0cac3ad877d05f61eb41a787410afe600c3c18381070a2af43a7958d06fa544434c85c70b8a147c39c852726ba5e541a281491d9a4b041ab8f6098771004abb89471102252447585d306560bec1e0824f17862e34362958d0f7230dc39e96f097871004abb894911d62e463ad92e091071f644418b20924f1f6459048838fb61f6495685d30f5e0cac200875b0efa0bec3d687410afe220c0bb932d124e1a642e385c50e46147c39c85df2f2a4bdc4a492e526ba04847e5842b0375249e2bf87410ba60cac200875b06fa1ee439185c30bbe4bdc4a488eb0f060e1462348838e82174c200875b18761a6436288830d12093c9798b911aba2f0a441c40105f61eb41e089232caa220c3418926987715fc3a085d3065610043ad837d18da0924344868f049e4bcc4a5894926e222cc4758783070a31cc61d93a716ed31b620082fb0782221c4a78c6cadcb006c58e553fae1e5ba2972c8c50e8215fc29e4e178e7e1dfa61bcc371c32313a636c40118da4bca707c4ff0a0634e261ac5031869311e7078c3b188e385c4a64ca38eb6370c6df8c4d0e7e328a5d2c24f25ca1b2c5904b8d971a38645d254d58e7e5c3aa41cba529162dc299ec6d71bd24cf4a41894aa7734ee43e2533d9bd217c499e54c787821a2434796e4a9071c54b9848fb85f60f0447d946b849e2daaa01c73f271f1ae432652ad8036370a29ac25505190cae19583cd08020bec3ad853511d60fcc95693078e865bc293fc57d0c1d0cae1e683f3065649fa956c3eb07de2dea16fc2550dc20b7c15d527f849e4b9436b8d7c8253502c094525d8bca4e5a70cc5032a35385e3f78e158bd649fa195c3eb07e60f3419583ef079a2dec12792e50dae3122708c5eb09fe183a707d57725e61b5c6234de7849e379a6f4c6d70be21f1268fc6d91a3d379e36592e49b1b09e414086ae925b064449680889abb1d04baf894a9a3f1b5c5f94d1d8dda1bacb6d877e9a270444b8d46678c7e531c9c4447f8cce1ddc36e847f0cb933d697986d71b1933ce0bf8aed0fc2100417d8b5d30062d4a636c6d716212ef636c925c977702ec25f84e2967305840a24ad188ba554a38dc6d719e905fe0bf801b15a10ee63228e0e803b1b94a9f401b87721c6c2078b4d07720ff400d97f5168e55dc4a393092f6a2c2a00dcb4b0e360ee4bfa801d16720f6c2e9842b003500761dc83fd2f4a5aec6fc8c612aee0c6c6fb401b83125dec983801d037a006c036970301892a3e25e85d12d6100760c4977b03764c1c00e8a8e8e375fe438d8b4c917b04cc04181fc8e375fd438d82fb07720ff45dd8b468e375fd438d83b907fa348c68f8d132aee251c9848cf28e375fe438d48718e82117caa2471bafea22f417d871b07de1d6c1dc83fd02fe1d0420d8255283a0b6c5a586c52b1a4a5c1469495069a4ab45de8c6d10e2328e1c296fa977b0ee41fe8e191aba4e2c6f3471baff25fd445e87ad05f61c6c5a38bbd1bd2328c7094bbd8772) (ReplayFast.packedGroup 6 0x511ca8682cd05965e0431743b18e9e4d343a69455288a05fc1d8810d0eaa0c5c39e897912fa5204a2f8b5ca9031d34a2285a528a90ec61d8948129071f845ae493584a224d2a2fd4472a1a5beca8d85830b0a517aa40c8532a75517e11880e92ae951563a78b24a88f1d54a9d94751c2d51163a68755288e51143a687550e9e1ef436c944f95da507c55654458e9a1d54a229447929223ac3a6874f25c22c92a22c74d021a1d543a7932f0f7a1b645ac8ad927222ab2a04c5eb1625501e0cf84dca3c709b48f1540388061f0a5f3cbdd08022f9a623c45f0d72311a9fec52308be14fa623c4f9188d4f86424887aa7ab1c8c38e97110ad54dce359845f096624fc28193728b8b1d842e253d18d961f0a1a0c4bd0ba25a9439193ff0e3a0e4c20996a32ff60fac1a0975aa74f040c496c1552cdd0d062e883eb0186535cbec84a3125a07041a08131266a0a2a496c3eb03a2074c4964d918dc236429c8c39308224e429cbc4a1297d4e46392871d2ea14e0620793f30d461f2a9bfc55d0ae54dae43d838aa6af1b5c2f887bca69b1d3c5a9533d955a0b2454b474d8e9a1d3c5b052338eaa48cca9d52f799a2006c69452e58d9a1b3c5fa431b863654ea96ec3f30d194ad6a9d850325394ab649f95371af14a8e24f8486a5371b2ca82931ea52f1f4430052938956598293dc4f90bce4a4a93cc5e90ebe4c7a7e5c7550f793e5e3b08f618bca4c0a766c22726992146414885129b5386604680c69c03051c0a0876d29fd37660e393571dbd1e763ce85570e7504a60ac81030251373e6b5845f289d361e6c393889b9704cc0db4dbb802620dc0bc4db9a6ce57ba6dbc4b3122536d639b97d089075f3c2414d918f664ad21dcc7b3077135f620897d69af31d14a2a46558eba19522c8c5f70b2135ae3a292789abb1d146ec4c098d765112495c1df2c8d0f9e2e983e703120f243928c091255355e39f93d09aa71d0c9fe453585b614d26a7c4cb2a66500a5f7c6b917dd34f625485149a3b1dc4bcf4cf587de2f3a679c3ff155d30460bb81b697930f3c5e7467d810a2f2200dc67d0036304431e8b5298230bec3d6937e8037006c59a867d8f9a19f2266d3e1099917e62e786c306f9154602480450aa112d629185211bc9006e25a867d0eb617e43e687d10fa6006c2bf85272fd62c045ae887116a52fbe22f8c108cfb2fbc33e4cc980fa1452651d7212a264b825f7c7d917dd31ce3f28d1c98db0204a044c4789624a8a608c4f92d6d302634c87b897df2fbc00d857f021a1d6c5de8b1716aa2ff63598bf99c2e55045d54bef8fb619f25e4c07d0a2d2ef60868b5e941f1b245074bab8d9a13fc3754b918d921baa50cc3ff17ad12d625a8a1917222d025cad3d525c12e463e684b4954f1f4c0bf4a198fa6006c3e68b9112664c24bc88b14941f556497044b5896a19f247dd3112f2236aa439c2fb270119f60868b64896b1f643ed801b0afe04343ad84b50cfa382c1f988fa8cfb006c086875b05f619f400d85230afe1d04086875b05f61eb450c8873070a1e0c499893127b23e5c2178fb8896b1f6c00d857f021a1d6c1e684b51c1623ee47d85db1ab221c470148fb8e82380c3598e1710e2551449c8d5908aa4dc436196bb0c9a31a40f481eb1772030cbd044b5803604343ad82fb096a19f62ed874125c224e449988fd27b218f433e8a0e896b148c1e6801b0afe1d04086875b05f61eb447d8a1910e60e141e784b50f0528663a0837d2d761ac49708939126623f49ec863d141f1a0c71195231ac9237e46f8da091f7006c291857f0e8204343ad82fb0f5a532c43983850f0624cc49888c307763e5c29e8177087604840dd487398f21af631e94811c2d12d6b6c8bc4877b0404a2f438984a20ef21c3c6cd09fe5d2a086c38917f204341c38b4086bb1c549cb410d870e1d6c1ae8a19141e1af41278401070e04341ae8947110223ec0bb87ad05f6252439f875b0c7a4d7428f93ff129621cc25a8b0090e72a9c69e46bd88020e1c086835d128e220447d81770f5a0bec4a48a0f0e7e1d6c31e935d0a3e4ffc35e444389fe1bba1eac5030d6a1bba1aec38708021d6c66487ad05f62524507863d0eb61cfc9ae851f080221cc1ae894b0f660e2430283d50dc20b9422185d1097a4ffcb2a8d4f030e060c12493912569110e4a48a0f021a0e1c5ca824f08852e563d68949141e18f43ad88eb12960e241c386bd25c2352425a8aa7af7a35f235ec10d070e110e5ca97bd17550f5628f810d07120e1c200875b05f60f5426285d1097a595412789a11792600c22143d5821a0e1c3d683d51792093c35e4a0f8eb60e244a488eb25c20e1c6e748898d961baa35ec715179235ac6d284b58dae1af21eac389070e100417d8e193006283c221432b89fe35aa086c38718da30243d983890c0a0cac3ad810d0ba2030c36384bd2e0a501c251959b08d2112cb2a824926261abc17582e9154d04363ad8387071230246398a191296252447582fb1946168c13487ad17de09cc5de83d511122ff431e935d25ba04344188d49171a12d40bd4bfd9b9e15fc6234bef98222ff4bde8bee99471d6c1c38a19129223acb784c73870e10043ad8c731946332697986d71629328ea0e8389070e0cac200875b129625249b888eb19463864bde82db04aa3754360828d03d2500a651d2dd1a91)))) (q (q (q (ReplayFast.packedGroup 6 0x10ac02384692bd23e0c79a8fe3201203940ad961b26d55a8e1e9864518f231ec5be8c8318e21acc364873f0eae5c3c49c92e118ad2a16322839d072656143388f4f150a32141e98b7d085e3f1413584391f052a162178645073a19c41c995851e9e1a9c34a872128923f14a378a852d1e1ee4213843903363f547c18f0504d60ed45c5568f9c4e07ac5e74a859f8a1a9c34a83d3051a0a4c5428d33084656047ea83b51e0959de19194f683971cdc39081caacc30b6c10e965588520ddab23c035045e554a996c6490c8e4cb2b16c3e903f558362108376a57b0e4c39486a70e6e1a54322864906f2524c20884211b6a4af410e55598e521cdc1bc949308225562adfcfe51fb2131c729557585ee1ff2ab6ce8b0a723dc2ab5c6950e4206a40d587b8aac706ac26e555984724c2aaa0c645010201fc33a553f821e00baa91c6450c8e59da277cffd202213bc73e532daaf24cb2a8dc7290e6e0abc1558376aa27043c9cd427d8c9209f4a82c23b03f536e67908e511de2037c0aa8db8a9b70b6c98554c7822e5832a5fd5bf1ecd520e190832323655206636945f8952146a6e3cdc716914b6e12592daa8ab12ac5ca544581be4d260aa81c49b8f05fc6e3450f8952143c2d052ff89524d2232ad32f25fe1952a12c17f1691085e0168217090950860bf8a1ea7db1d542f2874103b212e4ab1466f83b21e0a336c66d0cde022292fd267211213ac92f53eb8a4e55aa98ec06f00e616627e5c6d71f9547a603780730b39260e01e898299471d5c6514a7594ea29c45a24b3195d24c74598977123d14f0e02680510ae947a68f48b470bd62c42598d31d15d247a459885f3162147a62ef8a7514e247a29dbc72d2e254e469db80c8a6fb1dec186873aa63b2ba42078ae9263a062470d53638c0e45d298ecb1126c6177c98e8b46a6c7179c598534d86ae0832986c10f28494c16028968e9b2f05046cb52af95ae1014555528b967e17945b1527b87b64c1293bc3dd06321c941e151e983120f6c1324ecd8d8a1ee270dd7c50d42556a704c77907bd37ce4a59371181121ce36a88729b4b03349e694209a574a0c1df4cffa61a4bfc4904cf9893a121a650c10b0f661a94261977c8b931eccbbf85c88f8b1d743e24c47842e5b8a60dc52327d92fe631e97d4973b03dc9574b958c8a19da537c4012ad921ce1ff8873040e4df41504a6d848a0eb2461c10b2a3a086c11b83448f8f08fc0fd474f83d63d0a3a6c099005d19fe3d997588ca7076470d85791be51536085803d00760d2220bc5ed26c50f7e9608663272e197a1a0c60b2479042e3a684170eb21cf4a2a857b0efe0d0408583170a9a0f7c553454d8e9a105c3ac873d28aa15ec3bf8931117624e4485852102161d3c38e834f00362bb4a279381081e507c1eb83112712177c3e38b590a9a11bc8f443df8bc215ec2908759126624c446188bb0a7a51842a743418cfe042c3e8874d28aa042c553934d0e9a515420b857b0eb2042c3a78bfd1c1229b453797db11e249ec32983df06823362371c81d0fd2015c0924095812a36ea20bc74d28aa1b8c3a78bf3082d26f631e8c46882f1b8c3a78ad9082e3282317c75b172a4e2220bc74d0eb651544de81d902fe105c085934d0e9e1acc3678bf91c2e24e447e86ed059218bc20793f717392fce00d8ad8882f2fcc085874f082e1f4460d441782161b8ca2a874d0e9e105c3e88cd999b2006c6954bf38dc65154085874d269a1d3c5f9941f15b21acc3ad801b0fa605fc0ec8bf919f12fce3e9817f03b21acc5ef8bf30eb62fe2423c22d05a221a442387f919e300140f64cad808e3b32371c74d28aa1b8c4de817e8dc733c4656874d28aa15fc085934d0e9e2c545a08b352ab61b7c3718b5d16b21d5c5fe464b88ba192a656c74f195a178c58a4cf18826042a656d4550e9a19fcbc8931111da4ea427f8ca182161d3c3e88b5c98e7030c36397a0937b1f4c08546db8c7a1b6c48c89bc8ca31d6423986d30ca12b363668d7e93ff1d6493b49bd8d9a5d1a36dc7ad0db5042e085874f16c925f66b59371127215fc9708711276125e60ee8266926b13740da84e09213173494548b988265392329c74f160116ee57684031559042e329945502161d349a6874f160219fc2f597450b75194e08585df0e465fac32948539942043467846538216194c2f8867f8e9e2c52329c74f168118be3a78cf88b4b33fc0868cac8b0b0434566451988065432284d62d105912e698893ea87635e44166c51926ad0b2e201893483b315fc0bf410ba8aa1d3408594450b49042ea2a82cd0a460b2c3a68755269a1d3c39e83b113fe27ec695953b0d661b2ca2388532466252c4a489470b0a4dc447e88eb2612415432694370b4e115c11781d9012a042c63943b18e9a1d3c1d89455059a148c3a694450eaa1ea49a6863d0e9e0c5c39e894b1292251c9b888fd118a4d74984976b286e24fc2d39375012a042c33f86870972507c317944724661bac376864d0b0603a4284823103b222e442387e903da0b244de462f8e9e36921d8d53b16b90b36165874f15da1d3c5a0874d288a51540bf87230b9a0624be193c285971d34086944528aa05fc3aa874f0e3a0b2c56c8aad08224e44bfd8b5904061b443298909129254eca4142cba69a1d341d88403288a51540bf874f07d652044bc897d16ba) (ReplayFast.packedGroup 6 0xec3248647013e04440174a67840e0fbc54c968f16a9278e2108f42921b0fac0ff42a38c8a192411c821e840f081c31782d90e6e1c844868ec105464c341a349c181b2088e11180c685470a8c56249ab8e6e1924390854d068a0d1ca389512921b18bc7c382d90c8a19241ab890c85470b643228649054624367ab821f04723f12151c62f1f0e0c5c16c864906ae3b041518141010605840fe8e8685470c5c3178f87021e3a1cad28fc48447203441c81c4840f0a8c10382d90d3a1a9c34a86450fe224344468c1f05b6088c146490d8d4e1cdc43a93f12a820f2243acd33179232123a7c62f0e9d1fc631786450c920f4c3ec81ff0fae19c43a7cfd5085219da151c2070c5e1cdc390834505461d3c31787370a9a3774577474f96ca2c9c00d87d716c50a8e16c864525521a74353864900e2012c4e081fb05b60af2111d2a92f99081e15186450c920b6414b82230fe21d3c1038f59085210846998f571ea21a9c39b83c9121a21d4721826f135521d67ab862f1ea61cdc324872110ea065c1a381ff16fa09ac79c490d8e6e1a9c1e4862f1ea61a5413495f3052221d439b86a7079218bc39089e3032e504243ac1971d111d3e151864514d2299c57388750c8a388435387370c924fcca218c7b178e07fc3a749078d4e1cdc2148433078521d62108ddc8fe3191432482d9052e088c1e987d90fae19c47b38fd5040e10a45e38c2b1c510a8e31787370c8a1c8415196b907a61f643eb8bc72db238a433883ed068a0b24ad08f828547094417d86450c920b6414b82230c5e1b54103887527123d9c7a98f59120e2434214842b11021fc47a88f0b07820a8c07281092a06024441c880d104a0324ad884732a463d72b6cc6451c422f1cb478c7aad731914715462f8e6e10bc353842707861a7421c82d92d6e0aec3178f671f8a3e0c7ea829917d62f841da83591e0a4f2c76c5479a8f24022acac6472b295ade32286492ae15a96322864709095a8e13782711e75567e7288e590a7238daab6d59f1d054b6eab68f7a8c5f1e843174ddd8d4e1cdc96d4a19943230ca317c64505b21924122821f0d3a1a9c33887d908721f8421382bb1b8e0b643228e2b19be38b460f862f1bb92a1664e8d4b1ae2006c67642d9950a1f6416c568f98125ff4a905661895a57924bec74512f958361229454abcb090c5ca55a18c925412975cf471c82131c7a2441d9e1e09ac78c42d985b210bc16c8393190a561454286a72576512420e52bb8d4e1a5497549e38d3a1a9439b86951866278c95d8b7caab3392c7d484c71f6155064df89c12d7154fe324864700ea5e3a4d5c9ab134e5ae29b5c29b1e154af611c821c99eb3c1c789831f1e3129fe2568b9490d308d498546778d2a1a9c14688691f050b6616c843525791076aa08d3285b354fc54292bd083a33d413482d90e521cdc3228e2714fe2a0cb478c091e9e3cf479d8f0711f252fc0ad80e510fe0f6c699952107fa0ddc99182390fba123433b441d8e521cdc20e936b06ed54fea4992bca9b73da479e826d1c8d52fe11782311e754dae322864926d5524e1f58ac499eb33d495e536b85da0b9410e52bd8e6e1ca454294930d4e512439082d90e6e0d1434a828d179e2b14699968f29b521a63908737068a3e847a78fc5063e09ac5be42d9ac0e2a14374834f0e521cdc3248647007a4af4af581fd03fe0d34ad2822504d20ddc1bd8fa11f061084215888d1f8a3cd416c815b10d221e41c58321017254fc75752bd950a1924aac87370e4258341a3936b007a581c54286e90d3a1a9c34a96611f421c1c7c18fc50fc24af41188161021e4bf453f8a831c3a38b4a5f826905225684af28097091a402473e85872f3952fe394873725822f3c1bb826f0822398460f8097297d5836394873707ea4b04b0656558e521c8437f87a6abcb12a439b8721068e05b4ad042d98462039416c55a1807a1a9c34a829103ee03dc044557f8c8a191c2af8486aab308ec17581faa9270bb4172930b2ca94af6a4992bd06994dae3ee8a84a5b75ae41e442a98e521cdc322864906f20aa4a494d73abc23c62542ca850c924dac18b8d731f424b6c1e981ff1e9e0c7c1f98fc4a5b72a146b98fa126d60c5c394873725b60ddc1a68f4f2d1e0c7c1f78fc4a5b7102c699842115022a146b98fa126d60c5cb0387290e6e19243238fc506420c7c1e78eaf1e9e2f3c1a6888d06f602e4a9f4d73a6d60c5c5428b5f0e521cdcaac95a51ae60ddc20892db25be580aaa0d68f179e536e1e78f40a5b70f341f783f3179e389c96d8c1e9ae70c5cad28a852ab25504abf86450ce2581c5af86a50d2a08e43eb87df0cea4c9c7138e1d09564b7cb018ddd2b4224d46b9536b950a1ca439b936b2bca5a8c121842908660ddca6d8db4ad472a14b30d6070e6e153435386950c921c841f583452a221f1c97e80b90521579632286710fae32129b5d36b07e64dac1f58c84a6d72a1439487370c8a1924390936b190a0d1c1a296a303ee598435394491a662a047e28a852c0e1ca439b86950c8a19247c182912bca3c141da8fd50822087460f837b297e043c04b92fcad471c845428737068a2d7c3948649179e36d40fd8377047610447c182c9183d4dae7e28a851f422d7c1a787290e6e1924323872107a61f5c3ed96a3068e0d146da81fb06ee3d9c04382250476)) (q (ReplayFast.packedGroup 6 0x4147ed82d501923e2c0ab92d700925a947ec42d5891a12642488f531fb904160828ef1020603247c5815705aa0c5c092882110fa048439b872106920d1c216864529ee0d3c9548f5b1f4a3f1c317841f1e4118be0828ef1020603247c582d5062e048439b87210692055c092881b10763d0c31742d5820a3bc408180c91f16055c16a8125103620ec3258f21105a18be3178f70905b03240828ef102063e2c0ab82d5024a208443e842d07223b047f1464b887a192c7a281051de2040c0648f8b02ae0b54092881f100e3dc44168e5104da160a416cf710c963d140828ef1020603247c5815705aa0494410887d103e2124416826b1c5120b60648f8b02ae51cc7ad8fe325720d3c151464b820a3bc408180c91f16055c16a8125104221f40908f43069a3dc47ad92b906a610ac7e34583811e038405742d581923e2c11bc323020e3d12082c10505aa3c82082c10501b208da082c0c91f16055c08281c4885b191411282311fc63dc438184ab0ce904160648f8b1c6218ec16b8f45020e0c5c0824107ab4a3f8a082c0c91f16048431d8e3105ae3d147a18f71046220f443c883b1036055c019812502560e441c58003020e04143ad87410ff224942c189330efd0b5e41e88791076211440d8157006608bc19196cd024a0e441c58003001e041c082875b0e821fe40f681f10ffa1aec47c864a848319243e383e92b49032632292e9019108deb698e7281930b5c4228033046e3d6c023886701923dc4114842d1e4205544368297053639ccae78c43085a08dc7ad80c91ee208a4023882d006639441208db8988703247b882371eb600cc02382d7108a219c114842d1e420554436829b1ce60a5c9de486da71220b49dd442d81923dc416b8845046e3d6c4339355085a39440d58fde885b0904af68ef105ab06547ef42418c9209a413694891e89032616b8845046e3d6c4339355048239cc16a8e51011a032479080af04d256844368f448193090473982d51ca2023416b8845046e3d6c4338047105a3f6c9aa803302aa310c7a29697044e1fe441e8811019213e40e342d5885a1924a388f45046e3d6c16b884510363ea419395fd04d20b5404c8ef1020604940aa8e1885ab1a9434a973309ba067c0d58ef11e42040c63d424185ae211411b8f5b10ce206c02582411e8a0b54790815519e600e404b92fd01fe0a0c7d48f59864e0492141c6a50d2a0a0c0da84dd290933ce11b8f5b05ae211443382411e8a3944679842d1f513d5e0d08fde8483012c12082d726aa192401e958503f651c418b82691ca252ecaf6814d1de2531c76242d585ae211411b8f5b1e8a0b54728886d90da3ea4679c2712bf921b60d68fde85ab06a467982d51f51219e7ed864901d2037407180e71ee239cc7288f21035251c46798fa91e8a0b5613495fc846f20b47ed823726160b5407480dd1ee20aac739482d891a219a16ac2d52d6e0d9c762814d1eb20d3c01992d710563b7a16ac23726160a5c7ab882d105621b440982d51ee20aac73980cb09d63f64a918fe285ab08dc98582972d6e1914324822d1e8a3f8cb0481fb0ce209a437482d485af209c16b8f57a4fa5ada70cc4371e41219e32288671fb5109606b8e1885af0b5c7e3842508463dc2212c2d71f8e3d5c07284249eaf3d6c1148f570f423f8a7abc2d71f8e3d6c02380330c8a3d5c3fa848d2c8a3f8a7abc155084b10947904867893257fc7ee87a52c890b5e7ad8f571eb6219c21c8f7104524dec7ed80e905ae4e2632286e91fc61e84338537b8c8a4ba633c8fe29eaf0a647b88f571fc549f61b3834f1dbe3b127acc047008a3d6c1b38ec49eaf19143d095fa9ea755fc7ec4f438e6e1c8413e83472bd53b063be8e898c8a57ea743c48d2bca57fa714c1a91f5133ce35286952ac65212648c2430e0219d263dc1550249310ead08269015d30ae0728bc998860b42533c0d901ca39a2483c23928a91fc61ce96b68cef00cc991462f81ca071216cc1eb1715081e10387f117922d5433b83fd0c5e0b645628aef19e6299c6158a9903d6241a615c2d9040e0ff433b87f117922bbc6798a670d4e1a5416d92e89793081c1fe86a70e6e49f2533c69d0d4e191495495eb057519de5338677040e0ff435393f3183e1fc410383ff15dd299e10383fd0c5e0b6434e86a70e6e19143908a6705764aa41f5834494cf081c1fe862f05b610cc34e86a70e6e1c846da83452b420aea33bc3d30fe2081c31786450cee1f643eb83ed0ce236d47d083531ecd241e79e8f4f06a60a8c79c46778c920f4c0ff87f1040e18bc16c86450fb21f5c3388fa106a63d9c4f183f30ced1fc631782d90e6e1c845338bc907a62e14ad08433120e0d143f88c91079e30925e4c2d919bd1fc616c8cd10c5e1cdc39083450fe1299e16c8cdf1792081c1fe862f05b21a74353864507a61f645c28cdb1f060b245f082bb25523d3c533867697930b643228cdf0fb21f5c338474f8c8a1f7c3f08670840f0b64103874f19bd2f1eb088f1c8fe34dec612474f840e18bc16c87370d2a1914324872107a61f643ed87d7170a19c46658fd5084210a4215874f0f721fc47e28f831e6a07ec1a3826f010e57a473095e32ba1299e16c8cd107a60fb45c281eb1849278e3228649046a087a103c2072926299c18b82070c920f6c1f78d2903fe2e2c0f589e294d3) (ReplayFast.packedGroup 6 0x17c4218849103e3d6476494ef1fb20d5c7e484231f1d3d667d88039046e3d6474f4fd980be0d64a774e7d94ce03646798fd91cf938a602f80631c513f6e19383bc8583191432382c09fb3025c9958a669f8f0abc0664cf3895633ca714ce29026d11d622084748413082409a4e29905622a423a4a679c52525453341398c8a04e2763c649044a08b40fe8f4a9bb303940e74a6981be0274a2996649357040cb0f492589224b5a32bcfc9055e573a065d76d0255003e007954f001e2494065421f8c925734a38937881973b1c32b806500c2089410f800f0196565453486492ba23abc6ec958503f60c5c13489ab1cc252ecb2c4dd980ca018453493792d6e0d3c1b38dd91db13b1e32b821f001e032caca8a692ba652649bc819b2d6e0d9cae88ec68caf195c8044fa9a5be0e4c9864f8bad361fd27abcf5d18f656ba32bc00f0c8a195c534800f019656547fe80e72ba20574a3c8fef009226ac73080312aa526ae00780cb0c8e575a10fc00f0196191c10f8f572bae398213ec1030ff5087e11286450c923e84118822b045e3e0c7b38f4f009e087c31781fd04fa3d0c154819b13553d5e7c58a691eae003c065959528f229a406f8031001e5264b448fee9f4b012474d4f8b94d2003c06595952ba13b163228ec517293d6e11682311e9e574c7d04ecf848a4c9a762d6550ce908de0268236876f1d1c1db40cb801e191cb1f80ca9b03089c7a8486b839e21ac16840cb801e36040654e2981ca037c722449b82ba053c76740cb94d23e2c790800f1d8a3d6ca3c95a71cfa40247a7804302ba00d40e38839107a20343fc8f45052e566c065849b1c513d7602480471eb920b64168fe89f17003c35286950c8e11aca4a84e29ee3509458e4f5b8d4a192432381fb27de11aa7abc15d1ea7056c7c94f45844a4c2c9bc4f2181ce5802778cb4902fe3132763cf051ffa3b64ba68ec1a012585c7f74a699d8229a48074ec5810e566a5bdc097013e06fa534ca69001e3b0432481ab034e06b4acd8087087a10ec0e581fd1d8a3e0c7308fa11f8a3d3c1378b7b1d5d3b1632387210d1a11aa760c925001d29a6534800e992319146484b7b8d4e1cdc34a872103d20c8c1a4828f16f53a6618b92de9ce73c74783862f1e1603fc74187350e6e3ad408f8359033a53bc78c88191eb1394612292c29c631accba14e299ffa13ac7f74e19829a0ef26efc35729ed36e62f597a89b03128cacd4cf990aa2052679c6450e064dda63dc3672d6d29a679a89258c8e58fa416d0010a923b4229fc5210a7d19e613594728c9736046ef442d9fd610b42a185471d8d10b67f3854b1d9d041e0b1944a8193013408b874c801f3f7c064800f1d32069c790810702ba18a47ee4107801e3a640d38f21036239440cd8ef10366192c7d440c9801e3a6432280c9124a15045348fdd105a058408785671fb201242498fdf033606cc0d381b11de23ea47908e5102ba00c406f81072bde050440288d70ff204143068fdb085a3e2cae983670cf24de2621c7290e6a0134028857094d32494064855d105924960078e992dd620b67628fdf001e3a640cd81a71de220b4790486d8096509a433c14f021256ca416c14f001e3a640d981b11f523944325c0df020e4d7caf7448d89521662243c70529c1107e14e95b8874f12a4af44237821e4bf20f6c10f2c5d04e637f867081933f7c064800f1d3204e4254816d0b421e7c7f1413982723f840078e991fba18240f64139801e3a6411b8fdd033606cc0d381b11de23ea47908e5102ba04e216ac04b14d10a16322864719f108de064800f1d321ca439a84a902da16649e181ed001e3a640d88e5102da12a42cc854103363bc42d0803b0e6e1c8406f93691d8a043c96f939b03664bfc7d483a71f160d140ad823b2b6e09bc7b840c981923f6c7f0800f1d32182c0f640c9801e3a6406481ed834e3c82064cfdb001e3a6407380c91de207b40ad8f8b2ba63d140d981b103923ea4728883b04e24d54af641ed81923bc40078e99036606c47d48e51027356dc083c26904e209bc7a295a11ee104162c481d90b190326007819b1d31003e00780c91f160484118822f1ee23d0c7a2400f820a3f6c0648f8b02ae003c7628101027239440f68125103e041c42480e910ce3dc47ad82a913c507b60648f8b0c920c5c19183211e8a3ea414281fe8273003c7628101020a3f6c0648f8b02ae038c0838125062e08da083c101008a3f6c0648f8b02ae00cc32286471032207c41292d7091a57fc2488fd9090e150409c834f06ae0a8c7ad400f820a3f6c0648f8b02ae00cc02682d5083e207c325882d1ce6010c3fa8845020e3d141919631024a3bc407f800f03da1d3472882711eae3ea23a6c6490c8e00e43a6410781923e2c0ab841f103e048439b8721020e0c5c1a3812502063d5c778482d883e207c02680c91f16055c4168f45007a531c7788103024a0c5c083482d883e207c4168f71020a3f6c32582d5009a03247c5815700660c8cb1881251de2000c00794c70fea00e44228e5104da07b2416c04d01923e2c0ab81211e863d141919631024a3bc407f94c700ee5b3ca8d81408c9703a40738f71087a3c8220fc1051fb6212420f80e901ba219c7b88e731eb618be11a82ab2615107e0828fdb05aa03247c5815700664b5c0248fd9083e12847f1441f8066))) (q (q (ReplayFast.packedGroup 6 0x177c3bd85750a4e014e4ae85f112cd000e023911f21fa01fc00186bf00a5000e88f80a301a6448c02390fd00aa01fc02d92c121ee000c81284c7132209b488286f92251034e03f805b0dee44a202dc04721fa014c88f405580fe011c87e911f0d82014e02991288007000c02195cf20d1014e11c84a10cb219d2001c00300b64092001c05504d2014c069834f008641a402390fd05564414001805904da43dc9ee8317066a0cfc88794f72121016e10e805280ab014c03f804320d2015481280eb012e0a2415980c480ab010c834804721fa0aac882829700020164aa34053808e43f402190690556441414b800100b2445411080532a8e4092029c21721e2011c87e804320d20aac8828221052e01fc029805500ae016c1599485050e068c87b9091064e211a159c04721fa034c10c86e700fe012436389a90caa266a10bc04721fa010c83482ab220a085c110c04721fa09a413592c121ed085e0219069008e43f41559105052e015402b80591791034e0219069008e43f415a911b0556441414b80530006000402a805700b6016406992a921ee085c1348221222a0a2c168884710ca0c9c4189091032e43841da817884430fbc10bc04721fa034c95490f7008641a41559105042e09b41359025222a08760da9124842f034c0219069008e43f415a807f0d26447c4cd821713521f2c3b992b12251085e02380490ca9034e02390fd01a6447a051d66d223901fe0219069008e43f488f8ed71daa01fc15982b70d5e1134894407f891a01fc02390fd223e028c11080d38cb244a2051c04320d2123403f8081008e43f488f8ed70146010c9fc90688147085c10e865b0146034a246c04320d2011c87e911f1dae123430d400580a6001c00280030002015419386e32961186e0668027004a0284051865b2eee1212246c04320d2011c87e8ed71daa4e8c0674437aa02527cb1842af8646433a14ac7650ccd02b635c953480bf04b4056805f1d6a06ac768405f815a04b402f81a303623cb202fc0ad025a017c0c9819f1e59017e056812d0e6a1cdc08f83bd00be399406e80db091a3c9202fc7350e6e047c14a80ad00be19240b881ab03520abc06e80db1fea18cc25485990a823df4a388ea71f763f6c7a542af83560ef473d4295815a10dc157861b035639ec0568437055e186c0d5956b01ba3fd48008431050a33cc7538fef0a920a5230dc12d00be003c7948e831cca14e408080dd024e3c9440c8431050a2094245d6331e450abe32480ad28e204b402f80d50e6a1cdc1de811f03264f341578e72886f1cd439080ad025a1cdc34a84371e1e3ca474180db01d2399479282c1077a10c4791811f0a92067c0ce87b9052910de05687350e6e06ac0c9956b023e0ef4245861b1cf2152421b461b8a82037406d8f791ef60a142a48f748917122c21b80db1ef910de7348e75086e579a245c7350e5211bc2b88f7d01b6398c14a8e78877b00e4324864710d90a5600785391b6102b6096805f001e11543538695077a038414a848b08620a1430d8f751e1e3aec7bd85491efa069c0d68e8b25b60a4408094d3015a2e8230dc48b19e604b421e8f3488631ca439a84310ae1151e7b383571f41122e24583bc852b0ef414a848b81c604b479280e1087a3de214ac48b01aa12a42a3851b0fba0a522a3c4a909160ef4070812d01aa3c3c382851a89170ef4096848b0a8e18cc3138f2c8a8f038c09686351e49122e1de80e3025a1ca439a848b0ae215bc16086251e49122e1de848b01c204b431b848d9e1e33cc79a448b8c0a0ef406b80e3025a003c22a86a50d2a13847928ec91cee3fc47fa861b1ff2018c06a848b27663bd2245c547001e04245e18b2d08be2bd221bc28508631274ad543bd825a38f432b83bd1ca61914323848b001e11541de8e5308623974acc959f1c6e38e42a0810100be5292218c3bd1ca61ca439a86450c8e177c218856f093e1212218c6450c8e59d473043bd9c72003c394873508de11044218e3702020ef42ef854b0aea10c421b848d1c6a13c4714448d81aa4eca21bc54b0bbe003c22087290e6a1cdc39085c91c522cac2f18b288863152c71b8101001e11040968e3d08aa38a42748e550c66567ca5343bd908638e41de8e35091a39540748e450c5e390c71b8101025a38f4030843708623d0c72396031bbd123672e812d1c7a0ef471a804b1086017c06a869d0e5e1a5431196d3019e034400a848d098a299c254851b0fa2588c3004a679c7238dc080800f08aa567ca69448d8c465afc2558e60877b210c71c848d1cb604b471e80db1c8a38dc02f81ad1c960ef418b83272bd63902246c0dd1caa39740968e3d0c4615042a48e5902e21232421c12d1c7a195e0d38e5a825b037c533812d2bba33cc7304283acfa247a096ca6701ce035400784550d4e1cdc3248721007251c473e8f2105063d1c02580970c5e3ec47af88430cae3bd41e4812d046e3f1c1a58e9f1f920c9c1da8ab28caf1924a388f47001e115435286952b023a7cafe8269280e0312096c0e71cfa3b245338ffd04863c840258039012e4bf406a87350e6e047c32b88251072072409681b1011212b4ad3465781ce39f45338f21009600e404b92fd01fe18bc7af805f026a0d6432b484381ce39f4007864914ce51c47a38f210c5e3d7c0258039012e4bf407f84550506) (ReplayFast.packedGroup 6 0x544da86b30dd21d1c31e87a9007600f401f807900f626e433d87552a2a193485a91bd11f214dca9842b784b257ca159c3db2891087608588fe81d71a6c2704015802a25ea069c94b00ff23f444440158fae005202ac6cb0dd9006612f84151f35005e01d803d067d005602a82b30be60acc02a807f00321ea43aa80d31326263c4cc874101d626542918015130e042c1f697c10baa0bcc0ec86bc802b034c4c980eb132a148c00c801504be55444c587db070a087200ac0eb007600e400b801507e6176c0c781be8567015403f8039007a28444d182550d8e0b6c147405580aa25ea075c6c3007200fc075405587e60152075c4bd0b9e139202ac07f00aa289452f80eb13aa282c15996ad13ea0f3c3ed8a5f144a01dc03c807b0b4207643ec867b24690ace51280eb13aa006403b807500f201ec4f3854d070a097c2069277148a1f6c291821da7da5082075c3ed283e028c2a6405580321eec07583f300aa0adc10e85df07f2272461087db05650fe639f80190eaa1aec01d8039007a01e403d87d906860fe433d83810d965454aa1826b04da415a10ec01901d60fcc02a82b70fb600640ec9447043a0fe63ec941f014627a400d89f6856f1cfc01d803d1406272c08587d90bf20d0c2ea8a29056e0e04919405592be0fcc21181eb062e03ac03b807900aa0eb41fc44238bb214c21fcc077007600f403d85a103b242bc8d88321234501560f583f301d6006403b8075007a01e403d80552d5a0c6c3ec89f70fb60f3c2d081d9236108763ec89d681d72834b5d89d903d60fccb5d89d901d60f3c4fc868d0e4a4fc2075ca2d00ee00ec01e803f00f646b48538539236246cc2ec85a080ff006403a803b007200f401f807b098a25ec075821d00fe117c06983f9133e27ac30d941f0fb20fb44fc8b5b0686100421187db284a1474281905904e246e2211c039007a00fc8d69223209e108c8f1461b88be01dc01d803d007e01e41d6862313b10fe6069821d08be03ac03b803b007a00fc03c83f91316006c4c6941f07ba0eb44c38385217a467c193920287f3087422f80eb003201dc01d803d007e01e41fc861b075a270c311c1eb233e42ac1f983212359186e22f8039007e01e403d87d907da19ec30d89e887f3087422f8019007200fc03c807b00360fe4a0f87d907da27dc33d861a87f3087400d845f01d6006403b8039007e01e403d83ad07f2271c1ee87d90cf6275c30dc6cb2e6a416c137922687f300f401f838507f101fe4bd821d01d6006403b807500f201ec52f854d0fb21f6c03f8a5d284a076452285e525690fe60f5919e843b03ac00c8a2d13ca04344f8941f1396006408689f1144a0874b7a899281d7257c03c807700ea01ec02a83f901d6186c06997a30c4625b403c807700ea01ec02a893f11ca4dc4b904623807a00fc4e78a43132a27cc22f81eb079e0fcc8d6461b94be276452492ad03d617ce069899e87f3131403b807500f6034c07585d30be6168430d81d907f21f6428e461b807a00fc52f899f13b2117c0f591ba8be7174c298c03b007207541f981c0891b38549428fca89071c4498f43e78bca54ea1ddc5eb1f950cfe1f6938c85a309bc8cb421d87b2087200cc0190f9e2a043eb801880ff097c1f3401980322a0400c833f05a2120c05189e10776280451a803b007200f401f807b00fe29844d381eb036e06fc1e791ad214e59fc29c91b0890700641f98a808813056c86043bb80320eec3ed8a808777006453c8a3503b201dc03d85a1067e2804168803b007e10242f9842f034214c424683bb090517ce01d8039007a028c8d89053219608744f089a7064609b4903843923cd123601d90d68907278401e8323237d10261e680a3043a27841e789a6803300643e68a3287f300e401f848c803325dc1fc833f00ee01d400b8015003201e403d8409031e2554be7848300aa258c4b8857b12b61b4c2908473119d10264bb833f069e10244ab448dae9e4952204c01b12a90fe64bb87d112be2a9c03c807b0cf60cfc4af83f911e201dc03d86050b4215fc89f84090f9a27b400d89fc883309c44c3440980724184047803f24ae0a5c03b807500f201ec1a7841900aa492430796671012224420443f992be23ac22683f9091915364f3801b13e91236970875b0f9a27b2226c75725c10fe61fc87cd14c90fe603c807b0cf6533a1ddc3030a990cfe19f97f300ee01e403d941f0f9a0eb41ed87d30b42257c53b83bb03b200ec01e9207234643041938952877727b44ee838514ed0cfebf98a79146a01dc01d803d00f201ec4f7941f075a27841c2833f148216742bd91a321820c9c1ed9206867f27bc53c8a35283e27841c2807900ee0eb401d8039007e01ec1ed833f0a6207040ea85a0867f28d49988189149605dc53c8741283e27bc4f0838507f20bd43ad833f077624cc30c866e87f301dc00b8140867f01dc03d83db27e21cb439c856f066b18a42d042d193de28d453c801b14010ade50d85e5143d0ad63a293b0856727844e885e5139d0a2660483cf19c9015602a80890bbe1b9c4c0895b0bd625a43ed897a84431dec08583030cfd087616d973a842f0c0c1c9854c81d70fe405140d387f601fa051c10b06065f0203fc2550d8a57ca02ac5df0dce01544c0405b809e012c35686a10585015602a89650be6257202ac051009a)) (q (ReplayFast.packedGroup 6 0x5b024d1c015268d267e00a93e4933b0054abc4999802a4a924cac0152a1d264e00a955493230054a16498f802a4e72171c01505c5263600a939e931700549cd4987802a4cd208ec0150239261600a933a926f005449b497b802a4d1225dc015097525de00a92fc92eb0054955402f802a00ba044c015011125c6137826b207925be5f3840508063232423d307108e24c24b6c01509524ce24b5c60527d91e763b6879c92d31aeca6a46e780921b9a4b3c7ab1835259639c93b692c700d465644178c0a105a328c73f0ca116960bf85a4876f1aec1db496189563b12144c24f0511257e3dd8db892b719249be49598e8a4ff24abc6b91b9d255635c972480ef053403b4953820657c223ac48f08e90a8608582a0800b09c4002495181b25862492c6cb25c90c3e1879786872b042c1ca49238216504247fc10b2a99233e0859510868b042c1a2434b82160d2a1a3c10b068d1d4608587508007011400148b18216568a170c41105c2084415c48918216355a444c025287521ce3ab8a0e86531d0c194486d8e7e5512432c6992f91211e3a1952a90871cfca8a48318ef24ca240cc0372c911d9600a84ad04864d4a03bc1010249003626396d1100a02c4000800d00ed1be632c844e8def042c1a646ed86ce4f22373c0e712491b8e26385108dbb00540c492752709119e3a587b880a754ec9c59054804325ac010807312ba25bc029895908ce13e44b086db88be493a029c05312fd1b4e38e87230ae1014e029802100e612f4361946c8ceb014402685272d95014e30086d300a619d44ae46d38c02295c5268a150bc619d6028804b24bd199e49f95371ad510de1b5873a83af075c21b434982160d2232dc55d2825195e9ac81048cab19540ec8b490af22cca32acb1d163215f4591456982164b7a0a3c1652c4e52dc0a081470ad253fa312c01525aa4c5a311c26f0b050ea600a83a881434e5406880cf0a36145405086e12d79186e6dc97a90bc62d0a2f9c015252517560188f8a8a9b03644d542d782ae037c16b92ce8717055c191838a8a6f08f419795a30cf6591436e8c468a6308f419c956729d5101e01880d70fd50e7e1cf9486826b04d4ba484068a330dd4a208378890f12a424340b584e202d2288c0df2cc9108e0198031203910663ac857d1c2d0fe636688fd2e8d0fde14e829b23a90a6683c9075053241fa1f8c503122e178498888ed24fd0f8600a873326764c6219fc15302a2486a15bc10b06120d2a157c153026d0a861f0929484e71b1410ec28b052207740fe4217884e510a051c015009a4db203dc3551dbd01e601384bf1776564c2724077806e131c24a93d6807b1a4c3518292802b25ec3e6801480771acc36d401784a221ca00ac3f3002e29843eb8a790e7e1f6453886b3002a26fc367807900f619ec01d807713c200f44d382a1058a10e4376891d1146193403ac2af24160c9c862403d802a01d401e807904d20b240f582f1233101de00b8a610fae29e439f87d914e21acc00a89bf0d9e00ec01e83f70686028c4d3838113de0b243ad9542807f2fbc4589790807312dc9779790802f25ec00b87d712ed005e00b897b07f200fc00a807700ea00e401e80790efa085c1a783ad043a0bc421183dd04e629744cc89d505920e148ec919504e24102139c3f9007e1cfc13982b7059214444c342b780f201dc3be834f075a00e401e89d7133a07ac1c2919b04de40ea139c3f9007e1efc4a488eb080a1d54a8689d7070a0cfa10ec217021a00fc202801712f61b141f8973b2be60b1412c821d2a1a27d210bc97b042e0f7413986c5056d09ce139897b042e0f7403c83f900f61df433d8755002e00fc36c801500ea0bc428c896d007200f439f86b32332550c82491eb063e106228cc3f912e909ce1fc897512f60b14150803f0592254210bc07907f201ec4bd877d0cf61d5400b803f007600f410e8217058a0b241508999131a261c39f840304e65bec18f832121690a861f8973a843b1d544bd83f9007e00ec01c8a5d13ee275c31e873f08060bdc13997af079a251c4409273145205dc9ec81bf0ba6291a10bc07907f201ec4bd877d0cf6005c01f86d9042e1b141f895f304921a8c10e89e713ea100cabb894b1292218447587db054228945278203089a29643bc865e843b01e41fc807b0efa19ec3aa803f0db200ec39f86b32a1a1bb4aa18403123a271c45182af0c99085e1fc803f002a01d403c82f1042e266428c898c842f01e41fc807b0efa19ec01f821713ea2754201942a842f00f4a869199080607ac4e3401792f60fe401f86d9007600f41f683f7042e08741a18381002e1d5421189e913ce262c39f86b30592550a211c3f9007e101408689f7131a2e3c4fa4017807a00ec4bd83ed0686087410b83f7002e00fc36c8039133e27ac4fc824b124610ec60843f98fb225ea139c2f704e50cfe39f8780807f00544dd87d9007e00544dd83ed002a26ec01f83f7130a26dc365833f021600ec01e80a3252a26bcbdf89b087ef00ec01e83f72e7610e41a1433f821600544dd803b007a0f340519295135e26c40868017137100fe00a803f136e1f644dd403f802a26cc00a89ad002a26ec4da86b30d961ba43a3803b007200f403c807b067e26141f8828b058a1f5c4dc867b007e1d54aa182af863e0aba19fc015137626d40f587d7007f) (q (ReplayFast.packedGroup 6 0x9b48284417882e17a42f28b2885870b0c5a64a3395c62b742818ae894632ac42028a9a93a32da42028b7e92ab25544e84a2d945a348c66583ff181928b65168be3080a3222516c40308022f62514c401155d287e20183ff15b521deb4d88769437561c2f585e9160d192e3138d3c8bdb17b4325495f92be17945844a13a34e055c85949db810e020c2cc464b8c96105c6fe49d1970a0ffc5b64955880610045b3493fa356480419190c691bf0c1c0fd48b58462554a423c4c113a11fb634983de84eb1fb413a87cd15b61ffe1ee840b28b20e4c3ff92cc8fdb1f6c3e687ed16061f643eb87cd1426371a10bc3052e06085c3ffc19b124519be3a0866e84eb09d43e68ac48fdb1f5c1ee82750f9a1a3445a96bb0fb21c945be8c57190631e463f93f10d6e07643ad8e1717ae24e447e89a08f031cfc45188eb0c9a1e040f4838106891bc63f693a885872c0c2818b5e84eb1f5c3e686f11ba21f6c3e682c30de2380c13a8d651c4a384c0ec88de84eb22d413a46f184ea1bc445a87cd1ae21f341618e0d09661b1412c83dd1bb65cb4472893f0fb64a2ca1246f18c7a09d4b5782c30f9a0f743ed8dc70fb222d44aa86f11ab2352c3d58523108d1bc63ad82f50e8e18f436282590de2382c6eb87ab0966148cb9687fe8de31ae43ad83852916210c281893903d223f4378930092ab33146598cdb193a148c0ec9792916b176c98a84292d6909d616187cd04ea276c4aa8e0303d61f341618e030bb2176c6fe8dbd1ab235e448088b517de364a4aac2750f9a255471285d90bb6384c6e88d650afe237a4aac7470c7a25543d58275143e148c2ec8a1b03b20e143ad97b0943709d43a389db03d61aec50f87cd0bb2371c26485db1ae1132629184b308be35e49568a1b1202181c45a84c892ab1f344aa8523164d25564aa8a1f8f9a2c9a4aac9db04ea1f344aa85d919a207ac66e874903b2286c2ed8c9c9437117c9d78d7892ab276c3e6945902ee2d540f589551606176c13a49db84ea1f345e689db0bb22f024edc7cd178a0b0c5dc86050bb62e5c4ed8bad03b24f3a13ac2750b5528663d594fc8b571f3454c42758f9a09d47128a190fb61f346b28a1b02ee0b0c70187d91c46384c2818a1f096616ac98888ed2752374250fce130bc6368250dc3dd0fb21f34711931b28b24a446098cd105920e14213842923b928663e683dd0fb2388c35b82c30d861f6c3dc8dd11b8e1c949f88c130d9e0b2450c88e511fa1bbc27f8da09433380cbc88da084eb0f743ec82c30f9a07ac50c817714361eac50f8b5b0fb62d2451487b91bb61c94291895527e235c460e824b0d9e0b2413a88e5251616a213ac6bb03d64dc442e8bf925025d9c13a4a298f9a07ac0bb8a1b1bb61b0c4aa8d70943f28640bb8a1b143e28963ec87cd16bd287e35d87cd07ba302447c88a32622247450f96ad0fb6371c4d08bff13b650da50fcc0926e224e4451891d0f9a1f6ca458ccb070e32aa50dc6bb05861f347068c0911464dc448e89391436522c6624a1b85861f341ee87d91c165ab44d08c0a94331f345b187d90f9a2d7ca2c83dd26361aec3e68c0911464dc448e8939260e26845f04a1591ee5aaa161c7cd142a0b0c51b89be942b1f343ec8a7485871f343eb82c314fa26fa161c7db0f9a1f5c6e382c32f2e298c4df4a1396aa2c9c5b1979716bd0b0e3e697a5142626fa04fc6e504be105410c94512e2a027c1614a118d6a140c5c84a0f87d64a1a506c14f0389282e9148c750e923732368c6d10d963052501c109029e0ed499281c4940309b4af7444b894e112c23449fd8b8e045409949fb943210042028bd093f3040cb3b49f784120d14183821a93eb0404af849f381c65992471c7550bca1ef2246c5eb09191bae2e994048d0f1b3427f86ea8d071a1c34188e293e3599c26394e282f704240bd49c9831227224c6c04f03b626b24b9c7550eba1d4c5ab89f112e62d64185874b131a55424f8c75f0eba2cba428c6650bca4fa2408c6650bca5eda104c3030689031e019815501ca1faa005c22910a220440638009001608224f7c16d2cd127b61aa813a93d7035c9ad842491eb100ca2d46658bca25343e186d70bca25349e8866516211f1624e96be8ccb25342f287c30cca27bc3ec894d0bca1b5c47a89ec8ccb19943ec85e5129a1f1447a8cd48ccb17944a6930f13de1f642f2894d0f8a368c33289ea93df1f642f2894d289a4c3c6d349ed9a3e199465449eb9a3e1f0a3e2c6d10f8927a65738c172d5a334a45cc5df13b622e42f18b0e85130b2414449e7813603124edc5e30bca2c5a375c60f2f321baa4d0c2c92e3d21be3d58db690b700c401b905a865b0fbc1f583db07e60f340188035006627ec4ed89a1049e0bdc4f3827710b621bc19687491461279e35b87dd14d5277625985248cfb19f431c44cd806200dc25986b5099a27724f2c1132e352786a99928093bb148cbb54951853a25424ecc35728c108de070822926ce160a00ac015046d275e00a8ddc93ab0054996450f802a143a336c0150cd9274600a8ca0939f005498249cb802a49ea4e4c0152709271e00a9400938700545da4265802a09924dfc015168926ee00a975693730054bdc49b7802a50ba4dac0152f0926ce00a970a93630054b8c49af802a4e624d6c0152e1126ae00a9700935300549a849a7802a) (ReplayFast.packedGroup 6 0x1ecc3d7823102b61774262836b1d5a066c0d88f030baa397a1b5c15b0462039c33b4237846612b400890131e6e182c7ff423380221cc439386050ad6360c7998ffb0c1a401a008c0110f661ec430285ed00220dac3028371046e08cc80384c5201a06540d381ab035a3c0c7568e5f28fe040c071808f0162201440e95f108763e7a1b8d00d0f661aa434b87af0bba06ac270423782e259a2008c011086a08dc7e042338f661ebc30285dd0e3d004600881950322064c1e68733087610f41a38b6680230f342b485610e621c9c9e1836b0f621ccc3d78605002210f430d842b08760d1c11987e30efa0dc430388211df63b9c740855f06423bcc2748c4890431df43da8b6d10423a5c75283b50abe257c74e4b6d8f6a3e247ca83b50abe3e344afc4e915bd2086190895302ae208443e8391044a074c04443719f023e7c7818ead064208c44a981572d0108ce3998011079a181439887272786158421e861b08760d1c21587b10d561a7c34b87b50f5e1f74383823301e658dc44b8225047e0ddc146887512be3e7c7818ead1fa63d341b889f892bf1ecc3da88098bca17ac40442338e660f341a387b30f621aac34b87b50f5e0a4443a895f046520264298d8e8467397c7c08f9f1e063ab47e9826f0642055c1e840118ad20dac0e18605002210f4119471fa01a181c80142338ac21cc439393c30c364c3421d83cd0e661c9c1bb810f0266074c1a282330111186e3d887270d3e1a5c38f87af0c361c1c3f1843b0b261e9a30dc7310e4e12b4250856a8ad310f440486050ad20f340d581a70e621c9c2b785750ac21ecc3d887330d561a5c3da87af052210ac21d83470c3621d43f1895f0efa3f4c76b8e5f1f023e7c75683552ca5202640485690e621c9c2b785750ac210ac21d81d3139e08947698ea91f3a3f445b4c3210a112d9e1e687b30f621aac34b87b50f5e0a4443a895f201920262b487310e4e15bc2ba856106d61aa434b87b50c0a06440d184e30856186c5198eff076a3f4230dc49f0c0a1f742d0456986d615a421a8fbc8ad31cc439385750a82069c0d581ad032a3a4c7618e4d1dda0534080808f026e209c9aa966713e65b1c7d545618e621c9c0b181710add0dc61aa83531dae3d940b1889686d73fec11bc7b30f620506302895f0c362c5a008cb67046e10ac0088f2d1011004611b8b670ac210ac3028141021e5c6c0cd856906e25bac2ab930d2d3a0dac104801112b617242ee83d30f8e3cd20a0c605046e2d9c0a081b10ad2043c1b884f72dd64c3400881618d2a1a942704141821e15a41b881612a9e27bc008814096cf08dc21581610c0a13dc3d786970d521ecc79785dd036213842528b458b422cbe3cf8f368ac310ac0d98f2f02c2043c0a0842b046e06cc796856086e30dc4b6e4809a61a15861b885612dd511d679986071e5508de2158b2f036208da211c4eb2c7a205c23a42378852108c2158b2f0336043c986969d06de20248c5903922aa457489791690932011c0af81b3046e09bc8b9480989ee10ac597819b0c0e456481a912d036645bc96f862304de0c5cafb8808965f4624303918c884710ac2114561a5be042c0084423965e00c401b860508462d9c2b09035036246222b0c10f006e003c01a89ef0ac2155cb8d810b16d206c47978b4522912da60858037001e00c401a8e3f168a40b25b3d17f036240c25a6c10b168b0ccc39d4423965e00cc84f90a1006e00cc84d84a516ce108a597c0330c0e2cbc2158b45169a42825b3c4db08d92d3621180370066426c26d952d21492d1601b800f006205845a28e3f207215a4986836b2d3d2d160b0800f261a0dac0d8918d1e5e15a4b4f4b2f8856043c01580370066108c85095d721352cb613f97329657011c021906a96530124023915296332c645948229239d2ca68f08b19845608c48e44b0f86420c9c8ce4b0782b6591a571c22f2d052abe155888f846a086a1e8d76f076a208444783d08a1305341aa850900f52a9e4af8f70936b0c2c4da496b8a4625aa54dc31312c92a06564840515412146291885094fb2d6c28184ff1a7510de9e8953b255d002e14d800a8023155c21b4009a56614e4004801113e1003624a800c92231a0ca47451d894614722f9c10b0c8a1de4a93416f82de03ec2f943e18e6e0f821aec7ab0a0612cc377891b26120d744884a798922595a0fcc1dd03f129de0ac815d02be426253ac0332bb529c607b84a32cd51c0e255949a8a2f03f438184ab0a2d12ee155892e8893076c156804f094e4b046c684bb089129ae08095b094cf53fcab0458b8a9204042c54a6582e216624fbd51d047227da531ce11250a0eea2d6c0830b5929865b882c917a5297e014802304cd27462bc92790bd24a724aac95513a1297689c9097064644ca52cca590bca17a45d74a59977217845d94a578ec21d743af8cb893a327445c540178592005a527cd110bc2346a526c0ef0111292e810904b064640fa524c04d009e0dd2523c8ed0c210bd617a8761291d225e0278239011114fe29088970a7d29163a285c4946b4a749e841df83be07fa4afc60512bd27865f7845f13c125c64b88a348bdf17bc2f285e918b117be63085ef18b5290e6388c690bc2317a520c7450e9231e23cbc79705a30b441358271208d0b46168903e946f1d1432640818102021c1784a35a35e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23dc3264509a2ba45a4851917b21e2452c118850887ff25bc6c18d3107fe33726c1c96f1839355e0868cbe9a7b000c5f0969324b51a6e349869b057534de1a989f89a3b347407380e523f134768ae80e92309344607280d920f52db60ad814f221911d623a908923fa418c90e918d02b62db2672c0d901be40625c5d0cd21860c7c8584b6982aa430a4a2cf771cd63dcc7b58f1116d2012406c803712891416852938722d514068529187006614142808b8a99b754243774cd58d661adc5484cd387d62792665d227098e415a53cc4e914f119de26981c088eb11d433b4cb98c4e144a526c00f2aa629342478fe4995b4b442884c89a6d6399223ac0e508e92fee3498bfa8b3f01cc037859e8cd708c499143f7847e4f9a14cc66b011103161fb8299191247ba005c1510015026604c80c4995316d42ee4ca1991a06c40b04b7fa2be2dfa25fc4bf0151323634a86a509b9261634a86a509c9237e46f834681d70f144c280eb078d237e46f834299130a7c8e24bb38e6e1cd45d94b39934e0d1a585c10f16712be640e8af909f62c2a005c357001531c6183834894fb012402290e894d729ac53e91e08a0b457c8b590f3008a4e1a27ec4fd0a0a2c2a630c00f1d363a340ad88189053090c41443f787ee0a6262fc15b25b1316e34a86a7052531667078d951c1e13ec6ad48358d2a1a9c14847878d3250523c2c6932fd91c7e38f88348913127c24447098f0a1c243c34c578c7a18fc7104c358d661cfcaa48e168cf719ecb9c47279a3a1564a7242878e4e440213dc28704f5306e0aa9322982b055460a4c17a14a451c89589f922c530560ad90c4981b4d24969809c97cf30345f390c9064646ba608c3ef130e10fa606cbe706420c7c856407580ea46da13ec15504f92fbe0ad932097cf468485f832724092d161f78b4497af0b9c5e2c3ef087d2cbe0fe94c3165d0d7e1af873b0d4e2f12399c73317ad2df684e917522c6451c875912b04622df241ac835211a054484c4be3838a2e3c41d93550ac10c561a7831506b12be640e8af897931ba462284ff186919ee256867b27be020c5e44a6b94fa29aa5f0c14f02b644425ecc6e90c8a19c479a473381ca1cca5ebc73301d203848194bd3806600d4018901e97a349a4305926e9793127c9d24bc5857e4c2a1acc359241a445c1ab91d286b30d64884835321f10d661aa835923952f0e1aa835923992f061aa8359229d2ed61aa88669767047c4bb4baf8c8e4e0a5d0c0e7008a053cb49936e949b00dc0738a4c97230d4c871486b81ca21aa38fc1550e3d2e3e0a797f103892e2e28284fd1a6d2dfe852916b21e64534898917d16fb0d544fc4a7d845a08c453e91a896db0234967822310760b24acb4b69a3e6123c8fa4a6b94fa29aa5b3c49123012d160ef81ff165f192439d4a7d869a2c62535c22f2331293624a9552948700dc9914391845e0c8c1c84a29908a07c24f9c04f046a02224ecc54127c526c653e8b48846f036411b495f80665762204ca770811227e0469640906b055c0aa814d21c920a60258a4c9043074c28d47b194522f821d0c1f707420d0a399c73301be039c8214733a05e038c8ab46778cee41b406b902e8e631cc43d88732903b140c27f8af08f63038c06e90148e6740cc06b906e8e63037c07380d920351c9e8ed835523d91c7e0ad814f211d0cee251833a8cef037c06c9016867703dc19d4309860e0c244d389b108a515a6118839182ae593c1c84567876a28ca2b0d02321ea280486f40b784da02da23ac0db01c24052230c3a50fc50cee19d9698819705540654325822e051211bc1552cb604aa119c83b2889049e2b38148800f055404e827d103e001c44f846080231ecc3d786050466004409383250c12182c11b8ff31d4206c40cd849f02da17742cc8e571dee13142a0855f0a223b2c4028109105256c2192c127002208cc3028ffb1d5a1834803849f064a57a2093c0110466181409385611ff6183423a90068ac31814304860b1fe611d624f8370824f00440938f9f0c163e42093c0110c0a049c23a860b046e15a40da81a10ac115a609087b30f621ccc7d98347064217ba2b0c60b1cae037c3d98605046e1ebc77b85610ad259922b0c15526bd11d609380110c0a3fec30690070ae60c963cf9012824f00440aa82330a8211d47fd80e70c1a401c806855f1dae04040938fc1064259ba093c10102aa06d40d08e5f1e06023c09b88351c32209c192935510361b8c4f992f1024d11d62a087b30f5e1814304860b046e3fcc2af8ecb14d63864413832126aa3ecc0da81a11cae3bdc2ee80df2d15004611980110c0a3c9c2b084748bdf17bc52145619e66158475b855f1b0515862b08f370c371e7cb7045618ac205cc0b68f151d0a186c2ca8d828c371ec434f86970f5e1f8c30d87070cee3864a3089d90a820d3c9588f0c8cef0c5c19183211e123c6c1f7952e8c3710a42198f1f16d23c6a2b0c49f0f621ebc59785a102e63c541188f110ac23cda1b5c1670b3d08de3058ff684670dac11987270e621ecc30287b10bda15d40b382370c3652bc7ff461b84661c9c39887b30c0a1ec41b585ed0aea08dc008860b02ce2d122b4c4c50bb90dae11b823300221ec43d786051e6640341b590130ac31c043cf87e286d73fec7c0836b1f3e0dc63d193c686d73fb4248804901ce) (ReplayFast.packedGroup 6 0xc8c1368b6e89c7138c37986ae90ef17942918910814303c405048138df61aba3cac4ad09521c1a3b9c23124411c9e25496be8e3f003c2478fee8e27131c53446aba84a371234fca2314a2117c50446758b6a19d234bc8872d6519ee29192e68cbf2ba42018aa88cbb1ea43ae93d3265d15d64a189288ac312e447640178fae1f7400b8b5c8aab179459e44df95fa13e458843cb8dae26f21c7c00f08aa57fc79a8ffd1cc25a3476c411f8aaa137c27f8d3e80f7149cbe34017886601ec0d08017023e10d437487210c8a1a5403d954f07963cd409695ff085e003c01b87290d4a1cd439b838f0aba1564ad78be107d629ac99143cb8f3e19c21c7c7b70b92067649a85dc823f01ec0d0838f002e1cdc374807b0e6a06cc08f819c871f005c21086e900f610bc3db83cd0aba0fbc1c78da70d3a1a9c15f94d126150e3e34e87290f961cdc35383cb06ee0e3a0cec4a90d4e146c0ce953e8aab140c26f4511a51e10921dcc49105050c2618483b8865b1a5c35484e0802f1ba4196807b0f6e1f8c210867b002d14265a4817f1a8114161f985dc899f11042478476897f182c0e3444d914a11da196c79f002d0c5696083f50699077e2f1955e802f005c0ef86e900f6005c18a87b70fc6177421081a11c350c5600b807b0dd21edc3f184210ee60c542ae81670f961a4c35097a712690c56374801700f61edc3f183150bbe10843938577162a3dc427f860f11e223ac5b08b25089a2d6218ac01700f606d4374807b0f6e1f8c3b984210f9610d421784c50a8253ec25295e903423dc458a84ff0629005e03d81ad0f9e005a18ac733062a429489890eb20660cb448f43158e3e1ccc18a81c4865b4d3cb324315907220ec4129355062a144486f891f21250c568149023050f0424ad8401780f6005c3db8315050e00445a5428780f6005c0da873303661e543d185950efa0a1c2ab855f1c021e2ca5a834f065a2c6425f84cf16522d9c28244cf982a07145f7883f0dce485225fcb19230e2fbc90c4287862a01ec3db83db07de10841f58017036a1ccc0d081b30f2a1e8c3b6877d0a821c7c25f85550e762d146d88a6b050e2dfc0e2883f1a7a182c5a542878e3e1ccc1438c1717c62e3a25fc76d0aea1ce41bc83cd071d0c5603d8017036a1ccc0d985410aba0c547588f3710263b6a18ac7a300f606cc2ae855307b610841f58017036a06843ca876d0efa15049628b450c02174425f8af9050f1ccc18a828701fe158225fc73314262dfa00bc07b035a1f3c03d81a103661edc1e683eb08420fbc1ed8016871f2b645b28aed1bce2a5a00bc6e90b26537c3ca87a30b2a1df465c851b29a2369c26284cf09a6174403680d514d6080425f85090aae157c00b834f027e1974a5a89450c0205041c78a968cbb18040a08a97071e21da00bc76d1c021a7c32e80168a13180438f8ac3028229745258509195a4b3a25fc7950f46165414b82b90cbe155c2af8453003a1c4c09f9765296a00bc35584be8e27380434f93c08cbf180438f814123fe14245be8c2a802f1c4c32f8017080a3f5a00bcd33179e005c7154713999e2f7c66f8c231706323c201968e8cbf30645f48c1f16d61b24bdf419d9b4e537425f851280f710d403d86e9084231b44e18f710cbe06640ce93b3085e0fcc3898733231e2c546d184ff107248fc8fb908520ba203414e84248cbf01ec374842113861c4c32f495193760de232fc07b1ee20fac2a0842f07e6463c58a91431b7213fc90b923f23ee056c0e28839101a20944a8865f210a5cfc89049c380f6077e374948080f71e7c807807b0f9e008421084350f2a1e7c3d1876d138e1ecc33f8cd300f6463c6dc85271b4620e441281df033a170c2ae89c283bf0fac4cf85950b26304403d876d0372060c0ef49c78b2a27e24e1c54121b6247c893400d81c6003203cc0bb00f110260aa8408816f038405b49a186162a6a35ec15715c5197e0a789ec8c631adc4d044078086101a1c5c22f07150fa6113949c87430fa41d04625844e5b52243c631090d17565248624825300cc09445018e7e1af227ec0df0ba9139e3bb89c683c71ddc4e141df83c615740ef44df9b3613ec6af41df8e661df42a081df15f20c54509850083c7149c3d985c1135a5c1c350895b03c6197c4b241df8e66149c3d9876d0b261df42a084bd27d6139c26f855d175e077c1a78bd309fa284e66e8d9289fb45ac852915f14fa4e1c27e918693f31f3c30d8601028249ba43bd1352172477c8e391f11a6e465a1c7c877071e40ac136913290ef42cc1369020871f0e3c13689f920950e3e50991a7207e21dc1c74b7da38609b48334475904a247a03dc5930dd2144c6d394dd08ea36f42ae8527251a066426285950a821e8c30d842100f6360a23ac6e916fa164ca6e8da70f9e18043d1847502830504bd44dbda7d6144a6dcc0e501ce47da5d7cbaf08d136de21087ca9b635c8ca4c85290ae92df625488208ac31c7c5be81c5107220ec41293552b621582059cb490b4a371a03dd065224e422c86d921f249a02cc03d4da781e2517a32fc65f0909368e9a481c502b6430a5c7cb8f17de43fa6c9cb8f220d337666e8b8f2221360e822910320f242dcb4b934f123d204e48f882510724d22059c82710564d5440980b3059210920bdc09102f50d4e1aa835321f533761188bee91ef)) (q (ReplayFast.packedGroup 6 0x7760ee950489ab31d46338c530cce30f220fc091083d134613788030c45084e1928ac2812f025cae78213005d11ae07482311279105e3b78114854b0c0c1a341e183c20a9413343c1808e010c83b43a985ca5b3a1cfc26f274109fe3cd87910e750096596827f004a5b7a1aac57d0af2351a19fc0d702f65594a3d425d84ba537a192ca97079e2bb2001c003064a17b42ff900a864b2754001c003057a000c5a542f18e7e1b2ca9d923312960e0447e951f087d0af63eb8f70854f0e4cc008208846f10fc1ce87e2830b31bc5df83cf1a4101f6236846b010e58aa001c07d000619443eb818484470c7c5b84185882e0af209ac15302be4392040c15b029e442a001c00301025bac0dd40a79e5e029c7fb4003810201f40de86511446000c2148439073e105c19f9141231a449490e83b502120d5409a8867052e0364ae79088800702040de949501021944511807d082e000c1cf9141231a422489280911a22280a001c003037a282407b842714e21c0c8c6926b2112195419f921d24b2540c68887732f0503060738866814f183480140a58e0a55ea040c07d075202043288a231412029420b96eb0382061406084d109aa136417887e3014e10fc11190d9231a49ac806921d24b20a9c1908539046e4222053c165073a0c92052ca09144613141e08197014e14341cf85ad0e0a10e43f185ed0efa0cfc07e918d224a487406f83550de62fbc138822b238249bc8eb84ab014a4f722d6ca23098a195413785ed231a49ac0ae86f28a1b029c2138429067e19541378a590de646321e0ca09038203042f6870324dd0bc6ab7850d02ca0e6419242238b5a0bc419241858b36045c20597d2814b04c44cc80890476292a040c3a900fa19445118a090782029c0528185082e5a1c8c6926b02ba037c50490890be6023413782230caa0a5c38280808cab47f48fd860922b5029632883a914120f040e0811100fa02922f9ca59231a49ac84480df02ba02340e2d5c10389029e831905f0c1240da052ca09082e063c80680a7014a204c28943a980fa0ea403e85f30186070432a86510852044406184c504d2105c37d81330296463437990628df71b1c9fb8079031d1bcea5e94388cab030c0e08111262a4c4c12d818e8be717cc2894569864214e42b4465180fa17ea2f9c07d0bfe1f742f682bc88c3100c93943a98bf628221cfc5f324950bc607e96c505e25de411a839e848f1e4c3c4873a81a7034c9e8420194ae1ef203ec07d13fd079e10c83748287197c5af41158216549a03ec65100fa180cb73407d80fa10e403e8651022a180c61097eb0fc655f4a85407d8306194408a81430382180cb838c21135a5fac3f1807d02d61184099407d8e725344a8584ab0e064cfc03e8133068a076cb1f8bfb0ed505d63648a148287194432a81152b2203040cb860318425fac3f18739141e050ca688200828719540a184ab13f249ba0a1cc211446267cbf587390fc6283c43a89ad03060ea4a85814302ea4fec1a781e70bd22cd20f3ca2324d647f490e90d924b214e4b2841438286022444b81e7087e091c20d837b0e3a1e2418c87e28cab4c4c12b86031359194608a85128b1714e42c545f3a48a18248bc45bf8f622a7a271ca3113f630921e0c0f701310e6e0a890ec81030204a704115933e045215ec65524d50976251849d08a504564ff87dd022a097425e96b084bb045428684bd0fb21ecc0bb81870c0627e4b838a23135a138c409825d03ca25e42349621032e0d2c1e08874822b04544ff41f3868a545c39c88470b8d026e357809b12f104560f981bd0f661bec50d86c105d61bcc49b811527ea26aa08ac1bb026604544f641f38fba27fc0f981830f660af430189f90e0a1bfc37d81c129d61e5c5d8926c857b07cc0c381830fb21eccab78603143627e4b8389ad0e0a1bcc37d81c10266269c1a281e9131a077440984af0b7e4e5415e841b0be619445548d5d153507ce4ff81f305d61b040c381830fb2180c50d89f9135a109c37993f504ae5f2c95f828d052212bc0f4823d2b120eb424e8c470ca21c34554439987360e6404441f393fe0bac37984f7087e1b040c381830fb21ecc30189f9135a4fd412b92bf051a12bc2df939503d226340f994c30ea20af439d841b0ef2194454e870da4522a6a1e0c5bb07821c324ffc60314111f06922923f0c1a45e2386c7c1289a1d7c6f843c19292251c475888113fe1c341e08c310e8634ba4ffc9ff15460bdc1e049ff98ba27fc64043c1a4e651ac1e04ae398262f6c5f2810d181d24464888b608ca338b46fa8e271c5636ac2be8650953737bc68f87bd129625244758a9a9553367c6b184f915392a8e68789ff1a5d2a766cf8deb2a52387a54dca9b1a9a27fc6b74a9ba6e24e3a53ec63d0f5a0bdcb93928094bb0bdc3aa887694a3140c4e8448d8afe1232329c6531b6615f42bc8dda84bb09746c8433f96da0cfc8774a4baef20d12511d23122e2182491b4a0994462824304860b24c1288e8c4918d0c0e460a50dc08519911bee37986fa9427095c0174a09a4ce183493549f994362cdc2f38b1693db180c2e144e3897a1b043d989ad0186095c27146fb8df603dc4f348e1896e23846f448138de6204a4e3cb6315de2b6c00d8b268613042c293830893872a8c54e801b153d2516305924a92232bb40868ad891e3) (ReplayFast.packedGroup 6 0x4bac18f955886c706cc19bc0b50a1a0cdc1b18b0f036d0d8e1b180b50a1a1cdc1a395a52c061a9c1e487df0efa0e443eb84290b1e2f1c6b986791dba2cb41da8c288cf304b433c4391816a143439b83472b4a580c0af87df0efa09a41e98c6f024a3a0c5968f1307223c1a092cb37001e00dc09695c72c16295c0818125103e206c42486bd045e581235eccf10fe90d8e59b80b50a1a1cdc1a395a52c061f7c51d849b0c761af44e983628c773ca47418edd165a18ea35eca3b0cf3571c9d3960a8b1f1a9c39b83c9030a163a19bc0b50fbe2cac19b463b939a04a216bc63b0c1238cc7518f931e920b5c72c4337816a1edc28681b5048210cc19b43ab9e4a560c35d43a5825a571ca4b960a866f02d40af800f1476126c1d28b8f066e3c94596800c866f003c22a83372b8e582c52b8ee5098e58c47bc881f100e28021d2ca3b166e1f7c5298362866f126c59b877d001e571cb058a57000e14e47c9963129ea1af205ac3ab016a574c3d087f1073a4c340a9843115960a1409a8b4682d7390433c8e42816b0eacae9816b0fbe003c22a86450c92191c19b819902225d0418b83972ae20e9464695a9032e1a7c017808b1fea3d2c72d8fbb1ec6131c05a43a58756066c19bc3ab15920e94ad481bd066e2d9e96f8153001e3cb47fa8efd1cb6131cb4843a58f422e0c3eb83ab2ba62b243d087df03663cd40968c5b0d4e1cdc1e48b37074a1fc421c81852b962d8c5b34ac98f42403c0d883aa94af3d243068f4687571e8479a843911162dfc52b812d0f42003c01b8f8315920eac3f8839d25c610c45658285026a4c8a52bca57085e06ea52bcb7f0fbe10bc0db87dd14ad1d360078eab200a3c043a68e5c975f04b478780e11c792d1e9bc800f006e3cd4534c12d26451d3629c8a6880130024007869f0efa1d3407f8b4720012e76654819f02c1067600784550d4a1a540ce4b7f88722dfa5c8c00f2bda4e8477a4b8fac2638f25bfcb3714761e843f895cd16fe2e0eae88f3496ff572c1b14b7d9cca39dc3068e7896db1924a444a3b825a3c940748f0e940b003c5028a1708be28ea09ac135001d2dae00780370fea554c9aa8f251dba5a1471e4b69801e115478c95591c965a447754b67801e00dc0e79553107609ec9aa8e451ef21b8c7714b639e3205747db4b47a5663a9a2c7c00f1f6e3a44ae18eea86c7222c3be800f006e4b5caa988d91e522cb42c7435f86c60d7a56fcf0b04563c4a24dcadf297e08b479e41538936054a0afc15f1ea63ca25a2c049008639d259bc00f092a125c7f8488ba832222a004c77d001e40047fa8ea70012396a596c00f08aa55b20cec7b703392cae2868b29acaa53444b04b0f89ae2e7257cc9610a19057e0af815d1e252b7ea5f8f6882a73ca40a98eb49597011c0228eb89593573411696b72c123d3a13dc22d04523ce204dc27b01352a6e5898a9b15952aa62b9800295474b2410483750ef25eb2550c39304110dae34e869506d52a7e0398071172929265248f1302a23ad2524c14f02b63af226fc4df14912a760238043165641c4306907295372b7c0868b16953308ac11791928ed725e4638826686d715741b546fb8df61daa544c7b3256d0f961ec8ecd08560f921b5c79506d52a1e8b0835722a129de24e8a4a875b021404383ac94b32b742018aa094af135c2894a4b89ae56221cdc7c9087d04d624784971fcd020609a808107364592524caf9168d1b7e36f8600948f1dec1bd4a2b95122a64543810d1529289e5818aff14472b740868ac88be717cc4e3840508062b1a477c9cf0add1e0e3aa95390f05219e4338d1a8eb71d6c4774a1b8bd617946c74a1599123c3a429c5eb0bca214a507c4f906b1280e32c92bc86a72f0c1a9910c93ff27fc0ad8b6893ff459c0ab90a093f717ac84048ef8eae335a28cc77b0a311a5e8b788ef0d2d27e614e93ba9387003c7538efd2b8640024d5c9c3135649924f6c0490086420a4eac26d03dd270e24c89c28813102453b89d4826b057409a479b8f3633ea4ead16502ae056c84f49c3892a495a4d5c49724a519a62ca859301110a663348298931b2e448724955a48625c44aa4953961e42a418f90ba8f0f0f4c3c349518582058249bccd91ba923de24c858c91df1824303916c8d771aec62248eda1960c8c8d8478784b21b143c287870d5d1aee3028bc928650876363821c8c2705cc2cc427783d61aec13b457589fe184c47788ed261215d2169ca2b144e0b4a47ac4b9148d1bee2bc86fa8d2f48b430691728713100c34b8388865713e419548cb9aa6252243ac6b311ed0f9639283e48ecf18fc36a886e8ec71d8c3b38cd690071d7c40143e18dca0f82401c7611005219e706801b198920764a68fca902734ec0868c928cbb18fc32e48038eaa32ea3d8c7550ebe34323d3cd571bfd1e6e6d48d7f003632aa3cbc10d193d1e46a9e88cb0c611e264a489472852259a02dc4c30982016c01743f98d6a0fe206dc8f525061182005c0db00151dce665922e8ed735d42bf8d848e1b29244a8446b8066502c4a9433f806208c4137846a82f7024406e833f02f613e4b1a4161801e11540b046fb9af615f46ba46558e6e56841a5451d8e0a1472328d0d1242e0c8491544df903a137a2f9c9c3155516b612a958a88d703a42358503253d143639087290f4d1366070823109a1))) (q (q (ReplayFast.packedGroup 6 0x1ca439a86a70e6e1914390819b079206c40dc8345119e08ecad0898b12da0f4c31780ef2bfe058433489cf0bba5bac20e85c900be292415485df0fba1f3c21482db040e3f543688a2d040225343f7861109bf4c8c245cfa104563d9a0dcc0c900064b7c0cc87df037203f4382945e8373066404182a913c62b2caf580030f3e4de4524805f03723cd2218c00f1f62392c3718eea8193020c0cc8f430e6e0d2400b80c90d2a10c423386a70006121c48289d704263eea218c08303323d0c001879f002e032407e84a92c061cdc1a489d70f9e10a4218859513e60b8ca4384e31fa910c600b81990106000c3cf87df0192121c7a187370692580c3e785d10bde17fc80840c9810606647a180172c061cdc001879f001e115439486a70d2a191432495ff086232340dd89af0382032413496151e9627fc7b1805f12c510c621885db010606647a180172c061cdc1a48ac288631f5c001879f001e1154aff808303323d0c00b96030fbe1df439487350e6e192432387210bba26742e49599083a1f7439b8349001e00dc35d82851f1e3d1c096822f18bd0cae05d819f176507b626f8fb08333000c3cf900f0332005c00186a70e6e1a5432481ed0c4e135c148808306560d140fd87dd29a10cae001879f010607b45358f3506564b7c218848583960b04ad7443185821c7a195c7dd002e0664390868d033207b426b8017175e020c001879f14d619243538695052207fcb0185d11e6a044431384f70aee10fc3e783fd040e277c1958363146a31f21b1c2070bca2ae2195c00f006e31345688c6a816f39847578f4f1ece02dc13794b32bf907b60cc8017001e115439b81ed065632841a3432b83da06640b0832b01862db2195c017001e115439b8ca1069507b60cc81610c9207b406181fe83db020c390801703320cacb01868d03d90cae0078455194107b604180030f3e29ac3be89df001e1154aff8a3b006e3cd462f8fa08333000c3cf900f0fbe06643ee851283331f5c001879f002e1e8c3ef87290e6a1a9c39b86950e4206640cd81b10bba0a442e4832b258257340f6838e86571cdc39087350e521724acc800f08aa57fc51d8037068a126c79a92df149256bc99141af801e00dc1954199802e1cdc00187a3068e1f7c39487350c92191c39085dd033207fc0fe801f106a02e44ed899d176615742e441998006005c3d187df001e11543cf8737068e29acaff86950d3a1c1c51d86a7051a06bc2c98363050a04440cc43638bba005c1b18675036d066651d800f006e19143239485090a06621d5c00f189a50d461c41afa63a0d8ca428285022206ba1c8c26b04de39021b1c6490c8e17744ce81b6839704b4524833e802f005c00180b58f3e403a00bc1b3086606d45d786450c8e000c05a8627002e4a8c3cf871f0952020c0e58a6b1e6a04442cc81672b5e0cfa19bc7290e6a1cbc32487212c5a2cba195c11126450a1639b8349075502d62198a3b016a19143238003010618a400b92a3039629ac79a828505ab01247f74285822206e600784552bfe290a0d7c6450c8e4a8c007803703332d14991411182aa056c74640b58f3e000a041c7a3000500262638e608007003c22a87df016a14340af80030012044416a8199010625840d78c8d2b521a7c0cb89770e62022c7968ff51cb656d4b3340838e6e020c11f83452e8106be004819b0005066600481990005002605a850d0fbe00240d780b50fbe2cac00480030fbe003c22a86a50d2a57240cf84e10fae32a20d7cb292b51002605a850d0fbe1cdc00483472b4a580c55d4009800602d43ef81a10a1a2ca40078455166e3234004400380061f7c05a8b2a80070a1405a850d0c922cdcad480031922128420e81af037a51c47968f991e9604b458340038fbe003c14295a908aa323434f80b502be1df451d81af20023cb47fa87cf039e000c41e854111ae23da0d7c1af07d60a14ad48b67037106be14295a90efa06bc4e14285816a057c286800f006e1cdc19b8363065625846798b0f0106089411c823f175e0d1496f813308622b2c07f8285026a4b5c415833f1d6a122c794433f9486003a195c6a70e6e0d8c1e480b50a1a057c00784550d4a1a54324833f0e02324425083911ae6163c2708b8f06561f1c1a28429178e07147928edd19ea131c1da8c26838b04b40e2432b971e003c22a86a50d2a138459b826907a61af47948f251dba3c8c9d0808f088220144f888950af20cacb3146bd84d22e3c0af812d26be2e4220ecb450c5e3d721c8c6a70e6e0d8c1e48337016a057c28687df0c9206c41c887c7068a1f5c0c28b6887231f7c05a833706c60cfc0d8850d0e02563c0af888d025e262c317839100c22b7c31782690d4e1cdc1e481cf10761f3c21482db26aa521c5168b911c9d0e4605a850d067e324425087012b1e0cdc1b181b1111a04bc4c5862f1eba09a459b815f001e0e447928e3d01c6577a1c8c0b50a1a0cfc64884a10e02563c19b836303622234097898b0c5e3d74007815f006e04b4526433f966e1a9c39b8363016a057c28686950c9228ec1c88d730b1e0a445c787c7068a07147928f1319ea3c1c20e8f0f13120cfa0e2d60b14ae023c13881c48b1f06c419b4391816a0d8c51d8b37066e057c28687df001e115435387370d2a192465081b105221f1c1a2849b16d6265c50389d329b6) (ReplayFast.packedGroup 6 0xa1673f81af181a3e9213dc0030d3a15ccaad850484830004001801f02d712b4a0b8b94803f177c00080030d4e1cdc34a864902d6275c00f819503560a4412085db0ba610ec1a381ff2c063bc40928f831f8a10ac8048eaf1e9e3c1426a8fd50b0e09ac1e842418d4e1a5414887370c9210ec1a381ff2c06090400790091d5e14e462a42418c921a9c34a82910e6e0d1c0ff800302720b4a00fc01f0ba600040e4c7cd0c0102ee5b6869d0d4e191432481b7290a0afcb8b8f451cce02ea092c0030c8a575200fc16b0002000c00f80b7024a06662da9296824b1a5434e8125000600040b5801f016e1c1c16081350e6e0d1c53581b709ae0664a4289ed1e6a04b40d741998002000c0b5801f016e06dc34a869d024a1c1c39b83470c924aec0fe8087149502de1cd87e2803f04940b580010d3a1a9c34a86450c92007c0cf8ca9173a0a4426296d316da3e0c7e28427057e5c5c05b401f824a222c0b58001036e109c00f82c109ae04d47ab851303322db4ac2826901720c5cafa95cd01763c64741850d1db9066637486a70d2a0a34a4293411e8a02ec7878edd1e3a107c73240bb9116003c01b8a68803f00040b58125036e109c001869d0d4e1cdc34a87070fc6007c1a5839316da4c4c05c85dd1766556caab401f8002000c34a869d024a28ec59b816b13ae06dc213888b001e00dc3539585051a066419580bb29e225dcae682bb01fe573c1208e67030a007c3fd932316590666a42821304810496445816b0002000c00784550e6e04e459b8a3b173a07241a395a52c06126c0cc8ef1024a578452b801f2c1609ac08192db139a1fea0e4c0030c8a19c4000816b13ae1f44213813911161cdc324827b062e0d2c1c987c7016609a46b9801f03922f1a13dc16b036e000c32286710002275c3e884272c8a12847ab82450dd204e435386952b4a0eb4146827b290a0ef42e8830f0bfd09ee3538695051a28ec59b888b001e00dc394869d0e6a1cbc390835f0482032c0c28bc716fa27e49918f0e84833c64af0843483930f4433c8edc82d700040b581b5035a2ebc04182c107d610bc79a8a6b05aa04d40d74083836a06b45d7888b0342003c22a869d0d4a1a543248b370e0e13841f783eb085e07fc53582852ba2020a0b5c001000604e459b819d0b4616d40da81ad04821ccc445842f093606640418b8f003e295c1d286790646536a041c003284a28845b5401fab8e3a0a000c62d0c5207540418001033605ac1a484391e6a0d24096815f166e181400f82a913c6122c5658b6a82d700040d989d70336020c30280030e9e05ac0e48e3d1e323b745ec8f0f09b23c4a0e4c15f0d4e1a541488a3b166e073c41d9355086207246da8b1916d6011c7218f510c463b820e4d2df14d60e3a0b5c6950d3a1d3c35382910c0a003cae98f831e6a3f147ad87d3084e0e3c63d92df05760c5c5508955039220ec9aa8845073e05aa065c27b1b023cea000c0830bb21cdc00089d701960d2421c8347111a084c7e2434980063a22004c0091ff9032e35387370d2a192414880cb068e07fc169c2130371032e34a874f0d4e0a4439b8b6d1f8a0d2c1094001886606844458083166e181400784550c9228ec1f583ef03fe10bc3a7849b1e6a072c06581cf00024b6cacf883b26aa02c4057826d25d5066639b83492b0618ea065c00f1ffa3abc73087131e09020e3028003001e191432481b50362020cafd94710872580c8048f351d5e04b429c80ca810717642eb81b50362067c30c89d70c0a1cdc324874f0fa61f841038083290a06641a381ff2c0613bc62441998d3a1a9c21382bf0b760b4a041ca3b0362222c0cf81b5166e003c01b86a70d2a09a405c828d2bea087c0cc95cf052e020caa9886b008e3d42286c3d11e39066651d888b166e003c01b81991cce554a271cb6d068d10d60078f191f6e3a447758e6f0a721532169c00f08aa56ec78e8e951dde153473841cb801e00dc096955283332854041c88b166e000c5ec8b2d05a63c3a00fc6a50d4e005498680a901de546c06840038006020c039806d033218d421a8003033218d400f80830f9e008200fc1990106013c02680030e6e069c3d1879f2c0e06b41a3801f2c0627142a38ed88333020c028804d00061df400781350332072c0d190011fd23b442c58ea683970664007845501061a9434a84e509c5066604180710396066457c44e398860144026882d140902d62168a04810702d4001808301f612a431984358fba146a0ebcfbb1efa3e647b18f4b1d4e3bf413581d6816b000c04180fb086a066405a4435810618dc00140b58e061432041c083016a10d2041c08313ae000c21a843d000606ac0d386a70e6e1a5432482910f460d1c0ff81b90fae084a21ac083000606640e589d7087a003c22a8c8d0d2a000c3be86a708563f3c8008fbb1fea3e647be85691d4e068c0c88e5b05223bf41378201898e0ed45c341cb81061cdc0cc8003034e0d1c0d581610a1a5694b0187d7001e315461f845f18ed06e639b8347111a058400784551ede3a447a08e4b2ab223c47c341998876000a041c4350005005e0e58f348007020c001879f002e013c245804d14923cd4028871f001e00dc020804d00be4c8a064c04d1db23e847e289f51d5d005e001879f201e000c064816d0fbe1e7c0418199002e15dc007803708aa)) (q (ReplayFast.packedGroup 6 0x5fc6e085090ad656fc6d684731aed007e00281b5033e007a05dc4390009007e3249471069210e4b018f351d5e3c1409693a6800f503c3f140058d4e1a5400f800701760a445d781ed1e6a3e0c7e2839115220e440078f4f1d5e3984a37822d000a055453a845d295902ee003801500021ca439a86a70e6e1c8405d81ed07a6067c98985c90bb902ee00f872101761cdc003801500021ca434e87350d2a067c2e480cb2c061a9c34a828d0e6e0d1c00784551d663e0c7e28f4f048209ac4c440bb800e005400087290e6a1a9c39b8721033e172405d819d03d902ee39b87210e6a0054394819f0b92007c000869d0d2a02ec065c70709ae1f642ee40bb803e003c22a8eb3000e3cd409686a70d2a0a3400a8729033e000400180370d3a109c3e587e30bb6521405d82bf2b8a3d147ab8c1b1d5d001e00a80010f6e032c068842f093606d400f8f35175e068435287352f8e1a5434e87070006141426289510e3e001ca1284850332505c0b3850e800f04440078c6110320a14a798007204d034632480d103fe0c5c00f83152b9a0cdc21781b5175e068435280150e6a5f1c00087b700061774a0b84c502be254438f8f5d035e3b747418f29165a04a20d7c003001e11543a681af284a567c30484fd1df106be4af8c6083330b5c3a640d1885e06d40d086a5002a1cd4be38695003e00043db87290d4e1cbc390826907ea0a3c597834d14d62ebc001800f08aa1774a0b84c502be254438f8f5d127a567c0cc40cb80061ca434e8db70fc5007e00a80010006191432486470ce204e400f89d701a206dc4ce87d90e6e1924353869505221f1c1a580030c8a19c4374800f006e032c0dc9603093606143e883631e623dfc7fc82d113be044424a95ac81a3007c00a80010e521cd435387370c921c840cf85c901a21f1c0cec3d326261772068c0030c8a19c43ec801f0e6e0d2c00a89d7000604e400080cb2c061cdc3908735002a1ca40cf85c90002000c2ee8ef106565eccae440cb8d4e1a541468a3b0006003c01b84550c8a53a4b22888b2b92032c250942514422934ade401f800604e400a80010d4a1cd4be3819c802b007c21e801f01a233cc160871f083a00040018201035e0e9c0d8819b02be1c140e495a104d20b6c2898869002a1314245805f127a0cfc71e41c9803e00040688201035e33cc0d98f35025a1cdc1a28003074e057c160871f083a003c01b92df055209f20d7c201003e034467982c10e3e10747a18f351f423d3c096822f035d005635286a70029034600f843d003e000400187370c8a072406883d32b4257ec1008345040e06c496f82a913c6122c1c742078006003c22a8e87040e3cd47e28ffd1f423d3c7578e61025a044411784c704e2001449e40d18392007c000820104f606c40cd82a32bd6568446782e905b603444c542a3801e1154000801f0392275c100827b033606c41a480031d0e00dc79a812d038a56642b9841d0aba0aa4524827d93c6137a0e2cc5b1e6a1cdc1a28fc502be06140e28b8e84f70d2418782079e86000c00784551d0e067c1039599083a09067e28f351f423d3c7578f05025a0444117846a840f3d0cb0182070cf23cd2103c0030e6e3d0c1a396031de1080621c801e839310cc00f41999c7a38ec71b812d04f904d607e84a91345007e0008199003d02de39b834509364b7c1c740a9801e574c7c18fc50722109c7ea8ffd1cc20804782401f803e069c00f80010006003c22a869d0d4a1a540cd80a9074e15ccaf48ca10f2a1774be287e28153007c0d88baf03921a9c34a82910336275c0008003001e00dc3248647040e02a416081350482057c05b86e904f607fc0fd92c1025e021c1128f5d005e262c3fa808b2d7e4d5426280b11cc109ee00780371f06126c7e2839105aa4a7a120c001003e07240d889d70336081c0548baf1e6a3e0c7ad82c11eae04d419f8fa902a502a6001800f08aa1a7434a8ca10e0e02dc34a869d0e0e1a9c14880032ba63cd47c18fc51eb60e443f187c9134a02a40ae8ef91fe2159c7e642078006191433886ff0d4e1a540d882910c921f1c00186450ce2066c39b824102be0d1424d80a9008e10fc3e883fd040e33fc4ef8ae713365a3c52d42418006191434a86a703620a4432487c7033659142508f57019602a40a98b63261a0e4c10940cb8c921f1c06582a307260904787822d1e0d0906120822d1ede3dec7bc860d030909067a08a57030902a659b8baf001e00dc3fa8b6b26aa35cc5c796a31721005600a93ab015107260d9801f8002007c0ccc5d30391007e00f800100061a7434a81990482275c13d87952cfd09ee353869503560a440b881c30aee177c00187370c8a19c40f6834b1f063f140c283910c2210ec47982bb2c0623f40b08b7716de28445ba4241835a06620f6c7370c92138c0ff4199803e00040f686950d3a0904383879504f6292c0cc81b683db007c13d8001000602dc16980030002007c13d80b702e60aec0f6830f973a06da15dc4a90b4107b600f800105761a9c34a827b051a1cdc1a5801f000600049bf89d700020cac10981ec85a72db441a80b9033e4dfc5d942bb8952537a0b5c00302d509ee324827b07de243213dc2410002007c21795990e3e000c34e869509363cd413d870706d6121213dc4210006003c22a86a50d2a1f8c13d94811269) (q (ReplayFast.packedGroup 6 0x1f646a243379a8e15f42f494471a850cbe93c8bd4818315e4060432b82ee214218ac523061f179447a42d7a8ea4b8213fc27f11ce245a16ac63d121d030647387ef11a25674308860f0182153a169c5df02ee34ac7e542d187262a8a167ccf90849096e12d8a12819f008c06742cd8b7e287c57742c18e4a0dda151c7610db20a8a15fc1ad272a4d0a154c7d305510aee00d8ab0855317642e68b41055217643ef815e855317645b242a3880a4ee2147ca6118a10a163eb8a9484ff18fc36a869084fb2bb45b08bf3164909ee4098ce084e31e9c68a426f8c7e09446c3426b8be22c52000c0011511091e000827e848300045a642218002105a10fc0011b21085e0008246822b000408a420780021e3204dc00101350806000965c83ff000453341fb800212ea0f6c0010891077600089e683af00044f241478002051a0e7c0010ba9072e0008d8c8143000405041c9800214da0e2c001044106e6000867e836b00043ce41af80025b220d6c0012ded06a6000892e834b00043c541a180020cba0cec001067906660008798830b00043c741138002044a0bfc0010d5d05ae000873a82c317c4166937482bf2d840af8b1511ce17c440e415f964a5ed458a415381922d6a09cc44108ed04b6498877e825324dc5ad412580024f6cb2e4111a7c20e2a068c3d71245032e5678405154903267058cc1021a345a05dccb1177a340a05bc58515c102d629c925081632bac2008ad681530e4c15240a58db20e2204bc04b012d022e3a38a7c81071814329405f8afe4ad2027c0fd0a39010631383a6803f1d543ad400f8ebe1d8a006c27903b9002635a835c800f523c3428682800b1d14264400387ae085a000c005000205ac0034001801200040078455000632344c281a3032606a400f800680070004002900f000240040048003001e1a9c34a86450e4200340d2819103461ee47dd8efd1cb601047fa84c72bf635247be829103b209bc5c9404180023eec00186450ce21ba467994551efa089407084d0801b00048008003001e1a543228ea70a7205640208e5b027257ec7fa8f7d098e0034763837d1a9101060009001001e3a9c29c80090e6e06a47dd843b1f320d1c1908ab6803f00040018cf32c1a5154483823f03ad005e22687ea8013000400480050006505c807800314fd00561278d048013001c0018139000256a4092800500061aaa003c001201d00163f0800100061914338900e8003000c0008073000a59fc00080070bb60022003c001188600140018a9f00e21a9c39b86950c92001c0d381ab035a06541e4843d052207ec1a58f831f8a0e440c28bb120110026026805100062a7c6218ec114090016000806f00e6000c00385a10002013c0018a9f00e2192400283d303f60052002c001000e000c03780730b4200040038073000a0294000804d02a6000c54f80510e3e017c0278041001e00dcae68008802b4de4026815300a21c7c02f8041001e00dc004d3231e690016000800700062a7c038869d0d4e1cdc34a8649002a001438380090362066c1e482eb087207ec0e240098d2a1a740018001153e00143838015000e01340a9800900a21c7c02f804f0082003c01b8b9d036e087c96b881f08720322002c00100062a7c028871f009e01040268005003e10e42458016803f01340a98003153e014438f805f009e010400780372b9a4c8c5ec40158002001c0018a9f036610cc041400980062a7c028804d0e521cd49e1859f085a02c451c40078002014402680030e521cd42eb8619278647a405a40059886000c54f8051009a3b0451e400180061ca439a87370c8a1c840008015000a007c0d881b30336069c2e4800707a6176cad095fb20223cd40048439074e0d143e692df0ade17b2004d0110012182c7fe40098006003c0048508800f0054394801f0002000c34e8007000a06c405d40078e0a001a00fc005034e007c1e98005002a0004001808b0bb606c40d9819b13ae02a41d387d90162000c0078b4902fe370c2848ba3144236fc7c18f3520120b3c22d815d039502a65d78003001e115432495ff015202dc0fd92c1044a505cae4815f2b962daa058d60f1e69022e092801f800a069c00f8005002a0004001800f006e1ca439a86a70e6e1a5432486470e422ebc0d9819b0522172405d83a701960344ae981fb03fe4b040af8225025e177401784c501160b0438f8f5d0fea40443fc9355107a02c479a81cf0c123962068c6a70d2a0a440018f351f063f141c8960f169205fc5d140cb803e02ec001813881771cdc3908735002a1ca4002819b0b9200040b085dc803f06c4002c01f087a001200fc0050002000c39b8645003e02ec1e981ab019607b47c1834b1f8a0e4454885db0876580c5bc8b7516e62dbc6518b708197049405dc01f0d4e1cdc34a80bb052203440f6834b01963f12068c01f0d4e1a5405d8291000a000c39b86490f8e0d2c09c843b0372032e4eb8212817706ac002401f835a001600a8001000a007c06580d101760f4cad086550872580c2ed85d307561f3409440bb803e03440008015000a032c394869d0e6e192432381b7133a02ec7a183472c063cd4088940f1e6a000c00784550fc60ea4172870510d23d147438e67039604a61b1901081a310cc00240cb8006003c22a87290e6a1914b308cf32bca57240b084a11692) (ReplayFast.packedGroup 6 0x176c69f431582860f2caae85a30f9a014c581877d0f9a014c3cd80798d8a01e406183fb1d9a1c9438e8315087610ac21e949106ed0c56b9b81bc85231b3c12882d480e323f445986b509961bbc05582c52879014e3eb805300e22baa0e1c5e526e6349a038c053158201c40a186cb07f61b1417b87db1ee22cfc2f281c309661ad42818219116623f426583d5141602ac1628291049221bc38a870f000d070e7b885e505ee2c8c3a485230b8a19747b881c308060c54a0e8aaa862b326c6b38d7d17d9070e29185e50cca214447381772f22169c2578d3b02861b2c1fd85db01864fbc0de84f7038651a2038c1430dd20fec3ed821d0d8a0fec0a180530ba61bac3a587db07962d4457f86cb0f521ba4262850316462bac58994090a2626f491583b30909014e0388b1f00e20f2c0298301891a2c32029c0530fb60c040388afa8603050c37483fb0439036e0e1861480e3014c03881430eaa0fec3ed83cb03b25e5c0268bfd0bbe308457840718286014c1e5807112964dc447e90552a4a1154bec8af280e30eec582405380e22c6c06d83cb0e7e050c35986cb07f6238c2f2894b00a64dc447e84550c9a54940f48af30bb631ca06dcb1f00e30c04038875502861df41fd87db0796076418a953b0636017c4a488eb0cde0e04138849b0bb6030c346941d1a2a300c38e872505ee036c0bb848a8937050c5318d34862b0f2c2f58b08860301c43ed83cb03b230ec0a1944718c501c60a1849b0976148c3a087550d961ea43ed83cb03b2238c43b85e5062a01c44a483010a0e2314496853c8977050c3ed83cb03b21794a238c2c8937148c3a0875502861b2c3d487db07960764471887712921c5c6a9414382860f2e3eb87db1ee10da61d6832a84030c0c08596eb04020da41a341438fb2050a195c77b02290c3e3d483ca828718141fd86c5061e0cacb5d85db01861a3418984670e3a1c9439e8b5b0f9a507410e81430c0a2c6c7058c651a2e032460281d90aaa1d5417b86d901b61e0c0bb8381091706f40df842b2f55121612486890d1e1f0cb96894a86570c3c5908afd167a1bac3a58b5b0f9a2d7c2468b10861f1f3459087d716b61d0419587ab061e5aec5748b5f14ba2afa187cb210c0a1f5c5ad81d90656148c57e84851a5a1d544b58811061e0e041fe865f03865f7a242c4b30e8218140ec85230f562d7c3aa85e510ee0c3c038867b05ee0c04073892c86572c8429187d704ea5abc5ad875512d6179456a8741000e0bcc1a8832b27890bf61c997fb06ea1decb75412587ae0492168c6b304c71cfc365875506062a8444881e92a7630d43038874824b042c3da82b328ae102c17e839504c60494168444f9c625d4c16a4217842e12843c986590aca113a16ec6d92805044e08997888043008416e42618042098219ec0210679078e01081e285fb008417e425b8042096a09ac021026905be010816e89070084554429980420a62184c02106110e66010839883e700840f9447380422ce2075c02101d5117601089c888b70084767445780421b72226c02112d911260108764888700847284441804219b221ac021108d10c601089ca885f00844df426580420992216c0211375107e0108864883b00844dc4419804226d220bc02113650fd601089ac87c700844cf43e1804226721ecc02113310f4e010899487a300844c943bd80424c9a1d6c021131d0b8e01082e2875700844c3411d804204721d3c02112f500be010802e81130084044434186822f045434341931a439a16bc2d7248e183492042d78c120d02039d23f128a45e2037c781123901b63658cda804325fc3ed806d004201cc03740718ac2183a037c51b0fb225fa028d29d0f790136a9d875505ad012e17f825908520a4c0cf9466804325fc025804d0f9a00842e98600809b1f6c4bf404b92fe1f6c3e6895d0fae01347b887d700950136037806d00e201cc4c0404b80a2013403780730b4215b402585eb210e0e9c517857d142d0e9e0ec8579147d0bc635982f0874b091c536439f8d9a110a1cdc1bd1a26070213fc4b304fd0e46a9096bb15810e3e491876a85bb042c4d3816a82d352541aa82dd26564ed49c98b7b037a05a44fe437f8dee05aa10ed4d72fb2128c06194d12af60872130c40d07c24efa10cc5e511ca252c24185a6842b23944a5892883c75be410c92710dca0854130848103c626ec09f837e87133dc43eb8b4a86d7045ca064241889609020cec10f028a5b740ce436386724f721afc16d2dd64c3408792df2596155c08a435d86ae053ca3e435585161e142d6419d8aae06721a4c4ab112d0cfe122897486270f8c189931508520c42189c3e3018609648da4181862606049e2433d821626dc4c883fd06550a7614e89c0866f0aa431c42ff87b25bf217ec10b136a0f5ca2440c1a9961b14b394095865e02543e68d4a812b2bd42ec850906aa1ba42e980951aaa26c40ef8d3a812b176428485d315ea02542f385e11a69025657a85d90a120d542e9832f01820cdc19e87ab00361d6429085011c2e21b417e82ff126624c401b8457261222ec2d485a70aa2025219ec7cd1ac9030657a87590bb214242e9832f066e0304aae893b083234e219bc7cd1ab10cbe3ec8afd066e2bd419e857b0ebe0cbc4a488eb1c2e2bea19ec7d715fd0cde19b87db1a810cde57a87d7066e))))) (q (q (q (ReplayFast.packedGroup 6 0x17643e696bb01662bcc0958d650e8a34fc16180c282570f2c02596bb01662bccac686c506fa17641fd81430152000c0688347068604ac3a287a905e607a40a38c9510ee1d543eb8c9a828f1d14359863d0f521d8443b8ce314de252c4a4894d26e24d743f7864f0a662872095caf31ab6325c6a88761076234e2059c04b07f6000c06880a9016604ac0a38caf1a0204343eb8dcc828f050c025958d0d8a0df42ec83fb0152000c06880b30d9604ac0a3850302d232fc2f284b310221bc410c80710fae25ba0b4c14300965634362837d0bb20fec054800301a202cc365812b028e1d847b087d704e1051e58e8cc71bee1d840b08d948257050c059804b07f6000c1a181e90d8a56341e580b98c7a1b2c35a850301722c6c2598219116623f4437977507aa0924a2e40b98a061b2c3a288748167050c35a804b07f6000c1a181e901a21b141be85d90f9a02a4ac687d71ee20254281807d80a6001443340539636341c6ed87ab09660a42001c3fb00961b141be80a900a607a40fa892b00fa000c05980b90fae050c35a83810f9a1b14025837d0bb2563408583fb0f5e3dc404a8439016a0eb40b587531086376c062c0051c1902e61c086c500960df42ec958d0216050c1fd87af0fae3dc421c80b5075a05ac3a9877701722c6c05fc4b32a4a23f410c40b98a061b2c35a8f6104e21d14421845f02ea381205ac027004602e41e940b38286012c362837d0bb2014c03e8003125607d40f483fb01525634b5d810b0f5e02cc05a83ad0a5214ac05c843907a502d6579838102d6081c3a98f71016a25ac64d8ceb148a358205ac27110863552059c04b2d761f341fd80a90fae2a1204ac6c500960df42ec87cd2b1a380c6e8831b1c49020e1978d5e80fb1b14025837d0bb25874029892b03d21f34ac696bb02160c5c0a186e907f609a43d785130bda17ec03e90d3245a02549318159010657e409540838bf617b40ec85790a724944158816b040e1d4c37d808302c2378a04acb1d1ee21e8c1039263056202d203ec5ed0dd20b0c62c832f0a0613ec58e92ad1b11014e3eb804b07f60d2c181873905420adc3e686c506fa1764b5d81430dd202cc21d843907460a2c14694cd017e067c12d825d00fa0254029845b067e114a029c503062e09a4029407d80960fec1a587390d8a10e4a6682b7051a096c1d18079051602fc044923b0e5a042c3d7847b258e051c2b8407980960e8402586c506fa07dc1fd81b105ce0a2a029d0d5230e48bc89e81552bf25dba025c7cd00a605a401d83fb0d8a012a029c16900761b143ed87d700a60c4c0c0842f02861ba41fd834d00fa18040c183fd081a01e49e294f9291a530c49588bd154e10ac21495cf044a505c11f94d12472437491091450782347420489ab08d501e60b48053028600ec3ed8313085e0fec3d78177033e01e43c382c50189060ea219299298624ac0ca8bd682d300ecb5786c507961f6c3eb8313030210bc0a186e907f63b341f296b5090610a417f860127aa144c0a0939717a2464203cc6b50d6601e457988511ab5031636580551232250c0a087c280f31ad43598d5080a709d401dc3b30efa014c3e683150076050c1e58467018a380c433979700f23562062c3fb0286014c3e6831500760ecc1e584671d9a1c9439187db0efa05a414b86e9043a0b0c2898485018a109c215841b0852120c0c1834d148e4b7c3284183adfe2f9a062c14300a61f3418a803b07661b141e583fb02d21f6c2338ecd0e3a1ba410e8485052e1df40ec851305861c8c2278273059a122c21c828b051a533405f95cf04ae171c1cc83e1030611ec91d86d30dda0312245c7250e3a0de496f8be6890b31e4bcb8c40859b0b3491f427387f6014c3e68315007605a41d987db0796050c2338ecd0e3a1c8c39286e9043a0a5c0ec84850a260b0c1a68273087200941bb839b059a48f2139c34d07f60a5c5e2823d04e6573c0624485852e10f4a318485069a0312242c28b299a064c2e3444f8ae6120c301923d08765c1cbf285c3059a041c386421d8dd208721d9c14302d21b3c3e68053062a00ec37483fb079618143eb8d311c1a38943d68251076608746b843b3937a36a20b4c0530f9a0c5401d81430dd20fec3628169079618143eb8e0d1c4a30742e9941d0a6a35c4161851300fa1b6a0b4c3cb00a61f3418a803b02861ba430283b302d213dc281844f17e2535c605444fa83a0b0a1d9cd2917d65e5ca0e8cec82d3050c3e68053062a00ec2338a4107f61b1400d844f0766380c6098cd105b614d4208834d02d20ae21d9c6b32f2e38c44398875076611540f48c7288cf176c2e98e032f2e3562227c0530f9a050c3668da102861f3436686c900a60c5401d801b2f2e0ecca0e8bf4876732745f88d7d1ad100ee0a186e907f61b1458d8d070dd6174c3eb87db0e7a376c6e8803b17fe507429a81e9058635fc061c6cd10e900ee3d686cf04a2030c579803b1afd030e35980c329ae13dc22743158f9a014c18a8b2685231ad41488bff05b614d4a1e81e90156353a18ac3b30bb60c543e680530fae0f2c6b8803f9b5200fc71243b3862a168c3e6805302860fec36284671c4a0f2c1d98d7100f2271a1d9c5a325164dca18ac7cd00a60c543ed831b82861ad43be8f712aba140c378887311721e6a18ac7cd00a6050c1e5955d062a) (ReplayFast.packedGroup 6 0x35ac48088c912ae23e4988972b0a461d1c02a82b5096602b424c80e3006257b440287f914e61f645414059958a35ac48088c912b2048c4ab88f926225cac047845f0a46199c15a84b30e8e02b4303849901c600c435c863d0f5601640098837010657b4402880b117e142c27684e902f21fcc22282530fd1020e3d5863d0a4612cc22f86b912ae199c5628747015a35ac47c8901056a126430388c926225cac047895902460164009883700fa1f6c6d5407da6225cac25987ab00f9004e07180311156201c28580af09da13a43f98445049a004a03ec4ed02f2093c3f9407183aa0cda02ac52308be25640ac853a80a71f6c00187d704ea01c47b8807d00a62c6c02a80bf15e5015613a87d71ee21acc36586e907ba5aec96e872527e22c8c471894b26e223f41c38055051e30245cc407d963e014e3eb80530fb65092029c07104ea1f34041807d00a618140ec8b3b0282511a029c60503b21d043aa86cb0f52148c02988e310ee511c4a487171aa62af203ec08304ea01c436587a907ba1f5c3e6928b1582282c03e87bd1296251c47e9309012a148c43b943705ea0bcc0bb93f128b20f245ee82590c622e0204ac7d7167d01f63eb808300e22cfc13a875d0ec21f5c30283dd075e025414b96ad13d201f43618260812b09d438787110d960f743eb80952d5e5164a248cd502ee092450c84b7162502563b092af0cca239cbda8ca6810709d41ee87d7060a1ffc04a80830ea61d84401833d1985020e04a941f04ea01c43ff87d70f9a4a2c21b894b10c24abc059885102ee5c0c04187d707ba09d4a0f87ff012a4abc059885102ee53e4b8183052846109c1a287c707921a8c46180710f9a4a2c21b8949119a042c20e866108de4a8459940b38fae2cfc04ad41f0ffe09d403880b3129218140ec875514c60252059c75525ea0f9c06540958c0a07643a088c511d6385c337838101a2048429e85231b15020e54a8aab122a2b5a03ecf710bca148c3658ac114160bd464d9373199901c63ec83cb0c0a249c13a87a907ba1f5c5ad80710eaa1d042bf8b3d0a4621dc4b584b905e60e04460853d02420c741a38abe80f31d043a1873f189d01be037952480e3014c2aa8df880a717941c4404b89fe1d742f5929a807b1cfc3aa8523097204b200fc7410ec21ea443b835112d5003e559810d1561002605e83d2800b1f5c2e783192512120c38e87250876041c1bc400380965aec0018af302861b141be85d90f9a56343eb83cb02822c0c0268afe80070fec0a1804b0d8a0df43e680050006066cb81958d0d6a00243eb83cb11fe025428181e900a65e5c062400982861b2c3d486b5000a1b141fd804b06fa000c0d880830bb256343d7800916362c7425985030a4a086447e86ef058a030405a824917f20da46d740098fae002402586c506fa000c0cd970303621764ac6814307f63dc4a0d800f060237fa007c5030bca1bc40e188110806303a004c1430d6a001402586c506fa000c0cd970302421764ac683fb0f5e00240078f7104c623fc0f48a1b255a34646038d8f04a20c3a007c45f0e8a50fc11081e90a3e4eb2004c6c507f6012c1be80030362506a002c6c507f6012c1be80030362506c3eb804b2d760014579800903d2003c362837d0006066cb8185d92b1a050c7b8803d0eaa076461a8a631a710016025800903d2003c0a186cb000604bc1fd86c506fa06c400283d3058a066cb8185d92b1a1f5c7b880b907aa09c447e84b30431003e0078008800b0024002800f8fae012c362837d0006066cb8187cd2d762a14362804b06fa17647b881430a061ad402581e90d8a0df4001819b2e061f34ac683fb00fa05a2002c0030096002419981e90d8a0fec1be819b2e061f342ec958d2d76042c0a187af0d960014294816b0ea61ddc3b68f71001e1ad405c801f15c609c416284b31ec2030410c8dc904921d9a007caf3007a07640268c35001d00f664d8d6119d60bec0a3401f83d21ad428180b900da003e2f2827080131b141fd804b06fa000c0d8828b00121ce403840098d8a012c1be80030362069cb5d85d902860fec098828b0f9a2494162812f0526096c124973d03365c0c090958d0fae0f2c1d58429003e114c23d847d0942003c2f6832f025625bc178800904e1007e36283cb00960df400181b107f60a2c01e8083026202cc03c821b2d7617640a1842905d21f5c3e68925058a066cb81958d08aa59b41de866302560ffc00f972915c631640b4885300da101420186b5190d05a602586c506fa000c0cd97030f9a5aec04a8a8482571ba42899243058626c4a868c58816710e4a8b408384ae5cba002c005079501c621c8344801f003c58e80831bfa02cc709400f801e2bcc25a8070801f003c5278d071a364dcc694400f8d6a315c3d6812b001e32cc0598cc48257380c6f68e2104fe304a007c2fb0f5a04ac58d8de50e8a117c007853e82571eb435a84b30166374c5ff86c904dd02cebb088c712b101c65798c9d1aca35646768d6917e21d1417d87ab0529001602586c506fa000c0cd97032b1a5aec0a183fb065e02cc35a850300e227446bc800511f232d4684894314dd01c628186cb163612cc292821919fa2e340388bf681670cbc36583cb01662c6c4ee8dae8167140c36589d11bc23e5c65b400380960fec001834303d2050c37486c506fa)) (q (ReplayFast.packedGroup 6 0x3cfa05cc0651f6a125c06383651f4600d47aa834f00ae190c31f8539012e22844498855104608341078229052e0a7c7b68e6d01de4f3405c40c7806a3d540328fb5069e190c31f8f8504560834427889b018e3a3c06c8fa70223125c04b40d99f0a00d47aa822b069e190c31f820d109e21140638e8f01963cfc1528fc3094e568c01684688197190c31e832303e1031e7c280351eaa08ac7e18e2f017a3e9c96f80c1894e0824120823f0ede52a205ec34f0c8618fc01a8f55041a213402380651f6a015c01b84970fd63ee40d381b11e2e037c7244035806a3f0a04bc6410c7a14e4232403586ce3e141b9836d069e38bc321863d017a046c1b9836d1c5e1c8c04b80d9006a3db405e823906ce3e140638faf01d20302063c4ab13523c5c07280c18182112c7d34097806a3db405e823906ce3e140328fb5069e015c320863f0a8215947d68049092611dc45688a510fa4ae418b92df1d1e00cc06396db1e2e3ebc25589a8806b032c09f813d07b23ebc08885650a523eb401a80dd01c639b404b8e488223032c05e83671f0a0dcc1b6834f1c5e190c31e832b022205aa065c0bd06ce3e141b9836d069e38bc321863d0196046e0b5811502231bdc96f8f3f1d1e0c8c08881f081970dcc1b68e2f0e46046c065803501b33eb425086f881970dcc71780cb1f5e039c0ff8f16819708e425589a91e2e037c06c8e491cda0aacae7403580ca3ed42498049017a0d9c7c280571c5e190c31e80c11f4e07b41048f3f25be00d474787f5064628a2060c0651f6a124c024834f00ae190431f863d006e586c035887b115e224c23b84650af614e41c68e991d1d02f61b38f851c5e02f4117823102363cfc7b681db055a032c08e80c1258104760328fb50ac604f47df83d91f5e181c7dc82a91ee1032e1b38f85045e3cfc05e811b1c5e08c47b681ed1f4e076c156872306de0dcc1b682171f5a4b041408279039603040e7811d0a823ba428b81fb1f5e108c73640c18396107c228406580ca032c0918f5506ce3e14152822f0181048e0658e2f0456089c0918f851e7e3f0c3bd85570abe0d840da84ad0391048e11581079f0a59c47e140cb8246041c1a786430c7e032c7aa820d109a213c02380651d1e00cc32096391dd2040c3f3808f024a3922095c0e7097d0496b1c8f171d1e00cc0b38057242600ac0dd964b1f4e04947d780e7092a1faa092c4a92981048e083834f0c8618fc0658f55041a215c45780650c8215042ae855f1f7e3eb4b4a84791f5e13c473694952da606da083c34f0c8618fc0658f55041a215c4578e2f0c82041c2a0855d0abe3efc7d68fc32d2a11e42568faf09e218cc0508e6c820f0d3c321863f01963d54106884f008e019474780330c82041c774810301a31f9c0478e49019f06ac7dc40cb86da0dcc0658f17019e38bc068872303fd0346068862b1f7103467178573030a3f0a067c0cb1e2e0db42ab81671c5e3f0c0c286352dc1032e0328367054a3e147478167069e03149a4883d10f20e2c060c0c11e7d031607380e51f5e3db411a844c81832e947e140bd9c5e08ac1178f551e7e0db41b9837e817352ac77440b5845202ce7b684491f850196717835e80af190c31f806500ae3c5c0aa815b029e3a3c7c28ebf01660d3c1b392df1eaa528402e40b380ae3c5c0a78ebf02aa3a3c0ad8f8502ba3ed40a58e2f0339015e02b843b1f0a055c0a88e8f261a3afa02ec6430c7a017202bc0571f6a0564059405d862e0ce402e405780ae3afc0a680b39d1e069c7dc40af811e02b60d18e4880cf0644774405d83e23cfa02bc34f00ba015c03286430c8218fc0568e6d00ce03fc08b810f1dd23a3c04881570fce3e144278367041a3d52033c34f00ce01940a58e2f0c86190431f956129724b2c2a085571f5a045423b88ad10aa083405740ad80ce01940a58e2f0c8218fc07680cf2ac252e496585410aae3eb408a8477115a215405680af9eaa0d9c7c292df02ae3a3a056c6430c7e082c1068297069e03340119360812b507c09240838dae17ac27a407d8d662242038cb650fb2015201cc7ab007101660bb945680ab168c5b2805316ca01545938d2d0fae0f2c698955d19f50156593805518fe32141e587d719065574625405596be01543ed8b6480ab015459380591c3a2f3c47d88f91811016659383cb05ee01542918a410c7a1eac02c931110fe1ff4bc887530026176c02a92dd07e61c945cf81eb079e54848d983fd069a55a48e8837706b62b6a02cc8f90a46302449888c111f21acc3eb8bcd03b228dc38483230a7901560018b6480272c0c0098ac50e8e18f43d584b3164e148c266845f12ae199c6b580ad056a23e4480850326222324b958959011e048c02a857b0a86151422287fd05ee0be46dd8a5515061f5453d4055964e2b143a384b3015a13dc0098523056a15dc33385df00aa01c40ec40558a46199c15a8747096602b428184991ad62404464805509f6163446988e90be9004e5938b030a462b143a3863d0f5612cc22f86b912ae199c6b582b5015a23e448084990c0e4c44464972b12b20154047812300b2295400988d9106e04142a2957502f101665628d6b120223244ac812312ae23e4988972b011e117c291874700aa199c15a84b3015a181c24c80e300621ae431e87ab00b2020c3ed8a8300264d2c41b807c8107) (ReplayFast.packedGroup 6 0x3ba2020c0611f5e1e940208fb880c318f43208025005a018423140699f5e0186263804f9c9206c47dc403588821682016c16d0c8618f40348063092a123c7d78fad07b23db40058f17009203ec4278983108a3cfc0f7826d0159002e2568057001639b40788029109a20e40e686050e05002e0b683d91eda12b400b8ebf005a110c44b8f8500163d52016c6430c7e03dc724802d1eaa0a6c167820a805b03dc72480171d7e015c32c9679091200b42a0967b14060d3c14b8511027500a600b8ebf0c8618fc0b68443112e3e149a68f54804b00a478b8899104a005c75f80351f6a0094747816d00c2039407380c5009e3db47d78f551dd204d41ae8f8480c300a478b889b1076005c5068ebe804b00a478b80351f6a226c41d934900523c5c44988231142212c00b8ebf00c2039406f80e71eda39247d7813500ee3e1418b8fb90196135c0128f3e812f08c4083403580523c5c4498823002e3afc01a8e8f020214e4b76406b8a92133a027c0df032e3922023c19b1f7100d644c8037002e3afc02286430c823ee40cd8ee902121f9404781b11c9100a644c8037006a011c7da853900523a3a023c8a110aa012444e88051126226401b80171d7e011402b86430c82011c7d7804f01aa03e407680f300d63db47368e49016a08c4116963b011a3d547c28f3f04d21f941b181011d1d013e0238faf02e2228442a80491132229401b80171d7e18fc0278fad2d42133c7df85410c42180c3e78572809f224c00b8ebf008a015c24f89cf044a01ac06e80e91cda3db44148fc2808f05c445088551132229400b8ebf0c7e03ec254863314ca15042678fc31f5a05bc44b80468093005c75f863f092e12542478fb51f5e3f0c7d6817101f60d240b780479306010e7aa8f8507d23cfa01ac8931046005c75f8035298a3a3a01ac899006e00a600b8ebf008a190c32081a303223924774808f02121f9200bc035009e00d4014836b1dd2040c00b8fa700ae18fca3285410086229c2678fad0abe3ed429c94d90221010e01a802906d63ba408180171f4e00dc3218641113604447da855f1f5a012406840299e2e005c7d3803500ae18fc986802900863ed4b1294130cb6157c2a08fbf1f5a123c09c8389114a06ec41c862702563eba021c029006a4c3474780171f4e015c24b8539012e226c44988d51046162404e85410b363ba2014c035261a3a3c00b8fa70c7e00a47da84970c1214e404b8fbf1132224c4528823013a5bb477480ff0b36049c2a081391f5900a601a80291f5e1814717816709524d840d285a0805300d40214017806a02f47d7801700523c5c021c60d0c163ed432d8fbe8053011c7748035261a3a3c0218f6d1c5e058ca32940d005600a401181191f86028c0778f8508e62124ad1881f018d005e01a930d00863db400b816328ca503408c80d910923f0c077c023005200ac7478e2f01463e1423982310196568c79f40d9806a005ca068119004600a4015946502c6011c774930d1d1e38bc40f8fc301463e1423995a3018f58c479f40a38a56091c1d282b703421ddcb6b401780863db402b8f17002e20fc6ec4017817a3ebc01a86411152005ca09865b0a82157c7df96951f59005e4548035261a3a3c78b8033017a3ebc0218f6d00ae190431f8fb50932028c7d6801708ee3e142a095568147011c01a930d1f7259b426d81b6808f00d49868e8f0066010c7b680bd1f5e03a402b836b279658942cd8f171f0a3ed42a0860d0462126405188db11b2212c37392d701963eb40238f3f1f863d540ed967a802f08c407280490926005c96b88b50a82207c2bc814901fe5bb200bc6410c7e124c00b40bd89463ee4269846c809f4c34747404380863ee426982a9009d028e02b810500cb0aa47dc404380ca028c02185411e2e3ebc7da860d0932039c7da8f1700ae3ee415486568087019478b8faf01463ed430680e7006a015c321864116163a3c01980bd1cda010c06380ff022e3ba404897ee818f02f47368043006a2c2c747803300ca3c5c7d780a31f6a183424c80e708723e1402b936500ae38bc3fc8fc3045e08ac79f81ed1ea902f601a8b0b1d1e019478b8faf01463ed424c80e708723e140a48033006a00a45578f55008e08ac60d40b9a7c63eb2051cfaf006a38bc0b384a51f86090c41483bd1cda03d472480a3028a06642ce40a38c8215042ae855f1f7e3eb444f88172d29019607c816300ca02241218fc280cb129c7e1403580ae01947da80351eaa031c0b283651f4602e47d380a3044a08a47e18f6d077a0f6407c80ef01ea3ebc78b8e6d1c92183414f89ea814702f4747803301723e9c06380351eaa011c0328fb5069e015c321863f041a213442a80d9047a043c7b680a31f5e1264a7687f71c920374a4a8e6c8147128c07e80a2821f031c06c823d069e190c31f80351eaa08344268839017a3a3c01980b91f4e011c0328fb500ae5b6c7d784a31352028c78b80f7288a392206cc34f0c8618fc01a8f55041a213c42280b91f4e031c0b280651f6a18f479f862504d2036424c8faf1f860f641228f6d067609b472440d9869e190c31f80351eaa083406380bd10aa3a3c01980b91f4e059402380570fee035422d8fc2817b031c01a8f55069e190c31f863d021e4b7ca7583171e7e089ca5140b9818e00d47aa80b91d1e043c05e822729d6))) (q (q (ReplayFast.packedGroup 6 0x1ecc7b8816d0b6605fc02394311536289c2f984f92485011e0d981b10266011c52f406b85ae45dc9b1917a80272d0c0098b5480d31dec431406787764be41c3406596062b6c5078b1680c72a64908406188ae32f202ec0791415015e2f88574809f148c3c440498f5621da023c5dd031606246e54045836e32a40e04043885e014a020c48518fd00de57587d715d900961a98024806b28c4612403392a624fa018c71d058100b639c872d11de2592014c4130ce500968ea835322320d5c9074017add64c3419592de8017019400b8ebf00163a3c08080291f6a00dc15788270c82190c00b8ebf00163a3c0808031008a1f9c0128fa7005a128c5388e49011a3ee473684d32d7d00a601a800b1d1e00b40208f170066392406f80291f5a005c75f80570c0a18740e38fbf1072152c23a4035801600b402080351cda00cc0128fa70cee1c9a020c0351cda00947d3802d094638bc31980a0806b190432180171d7e002c7478101006201140198e49011a1f9c413880f0fca00a47d6802d00ae00d448f8edf084a1504238834f052e101c1028f552a3a3cfc04b822f1eda04d47c24035802e3afc0058e8f020200c402280331c92023406b8068805300947d38029005900ce01680252dde3e9a005c0251f4e00b4251800b2c863922005c03302da00b40058f6d07b23f0a005c00b1f8500a62238fb8801700d4019816d004a3e9c01684a30c8618f4020881500160224014823f109e3cfc42289d4808301040318035004a3e9c019802d0946005c75f8855005203ec78b804310722832005c0330082018c01a802d01f63c5c0058fad01e239b40b6965f09e23efc30e861a808700b40128fa7094600d40198855005203c4736808d109600c400b8ebf008a38bc3218641101a1f9421280ff052e0a6cb8d8f5500ba03044fb4041806a00cc0128fa7005a128c320863f00822294406884d00863db40708fc3005203ec0788f171cda002cb2f8fad09e211dc7df85410c3a27ba021c03302da00947d3802d0946005c75f863f026a03f422689f30476010a020c035006600c400b8ebf008a015c3f580df01c202cc78b4035806605b40168225089a3db4118822d1f0a14c479f4033805a00947d380171d7e3ed401b8fb9088e3eb42498035034e22bc78b882f050e01da016c02d006300cc018804f1d1d00b67d780491e2e039c0128fa7002e3afc02b8641005a3efc30580411d1e04040e38839114a209453c80612b6101060238040805b00b47da861f00823ee40cd85b51d1e17f40168fb51f5e005c75f85410ab2019c7d640419dd202440478e4900d6206c41980491e2e005c75f8faf01ce00947d3802d1f6a1294345870b0e2a3ee426d81b12cda3a3c7d6809d0922019c29d80410a9623047df931110fe185c2d3861302fa3e145da970c8123005c75f8109008a190c32087e700d720ec0248f17002e3afc7d780e7141901260128fa7005a3ed42528faf002e3afc02280570c8619040b880491dd204240678e490062038c04787e70fca20040358e6d01da022411287f509225994b638fac80d7005c75f810900d501260128fa7005a3ed425280171d7e01242a08a650c423efc2a580b88093005c75f81911d1e040401980450c86190448f88270fce064c724808d0091019e320863f07710126b548e6c805b012478b802d1d1e005c75f80910212019a048c0491e2e00b47478037012206440578ee88123005c75f80450c86190415788270fce00c4056406b81ba00947d380171d7e011402b86430c821f9c034882709d604dc030c9d91f5900b60128fa7002e3afc016806080d3190c320939080c3005c75f8101006601143218641123e209c3f38fb903563924046808f1cda5aa477440499f5e1264073860d00c200dc0248fb880c3015c42081c6809300947d380171d7e015c45788dd006a04147d685d72cd900de0128fa7002e00b475f40358c8218fc2a48476805b15042a480b8804b190431e8025005a3ed424b811108c63a3c034802d1f6a00947dc81111d1e005c75f863f03363ba408480371f5a0aa401a4037ac66539c0354035804a00b47da81111d1e190431e849708c613147dc81a71e2e005c75f819b1dd2042401b804500ae190c3e2849d14ee39b428a8e4919ca024407e87e70fca3db440787f51002160c1638424805b0094320863d006a3ebc0308f1701f600b423184c50c963ee2016c0351f5e12a40308f1702e203ec0448225005a3a3c24780491f863eb4427816f130621147c280cb1e7d018601a8faf00c2189c7dc4061806a3ebc254806106e23e12030cfb90146392403084c51f86037c0168e8f002e3afc0808057125a1bcc18b832304d254bc79f406181be00d47d780171d7e00b47478101006e01842478fad0f8a39b422c8232814700d47d784a91495018600b8ebf008a015c33584871ed900d601a879f1f8500d601286410c7a12542318fb9098e392401a819f1dd100d601286410c7a1254231802d1d1e3ee42638e4903563c5c07380351f0a005c75f80410ae61814ab9962907062e82020c0171d7e039c320863f0a820a0c9b48fad0c1615647df403582e63ee47e184ad0f4a0cd2016cfc302da009401b86410c7a12b40168463098a01847d783d91eda01047c280a31e2e03ec31980352d85028e11880171d7e0394b2640778336) (ReplayFast.packedGroup 6 0xfe51980510d961c6a01cc5eb0f2e33ba00ec7410eaa1794024852312d60bcc25c8381068e2304bae401b83b21d0c3aa87a90bca148c47188cb000f1c5438b80068027093c17b83cf181200fc1db890302ee048442f81bf015609da002c7cd04ea2bbc3e6801b000a1314009801d0f9a006c59383f3144a1ba400284c5002a1f5c2e983cb0c0a0104281857f079e48aca649230803b000c2d5401b8fb21f345af82750f9a1f5c1f6801b0152271a00dc7db0f9a001413a80150fae000c7b8801d00725e5c00d8d288073140c25987ab0d6a341c5d68dd1049e2b3416a401d800a1f5c3ed8f710a06000c35a87d907da042c3e682750072341c5d68dd116361eb412785d30f721a4c34c801d1ba61b2416a84b11afd007600e872b0eee171c0c88482803b015408583df003a10ec19881b909050076098812f068a07cc39c8307030e06441f0848309020c24273801d094e365a02ac3931c12082201cc0050fae1f6c7b8850300061ad43ec83ed02161f3413a80152f2e21cc23392f71c421ee41c982090ef21fb201bca91079e313a00dc5030d6a5e5c3788873003622e456940219a0631441e78ba6800b1f340028d65000a008401b80150fb20f2c6e88e232aba368201bc7d700060fcc3ec87db2d761a347b887231c062a447118c7927fe093c35b83cf05ee05dc1df8da1110a23f45d54021800a09d4694400584ea00143e68ced00421f64696402184ea008468d86e92d760152010c0150e7e09d42fc8c330fb6348c3ec8d2d19f61b3427f800305b221d2002c275002a1f5c00183f3000a1f343ed80370fb25aec346806900e22c9c0108c6917720764b4783cf03d60a2461a83fd06521d5c1c08e07006100de3e68b02800b1f343ed85d30fb20fcc0018275002a1f5c002803700721b0c25e928918420f2c59381770bbe015c5e58c7f049e0f3c04b40578d66076402b86871895015e35981770e7e00fc5cf84ff0d9a2eac7188875123a11540f488eb09ba13943849481032e0c7c476403f85ee302412783cf2ffd00e639f8b971ada31040f58d3f023e030a01bd6bb15ea071454240058ba60fcc00182750fae150400296bb06fa1a642418a8508565a9c1534005964e00543ac87ad03b214840028c4105ee1402002c5d30fae15041f984830a42005400d875900061b0c25e92890856064c00284e5184a2e1422a808a802b1f5c3e680371c4a09d46988003179a093c3d687d916b61f6c5a48da90d9a00544de8dda802b1f5c3ec8b5b006e1f3400a8da90d9a1f6c5a484ff1c4a000c5e68d710bf22b04a3b81eb10e900de01b8003050900de3eb8043006e02c43ec8b5b0fb62d24a0493d112962c4c47e87d70fb22d6c35b87db17562d2201bc0150fae1f6c5a48039008600fc0e28ac1281200dc5a88aab1be60b7201fc3f3008600e43eb87d916b61f6c5a4803f065e015c2f48b3280af1adc02b82c91555015e28186cb07aa01b448c875f0f62250c16e8c00807f00543e687db0c06308201cc0390fae1f645ad80150fb600fc5a44053838a080201fc6b700a600fc5a84053aa4a2eac69d403f923a24644518943181249e456081c5166500e620887d70fb22d6c35b80150fb62d243e683f30d1a3084002872510622c4c0258b56802b1f5c59f80030fae027400a8d3b17361f5c3ed8b49002a00e41f98003007e1f6404880530bb65aec346805d19ee148c2f28b5b0d962b0417a83fd079e36740f591b3069a55a40188ca680731f5c6bd40158fae1f645ad80570006005401f86cb0fb62d2459181610e1e00e202bc00319a9005601f809100a61f5c3ec8b5b0fb62d24340868f014613fc00a81df0432015c2c088b711fa020c1cf8093053900563eb80150141028e5cd824f19ed02763eb87d916b600fc3ed80bf169100fe3eb87db0f9a383404e8b49007e3832048c7cd0fae1f6c5a480911c1a027401fcd71007e376a04ec7d70f9a5aec0388e248123014c3eb87d916b61f343ed80910146355400196bb176e2b046ff8df30139028e00187d70fb62d24051866511ce5e4467b87d70fb62d242f2866511ce5e443eb87d916b64f444a38881015a548456096bb1a7502b63eb8b9a81471f5c3ec8b5b0fb62d242f293d10142251c44087d71a0a0e4457940a18fae2ea2048c7d70fb22d6c3ed8b490d6a140c04885e501a502463eb87d916b61f6c3e6809127a2252c1fc8d8e813b02449e8409785ee0efc442937110ba4a04a8c827681234a2c5a4408f8b9a0f8a046c5230bca12e449892e080ef0c34bf340699c1601c47114065a92a0ae2023d483234a0c9c904402d878e50c40fc402190ce2c6a006c0470fc205b41d382ed05de0b9417587dd087a10cc21c84290dea1f4437e857308fe3dc40b6844d139e003435486ad06be1464010855b0aa6180421a85bd151e07741cd402180e617cc4d083c2801b11fc252816d089a1374010801106be05fc0ee85190736233c006802d068900860b6855b0aa6180491d87b32d62061c0109740808f1f6403287d1008d0196177816d03621f841d384a505da11344e787dd086610e421487d10d7e066c2b984e1065a03ac25e860106be01a413e404782da0e9c3ee87e10ae611fc7b884ad05da113417789cf05ca0bac21e85dd0f660d7c21c84290dea1bf428c92a700ca011c22e8a9b0be627ea023c5dd0336)) (q (ReplayFast.packedGroup 6 0xe43dd82eb05ca0bbc21e8da5002e26bc030800d0c02282200bc01108660b9417784291b4a005c18887b50e0a1f743f08f7100720bac176843d00aa00bc22e83d12ec60634bee83c5005a5ccc44787250e5a06dc398811303ae4c340408a9d0ae21c04037966d1356216c0208359068213e49918a8100c5005e214843300221f743f080390f7610f4058860308b9004638287dd0fc23dc401c843305d60b941778429087a005c04c96cf00220234022800d012e1f02008c2e50072025c00b87050fba1f847b8801100761bf437a843908660bac1728429087a01cc0358055033615cc2db85b902fe0e3c13381e112f200cc00f803112b5005e01c87bb0fc21f742198429087a005c7b8870500220bac17282ef0dea1bf40d481dd037a06dc02a800d0d2e01ac050809d00a617ca00bc7050fba1f847b8843305d60bbc21e801700aa1b7c4d780ab037a003437e80a6802f1c143ee87e11ee200e43dd843305d60b941778429087a168c3d984390dea1c0437e81a903ba01140de85b30b6205fc00b8a5f013a00fc2f982a706ea04cc0f08085004e11a43b98a58813b0284153809c8163015424140a7814e0772055c43305d610f4a4283a9037900e600d8038805714843d4875f27a649e2010c5eb0041006e02487d30712006c47e87d100ba00a61c3806e8037006c3e8805d005213fc0374029927202ac2ef80b10052010401587cf270202cc00a40b1815602c403485e300dd02ce98380568163177c05880b300e2179c03740b38fa2017429397eb00a21ad420987cf29ca005402f887300cd02c63e780a8815f019c056d79100dd02ae30288f30c1e1f3c00a81d900cd028e051806880a71ecc1ca8052805f062402a40098d8e4fd4004802e80531f3c3e983db25da00a415997dd0bfa011e0238418805700ac3ba804080571f443b887690e5a0f6c01593f100ba005402f804d0f2201b2015c40f2885006e3e98388801f003c208801a804749c42af81e6803b00ac011813f0e19000e001801c808b000c02240a9800609f2051c00302bd02860018212813b000c4884097800616ea049c003046d0246001933c811b000c654408b80060c92041c003289d01fe0018d9880e3000c59a406f80062c52036c003155901a60018b4080cf000c592405f80062d6202ec00316b9015e0018ac280ab000c2ee405180062c02026c003152d01260018b52808f000c3a8404380062bb2020c00315b100fe912904d227641f40bd9112803f007c559403d808e2e2a01dc6f50dfa06ba01cc00316c900de35686a109861304bf1842d00b614bc0b5402189fe034a001c7db0005007e56082bb156d00765a0826b16c9006e2fb85271212105cbf29336802b00545b0401387260c0c3bc84112ea1003e2e680130fc2003a009c7db2ee2004c2c887e10251004e30280130b225dc41e5827c80271ba42e6800f8bee172caa5836b2c4a19f497140058ef606e2001c04307e61f6400780030026006c6178c29057a001400a83e7129223ac001875503b2385c616401b80261f6415e8005001e179400a801b1a0634940ec803c8037004c001803b057a001400785e5002a1b2c00d801e802700540028755057a003c046800300761f643eb80130016017400e8ab707ce251c440894912961b2c3aa87a905ee4d740108a9100ce2e62010c24f11060efa00ec2bd001e1f6400a80050eaa00fa009c03b000a179400a87d700420f9c4a593710d96017401b8cd512d248cc111864c801f1f640078b1b001e00745708b210ba6000c01d82bd000a005458f806700262e6200fc015000a1d5498f894b26e234046048b88803b000c55b800f803a1f6400782bd002a1a3400f401d801e0af400e80150fb2007e57e897d169d0076391800f00060054002803b0fb22afc5748a93167a0f3c12782f725125fac1698b10801f003c00a81d90006001415e803b003a4b74391801f167630842ef804c803f1d54a238e170bbe24e4bf5937115723024546401d80762ad457b8add15162bec2e98012801f0af400280390029000e15e800f000a1eec00a87af07da5aec001801f00820cac28f801d163601240a0805e80935aec57b401d87ce251c984925d15e6076400e4041800a003c00a83ed05a2000cb5d87bb065e17b402f8b1b07e236ba00fc0030fb2005400282bd0eaa007c01fc08d1641007e3ec8b3c8007000c00783ed15420e4c15280050f761f5c0e285d32582120c21582fc801f00fc021801f002a00145118015000a003c3dd87d700760fcc2ed8a2b008204340098ad280832b1cb7a8ae4807f005400280430b4a1eec3eb80b7091a2a6a01cc75503b221c4180401f8086001400a85a5000a1f6400a8049003e043401c8cb1002a0014086848d194900e600a8005003e01243aa8041002a0014086875500722b4c0ec8870803f012400283ed021600543aa801f0ba61ee434c86b1007e01442ef85e907ea1704183852700de342a028c755008330dc98f403f803e5aec00287d90f7600543aa8b310176076401f401f809200143ec87bb002a010464580c91a0617943aa801f2f75010602496bb0fb2010405f800480935aec3ec804919d200143eb801519ce019c13d4049ad7600143ec8015021a326456980671925010600a80050f761f5c0a98ce30a0601044a588092a75010635a807f0009) (q (ReplayFast.packedGroup 6 0x360028039000e00543aa800b00024bcc3de80090036025c0078002800b00e4003801500020e241dd806e800300040138389129223ac01c8007002a1d549708066800300a4000804306162524475894b121600243bd8007002a001420a809f00be5dcc10183770702025403c9768800b000402189472612252c47e800b001200a400d96af009a024435b86ef00de019c27d84ff00a20e242e580690006148c25b80590b5d00064a388810072001c00a8755075e00140008069002e00340008069000a25244a588fd121600a4004877b0072001c00a875500260ff400c805f0c7e5dcc10197fb002100660058009005235f466a81e2802701a40338039000e00543aa8523002500360008069000a0ebc4a388810072001c00a8755001a005e036809708c21c64009c01f00dd003600e8005075e251c440894b121600a4004877b0072104400c800d00ae004c00b97fa803300a4208894b1216006401c401d9296242c01c802904a2093c036804d082200666be8035002f010402f401180ae0bdc4b38066800300141d78947110200a4004877b0072071402b82f708c201b4208801700020044026824f0019004612a8010802f251c4408039000a00a400481c500ae0bdc230806d075e252c47e800f0712005c006941d1afa0144508805e802f00e4127804d283a00fa008c7b3006600bc01e802d008e0094a4a8889006e22c402a400580ce05dc01c8007000a028c0048039000e0054037848d2e3a0e22002c17700120144a8380070009002e01c86d700dd0026038800b12920024033400d85ee022c1df400b80720044038400991d6001c4a08014800f00e400480310fbe0fac1f7838900ae0134003807124f237cc0244007803200241f7804d049e0fac02b82f7079a001c00683bf02ee541c033800b00a100360048007084200a41ce801d07d6015c1e6801700da1dbc03b805b00f6177c01883ef009a1adc01c86cb110a221c47e894f03c64cbc02f400b80120fac02b806f07de01343ef838913c20122004c029000e002c02b80530ede0e5c181837b040600e40e280710ebe4b2403387b3022a14b4467801900621f7c2088429071201b42f48a51059601440048090801700641d78029003600e418b804f00420ff404b80310fbe002c1da808b001a0b6c1aa843f035642541909136801700e400c87df071200c417b800b004601c403387490055008e014804f00420ff400e803900321f7c1c48031075e025c00d806f0046011401d82c505b6013412786b7073e246c42c8dfb0091011603780290072006418b804f00421dbc1fe83af012e01dc0e981d1008a021c025813303fa01d2025c7df071200c401c829900be0124359804a808b00e400c8317009e00840e881d3087a1f7c1c48029006201bc27f83af012e0ff43b780450112479410882e106ee0174a4a9779009a0fdc4b840238072006402780210fbe0e24014803109fe17ac1d7809707fa15dc2c9859500460b8c02f843f0eba036a027c39d0051008618b87df071200c4003803900de008435a86b700a20874026401780320bdc3ef83890072005c0524019800e00a4bee8042800f01a401c87df00fe001c03387df071200e400c83fd0cca239c056401980861f7c1c48039005200c4365801900be01bc10a84ff2f2212dc45b88e709e619942379271012d0066014876f00721d74997894b1216006402b97fb0083080c490401985ee013a003c0390fbe01fc0348007096e01ba003c02900625abc02686b7012a015c205830b0fbe0e2401c86cb0f52086403387490a46001c2d3891311ce0924125894d078601b43de8433003225ca01fd52500a100a6024803900821d8401f80a90062010c20092f5129623f43ef8029071100fe033804100c20144031803f129223ac018801500721d8401392e1071100fe01c87610f7e01b412f803f00de4d5c034406380ca1f7c00a8039075e01043b0806300ae0c1404183d7080a5ebc03e804880c700e40318067008201943ef8015070a1d2400d80032465019601c804100c601fc1c48597128e4c24057806880c70184218805080c3019404780610712140c03280630d6a00e402083db2666099403685df080a034a032c063266201a4020801b007201b400182a300cd018e0208061031200e403486cb0ec2006c0338003260501860338039004e0e240188015091a01ba02ec69b00ca50f2006c6e900190006000805c80ab5fa402e4047857e0172022c6e9104100fe10f805c807b4d0402e403b8dd2024a01ac2df00b900ce0d6805c80631f7402e402f8dc20172016c6c100b9009e3f0805c804b1c1c02e401f8be22382003c70f000d00763bd801c802f17ac0374011a5f601ba006c41107de0b6c1aa81930125000600880010ba21f74002c0a3007100063ee87e11ee21c1421984390fa2004435f82e505de10a421e84831776033400093eb141200340dd80050ef600740c780472891001617682eb002210cc35f8705177610e417282ef019a1f743f08f71087a0004504800d11be07040dd842900e61f44b1285f3062251c4447803d004a00d2000c7d10fc2180400886bf0e0a2eec3e887dd087a10cc3f084830dea10e417582e508521ecca8383e3097a5e2c000809b032e0784133838f007a079400f803100090046214843300221c143ee87e11ee2) (ReplayFast.packedGroup 0 0x1a001401c8007002a1d5400580010f7a002400d97710005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32592 : (runProg 6 (evenMask 217) (s32592,get4 s32592 0) p32592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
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
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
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
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h46 h52 h62 h64 h78 h79 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32592 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R Z6674 u46 46),(R u1 Z8 1)⟩,⟨(R Z916 u114 114),Z4418,Z7688,(R Z916 u114 114)⟩,⟨Z1566,Z5282,Z1566,Z1566⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z5826 u62 62) u114 114),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩⟩,⟨⟨(R u68 Z170 68),Z3591,Z7006,(R u68 Z170 68)⟩,⟨Z1115,(R Z4730 u62 62),Z1115,Z1115⟩,⟨Z1805,(R Z5415 u62 62),Z1805,Z1805⟩,⟨(R u53 Z2725 53),Z6108,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3782,Z7232,(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),(R (R (R Z5000 u15 15) u62 62) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2042,(R (R Z5545 u106 106) u114 114),Z2042,Z2042⟩,⟨(R u128 Z2903 128),Z6282,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4118 u15 15) u79 79),(R Z7472 u52 52),(R u78 Z631 78)⟩,⟨Z1394,Z5099,Z1394,Z1394⟩,⟨Z2255,(R Z5717 u103 103),Z2255,Z2255⟩,⟨(R (R Z3074 u52 52) u64 64),Z6484,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3418,Z6745,(R u65 Z27 65)⟩,⟨Z968,(R Z4563 u106 106),(R Z7730 u52 52),Z968⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5320,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2487,(R Z5856 u114 114),Z2487,Z2487⟩⟩,⟨⟨(R u65 Z213 65),Z3639,(R Z7078 u46 46),(R u65 Z213 65)⟩,⟨Z1151,(R (R Z4925 u15 15) u79 79),Z1151,Z1151⟩,⟨(R u68 Z1854 68),(R Z5456 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z6148,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z440,Z3830,(R Z7279 u46 46),Z440⟩,⟨Z1300,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1300,Z1300⟩,⟨(R u57 Z2086 57),(R Z5570 u62 62),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2932 121),Z6318,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4181 u62 62),Z7516,(R u78 Z688 78)⟩,⟨(R u96 Z1431 96),(R Z5148 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2294 u106 106),(R (R Z5742 u103 103) u114 114),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u128 Z3096 128),(R Z6526 u52 52),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨Z88,Z3475,Z6818,Z88⟩,⟨(R u68 Z1013 68),Z4618,Z7784,(R u68 Z1013 68)⟩,⟨(R u1 Z1663 1),Z5362,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5974,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z269 78),Z3707,Z7123,(R u78 Z269 78)⟩,⟨Z1180,(R (R Z4949 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u117 Z1914 117),Z5484,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2783 117),Z6194,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z540 u79 79),Z3875,(R Z7392 u46 46),(R Z540 u79 79)⟩,⟨Z1334,(R (R (R Z5034 u15 15) u62 62) u79 79),Z1334,Z1334⟩,⟨Z2189,(R Z5665 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2949 57),Z6362,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z704 78),Z4252,(R Z7561 u46 46),(R u78 Z704 78)⟩,⟨Z1473,Z5177,Z1473,Z1473⟩,⟨Z2342,(R Z5769 u106 106),Z2342,Z2342⟩,⟨(R Z3234 u64 64),Z6560,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3540,(R Z6876 u52 52),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R Z4690 u114 114),(R Z7833 u46 46),(R u117 Z1065 117)⟩,⟨Z1734,Z5390,Z1734,Z1734⟩,⟨Z2662,(R Z6022 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u4 Z346 4),Z3735,Z7185,(R u4 Z346 4)⟩,⟨(R u96 Z1213 96),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1973,(R Z5521 u103 103),Z1973,Z1973⟩,⟨(R u117 Z2836 117),Z6242,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4084 u15 15) u79 79) u106 106),Z7435,(R u68 Z574 68)⟩,⟨Z1370,(R (R (R Z5054 u15 15) u62 62) u79 79),Z1370,Z1370⟩,⟨Z2225,(R Z5695 u114 114),Z2225,Z2225⟩,⟨(R u57 Z3012 57),Z6429,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4310,(R Z7641 u52 52),(R u65 Z849 65)⟩,⟨Z1533,Z5221,Z1533,Z1533⟩,⟨Z2402,(R Z5790 u114 114),Z2402,Z2402⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6618,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,(R Z6682 u52 52),(R u1 Z12 1)⟩,⟨Z938,Z4488,(R Z7693 u46 46),Z938⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5290 u62 62),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2461,(R Z5833 u62 62),Z2461,Z2461⟩⟩,⟨⟨(R u68 Z174 68),Z3598,(R Z7031 u46 46),(R u68 Z174 68)⟩,⟨Z1122,(R (R Z4907 u15 15) u79 79),Z1122,Z1122⟩,⟨(R Z1816 u103 103),Z5424,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2729 53),Z6118,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3787,Z7242,(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R (R (R Z5004 u15 15) u79 79) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2052,Z5551,Z2052,Z2052⟩,⟨(R u57 Z2914 57),Z6296,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4127,(R Z7479 u46 46),(R u78 Z635 78)⟩,⟨Z1404,(R Z5105 u106 106),Z1404,Z1404⟩,⟨Z2264,(R Z5725 u103 103),Z2264,Z2264⟩,⟨(R u128 Z3083 128),Z6500,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3425,Z6773,(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R Z4574 u106 106),Z7754,(R u4 Z976 4)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5330 u106 106),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u128 Z2492 128),Z5865,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨Z225,Z3645,Z7086,Z225⟩,⟨Z1160,(R (R Z4933 u15 15) u79 79),Z1160,Z1160⟩,⟨(R u68 Z1862 68),(R (R Z5462 u62 62) u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),(R Z6156 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z464,Z3839,(R Z7290 u52 52),Z464⟩,⟨Z1310,(R (R Z5021 u15 15) u79 79),Z1310,Z1310⟩,⟨(R u121 Z2123 121),(R Z5576 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),Z6330,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4187,(R Z7520 u52 52),(R u78 Z692 78)⟩,⟨(R u96 Z1438 96),(R Z5154 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2318 u46 46),(R Z5751 u103 103),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6538,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3493,(R Z6827 u52 52),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,Z4638,(R Z7789 u52 52),Z1023⟩,⟨(R u65 Z1692 65),(R (R Z5371 u62 62) u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5989,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z303 u15 15),Z3713,Z7131,(R Z303 u15 15)⟩,⟨Z1186,(R (R Z4954 u15 15) u79 79),Z1186,Z1186⟩,⟨(R Z1945 u46 46),Z5490,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2807 53),Z6210,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z545 u79 79),Z3883,(R Z7407 u46 46),(R Z545 u79 79)⟩,⟨Z1338,(R (R Z5039 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2198,(R (R Z5670 u62 62) u106 106),Z2198,Z2198⟩,⟨(R u57 Z2956 57),Z6382,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4266,(R Z7576 u52 52),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1498,(R Z5188 u62 62),Z1498,Z1498⟩,⟨Z2347,(R (R Z5774 u106 106) u114 114),Z2347,Z2347⟩,⟨(R u128 Z3247 128),Z6578,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3547,Z6914,(R u4 Z157 4)⟩,⟨Z1076,Z4708,(R (R Z7838 u46 46) u52 52),Z1076⟩,⟨(R (R Z1762 u106 106) u114 114),Z5396,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2700,Z6054,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z353 4),Z3750,Z7195,(R u4 Z353 4)⟩,⟨(R u96 Z1222 96),(R (R Z4975 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1982,Z5528,Z1982,Z1982⟩,⟨Z2859,Z6253,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4094 u15 15) u79 79),Z7441,(R u68 Z583 68)⟩,⟨Z1377,Z5059,Z1377,Z1377⟩,⟨Z2234,Z5701,Z2234,Z2234⟩,⟨(R u121 Z3026 121),Z6450,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z864,Z4354,Z7649,Z864⟩,⟨(R u96 Z1537 96),(R Z5233 u62 62),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2407,Z5801,Z2407,Z2407⟩,⟨Z3321,(R Z6638 u46 46),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3385,(R Z6702 u52 52),(R u1 Z16 1)⟩,⟨Z948,(R Z4506 u62 62),(R Z7703 u52 52),Z948⟩,⟨(R u96 Z1584 96),(R (R Z5301 u62 62) u114 114),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5841 u62 62) u114 114),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z3611,Z7050,(R u1 Z186 1)⟩,⟨Z1126,(R (R (R Z4915 u15 15) u79 79) u114 114),Z1126,Z1126⟩,⟨(R u4 Z1825 4),Z5430,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),Z6130,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3803,(R Z7246 u52 52),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5008 u15 15) u79 79) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2076,Z5558,Z2076,Z2076⟩,⟨(R u57 Z2921 57),Z6304,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4143,(R Z7486 u52 52),(R u78 Z679 78)⟩,⟨(R Z1420 u32 32),Z5134,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2274,(R (R Z5730 u62 62) u103 103),Z2274,Z2274⟩,⟨Z3087,Z6512,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3441,Z6785,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4581 u62 62) u106 106),(R Z7759 u46 46),(R u4 Z987 4)⟩,⟨(R u96 Z1646 96),(R Z5338 u62 62),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u128 Z2497 128),Z5923,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R Z250 u14 14),Z3671,(R Z7091 u46 46),(R Z250 u14 14)⟩,⟨Z1165,(R (R Z4937 u15 15) u79 79),Z1165,Z1165⟩,⟨(R u53 Z1874 53),(R Z5469 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,(R Z6164 u52 52),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z478 78),Z3858,(R Z7305 u52 52),(R u78 Z478 78)⟩,⟨Z1317,(R (R Z5025 u15 15) u79 79),Z1317,Z1317⟩,⟨(R Z2131 u106 106),Z5585,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2940 121),Z6338,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4198,Z7526,(R u78 Z696 78)⟩,⟨Z1448,Z5162,Z1448,Z1448⟩,⟨Z2322,(R (R Z5759 u62 62) u106 106),Z2322,Z2322⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6546,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3501,Z6842,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4652 u114 114),Z7805,(R u53 Z1038 53)⟩,⟨(R u65 Z1703 65),(R Z5378 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),Z5998,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3722,(R Z7159 u46 46),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1203 u32 32),(R (R Z4959 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1954,(R Z5498 u114 114),Z1954,Z1954⟩,⟨(R u53 Z2817 53),(R Z6218 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4050 u15 15) u79 79),Z7414,(R u4 Z554 4)⟩,⟨Z1342,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1342,Z1342⟩,⟨Z2213,(R Z5681 u114 114),Z2213,Z2213⟩,⟨(R (R Z2998 u106 106) u114 114),Z6402,(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4286,(R Z7593 u46 46),(R u96 (R u78 Z796 78) 96)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5194,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u78 Z2383 78),(R (R Z5778 u106 106) u114 114),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6588 u46 46),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3568,Z6965,(R u68 Z162 68)⟩,⟨Z1093,Z4718,Z1093,Z1093⟩,⟨Z1770,Z5402,Z1770,Z1770⟩,⟨(R Z2713 u114 114),Z6066,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R u68 Z367 68),Z3760,Z7199,(R u68 Z367 68)⟩,⟨Z1231,(R (R (R Z4991 u15 15) u79 79) u103 103),Z1231,Z1231⟩,⟨Z1995,(R Z5534 u103 103),Z1995,Z1995⟩,⟨(R (R Z2885 u52 52) u64 64),Z6262,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4102 u15 15) u79 79),(R Z7449 u46 46),(R u68 Z590 68)⟩,⟨Z1386,(R Z5078 u106 106),Z1386,Z1386⟩,⟨Z2239,Z5706,Z2239,Z2239⟩,⟨(R u121 Z3036 121),Z6462,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z888,(R Z4382 u106 106),Z7657,Z888⟩,⟨(R u96 Z1541 96),Z5257,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2415,(R Z5814 u62 62),Z2415,Z2415⟩,⟨Z3339,Z6654,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,Z6721,(R u65 Z23 65)⟩,⟨Z961,(R Z4557 u106 106),(R Z7721 u52 52),Z961⟩,⟨Z1597,(R Z5305 u62 62),Z1597,Z1597⟩,⟨(R u128 Z2483 128),Z5849,(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3632,Z7071,(R u65 Z206 65)⟩,⟨Z1134,(R (R Z4920 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u4 Z1836 4),Z5450,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),Z6138,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3826,(R Z7261 u46 46),(R u65 Z427 65)⟩,⟨Z1289,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1289,Z1289⟩,⟨(R Z2080 u103 103),Z5563,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2928 57),Z6310,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4166 u114 114),(R Z7510 u52 52),(R u78 Z684 78)⟩,⟨(R u96 Z1425 96),(R (R Z5138 u103 103) u106 106),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2290 u106 106),(R (R Z5736 u62 62) u103 103),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3092,(R Z6518 u46 46),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3469,Z6790,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),Z4596,(R Z7766 u52 52),(R u68 Z1006 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5356,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2502,Z5962,Z2502,Z2502⟩⟩,⟨⟨(R u78 Z262 78),Z3691,Z7115,(R u78 Z262 78)⟩,⟨Z1176,(R (R Z4944 u15 15) u79 79),Z1176,Z1176⟩,⟨(R u53 Z1888 53),Z5476,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2759 53),Z6182,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z517,Z3862,Z7350,Z517⟩,⟨Z1328,(R (R Z5029 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2151,(R (R Z5657 u103 103) u114 114),Z2151,Z2151⟩,⟨(R u121 Z2944 121),Z6350,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4242,Z7540,(R u78 Z700 78)⟩,⟨Z1459,Z5171,Z1459,Z1459⟩,⟨Z2330,(R Z5764 u106 106),Z2330,Z2330⟩,⟨Z3209,(R Z6553 u46 46),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3528,Z6857,(R u4 Z146 4)⟩,⟨(R u117 Z1058 117),(R Z4674 u114 114),(R Z7812 u46 46),(R u117 Z1058 117)⟩,⟨Z1723,Z5382,Z1723,Z1723⟩,⟨Z2649,Z6010,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z339 4),Z3729,(R Z7167 u46 46),(R u4 Z339 4)⟩,⟨(R Z1208 u32 32),(R (R (R Z4964 u15 15) u62 62) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1966,(R Z5504 u62 62),Z1966,Z1966⟩,⟨(R u53 Z2821 53),(R Z6226 u52 52),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4076 u15 15) u79 79),Z7429,(R u4 Z561 4)⟩,⟨Z1358,(R (R (R Z5049 u15 15) u62 62) u79 79),Z1358,Z1358⟩,⟨Z2220,Z5686,Z2220,Z2220⟩,⟨(R u57 Z3002 57),Z6414,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z819 1),Z4302,Z7633,(R u1 Z819 1)⟩,⟨(R u96 Z1528 96),Z5215,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u78 Z2390 78),(R (R Z5786 u62 62) u106 106),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6602,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3583,(R Z6978 u46 46),(R u68 Z166 68)⟩,⟨Z1103,Z4726,Z1103,Z1103⟩,⟨Z1791,(R Z5407 u114 114),Z1791,Z1791⟩,⟨Z2717,Z6082,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z377 68),Z3775,Z7221,(R u68 Z377 68)⟩,⟨(R u57 Z1244 57),(R (R Z4995 u15 15) u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2032,(R (R Z5540 u62 62) u103 103),Z2032,Z2032⟩,⟨Z2898,Z6274,Z2898,Z2898⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R (R Z4113 u15 15) u62 62) u79 79),(R Z7457 u46 46),(R (R Z620 u14 14) u15 15)⟩,⟨Z1390,Z5085,Z1390,Z1390⟩,⟨Z2243,(R (R Z5713 u103 103) u106 106),Z2243,Z2243⟩,⟨(R u121 Z3040 121),Z6470,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z911,Z4410,Z7675,Z911⟩,⟨(R u78 Z1545 78),(R (R Z5271 u106 106) u114 114),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2439,Z5819,Z2439,Z2439⟩,⟨Z3353,Z6662,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R Z6676 u46 46),(R u1 Z9 1)⟩,⟨Z917,(R Z4474 u106 106),Z7689,Z917⟩,⟨Z1568,(R Z5286 u114 114),Z1568,Z1568⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z5827 u114 114),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩⟩,⟨⟨(R u68 Z171 68),Z3593,(R Z7020 u52 52),(R u68 Z171 68)⟩,⟨Z1116,(R Z4731 u62 62),Z1116,Z1116⟩,⟨(R Z1813 u103 103),Z5416,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2726 53),Z6110,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3783,(R Z7234 u46 46),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R (R Z5001 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2044,(R Z5547 u106 106),Z2044,Z2044⟩,⟨Z2904,Z6284,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4120 u15 15) u79 79),(R Z7475 u46 46),(R u78 Z632 78)⟩,⟨Z1396,(R Z5100 u62 62),Z1396,Z1396⟩,⟨Z2256,(R Z5718 u103 103),Z2256,Z2256⟩,⟨(R Z3075 u64 64),(R Z6486 u52 52),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3420,Z6758,(R u65 Z28 65)⟩,⟨Z969,(R Z4564 u106 106),Z7733,Z969⟩,⟨(R u96 Z1637 96),(R Z5325 u62 62),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2489,(R Z5859 u114 114),Z2489,Z2489⟩⟩,⟨⟨(R u65 Z214 65),Z3641,Z7079,(R u65 Z214 65)⟩,⟨Z1155,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1155,Z1155⟩,⟨(R u68 Z1857 68),(R Z5457 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),Z6150,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z450,Z3833,Z7280,Z450⟩,⟨Z1302,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1302,Z1302⟩,⟨(R u57 Z2089 57),Z5571,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2933 121),Z6322,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4182 u62 62),Z7517,(R u78 Z689 78)⟩,⟨(R u96 Z1432 96),(R Z5150 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2295,(R (R Z5745 u62 62) u103 103),Z2295,Z2295⟩,⟨(R u128 Z3097 128),Z6533,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3488,Z6823,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4626 u114 114),(R Z7785 u52 52),(R u68 Z1015 68)⟩,⟨(R u1 Z1668 1),(R Z5365 u103 103),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5978,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z274 78),Z3708,(R Z7124 u46 46),(R u78 Z274 78)⟩,⟨Z1181,(R (R (R Z4950 u15 15) u62 62) u79 79),Z1181,Z1181⟩,⟨(R u117 Z1917 117),Z5485,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2787 117),Z6196,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3880,(R (R Z7393 u46 46) u52 52),(R Z541 u79 79)⟩,⟨Z1335,(R (R Z5035 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2194,(R (R Z5666 u106 106) u114 114),Z2194,Z2194⟩,⟨(R u57 Z2950 57),Z6366,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z758,Z4254,(R Z7564 u52 52),Z758⟩,⟨Z1495,(R Z5179 u114 114),Z1495,Z1495⟩,⟨Z2344,(R Z5770 u106 106),Z2344,Z2344⟩,⟨(R Z3235 u64 64),(R Z6561 u52 52),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3543,(R Z6878 u46 46),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R Z4692 u114 114),Z7834,(R u117 Z1067 117)⟩,⟨Z1735,(R Z5391 u114 114),Z1735,Z1735⟩,⟨Z2665,Z6030,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z347 4),Z3737,Z7189,(R u4 Z347 4)⟩,⟨(R u96 Z1216 96),(R (R Z4972 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1974,Z5524,Z1974,Z1974⟩,⟨(R u117 Z2843 117),Z6246,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4086 u15 15) u79 79),Z7438,(R u68 Z577 68)⟩,⟨Z1372,(R (R Z5055 u15 15) u79 79),Z1372,Z1372⟩,⟨Z2228,(R (R Z5696 u62 62) u114 114),Z2228,Z2228⟩,⟨(R u57 Z3013 57),(R Z6434 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4312,Z7644,(R u65 Z851 65)⟩,⟨(R u78 Z1534 78),Z5228,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2403,Z5793,Z2403,Z2403⟩,⟨(R u128 Z3311 128),(R Z6622 u52 52),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3380,(R Z6690 u46 46),(R u1 Z13 1)⟩,⟨Z940,(R Z4490 u114 114),(R Z7695 u52 52),Z940⟩,⟨(R u96 Z1580 96),Z5291,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2463,Z5834,Z2463,Z2463⟩⟩,⟨⟨Z175,Z3601,(R (R Z7032 u46 46) u52 52),Z175⟩,⟨Z1123,(R (R Z4909 u15 15) u79 79),Z1123,Z1123⟩,⟨(R Z1817 u103 103),Z5427,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2731 53),Z6122,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3789,Z7243,(R u1 Z404 1)⟩,⟨(R u121 Z1274 121),(R (R (R Z5005 u15 15) u79 79) u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2055,(R Z5553 u114 114),Z2055,Z2055⟩,⟨(R u57 Z2916 57),Z6298,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z644,Z4130,Z7480,Z644⟩,⟨(R Z1415 u32 32),Z5114,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2266,(R (R Z5726 u103 103) u114 114),Z2266,Z2266⟩,⟨(R u128 Z3084 128),Z6502,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,Z6776,(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R Z4575 u106 106),(R Z7755 u46 46),(R u4 Z978 4)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5333,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2493,(R Z5868 u62 62),Z2493,Z2493⟩⟩,⟨⟨Z228,Z3647,Z7087,Z228⟩,⟨Z1161,(R (R Z4934 u15 15) u79 79),Z1161,Z1161⟩,⟨(R u68 Z1863 68),(R Z5463 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),Z6158,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3840,Z7301,(R Z466 u14 14)⟩,⟨Z1311,(R (R Z5022 u15 15) u79 79),Z1311,Z1311⟩,⟨(R u121 Z2125 121),(R Z5582 u62 62),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),Z6332,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4188,Z7522,(R u78 Z693 78)⟩,⟨(R u96 Z1439 96),(R (R Z5155 u62 62) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2319 u46 46),(R (R Z5752 u62 62) u103 103),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6540,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3495,Z6836,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),Z4646,(R Z7791 u46 46),(R u53 Z1027 53)⟩,⟨(R u65 Z1694 65),(R Z5372 u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2581 u52 52),Z5990,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R Z306 u15 15),Z3716,Z7132,(R Z306 u15 15)⟩,⟨Z1189,(R (R (R Z4955 u15 15) u79 79) u103 103),Z1189,Z1189⟩,⟨(R Z1948 u46 46),Z5493,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2808 53),Z6212,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z546,Z3884,Z7408,Z546⟩,⟨Z1339,(R (R (R Z5040 u15 15) u62 62) u79 79),Z1339,Z1339⟩,⟨Z2207,(R Z5671 u106 106),Z2207,Z2207⟩,⟨(R u121 Z2973 121),(R Z6386 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4274 u106 106),Z7582,(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1499,Z5189,Z1499,Z1499⟩,⟨Z2376,(R (R Z5775 u106 106) u114 114),Z2376,Z2376⟩,⟨Z3263,Z6581,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3548,Z6933,(R u4 Z158 4)⟩,⟨Z1087,(R Z4713 u62 62),(R Z7843 u46 46),Z1087⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5397 u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2701,Z6056,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z361 68),Z3756,Z7196,(R u68 Z361 68)⟩,⟨(R u96 Z1223 96),(R (R Z4976 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1984,Z5529,Z1984,Z1984⟩,⟨(R (R Z2880 u52 52) u64 64),Z6254,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4096 u15 15) u79 79),(R Z7442 u52 52),(R u68 Z586 68)⟩,⟨Z1379,(R Z5071 u62 62),Z1379,Z1379⟩,⟨Z2236,(R Z5703 u62 62),Z2236,Z2236⟩,⟨(R u121 Z3027 121),Z6452,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z882,Z4358,(R Z7650 u52 52),Z882⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5234,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2409,(R (R Z5805 u62 62) u114 114),Z2409,Z2409⟩,⟨Z3323,Z6642,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3386,(R Z6704 u52 52),(R u1 Z18 1)⟩,⟨Z954,Z4512,(R Z7708 u46 46),Z954⟩,⟨(R u96 Z1586 96),(R Z5302 u114 114),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5842 u114 114),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z187 1),Z3613,Z7062,(R u1 Z187 1)⟩,⟨Z1127,(R (R Z4917 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u4 Z1827 4),(R Z5443 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z6132,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3806,Z7248,(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5009 u15 15) u79 79) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2077 u103 103),Z5559,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2922 57),Z6306,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4150 u106 106),(R Z7499 u52 52),(R u78 Z680 78)⟩,⟨(R u96 Z1421 96),Z5135,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2276,(R Z5731 u103 103),Z2276,Z2276⟩,⟨(R u128 Z3089 128),Z6514,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3443,Z6787,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4582 u62 62) u106 106),Z7760,(R u68 Z999 68)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5339,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2498,Z5935,Z2498,Z2498⟩⟩,⟨⟨Z251,Z3675,Z7092,Z251⟩,⟨Z1167,(R (R Z4938 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u53 Z1879 53),(R Z5472 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2754 53),Z6170,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3859,Z7317,(R Z490 u106 106)⟩,⟨Z1322,(R (R Z5026 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2138,(R Z5586 u62 62),Z2138,Z2138⟩,⟨(R u121 Z2941 121),Z6340,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4214 u106 106),(R Z7527 u46 46),(R u78 Z697 78)⟩,⟨Z1449,Z5164,Z1449,Z1449⟩,⟨Z2323,(R Z5760 u106 106),Z2323,Z2323⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6548,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3503,Z6843,(R u4 Z143 4)⟩,⟨(R u53 Z1041 53),(R Z4667 u62 62),(R Z7806 u52 52),(R u53 Z1041 53)⟩,⟨Z1706,(R Z5379 u106 106),Z1706,Z1706⟩,⟨(R Z2635 u52 52),Z6002,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3725,Z7160,(R (R Z333 u79 79) u103 103)⟩,⟨Z1205,(R (R (R Z4960 u15 15) u79 79) u114 114),Z1205,Z1205⟩,⟨Z1961,Z5500,Z1961,Z1961⟩,⟨(R u53 Z2818 53),(R Z6220 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4058 u15 15) u79 79),Z7416,(R u4 Z555 4)⟩,⟨Z1346,(R (R (R (R Z5045 u15 15) u62 62) u79 79) u114 114),Z1346,Z1346⟩,⟨Z2216,Z5683,Z2216,Z2216⟩,⟨Z2999,Z6406,Z2999,Z2999⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4287,Z7599,(R u96 (R u78 Z798 78) 96)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),(R Z5198 u106 106),(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨(R u78 Z2384 78),(R Z5782 u106 106),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6592,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3575,Z6966,(R u68 Z163 68)⟩,⟨Z1098,Z4719,Z1098,Z1098⟩,⟨Z1782,(R Z5404 u114 114),Z1782,Z1782⟩,⟨(R Z2714 u114 114),Z6070,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u68 Z371 68),Z3761,(R Z7200 u52 52),(R u68 Z371 68)⟩,⟨Z1235,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1235,Z1235⟩,⟨Z1998,(R Z5535 u103 103),Z1998,Z1998⟩,⟨(R u128 Z2893 128),Z6268,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4104 u15 15) u79 79),Z7450,(R u68 Z592 68)⟩,⟨Z1387,Z5081,Z1387,Z1387⟩,⟨Z2240,(R Z5707 u62 62),Z2240,Z2240⟩,⟨(R u121 Z3037 121),Z6464,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z891,Z4390,(R Z7665 u52 52),Z891⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R Z5266 u62 62) u103 103),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2418,Z5815,Z2418,Z2418⟩,⟨Z3341,Z6656,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3413,Z6725,(R u65 Z24 65)⟩,⟨Z964,(R Z4558 u106 106),(R Z7723 u46 46),Z964⟩,⟨(R Z1605 u79 79),(R Z5308 u62 62),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2484,Z5851,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z207 65),Z3633,Z7074,(R u65 Z207 65)⟩,⟨Z1135,(R (R Z4921 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u68 Z1848 68),Z5451,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z6142,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3827,Z7262,(R u65 Z428 65)⟩,⟨Z1290,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1290,Z1290⟩,⟨(R Z2081 u103 103),Z5565,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2929 57),Z6312,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4171,Z7512,(R u78 Z685 78)⟩,⟨(R u96 Z1426 96),(R Z5145 u103 103),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2291 u106 106),(R Z5737 u103 103),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3093,(R Z6519 u46 46),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3470,Z6795,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4600 u114 114),Z7779,(R u68 Z1008 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5359,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2507,Z5966,Z2507,Z2507⟩⟩,⟨⟨(R u78 Z263 78),Z3692,Z7119,(R u78 Z263 78)⟩,⟨Z1177,(R (R Z4945 u15 15) u79 79),Z1177,Z1177⟩,⟨(R u117 Z1903 117),Z5478,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),Z6186,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3863,Z7353,(R Z518 u15 15)⟩,⟨Z1329,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1329,Z1329⟩,⟨(R Z2157 u46 46),(R Z5660 u103 103),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2945 121),Z6354,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4246 u62 62),(R Z7542 u46 46),(R u78 Z701 78)⟩,⟨Z1461,(R Z5172 u114 114),Z1461,Z1461⟩,⟨Z2334,(R (R Z5766 u62 62) u106 106),Z2334,Z2334⟩,⟨Z3211,(R Z6554 u46 46),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3530,(R Z6861 u52 52),(R u4 Z147 4)⟩,⟨(R u117 Z1059 117),(R Z4675 u114 114),(R Z7815 u52 52),(R u117 Z1059 117)⟩,⟨Z1724,Z5383,Z1724,Z1724⟩,⟨Z2658,(R Z6014 u46 46),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z340 4),Z3730,(R (R Z7168 u46 46) u52 52),(R u4 Z340 4)⟩,⟨(R u96 Z1210 96),(R (R Z4965 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1968,Z5505,Z1968,Z1968⟩,⟨(R u53 Z2822 53),(R Z6228 u52 52),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4078 u15 15) u79 79) u103 103),(R Z7430 u46 46),(R u4 Z563 4)⟩,⟨Z1359,(R (R Z5051 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2221,(R Z5687 u114 114),Z2221,Z2221⟩,⟨(R u57 Z3003 57),Z6418,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4305 u62 62),Z7637,(R u65 Z840 65)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5216 u114 114),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u78 Z2394 78),(R Z5787 u106 106),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6606,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3585,Z6979,(R u68 Z167 68)⟩,⟨Z1108,Z4727,Z1108,Z1108⟩,⟨Z1793,Z5411,Z1793,Z1793⟩,⟨(R Z2718 u114 114),(R Z6086 u46 46),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u68 Z378 68),Z3776,(R Z7223 u46 46),(R u68 Z378 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2033,(R Z5541 u103 103),Z2033,Z2033⟩,⟨(R u128 Z2899 128),Z6276,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z4114 u15 15) u62 62) u79 79),Z7458,(R (R Z621 u14 14) u15 15)⟩,⟨Z1391,(R Z5086 u62 62),Z1391,Z1391⟩,⟨Z2245,(R (R Z5714 u103 103) u106 106),Z2245,Z2245⟩,⟨(R u121 Z3041 121),Z6474,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z913 u114 114),(R Z4413 u62 62),(R Z7678 u46 46),(R Z913 u114 114)⟩,⟨(R u78 Z1546 78),(R Z5273 u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2448 u103 103),(R Z5821 u62 62),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3355,Z6664,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3375,Z6678,(R u1 Z10 1)⟩,⟨Z922,Z4480,Z7691,Z922⟩,⟨Z1571,Z5288,Z1571,Z1571⟩,⟨Z2454,Z5829,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z172 68),Z3594,(R Z7023 u46 46),(R u68 Z172 68)⟩,⟨Z1119,(R Z4732 u62 62),Z1119,Z1119⟩,⟨(R Z1814 u103 103),(R Z5417 u62 62),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2727 53),Z6112,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3784,Z7235,(R u1 Z395 1)⟩,⟨(R u121 Z1268 121),(R (R (R (R Z5002 u15 15) u79 79) u103 103) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2047,(R Z5548 u106 106),Z2047,Z2047⟩,⟨(R u128 Z2905 128),(R Z6286 u52 52),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u78 Z633 78),Z4122,Z7476,(R u78 Z633 78)⟩,⟨Z1398,Z5101,Z1398,Z1398⟩,⟨Z2258,(R Z5722 u103 103),Z2258,Z2258⟩,⟨(R (R Z3077 u52 52) u64 64),Z6493,(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3422,Z6761,(R u65 Z29 65)⟩,⟨Z970,(R (R Z4566 u106 106) u114 114),Z7735,Z970⟩,⟨(R u96 Z1638 96),Z5326,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u128 Z2490 128),(R Z5861 u114 114),(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3642,(R Z7080 u52 52),(R u65 Z218 65)⟩,⟨Z1156,(R (R Z4929 u15 15) u79 79),Z1156,Z1156⟩,⟨(R u68 Z1859 68),(R Z5460 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),Z6152,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3835,(R Z7287 u46 46),(R Z461 u14 14)⟩,⟨Z1304,(R (R (R (R Z5019 u15 15) u62 62) u79 79) u106 106),Z1304,Z1304⟩,⟨(R u57 Z2095 57),(R Z5573 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2934 121),Z6326,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4183 u62 62),(R Z7518 u46 46),(R u78 Z690 78)⟩,⟨(R u96 Z1433 96),(R (R Z5151 u106 106) u114 114),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2313,(R (R Z5748 u62 62) u103 103),Z2313,Z2313⟩,⟨Z3098,Z6534,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3489,(R Z6825 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4628 u114 114),(R Z7787 u46 46),(R u68 Z1016 68)⟩,⟨Z1680,(R Z5366 u103 103),Z1680,Z1680⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5982,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z277,Z3710,(R Z7126 u52 52),Z277⟩,⟨Z1182,(R (R Z4951 u15 15) u79 79),Z1182,Z1182⟩,⟨Z1924,Z5487,Z1924,Z1924⟩,⟨(R u117 Z2788 117),Z6202,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z543,Z3881,(R Z7395 u52 52),Z543⟩,⟨Z1336,(R (R (R Z5036 u15 15) u79 79) u114 114),Z1336,Z1336⟩,⟨Z2195,(R Z5668 u106 106),Z2195,Z2195⟩,⟨(R u57 Z2954 57),Z6370,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4256,(R Z7574 u46 46),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1496,(R Z5182 u114 114),Z1496,Z1496⟩,⟨Z2345,(R (R Z5772 u62 62) u106 106),Z2345,Z2345⟩,⟨Z3237,(R Z6562 u52 52),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3545,(R (R Z6879 u46 46) u52 52),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R Z4702 u62 62),(R Z7835 u52 52),(R u117 Z1069 117)⟩,⟨Z1736,Z5393,Z1736,Z1736⟩,⟨Z2697,Z6042,Z2697,Z2697⟩⟩,⟨⟨(R u4 Z351 4),Z3738,Z7191,(R u4 Z351 4)⟩,⟨(R u96 Z1217 96),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1975,Z5525,Z1975,Z1975⟩,⟨(R u117 Z2845 117),Z6250,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4088 u15 15) u79 79),Z7439,(R u68 Z580 68)⟩,⟨Z1373,(R (R (R Z5056 u15 15) u62 62) u79 79),Z1373,Z1373⟩,⟨Z2230,(R Z5697 u114 114),Z2230,Z2230⟩,⟨(R u57 Z3014 57),Z6440,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4330 u106 106),Z7646,(R u65 Z854 65)⟩,⟨Z1535,(R Z5229 u114 114),Z1535,Z1535⟩,⟨Z2404,Z5795,Z2404,Z2404⟩,⟨Z3317,Z6630,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3382,(R Z6692 u46 46),(R u1 Z14 1)⟩,⟨Z941,Z4502,Z7699,Z941⟩,⟨(R u96 Z1581 96),Z5297,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2472,Z5836,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z176 1),Z3602,Z7038,(R u1 Z176 1)⟩,⟨Z1124,(R (R Z4913 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1818,Z5428,Z1818,Z1818⟩,⟨(R u53 Z2732 53),Z6126,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3792,(R Z7244 u46 46),(R u1 Z405 1)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5006 u15 15) u79 79) u103 103) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2068,Z5556,Z2068,Z2068⟩,⟨(R u57 Z2918 57),Z6300,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z645,Z4134,(R Z7483 u46 46),Z645⟩,⟨Z1418,(R Z5128 u106 106),Z1418,Z1418⟩,⟨Z2267,(R Z5728 u103 103),Z2267,Z2267⟩,⟨(R u128 Z3085 128),Z6508,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3428,Z6779,(R u65 Z33 65)⟩,⟨(R u4 Z982 4),(R Z4578 u106 106),Z7756,(R u4 Z982 4)⟩,⟨(R u96 Z1643 96),(R Z5334 u114 114),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u128 Z2494 128),(R Z5872 u62 62),(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨Z244,Z3649,Z7089,Z244⟩,⟨Z1162,(R (R (R Z4935 u15 15) u62 62) u79 79),Z1162,Z1162⟩,⟨(R u68 Z1864 68),(R Z5466 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),Z6160,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z467 78),Z3841,Z7302,(R u78 Z467 78)⟩,⟨Z1313,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1313,Z1313⟩,⟨(R u121 Z2126 121),Z5583,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2938 121),(R Z6334 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z694 78),Z4190,Z7523,(R u78 Z694 78)⟩,⟨Z1444,(R Z5156 u106 106),Z1444,Z1444⟩,⟨(R Z2320 u46 46),(R Z5754 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6541,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3498,Z6839,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1030 53),Z4648,(R (R Z7792 u46 46) u52 52),(R u53 Z1030 53)⟩,⟨(R u65 Z1698 65),(R Z5375 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2582 u52 52),Z5992,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R Z328 u79 79),Z3719,(R Z7133 u46 46),(R Z328 u79 79)⟩,⟨Z1192,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1192,Z1192⟩,⟨(R Z1949 u46 46),(R Z5496 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2809 53),Z6213,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3885,(R Z7409 u52 52),(R u4 Z548 4)⟩,⟨Z1340,(R (R Z5041 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2210,(R Z5678 u62 62),Z2210,Z2210⟩,⟨(R u121 Z2976 121),Z6392,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4275 u106 106),(R Z7584 u46 46),(R (R Z783 u15 15) u32 32)⟩,⟨Z1500,Z5191,Z1500,Z1500⟩,⟨(R u78 Z2378 78),(R (R Z5776 u106 106) u114 114),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6582,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3550,Z6934,(R u68 Z160 68)⟩,⟨Z1088,(R Z4714 u62 62),(R Z7846 u52 52),Z1088⟩,⟨(R (R Z1764 u106 106) u114 114),Z5399,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2709,Z6061,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z365 68),Z3758,Z7197,(R u68 Z365 68)⟩,⟨(R u96 Z1226 96),(R (R (R Z4977 u15 15) u62 62) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1985,Z5531,Z1985,Z1985⟩,⟨(R (R Z2881 u52 52) u64 64),Z6256,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4098 u15 15) u79 79) u114 114),Z7447,(R u68 Z587 68)⟩,⟨Z1381,Z5072,Z1381,Z1381⟩,⟨Z2237,Z5704,Z2237,Z2237⟩,⟨(R u121 Z3028 121),Z6453,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z885,(R Z4362 u62 62),Z7654,Z885⟩,⟨(R u96 Z1539 96),Z5255,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2412,(R Z5806 u114 114),Z2412,Z2412⟩,⟨Z3331,Z6644,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,Z6716,(R u65 Z20 65)⟩,⟨Z956,(R Z4552 u103 103),(R Z7716 u52 52),Z956⟩,⟨Z1590,Z5303,Z1590,Z1590⟩,⟨(R Z2479 u64 64),Z5843,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u1 Z193 1),Z3620,(R Z7064 u46 46),(R u1 Z193 1)⟩,⟨Z1128,(R (R Z4918 u15 15) u79 79),Z1128,Z1128⟩,⟨(R u4 Z1831 4),Z5446,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2738 117),Z6134,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3808,Z7254,(R u65 Z422 65)⟩,⟨Z1282,(R (R (R (R Z5010 u15 15) u62 62) u79 79) u103 103),Z1282,Z1282⟩,⟨(R Z2078 u103 103),(R Z5560 u114 114),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2926 57),Z6308,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4158,Z7501,(R u78 Z682 78)⟩,⟨Z1423,(R Z5136 u62 62),Z1423,Z1423⟩,⟨Z2278,(R (R Z5732 u103 103) u114 114),Z2278,Z2278⟩,⟨(R u128 Z3090 128),Z6516,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3445,Z6788,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4586 u106 106),(R Z7761 u52 52),(R u68 Z1002 68)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5352 u103 103),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u128 Z2499 128),Z5954,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R Z253 u14 14),Z3677,(R Z7093 u52 52),(R Z253 u14 14)⟩,⟨Z1172,(R (R Z4940 u15 15) u79 79),Z1172,Z1172⟩,⟨(R u53 Z1881 53),Z5473,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2756 53),Z6174,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3860,Z7340,(R Z514 u15 15)⟩,⟨Z1325,(R (R (R Z5027 u15 15) u62 62) u79 79),Z1325,Z1325⟩,⟨Z2140,(R Z5655 u103 103),Z2140,Z2140⟩,⟨(R u121 Z2942 121),(R Z6342 u52 52),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4230 u114 114),Z7528,(R u78 Z698 78)⟩,⟨Z1450,Z5165,Z1450,Z1450⟩,⟨Z2325,(R Z5761 u106 106),Z2325,Z2325⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6549,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3505,Z6845,(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),Z4671,(R Z7808 u46 46),(R u117 Z1053 117)⟩,⟨Z1712,(R (R Z5380 u62 62) u106 106),Z1712,Z1712⟩,⟨Z2639,Z6006,Z2639,Z2639⟩⟩,⟨⟨Z334,Z3726,(R Z7161 u52 52),Z334⟩,⟨(R Z1206 u32 32),(R (R Z4962 u15 15) u79 79),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1963,(R Z5501 u62 62),Z1963,Z1963⟩,⟨(R u53 Z2819 53),Z6222,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4062 u15 15) u79 79),Z7420,(R u4 Z557 4)⟩,⟨Z1347,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1347,Z1347⟩,⟨Z2217,Z5684,Z2217,Z2217⟩,⟨(R u57 Z3000 57),Z6409,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4290 u114 114),(R Z7601 u46 46),(R u96 (R u78 Z800 78) 96)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z5204,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2388,(R (R Z5784 u62 62) u106 106),Z2388,Z2388⟩,⟨(R u128 Z3302 128),(R Z6594 u52 52),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3579,(R Z6967 u46 46),(R u68 Z164 68)⟩,⟨Z1099,Z4720,Z1099,Z1099⟩,⟨Z1787,(R Z5405 u114 114),Z1787,Z1787⟩,⟨(R Z2715 u114 114),Z6074,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u68 Z372 68),Z3762,Z7209,(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),(R (R Z4993 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2001,(R Z5538 u103 103),Z2001,Z2001⟩,⟨(R u128 Z2894 128),Z6270,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z595,(R (R Z4106 u15 15) u79 79),Z7455,Z595⟩,⟨Z1388,Z5083,Z1388,Z1388⟩,⟨Z2241,(R (R Z5708 u103 103) u106 106),Z2241,Z2241⟩,⟨(R u121 Z3038 121),Z6466,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z895,(R Z4398 u114 114),(R Z7671 u52 52),Z895⟩,⟨(R u78 Z1543 78),(R Z5267 u103 103),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2426 u15 15),(R Z5816 u62 62),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3351,(R Z6658 u46 46),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3415,Z6733,(R u65 Z25 65)⟩,⟨Z966,(R Z4559 u106 106),(R Z7727 u46 46),Z966⟩,⟨(R u96 Z1634 96),Z5311,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2485,(R Z5852 u62 62),Z2485,Z2485⟩⟩,⟨⟨(R u65 Z208 65),Z3635,Z7076,(R u65 Z208 65)⟩,⟨Z1137,(R (R Z4922 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u68 Z1851 68),Z5453,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),Z6144,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3828,Z7269,(R u65 Z431 65)⟩,⟨Z1291,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1291,Z1291⟩,⟨Z2082,(R Z5566 u114 114),Z2082,Z2082⟩,⟨(R u121 Z2930 121),Z6314,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4174,Z7513,(R u78 Z686 78)⟩,⟨(R u96 Z1427 96),(R (R Z5146 u62 62) u103 103),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2292 u106 106),(R (R Z5740 u103 103) u114 114),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3094,(R Z6520 u46 46),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3471,Z6800,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),Z4608,Z7782,(R u68 Z1010 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5360,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5970,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z264,Z3694,Z7120,Z264⟩,⟨Z1178,(R (R (R Z4946 u15 15) u79 79) u114 114),Z1178,Z1178⟩,⟨(R u117 Z1905 117),Z5481,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2763 53),Z6190,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z529,Z3866,(R Z7386 u52 52),Z529⟩,⟨Z1330,(R (R Z5032 u15 15) u79 79),Z1330,Z1330⟩,⟨(R Z2159 u46 46),(R (R Z5661 u62 62) u103 103),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2946,Z6358,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z702 78),(R Z4247 u62 62),(R Z7544 u52 52),(R u78 Z702 78)⟩,⟨Z1469,Z5174,Z1469,Z1469⟩,⟨Z2336,(R Z5767 u106 106),Z2336,Z2336⟩,⟨(R Z3232 u64 64),(R Z6556 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3531,(R Z6870 u46 46),(R u4 Z149 4)⟩,⟨(R u117 Z1062 117),(R Z4678 u114 114),Z7824,(R u117 Z1062 117)⟩,⟨Z1726,(R Z5388 u62 62),Z1726,Z1726⟩,⟨Z2660,Z6018,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z341 4),Z3732,(R Z7170 u52 52),(R u4 Z341 4)⟩,⟨Z1211,(R (R Z4967 u15 15) u79 79),Z1211,Z1211⟩,⟨Z1971,Z5507,Z1971,Z1971⟩,⟨(R u117 Z2833 117),Z6234,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4080 u15 15) u79 79) u103 103),Z7431,(R u4 Z564 4)⟩,⟨Z1367,(R (R (R Z5052 u15 15) u62 62) u79 79),Z1367,Z1367⟩,⟨Z2222,Z5689,Z2222,Z2222⟩,⟨(R u57 Z3010 57),Z6422,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4306 u62 62),(R Z7639 u46 46),(R u65 Z843 65)⟩,⟨(R u96 Z1530 96),Z5219,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2395 u106 106),(R (R Z5788 u62 62) u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z6610,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3586,Z6992,(R u68 Z168 68)⟩,⟨Z1113,Z4728,Z1113,Z1113⟩,⟨Z1794,(R Z5413 u62 62),Z1794,Z1794⟩,⟨(R u53 Z2722 53),(R Z6094 u52 52),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3778,Z7224,(R u68 Z379 68)⟩,⟨(R u57 Z1250 57),(R (R Z4998 u15 15) u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2036,(R Z5542 u106 106),Z2036,Z2036⟩,⟨(R u128 Z2900 128),(R Z6278 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z4115 u15 15) u62 62) u79 79),(R Z7459 u52 52),(R (R Z622 u14 14) u15 15)⟩,⟨Z1392,Z5087,Z1392,Z1392⟩,⟨Z2248,(R (R (R Z5715 u62 62) u103 103) u106 106),Z2248,Z2248⟩,⟨Z3052,(R Z6478 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R Z914 u114 114),(R Z4414 u62 62),(R Z7682 u46 46),(R Z914 u114 114)⟩,⟨Z1553,(R (R Z5275 u62 62) u106 106),Z1553,Z1553⟩,⟨(R (R Z2449 u79 79) u103 103),Z5822,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3357,(R Z6666 u52 52),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3376,Z6680,(R u1 Z11 1)⟩,⟨Z935,Z4487,Z7692,Z935⟩,⟨(R (R Z1574 u15 15) u32 32),Z5289,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2459,Z5831,Z2459,Z2459⟩⟩,⟨⟨(R u68 Z173 68),Z3596,Z7028,(R u68 Z173 68)⟩,⟨Z1121,(R (R Z4906 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1815,Z5419,Z1815,Z1815⟩,⟨(R u53 Z2728 53),Z6114,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3786,(R Z7236 u52 52),(R u1 Z396 1)⟩,⟨(R u121 Z1270 121),(R (R (R Z5003 u15 15) u79 79) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2050,(R Z5550 u106 106),Z2050,Z2050⟩,⟨Z2908,Z6294,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z634 78),Z4126,(R Z7477 u52 52),(R u78 Z634 78)⟩,⟨Z1403,Z5103,Z1403,Z1403⟩,⟨Z2261,(R Z5724 u103 103),Z2261,Z2261⟩,⟨(R (R Z3078 u52 52) u64 64),Z6494,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3424,Z6772,(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R Z4573 u106 106),(R Z7746 u52 52),(R u4 Z973 4)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5328,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2491,(R (R Z5862 u62 62) u114 114),Z2491,Z2491⟩⟩,⟨⟨(R u65 Z219 65),Z3644,Z7085,(R u65 Z219 65)⟩,⟨Z1158,(R (R Z4930 u15 15) u79 79),Z1158,Z1158⟩,⟨(R u68 Z1860 68),(R Z5461 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),(R Z6154 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3837,(R (R Z7288 u46 46) u52 52),(R Z462 u14 14)⟩,⟨Z1305,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1305,Z1305⟩,⟨(R u121 Z2121 121),(R Z5574 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2935 121),Z6328,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4186,Z7519,(R u78 Z691 78)⟩,⟨Z1435,(R Z5153 u106 106),Z1435,Z1435⟩,⟨(R Z2316 u46 46),(R (R Z5750 u62 62) u103 103),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3102,Z6537,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3491,Z6826,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1018,Z4634,Z7788,Z1018⟩,⟨(R u65 Z1689 65),(R Z5369 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5986,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z302 u15 15),Z3712,Z7128,(R Z302 u15 15)⟩,⟨Z1183,(R (R Z4952 u15 15) u79 79),Z1183,Z1183⟩,⟨Z1937,(R Z5488 u114 114),Z1937,Z1937⟩,⟨(R u117 Z2789 117),Z6206,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z544 u79 79),Z3882,Z7405,(R Z544 u79 79)⟩,⟨Z1337,(R (R Z5038 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2196,(R Z5669 u106 106),Z2196,Z2196⟩,⟨(R u57 Z2955 57),Z6378,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4258,Z7575,(R (R Z780 u14 14) u15 15)⟩,⟨Z1497,Z5186,Z1497,Z1497⟩,⟨Z2346,(R Z5773 u106 106),Z2346,Z2346⟩,⟨(R u128 Z3245 128),Z6570,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3546,(R Z6881 u52 52),(R u4 Z156 4)⟩,⟨Z1070,Z4706,(R Z7837 u46 46),Z1070⟩,⟨(R Z1760 u106 106),Z5394,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2698,Z6050,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z352 4),Z3739,Z7193,(R u4 Z352 4)⟩,⟨(R u96 Z1219 96),(R (R Z4974 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1976,(R Z5526 u114 114),Z1976,Z1976⟩,⟨(R u117 Z2847 117),Z6252,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4092 u15 15) u79 79),(R Z7440 u46 46),(R u68 Z581 68)⟩,⟨Z1375,Z5058,Z1375,Z1375⟩,⟨Z2233,Z5699,Z2233,Z2233⟩,⟨(R u57 Z3015 57),(R Z6442 u52 52),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z859,(R Z4346 u114 114),Z7647,Z859⟩,⟨(R u78 Z1536 78),Z5232,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2406,(R Z5796 u114 114),Z2406,Z2406⟩,⟨Z3319,Z6634,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3384,(R (R Z6694 u46 46) u52 52),(R u1 Z15 1)⟩,⟨Z943,(R Z4505 u62 62),(R Z7701 u46 46),Z943⟩,⟨(R u96 Z1583 96),(R Z5300 u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5839 u114 114),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3603,Z7042,(R u1 Z180 1)⟩,⟨Z1125,(R (R Z4914 u15 15) u79 79),Z1125,Z1125⟩,⟨(R u4 Z1822 4),(R Z5429 u62 62),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z6129,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3801,Z7245,(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5007 u15 15) u79 79) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2073,(R Z5557 u62 62),Z2073,Z2073⟩,⟨(R u57 Z2920 57),Z6302,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4142,(R (R Z7484 u46 46) u52 52),(R Z651 u79 79)⟩,⟨(R Z1419 u32 32),Z5131,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2268,(R Z5729 u103 103),Z2268,Z2268⟩,⟨Z3086,Z6510,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,Z6781,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),(R Z4580 u106 106),(R Z7757 u52 52),(R u4 Z984 4)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5336,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u128 Z2496 128),Z5914,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R Z249 u14 14),Z3651,Z7090,(R Z249 u14 14)⟩,⟨Z1163,(R (R Z4936 u15 15) u79 79),Z1163,Z1163⟩,⟨Z1871,(R (R Z5467 u106 106) u114 114),Z1871,Z1871⟩,⟨(R u117 Z2752 117),(R Z6162 u52 52),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3854,Z7304,(R u78 Z472 78)⟩,⟨Z1316,(R (R Z5024 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u121 Z2128 121),(R Z5584 u62 62),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2939 121),(R Z6336 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4194,Z7525,(R u78 Z695 78)⟩,⟨Z1447,Z5157,Z1447,Z1447⟩,⟨Z2321,(R (R Z5755 u106 106) u114 114),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6545,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3500,Z6840,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4650 u114 114),(R Z7804 u46 46),(R u53 Z1032 53)⟩,⟨(R u65 Z1700 65),(R (R Z5376 u106 106) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,Z5994,Z2585,Z2585⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3721,(R Z7135 u52 52),(R (R Z329 u79 79) u103 103)⟩,⟨Z1195,(R (R Z4958 u15 15) u79 79),Z1195,Z1195⟩,⟨Z1952,(R (R Z5497 u62 62) u114 114),Z1952,Z1952⟩,⟨(R u53 Z2810 53),Z6214,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3886,Z7412,(R u4 Z551 4)⟩,⟨Z1341,(R (R (R Z5043 u15 15) u79 79) u114 114),Z1341,Z1341⟩,⟨Z2212,Z5680,Z2212,Z2212⟩,⟨(R u121 Z2979 121),(R Z6394 u52 52),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4282,(R Z7586 u52 52),(R (R Z784 u14 14) u32 32)⟩,⟨Z1505,(R Z5192 u62 62),Z1505,Z1505⟩,⟨Z2382,(R (R (R Z5777 u62 62) u106 106) u114 114),Z2382,Z2382⟩,⟨(R u128 (R u96 Z3297 96) 128),(R Z6586 u46 46),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3566,Z6940,(R u68 Z161 68)⟩,⟨Z1090,(R Z4716 u62 62),(R (R Z7849 u46 46) u52 52),Z1090⟩,⟨Z1765,(R Z5401 u62 62),Z1765,Z1765⟩,⟨Z2710,Z6062,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z366 68),Z3759,(R Z7198 u46 46),(R u68 Z366 68)⟩,⟨(R u96 Z1228 96),(R (R Z4978 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1986,(R (R Z5532 u103 103) u106 106),Z1986,Z1986⟩,⟨(R Z2883 u64 64),Z6258,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4100 u15 15) u79 79) u114 114),Z7448,(R u68 Z589 68)⟩,⟨Z1384,Z5076,Z1384,Z1384⟩,⟨Z2238,(R Z5705 u62 62),Z2238,Z2238⟩,⟨(R u121 Z3029 121),Z6454,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z887,Z4366,(R Z7656 u46 46),Z887⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5256 u62 62),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2413,(R Z5809 u62 62),Z2413,Z2413⟩,⟨Z3337,(R Z6646 u52 52),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,Z6719,(R u65 Z21 65)⟩,⟨Z958,(R Z4556 u106 106),(R Z7719 u46 46),Z958⟩,⟨Z1594,Z5304,Z1594,Z1594⟩,⟨Z2481,(R Z5848 u62 62),Z2481,Z2481⟩⟩,⟨⟨(R u65 Z202 65),Z3629,Z7065,(R u65 Z202 65)⟩,⟨Z1129,(R (R (R Z4919 u15 15) u62 62) u79 79),Z1129,Z1129⟩,⟨(R u4 Z1833 4),(R Z5448 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),Z6136,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3823,Z7259,(R u65 Z424 65)⟩,⟨Z1288,(R (R (R Z5011 u15 15) u79 79) u103 103),Z1288,Z1288⟩,⟨(R Z2079 u103 103),Z5562,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2927 57),Z6309,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4163,Z7509,(R u78 Z683 78)⟩,⟨Z1424,Z5137,Z1424,Z1424⟩,⟨(R Z2289 u106 106),(R Z5734 u103 103),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u128 Z3091 128),(R Z6517 u46 46),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3446,(R Z6789 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4588 u106 106),(R Z7763 u46 46),(R u68 Z1004 68)⟩,⟨(R u96 Z1649 96),(R Z5353 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u128 Z2500 128),Z5958,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R Z254 u14 14),Z3684,(R Z7114 u46 46),(R Z254 u14 14)⟩,⟨Z1174,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1174,Z1174⟩,⟨(R u53 Z1885 53),(R Z5475 u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2757 53),Z6176,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3861,(R Z7349 u46 46),(R Z515 u15 15)⟩,⟨Z1326,(R (R Z5028 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2145,(R Z5656 u103 103),Z2145,Z2145⟩,⟨(R u121 Z2943 121),(R Z6344 u52 52),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4238,(R Z7529 u52 52),(R u78 Z699 78)⟩,⟨Z1458,Z5169,Z1458,Z1458⟩,⟨Z2328,(R (R Z5762 u106 106) u114 114),Z2328,Z2328⟩,⟨(R u128 Z3200 128),Z6550,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3506,(R Z6846 u52 52),(R u4 Z145 4)⟩,⟨(R u117 Z1056 117),Z4672,(R Z7810 u52 52),(R u117 Z1056 117)⟩,⟨Z1720,(R Z5381 u106 106),Z1720,Z1720⟩,⟨Z2646,Z6008,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z335 4),Z3727,(R Z7163 u46 46),(R u4 Z335 4)⟩,⟨(R Z1207 u32 32),(R (R Z4963 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1965,Z5502,Z1965,Z1965⟩,⟨(R u53 Z2820 53),Z6224,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4066 u15 15) u79 79),Z7428,(R u4 Z560 4)⟩,⟨Z1349,(R (R Z5048 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2219,(R Z5685 u62 62),Z2219,Z2219⟩,⟨(R u57 Z3001 57),Z6410,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4298,(R Z7627 u46 46),(R u1 Z814 1)⟩,⟨(R u96 Z1527 96),Z5207,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u78 Z2389 78),(R Z5785 u106 106),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u128 (R u96 Z3303 96) 128),(R Z6596 u52 52),(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3582,Z6968,(R u68 Z165 68)⟩,⟨Z1101,(R Z4722 u62 62),Z1101,Z1101⟩,⟨Z1789,(R (R Z5406 u62 62) u114 114),Z1789,Z1789⟩,⟨(R Z2716 u114 114),Z6078,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u68 Z373 68),Z3763,Z7212,(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R (R Z4994 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,(R Z5539 u103 103),Z2030,Z2030⟩,⟨Z2897,Z6272,Z2897,Z2897⟩⟩,⟨⟨Z599,(R (R Z4110 u15 15) u79 79),Z7456,Z599⟩,⟨Z1389,Z5084,Z1389,Z1389⟩,⟨Z2242,(R (R Z5710 u103 103) u106 106),Z2242,Z2242⟩,⟨(R u121 Z3039 121),Z6468,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z901,Z4406,(R Z7674 u46 46),Z901⟩,⟨Z1544,(R Z5268 u106 106),Z1544,Z1544⟩,⟨Z2428,(R Z5817 u114 114),Z2428,Z2428⟩,⟨Z3352,(R Z6660 u46 46),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,Z6734,(R u65 Z26 65)⟩,⟨Z967,(R Z4562 u106 106),(R (R Z7728 u46 46) u52 52),Z967⟩,⟨(R u96 Z1635 96),(R Z5312 u62 62),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u128 Z2486 128),(R (R Z5855 u62 62) u114 114),(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3637,Z7077,(R u65 Z212 65)⟩,⟨Z1146,(R (R Z4923 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u68 Z1853 68),(R (R Z5454 u103 103) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),Z6146,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z436,Z3829,Z7275,Z436⟩,⟨Z1299,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z1299,Z1299⟩,⟨Z2083,Z5568,Z2083,Z2083⟩,⟨(R u121 Z2931 121),Z6316,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4178,Z7514,(R u78 Z687 78)⟩,⟨Z1429,(R Z5147 u103 103),Z1429,Z1429⟩,⟨Z2293,(R (R (R Z5741 u62 62) u103 103) u114 114),Z2293,Z2293⟩,⟨(R u128 Z3095 128),Z6524,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3472,Z6803,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z4612,(R Z7783 u46 46),(R u68 Z1012 68)⟩,⟨(R u96 Z1653 96),(R Z5361 u62 62),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5972,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z268 78),Z3696,Z7122,(R u78 Z268 78)⟩,⟨Z1179,(R (R Z4948 u15 15) u79 79),Z1179,Z1179⟩,⟨(R u117 Z1907 117),(R Z5482 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2782 117),Z6193,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z535,Z3868,(R Z7390 u52 52),Z535⟩,⟨Z1331,(R (R Z5033 u15 15) u79 79),Z1331,Z1331⟩,⟨(R Z2161 u46 46),(R Z5662 u103 103),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2948 57),Z6361,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4250,(R Z7557 u46 46),(R u78 Z703 78)⟩,⟨Z1472,(R Z5176 u62 62),Z1472,Z1472⟩,⟨Z2339,(R (R Z5768 u106 106) u114 114),Z2339,Z2339⟩,⟨(R Z3233 u64 64),Z6557,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3534,(R Z6874 u46 46),(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),(R Z4682 u114 114),(R Z7827 u46 46),(R u117 Z1064 117)⟩,⟨Z1729,Z5389,Z1729,Z1729⟩,⟨Z2661,Z6020,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z345 4),Z3733,Z7182,(R u4 Z345 4)⟩,⟨Z1212,(R (R (R Z4968 u15 15) u79 79) u103 103),Z1212,Z1212⟩,⟨Z1972,(R Z5508 u62 62),Z1972,Z1972⟩,⟨(R u117 Z2834 117),Z6238,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z7432 u52 52),(R u4 Z566 4)⟩,⟨Z1369,(R (R Z5053 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2224,Z5692,Z2224,Z2224⟩,⟨(R u57 Z3011 57),Z6426,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4307 u62 62),Z7640,(R u65 Z845 65)⟩,⟨(R u78 Z1532 78),(R Z5220 u62 62),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2401,Z5789,Z2401,Z2401⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z6614 u46 46),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3589,(R Z7005 u46 46),(R u68 Z169 68)⟩,⟨Z1114,(R Z4729 u62 62),Z1114,Z1114⟩,⟨Z1799,Z5414,Z1799,Z1799⟩,⟨(R u53 Z2724 53),Z6106,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z387,Z3780,Z7227,Z387⟩,⟨(R u57 Z1251 57),(R (R Z4999 u15 15) u79 79),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2038,(R Z5544 u106 106),Z2038,Z2038⟩,⟨(R u128 Z2902 128),(R Z6280 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z4116 u15 15) u62 62) u79 79),(R Z7464 u46 46),(R (R Z623 u14 14) u15 15)⟩,⟨Z1393,Z5088,Z1393,Z1393⟩,⟨Z2254,(R (R Z5716 u103 103) u106 106),Z2254,Z2254⟩,⟨(R (R Z3073 u52 52) u64 64),Z6482,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R Z915 u114 114),(R Z4415 u62 62),(R Z7685 u52 52),(R Z915 u114 114)⟩,⟨Z1564,(R Z5276 u106 106),Z1564,Z1564⟩,⟨(R Z2450 u79 79),(R Z5825 u114 114),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3359,(R Z6668 u52 52),Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32592 ok32592)
