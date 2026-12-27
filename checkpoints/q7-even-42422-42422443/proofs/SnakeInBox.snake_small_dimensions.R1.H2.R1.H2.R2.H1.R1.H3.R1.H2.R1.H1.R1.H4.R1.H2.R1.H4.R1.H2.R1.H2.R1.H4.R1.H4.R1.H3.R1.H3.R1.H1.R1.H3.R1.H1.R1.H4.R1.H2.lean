import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s35036 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141304359002337) (lf 155655) (lf 155655)) (node (lf 99517413531813) (lf 1026938371710943318) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 138552156323916) (lf 17114325167) (lf 17114325167)) (node (lf 9003056068993060733092) (lf 140754334449752) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1006739467) (lf 3326247) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059277) (lf 16912449564) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698520779) (lf 9150621000632472748108) (lf 14698520779) (lf 14698520779)) (node (lf 1958091) (lf 7231817309306648477710) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 3490145) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328720) (lf 13690830878) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 981902380672499858) (lf 1022421578413490188) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17248952557) (lf 1153025968144105492) (lf 17248952557) (lf 17248952557))) (node (node (lf 119859250946186) (lf 1089566) (lf 119859250946186) (lf 119859250946186)) (node (lf 1515577) (lf 9298086850338686091310) (lf 1515577) (lf 1515577)) (node (lf 6107602973) (lf 1022425977802244128) (lf 6107602973) (lf 6107602973)) (node (lf 17114783959) (lf 7231979448788838760480) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1335435) (lf 3326211) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1080990363332509798) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042086981) (lf 16643981396) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 8559955859918876213260) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 80999653353768227677749252) (lf 3522869) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 117653516222492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906480269) (lf 1026943867054456916) (lf 15906480269) (lf 15906480269)) (node (lf 8389501005) (lf 7010555459613533536270) (lf 8389501005) (lf 8389501005))) (node (node (lf 83572884127876) (lf 3375473) (lf 83572884127876) (lf 83572884127876)) (node (lf 31339638579237) (lf 117653516222494) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384919) (lf 1022425976594284558) (lf 14564384919) (lf 14564384919)) (node (lf 679987) (lf 7010483406417541988374) (lf 679987) (lf 679987))) (node (node (lf 2214830093) (lf 1026919677798285319) (lf 2214830093) (lf 2214830093)) (node (lf 34638710399027) (lf 131953475846196) (lf 34638710399027) (lf 34638710399027)) (node (lf 17114603739) (lf 1022413883576811558) (lf 17114603739) (lf 17114603739)) (node (lf 141303956283609) (lf 1153029267752779812) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 188423) (lf 3211535) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 1144008871808172060) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821735768226848774) (lf 126458870415456) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789404901) (lf 8560009903114404757516) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81604190059559036492267526) (lf 3260741) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155279) (lf 1080983764853276700) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893197967) (lf 9298140915524447191126) (lf 13893197967) (lf 13893197967)) (node (lf 8523751535) (lf 1153003977911222292) (lf 8523751535) (lf 8523751535))) (node (node (lf 3825410071) (lf 3219847) (lf 3825410071) (lf 3825410071)) (node (lf 101716973625493) (lf 1135032458745249822) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865737) (lf 1044959918052671508) (lf 66526426865737) (lf 66526426865737)) (node (lf 1728691) (lf 6936696432321592819738) (lf 1728691) (lf 1728691))) (node (node (lf 10551816850933027127318) (lf 16107217008) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 9224227824150619963546) (lf 113262180548666) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 193520556769312) (lf 140752723509296) (lf 193520556769312) (lf 193520556769312)) (node (lf 1024123) (lf 7969840213335401267248) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1187975) (lf 3277083) (lf 1187975) (lf 1187975)) (node (lf 11745452171) (lf 1144013269854748700) (lf 11745452171) (lf 11745452171)) (node (lf 1646791) (lf 139654083887216) (lf 1646791) (lf 1646791)) (node (lf 893003) (lf 6493920524759159963662) (lf 893003) (lf 893003))) (node (node (lf 10805715087) (lf 3473751) (lf 10805715087) (lf 10805715087)) (node (lf 1450033) (lf 1144040757645852700) (lf 1450033) (lf 1450033)) (node (lf 16175079569) (lf 9298194964217533874272) (lf 16175079569) (lf 16175079569)) (node (lf 17114718415) (lf 6493992585651732906004) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563942553) (lf 9059942428) (lf 14563942553) (lf 14563942553)) (node (lf 12416508055) (lf 9298077842039919706156) (lf 12416508055) (lf 12416508055)) (node (lf 1117012018962432152) (lf 1022418280818081818) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980549861) (lf 6789140497428692369440) (lf 16980549861) (lf 16980549861))) (node (node (lf 123156108083344) (lf 1117004866834595916) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021037) (lf 1135009369000935482) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859747) (lf 140754334220348) (lf 1859747) (lf 1859747)) (node (lf 1153060609606910140) (lf 1153049060572987452) (lf 1153060609606910140) (lf 1153060609606910140))))) (node (node (node (node (lf 286739) (lf 141304224751857) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 1135026961791287386) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5033730115) (lf 119860592590926) (lf 5033730115) (lf 5033730115)) (node (lf 65427989127207) (lf 5903597691702104670220) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 10403029131) (lf 3522861) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511117) (lf 981896874993221660) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893197963) (lf 1135020364117213262) (lf 13893197963) (lf 13893197963)) (node (lf 2056395) (lf 6493974567954688507918) (lf 2056395) (lf 2056395))) (node (node (lf 14161207443) (lf 3424613) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 14630469662) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 1044959917515800588) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175145137) (lf 1153040261795479572) (lf 16175145137) (lf 16175145137))) (node (node (lf 18143888236557) (lf 810742494416699399) (lf 18143888236557) (lf 18143888236557)) (node (lf 11511308765289616048152) (lf 9150548926545760272430) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510256205) (lf 140752723378208) (lf 6510256205) (lf 6510256205)) (node (lf 2023639) (lf 7969876233336327274528) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1597603) (lf 3178761) (lf 1597603) (lf 1597603)) (node (lf 3825541159) (lf 245788) (lf 3825541159) (lf 3825541159)) (node (lf 97926681115943860034904068) (lf 123159664394326) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454243941) (lf 5903651734897633214476) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112711552835723) (lf 3277113) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637904994319) (lf 126450682986524) (lf 34637904994319) (lf 34637904994319)) (node (lf 1504262753983479822) (lf 1144037459110920276) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16980517101) (lf 7969849201842958352398) (lf 16980517101) (lf 16980517101))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 136347495596062) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134471) (lf 140754333843470) (lf 14430134471) (lf 14430134471)) (node (lf 2007267) (lf 6936768487716607623190) (lf 2007267) (lf 2007267))) (node (node (lf 4093878293) (lf 12483354682) (lf 4093878293) (lf 4093878293)) (node (lf 94905178124558541550600218) (lf 918833285667848244) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14698602703) (lf 1022425978204897318) (lf 14698602703) (lf 14698602703)) (node (lf 136905641107641) (lf 8560081975002093977638) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1237127) (lf 3195157) (lf 1237127) (lf 1237127)) (node (lf 15637815465) (lf 837768490630152220) (lf 15637815465) (lf 15637815465)) (node (lf 8486430125394151096454) (lf 139653010145376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 7010501415318493364236) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927820697673220230) (lf 3260743) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 96218744414351) (lf 1026943867054456860) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174932173) (lf 8486511200076538052698) (lf 16174932173) (lf 16174932173)) (node (lf 7449927759) (lf 7010456383720266088468) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972893717) (lf 3441021) (lf 5972893717) (lf 5972893717)) (node (lf 134702322458773) (lf 9371756731943835041836) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048137830297584074776) (lf 1022405086409916438) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131109) (lf 1153009475872096282) (lf 8121131109) (lf 8121131109))) (node (node (lf 53328528777241) (lf 16912523388) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064504365) (lf 123157785346106) (lf 33539064504365) (lf 33539064504365)) (node (lf 2105569) (lf 1022425979412856888) (lf 2105569) (lf 2105569)) (node (lf 2072827) (lf 1153025970023153712) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1187973) (lf 3211553) (lf 1187973) (lf 1187973)) (node (lf 1417261) (lf 1026922976333217820) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 963882476215369804) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 5682272792713718054926) (lf 909355) (lf 909355))) (node (node (lf 11879456909) (lf 3277145) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672337) (lf 1144050653250650140) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069697327248) (lf 9372063008604333998182) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1974385) (lf 1153012774004375572) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 229383) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819259543) (lf 9372080991117006307372) (lf 12819259543) (lf 12819259543)) (node (lf 6107586635) (lf 1022435873004388378) (lf 6107586635) (lf 6107586635)) (node (lf 2023543) (lf 6789194540624220913696) (lf 2023543) (lf 2023543))) (node (node (lf 11476967587) (lf 1035941172919189582) (lf 11476967587) (lf 11476967587)) (node (lf 138551150198964) (lf 8265123232001670463546) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076773038304280612) (lf 1022425980218163268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 14093884496544902529086) (lf 1153049060707205182) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1204357) (lf 9482770506747171700960) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1080987064797626464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 138552290541646) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 5682263784414951669772) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476787339) (lf 3178801) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884133) (lf 1080976068271767580) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 1026938369496236116) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 7969714093854136991758) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3457383) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 16107044894) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 1022401787338113038) (lf 48934106488855) (lf 48934106488855)) (node (lf 958563) (lf 6936669408524805292054) (lf 958563) (lf 958563))) (node (node (lf 33537051025429) (lf 11678031918) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416622745) (lf 9371783757939645825076) (lf 12416622745) (lf 12416622745)) (node (lf 6510190621) (lf 1022418281489170468) (lf 6510190621) (lf 6510190621)) (node (lf 13872496543863466164312) (lf 1153049058693939232) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 172037) (lf 3293449) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 123151745007644) (lf 7046766629) (lf 7046766629)) (node (lf 1026932878448541828) (lf 139652339056726) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642343) (lf 1153006176397639692) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046280383705464964) (lf 3440955) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 139646433132572) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1695947) (lf 1135032458745249876) (lf 1695947) (lf 1695947)) (node (lf 15906676941) (lf 1153030365788028942) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268893331) (lf 3539315) (lf 10268893331) (lf 10268893331)) (node (lf 103916265447603) (lf 1135024762163740702) (lf 103916265447603) (lf 103916265447603)) (node (lf 16577650839) (lf 1022413882368851988) (lf 16577650839) (lf 16577650839)) (node (lf 2023651) (lf 1153022669743390742) (lf 2023651) (lf 2023651))) (node (node (lf 34636831121435) (lf 1106004) (lf 34636831121435) (lf 34636831121435)) (node (lf 105016045559963) (lf 1116991671688134708) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144037465285902542) (lf 140754334040102) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 136904835801273) (lf 1153024869840420902) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 204817) (lf 3162391) (lf 204817) (lf 204817)) (node (lf 3959791659) (lf 963869282075574300) (lf 3959791659) (lf 3959791659)) (node (lf 1646665) (lf 138553766936676) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 1153024868095590412) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1187857) (lf 3359055) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 1035953265466703900) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101190289) (lf 9150621008329054142554) (lf 15101190289) (lf 15101190289)) (node (lf 7449731119) (lf 6493974571253223391252) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268893333) (lf 3383707) (lf 10268893333) (lf 10268893333)) (node (lf 9002839869819446395028) (lf 11543412780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509721) (lf 1022424877619511318) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389566549) (lf 1153022670011826202) (lf 8389566549) (lf 8389566549))) (node (node (lf 10625756950164884652056) (lf 17046683655) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570860077) (lf 136351925076026) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272225) (lf 140754334187576) (lf 15101272225) (lf 15101272225)) (node (lf 2072701) (lf 1153049059767681072) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1253521) (lf 3195173) (lf 1253521) (lf 1253521)) (node (lf 33538124849165) (lf 688156) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638143177) (lf 1035940071327039564) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 7010438366023221690382) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1450129) (lf 3440987) (lf 1450129) (lf 1450129)) (node (lf 11216124826914660876304) (lf 1135002771930857502) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5839167571) (lf 1022399588180606988) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363561) (lf 7010609506107596963860) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 50031738740763) (lf 5637373959) (lf 50031738740763) (lf 50031738740763)) (node (lf 16577454231) (lf 11677630510) (lf 16577454231) (lf 16577454231)) (node (lf 14698504347) (lf 1022407286104293408) (lf 14698504347) (lf 14698504347)) (node (lf 8523800679) (lf 1153018272367902752) (lf 8523800679) (lf 8523800679))) (node (node (lf 55528894308389) (lf 123154362794068) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564735) (lf 9298194943326812946490) (lf 1564735) (lf 1564735)) (node (lf 134705812644037) (lf 140754334285892) (lf 134705812644037) (lf 134705812644037)) (node (lf 17249067255) (lf 1153049061244076102) (lf 17249067255) (lf 17249067255))))) (node (node (node (node (lf 1204359) (lf 1157564758855909600) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 1080989263955099748) (lf 15503532199) (lf 15503532199)) (node (lf 1613893) (lf 15033172052) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 6936642381429482881036) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7453250302387237781643) (lf 3309873) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 113255335444508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167947789) (lf 1026940568519524436) (lf 5167947789) (lf 5167947789)) (node (lf 7584194605) (lf 8560027918612425900046) (lf 7584194605) (lf 7584194605))) (node (node (lf 83418980840614172431630340) (lf 3391851) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466515) (lf 1008918473160097822) (lf 1466515) (lf 1466515)) (node (lf 14564384979) (lf 1022413881966198798) (lf 14564384979) (lf 14564384979)) (node (lf 974931) (lf 1153006177068728342) (lf 974931) (lf 974931))) (node (node (lf 18143888187405) (lf 837768495663366196) (lf 18143888187405) (lf 18143888187405)) (node (lf 136901614280873) (lf 117659824472116) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389304349) (lf 1022435873675477028) (lf 8389304349) (lf 8389304349)) (node (lf 136905775456473) (lf 8560081973902582349860) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1220741) (lf 3244301) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 94563637493788) (lf 11342766245) (lf 11342766245)) (node (lf 56630687948871) (lf 136354072559706) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 7010483400919983849484) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 43432789811215) (lf 3350935) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524510351) (lf 1135024762163740700) (lf 97318524510351) (lf 97318524510351)) (node (lf 1958095) (lf 1117024657037197396) (lf 1958095) (lf 1958095)) (node (lf 15906480301) (lf 5903633724897170210836) (lf 15906480301) (lf 15906480301))) (node (node (lf 963853893275631750) (lf 3424633) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103915996995733) (lf 1080987063388209182) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106603593) (lf 1022424877485293588) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056403) (lf 7969876227838769135638) (lf 2056403) (lf 2056403))) (node (node (lf 17044242358287) (lf 15301910628) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015911276699) (lf 9150611980239078457396) (lf 105015911276699) (lf 105015911276699)) (node (lf 139653010866382) (lf 1022424879364341808) (lf 139653010866382) (lf 139653010866382)) (node (lf 9187586568371679461560) (lf 1153022671488221232) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 598041) (lf 3293463) (lf 598041) (lf 598041)) (node (lf 12550774955) (lf 1035926877187244060) (lf 12550774955) (lf 12550774955)) (node (lf 5973286981) (lf 138553901154406) (lf 5973286981) (lf 5973286981)) (node (lf 9150634525732254580904) (lf 1153040261258608652) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2214731789) (lf 3424597) (lf 2214731789) (lf 2214731789)) (node (lf 8781442908838841073806) (lf 1144039658134208540) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16175079629) (lf 8486529217773582450784) (lf 16175079629) (lf 16175079629)) (node (lf 16175194287) (lf 7305631310497920057364) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805780629) (lf 3506559) (lf 10805780629) (lf 10805780629)) (node (lf 12416606359) (lf 131952938975276) (lf 12416606359) (lf 12416606359)) (node (lf 136904298930329) (lf 1022405086678351898) (lf 136904298930329) (lf 136904298930329)) (node (lf 7852433461) (lf 1153029267081691162) (lf 7852433461) (lf 7852433461))) (node (node (lf 123156108083344) (lf 981896877879017548) (lf 123156108083344) (lf 123156108083344)) (node (lf 68723570810909) (lf 9150512904345811009594) (lf 68723570810909) (lf 68723570810909)) (node (lf 843875) (lf 1022435875286089788) (lf 843875) (lf 843875)) (node (lf 141304224653501) (lf 7969876248729490063420) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1646745) (lf 3162407) (lf 1646745) (lf 1646745)) (node (lf 103915728511147) (lf 15301640220) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107553867) (lf 8486466156383682871372) (lf 6107553867) (lf 6107553867)) (node (lf 1941707) (lf 5903651735997144842254) (lf 1941707) (lf 1941707))) (node (node (lf 1812127763) (lf 3318163) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 102260219002910) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134467) (lf 1022408384273760268) (lf 14430134467) (lf 14430134467)) (node (lf 141303419363505) (lf 1153024868632461332) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 120409073868939) (lf 125353386082332) (lf 120409073868939) (lf 120409073868939)) (node (lf 1107989974287270038) (lf 136351119769646) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 8389402715) (lf 1022420480244023328) (lf 8389402715) (lf 8389402715)) (node (lf 16712130791) (lf 7010609512704666730528) (lf 16712130791) (lf 16712130791))) (node (node (lf 88255274414891845003001860) (lf 126452897726548) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216607263) (lf 119860458373196) (lf 69823216607263) (lf 69823216607263)) (node (lf 134705543946405) (lf 140754334302278) (lf 134705543946405) (lf 134705543946405)) (lf 17114718399))))) (node (node (node (node (node (lf 155659) (lf 141304358969585) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 1026938371845161046) (lf 125906229502117) (lf 125906229502117)) (node (lf 139650796044462) (lf 139651667968076) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074083391570215076) (lf 140753059471464) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812045835) (lf 3375405) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511141) (lf 17046683676) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980235) (lf 9150666036628746534988) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 7969687072256372719630) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026295952) (lf 13825064990) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48933972369477) (lf 1022424876948422668) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175177905) (lf 8560172037099036901396) (lf 16175177905) (lf 16175177905))) (node (node (lf 981886983751221386) (lf 1105950) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 66524279119913) (lf 9371873826633658515502) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389353549) (lf 972865487086747680) (lf 8389353549) (lf 8389353549)) (node (lf 2089207) (lf 7969849211738563002400) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 1080990363466727526) (lf 1384489) (lf 1384489)) (node (lf 97926090784102505085681668) (lf 16912449620) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076843046387410583718) (lf 1153002877862707212) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000833945388945089052676) (lf 3178809) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 119852807913500) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 1035951066443415636) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389500973) (lf 1153018271159943182) (lf 8389500973) (lf 8389500973))) (node (node (lf 810731505810817156) (lf 3408241) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538930286629) (lf 119852807913502) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415303) (lf 1022435872199081998) (lf 135804250415303) (lf 135804250415303)) (node (lf 111830139851395718072385586) (lf 7231844335302459260950) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4093911069) (lf 1116991671687872519) (lf 4093911069) (lf 4093911069)) (node (lf 34638710399003) (lf 136351522422836) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101255887) (lf 1022418281623388198) (lf 15101255887) (lf 15101255887)) (node (lf 141303956283577) (lf 1153049058962374692) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 319495) (lf 3244303) (lf 319495) (lf 319495)) (node (lf 12416524453) (lf 11677319196) (lf 12416524453) (lf 12416524453)) (node (lf 118211393151171) (lf 131956428636256) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835916005) (lf 1153009474932572172) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81605370651179753903570950) (lf 3342661) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131404458762415) (lf 1117012562409111580) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714439) (lf 8486529212276024311894) (lf 16040714439) (lf 16040714439)) (node (lf 7584211023) (lf 5903651739295679725588) (lf 7584211023) (lf 7584211023))) (node (node (lf 5972893719) (lf 3375485) (lf 5972893719) (lf 5972893719)) (node (lf 134702591025317) (lf 1117019159478976542) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426865689) (lf 140752723279892) (lf 66526426865689) (lf 66526426865689)) (node (lf 9224480056518695862450) (lf 7010483408616565243930) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10551816850933027127310) (lf 16107233392) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 9224218816401005428890) (lf 12482936890) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843417) (lf 140754334122032) (lf 1843417) (lf 1843417)) (node (lf 1040507) (lf 8560136023695180660784) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1253511) (lf 3408159) (lf 1253511) (lf 1253511)) (node (lf 12550758563) (lf 12482723868) (lf 12550758563) (lf 12550758563)) (node (lf 14564270279) (lf 138555109113976) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 7010429358823966933006) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 3178841) (lf 11879456911) (lf 11879456911)) (node (lf 62125695688749) (lf 1117024657037197340) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080987069697327304) (lf 9150621013826612281444) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 17114718383) (lf 7010501419716539875348) (lf 17114718383) (lf 17114718383))) (node (node (lf 14564139161) (lf 98965106622492) (lf 14564139161) (lf 14564139161)) (node (lf 16577405095) (lf 1135001672419541036) (lf 16577405095) (lf 16577405095)) (node (lf 9150593986187843141784) (lf 1022420479841370138) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16980549813) (lf 7010501426313609642016) (lf 16980549813) (lf 16980549813))) (node (node (lf 2617548835) (lf 1135019265209892940) (lf 2617548835) (lf 2617548835)) (node (lf 139100905971885) (lf 1144016568389894202) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 1022424880303865918) (lf 1876069) (lf 1876069)) (node (lf 1139548161054703804) (lf 1153029269497610302) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 548899) (lf 141304224751841) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 1026943869269082208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277955) (lf 123159127523406) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 6051171644292049518604) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476770955) (lf 3408175) (lf 11476770955) (lf 11476770955)) (node (lf 130304812916909) (lf 1008918473160097820) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504387) (lf 9298194954321929224270) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 6936696425724523053070) (lf 2056363) (lf 2056363))) (node (node (lf 12013756563) (lf 3457381) (lf 12013756563) (lf 12013756563)) (node (lf 11289668610479358230546) (lf 15033171998) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 5704818709) (lf 140752723214348) (lf 5704818709) (lf 5704818709)) (node (lf 17248952497) (lf 1153049057888632852) (lf 17248952497) (lf 17248952497))) (node (node (lf 33537319477275) (lf 11543814188) (lf 33537319477275) (lf 33537319477275)) (node (lf 1405189058262794264) (lf 9298140893534214635566) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8389402709) (lf 140754333990944) (lf 8389402709) (lf 8389402709)) (node (lf 2039929) (lf 1153029267484344352) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 112155286552604) (lf 7046766631) (lf 7046766631)) (node (lf 918844288368394372) (lf 131955757547606) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500755045) (lf 6493947545257412608012) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552868493) (lf 3309881) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770743823) (lf 131948912214044) (lf 34637770743823) (lf 34637770743823)) (node (lf 1504262753983447054) (lf 1035953265466703956) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16175177933) (lf 1153025967741452302) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256524826167014998022) (lf 3359091) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 93091568025198314593337380) (lf 138546787287070) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134423) (lf 1022401787740766228) (lf 14430134423) (lf 14430134423)) (node (lf 2007251) (lf 7010555464011580047382) (lf 2007251) (lf 2007251))) (node (node (lf 4093878285) (lf 13691297868) (lf 4093878285) (lf 4093878285)) (node (lf 94905178115550791936065562) (lf 963869282075836468) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17114554583) (lf 1022435873809694758) (lf 17114554583) (lf 17114554583)) (node (lf 141303956185305) (lf 1153018272770555942) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1368199) (lf 3277077) (lf 1368199) (lf 1368199)) (node (lf 15637881001) (lf 12080021532) (lf 15637881001) (lf 15637881001)) (node (lf 8486466154191170060422) (lf 126459138850916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 1153011673955860492) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7600842263877932630150) (lf 3293511) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105904783) (lf 1035951066443415580) (lf 105015105904783) (lf 105015105904783)) (node (lf 15101190345) (lf 8855446081551400173658) (lf 15101190345) (lf 15101190345)) (node (lf 7449927727) (lf 7231817312605183361044) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825475609) (lf 3473789) (lf 3825475609) (lf 3825475609)) (node (lf 6936804533563976614036) (lf 102266124582956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048137830297449857048) (lf 1022407285433204758) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121131093) (lf 1153011674895384602) (lf 8121131093) (lf 8121131093))) (node (node (lf 53328528777233) (lf 16912539772) (lf 53328528777233) (lf 53328528777233)) (node (lf 33539064504349) (lf 125356808634426) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843361) (lf 1022435875017654328) (lf 1843361) (lf 1843361)) (node (lf 2089211) (lf 1153029268558086192) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1253509) (lf 3244321) (lf 1253509) (lf 1253509)) (node (lf 33538393350181) (lf 1135009369000722460) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012101) (lf 981896874993287244) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 5903633721598635327502) (lf 811083) (lf 811083))) (node (node (lf 1187981) (lf 3342681) (lf 1187981) (lf 1187981)) (node (lf 11215841098488869093392) (lf 1144052852273938460) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1080987069697294480) (lf 9372081028500401651824) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1657386792662171752) (lf 6936768486617095995412) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 50029859676187) (lf 1105948) (lf 50029859676187) (lf 50029859676187)) (node (lf 12013854871) (lf 102266258800686) (lf 12013854871) (lf 12013854871)) (node (lf 12765696388194831515674) (lf 1044959918455324698) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8523817079) (lf 6936768493214165762080) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013838499) (lf 117656804573268) (lf 12013838499) (lf 12013838499)) (node (lf 138551150198956) (lf 9298140900131284402234) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678058756990325784612) (lf 1022435875822960708) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 1720444884832141374) (lf 8560262135479863541828) (lf 1720444884832141374) (lf 1720444884832141374))))) (node (node (node (node (lf 1335429) (lf 1157564759124410608) (lf 1335429) (lf 1335429)) (node (lf 10847144904496058220550) (lf 1035953267547095140) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14161600707) (lf 139651802185806) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 5903624713299868942348) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624270987) (lf 3211569) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 1117004865827602460) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996997) (lf 1035945568885194836) (lf 5167996997) (lf 5167996997)) (node (lf 7584194661) (lf 1153009475066789902) (lf 7584194661) (lf 7584194661))) (node (node (lf 46732801187861) (lf 3211625) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 16643981342) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713788998) (lf 1022405085873045518) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 958515) (lf 7010456384819777716246) (lf 958515) (lf 958515))) (node (node (lf 1946378261) (lf 11678048302) (lf 1946378261) (lf 1946378261)) (node (lf 16711622837) (lf 112162266251316) (lf 16711622837) (lf 16711622837)) (node (lf 8389402653) (lf 1022420480512458788) (lf 8389402653) (lf 8389402653)) (node (lf 13872496543863466164280) (lf 6789194542823244169252) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 303109) (lf 3326217) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 125351036698652) (lf 3825606697) (lf 3825606697)) (node (lf 1026932878649892996) (lf 123159932829786) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500754985) (lf 6051252709085342334988) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 918828891447050372) (lf 3473723) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943849737030778894) (lf 981902372551442460) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893197967) (lf 1080990361923141716) (lf 13893197967) (lf 13893197967)) (node (lf 15906676909) (lf 1153040261392826382) (lf 15906676909) (lf 15906676909))) (node (node (lf 118207768879251) (lf 3252619) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740197) (lf 1008926169741606942) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1022418280415428628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023635) (lf 1153024868766679062) (lf 2023635) (lf 2023635))) (node (node (lf 18144022421519) (lf 14630821978) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399648939) (lf 1135006070466052148) (lf 103916399648939) (lf 103916399648939)) (node (lf 123159933796558) (lf 1022418282294476848) (lf 123159933796558) (lf 123159933796558)) (node (lf 9445854497302812360920) (lf 1153025969352065062) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 335889) (lf 3211543) (lf 335889) (lf 335889)) (node (lf 3959808043) (lf 981883680853491740) (lf 3959808043) (lf 3959808043)) (node (lf 4899528773) (lf 139653278580836) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579048063176) (lf 7231979437793722482700) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1140973581) (lf 3440975) (lf 1140973581) (lf 1140973581)) (node (lf 131404458745999) (lf 1080989262411497500) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174932113) (lf 9298194960918998990938) (lf 16174932113) (lf 16174932113)) (node (lf 16175194343) (lf 6936696429023057936404) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805780631) (lf 3408255) (lf 10805780631) (lf 10805780631)) (node (lf 9002857884217955877012) (lf 119858310889516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043081) (lf 1022425977131155478) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389566517) (lf 1153024869035114522) (lf 8389566517) (lf 8389566517))) (node (node (lf 10625756950164884619280) (lf 17046757502) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 68723570860061) (lf 138550948364346) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345441441) (lf 1022424880169648188) (lf 141302345441441) (lf 141302345441441)) (node (lf 8389566525) (lf 1153024871048380472) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1384593) (lf 3227941) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 14362001436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 1117004865827668044) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 7231799294908138962958) (lf 1958125) (lf 1958125))) (node (node (lf 1204243) (lf 3473755) (lf 1204243) (lf 1204243)) (node (lf 97318524526737) (lf 12080021534) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107603027) (lf 1022401787203895308) (lf 6107603027) (lf 6107603027)) (node (lf 16175194345) (lf 7231970434992514236436) (lf 16175194345) (lf 16175194345))) (node (node (lf 85232590831888008332066826) (lf 9060384796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16577257623) (lf 117659421818926) (lf 16577257623) (lf 16577257623)) (node (lf 1126020317460381850) (lf 1022408385615937568) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8523800663) (lf 7969822190140798730272) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528894341157) (lf 125353251864660) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638576082975) (lf 113263388508236) (lf 34638576082975) (lf 34638576082975)) (node (lf 134705812644005) (lf 1022435875957178438) (lf 134705812644005) (lf 134705812644005)) (node (lf 17249067247) (lf 1153049062452035672) (lf 17249067247) (lf 17249067247))))) (node (node (node (node (lf 1335431) (lf 1157563659344281824) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 1117018059967332359) (lf 11745419427) (lf 11745419427)) (node (lf 55531042021443) (lf 15301640276) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 7010429357724455305228) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 3309875) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 1026933971449659420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980237) (lf 1035947767908483156) (lf 13758980237) (lf 13758980237)) (node (lf 8389501029) (lf 1153011674090078222) (lf 8389501029) (lf 8389501029))) (node (node (lf 83418980840616371656237060) (lf 3457387) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12550824099) (lf 1135019264605519902) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 1022418280012775438) (lf 119311441748119) (lf 119311441748119)) (node (lf 974899) (lf 6493974572352735019030) (lf 974899) (lf 974899))) (node (node (lf 33537319477269) (lf 12080685108) (lf 33537319477269) (lf 33537319477269)) (node (lf 136901614280857) (lf 119858847760436) (lf 136901614280857) (lf 136901614280857)) (node (lf 8389238813) (lf 1044959919126413348) (lf 8389238813) (lf 8389238813)) (node (lf 136905775456441) (lf 1153018272636338212) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1351813) (lf 3260685) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 981879282806915100) (lf 11879653543) (lf 11879653543)) (node (lf 98530627489893313900199942) (lf 138553095848026) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 7231844329804901122060) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863553039) (lf 3547567) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015240155303) (lf 1144031961552699420) (lf 105015240155303) (lf 105015240155303)) (node (lf 1695887) (lf 1135039055815114836) (lf 1695887) (lf 1695887)) (node (lf 9298240007367613317292) (lf 6936651393026784149524) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 1135030259721961502) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882133) (lf 1022425976996937748) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056371) (lf 1153040261929697302) (lf 2056371) (lf 2056371))) (node (node (lf 34636696870935) (lf 15301927012) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015911211163) (lf 9372062981116543303732) (lf 105015911211163) (lf 105015911211163)) (node (lf 139652608213198) (lf 1022425978875985968) (lf 139652608213198) (lf 139652608213198)) (node (lf 9445854497302006923448) (lf 7010609521500759752752) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 598057) (lf 3326231) (lf 598057) (lf 598057)) (node (lf 11611234443) (lf 1080962874132037660) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 139653412798566) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579047833768) (lf 5534689832924518449166) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3288473613) (lf 3359063) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 1080990361923141660) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101173905) (lf 8855464099248444571744) (lf 15101173905) (lf 15101173905)) (node (lf 17114718439) (lf 7969714097152671875092) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416393365) (lf 3539327) (lf 12416393365) (lf 12416393365)) (node (lf 12819308711) (lf 136350985551916) (lf 12819308711) (lf 12819308711)) (node (lf 1117015867454570696) (lf 1130491477735243802) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980582645) (lf 1153040262198132762) (lf 16980582645) (lf 16980582645))) (node (node (lf 15033704600) (lf 1008918475643289676) (lf 15033704600) (lf 15033704600)) (node (lf 68723570745373) (lf 9298086856935755857978) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876195) (lf 1044959920737026108) (lf 1876195) (lf 1876195)) (node (lf 1153060609606975724) (lf 1153029269363392572) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1646761) (lf 3211559) (lf 1646761) (lf 1646761)) (node (lf 97318390292621) (lf 15435874332) (lf 97318390292621) (lf 97318390292621)) (node (lf 99739700883462732043010058) (lf 8265123241897275113548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941675) (lf 6493947546356924235790) (lf 1941675) (lf 1941675))) (node (node (lf 3422740499) (lf 3375457) (lf 3422740499) (lf 3422740499)) (node (lf 797232803100295312) (lf 1008908577555300382) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134419) (lf 1022413881831981068) (lf 14430134419) (lf 14430134419)) (node (lf 16175194289) (lf 7231979442191768993812) (lf 16175194289) (lf 16175194289))) (node (node (lf 102264984453258) (lf 126452897726492) (lf 102264984453258) (lf 102264984453258)) (node (lf 1107986675349635222) (lf 138550143057966) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510305309) (lf 1130506871300915232) (lf 6510305309) (lf 6510305309)) (node (lf 16712130775) (lf 7969840204539308245024) (lf 16712130775) (lf 16712130775))) (node (node (lf 88255274414894044227608580) (lf 136347495596039) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325103) (lf 123158993305676) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229124) (lf 1044959922616074328) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 9445881521099734106302))))) (node (node (node (node (node (lf 286731) (lf 141304358969569) (lf 286731) (lf 286731)) (node (lf 6641602578041397330052) (lf 1080981567373705302) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1597507) (lf 13825114190) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 140754334580840) (lf 1892455) (lf 1892455))) (node (node (lf 1812062219) (lf 3440941) (lf 1812062219) (lf 1812062219)) (node (lf 97318390243469) (lf 112155823800348) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198019) (lf 9298276018015710412876) (lf 13893198019) (lf 13893198019)) (node (lf 1859787) (lf 1153006176531857422) (lf 1859787) (lf 1859787))) (node (node (lf 10403111059) (lf 3375461) (lf 10403111059) (lf 10403111059)) (node (lf 1080961228892078224) (lf 688158) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5973385285) (lf 1022425976460066828) (lf 5973385285) (lf 5973385285)) (node (lf 17248952553) (lf 1153029266679037972) (lf 17248952553) (lf 17248952553))) (node (node (lf 981886983751221386) (lf 9060384798) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1405154423310975000) (lf 1026916379263664174) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6107537437) (lf 1022435873407041568) (lf 6107537437) (lf 6107537437)) (node (lf 16577781975) (lf 8560145022098342395936) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 1117019160485757030) (lf 2751782949) (lf 2751782949)) (node (lf 97926681079912863791333380) (lf 17046683732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 5903633720499123699724) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 3211577) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 123151745450012) (lf 34637904994343) (lf 34637904994343)) (node (lf 1695823) (lf 1080987063388209236) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 1153022669206519822) (lf 7315497005) (lf 7315497005))) (node (node (lf 98966046916740) (lf 3441009) (lf 98966046916740) (lf 98966046916740)) (node (lf 33538930286613) (lf 123151745450014) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441649815) (lf 1044959917650018318) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023669) (lf 7969714098252183502870) (lf 2023669) (lf 2023669))) (node (node (lf 33537050976269) (lf 1135006071070359604) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665770) (lf 138550545711156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114603735) (lf 1130506871703568422) (lf 17114603735) (lf 17114603735)) (node (lf 136905641238745) (lf 6789194543922755797030) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 581639) (lf 3260687) (lf 581639) (lf 581639)) (node (lf 15637749925) (lf 95663149137948) (lf 15637749925) (lf 15637749925)) (node (lf 127008023109831) (lf 136354475212896) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 6493992581253686394892) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81605370723237347941498886) (lf 3162439) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403519221903) (lf 1135026961187029020) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893165199) (lf 9298194958719975735382) (lf 13893165199) (lf 13893165199)) (node (lf 7584210991) (lf 6493947549655459119124) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797333) (lf 3391869) (lf 2214797333) (lf 2214797333)) (node (lf 134702591025301) (lf 1135033558256893982) (lf 134702591025301) (lf 134702591025301)) (node (lf 103971162662587912732344344) (lf 140754333892628) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007157) (lf 7231844337501482516506) (lf 2007157) (lf 2007157))) (node (node (lf 1318945) (lf 16644087928) (lf 1318945) (lf 1318945)) (node (lf 9224227823600260169882) (lf 117660227125306) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248821465) (lf 1022420481854636088) (lf 17248821465) (lf 17248821465)) (node (lf 1007707) (lf 1153024870511509552) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1384583) (lf 3490079) (lf 1384583) (lf 1384583)) (node (lf 12550758539) (lf 102260219002908) (lf 12550758539) (lf 12550758539)) (node (lf 15638012103) (lf 139654620758136) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 8559955861018387841038) (lf 909411) (lf 909411))) (node (node (lf 1187983) (lf 3211609) (lf 1187983) (lf 1187983)) (node (lf 62125695688745) (lf 1135039055815114780) (lf 62125695688745) (lf 62125695688745)) (node (lf 1008919579920498832) (lf 9371981942711529554020) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16040714415) (lf 7231862348601457147924) (lf 16040714415) (lf 16040714415))) (node (node (lf 7969822190145161576596) (lf 229381) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16577405079) (lf 9298140892434703007788) (lf 16577405079) (lf 16577405079)) (node (lf 1117015867454455960) (lf 1130506870898262042) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16443547829) (lf 7231862355198526914592) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422855203) (lf 113258758045774) (lf 3422855203) (lf 3422855203)) (node (lf 103916332548268) (lf 9150548933142830039098) (lf 103916332548268) (lf 103916332548268)) (node (lf 57731139018789) (lf 972881979761164350) (lf 57731139018789) (lf 57731139018789)) (node (lf 2089087) (lf 1153030369009254462) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224686305) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1035951068523839584) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 131955220676686) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 6493893502061884063756) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13624254603) (lf 3440943) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 1026932871938015260) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504331) (lf 9371981930616901648462) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 7010483402019495477262) (lf 1663147) (lf 1663147))) (node (node (lf 14161240211) (lf 3359079) (lf 14161240211) (lf 14161240211)) (node (lf 1482931) (lf 15301640222) (lf 1482931) (lf 1482931)) (node (lf 102762974708232082422267924) (lf 140754333827084) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445818464107210014896) (lf 5903651740395191353366) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214830107) (lf 11543830572) (lf 2214830107) (lf 2214830107)) (node (lf 11511308765289616048152) (lf 102266661453876) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510256157) (lf 1022408385884373028) (lf 6510256157) (lf 6510256157)) (node (lf 66528440295513) (lf 1153030366995988512) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1089541) (lf 3227913) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 5637390364) (lf 3288670245) (lf 3288670245)) (node (lf 8412634141899923931268) (lf 136353804124246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498697) (lf 6936669403027247153164) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 774698310208405636) (lf 3359035) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770711055) (lf 136347495596060) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920480632667160590) (lf 1080989262411497556) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175177901) (lf 7969876223440722624526) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517438318590189256710) (lf 3391859) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025196665124454420) (lf 1026938369496236062) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16577650887) (lf 1022405086275698708) (lf 16577650887) (lf 16577650887)) (node (lf 2007219) (lf 1153018271696814102) (lf 2007219) (lf 2007219))) (node (node (lf 18144022454295) (lf 13825515598) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178124557991190806554) (lf 1026919677798547508) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114554575) (lf 1044959919260631078) (lf 17114554575) (lf 17114554575)) (node (lf 141303956185273) (lf 8560118003799113007142) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1630343) (lf 3293461) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 927840484519739420) (lf 1400875) (lf 1400875)) (node (lf 8486466157489772093574) (lf 131956697071716) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835899593) (lf 6936768482219049484300) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 927837190414786694) (lf 3342663) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015105872015) (lf 1080987063388209180) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174932169) (lf 9298167939321234718810) (lf 16174932169) (lf 16174932169)) (node (lf 8523735119) (lf 8559982885914686996500) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972959257) (lf 3539325) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424759972) (lf 112161729380396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509769) (lf 1022413882503069718) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121131061) (lf 6936768489915630878746) (lf 8121131061) (lf 8121131061))) (node (node (lf 10625473221738958618640) (lf 17046683653) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570860085) (lf 126456320278586) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821409) (lf 1044959920468590648) (lf 17248821409) (lf 17248821409)) (node (lf 2056411) (lf 1153030368069730352) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1384581) (lf 3277089) (lf 1384581) (lf 1384581)) (node (lf 26941055082509) (lf 13690830876) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777865) (lf 1008918473160163404) (lf 1777865) (lf 1777865)) (node (lf 811051) (lf 6493929531958414721038) (lf 811051) (lf 811051))) (node (node (lf 11879587985) (lf 3359067) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126824) (lf 11543085086) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1080987069563076752) (lf 1022395190134030348) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 13577312605488510992432) (lf 7231916391796985692180) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50031738724379) (lf 112159246352412) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819161239) (lf 9371783754641110941742) (lf 12819161239) (lf 12819161239)) (node (lf 14698569931) (lf 140752723329050) (lf 14698569931) (lf 14698569931)) (node (lf 8121147495) (lf 7010555469509138186272) (lf 8121147495) (lf 8121147495))) (node (node (lf 8338730055520019054755) (lf 119855693643860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1135011022429913260) (lf 9371954898024021098554) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076771388835266596) (lf 1044959921273897028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 1720444884832075838) (lf 1153040265016705092) (lf 1720444884832075838) (lf 1720444884832075838))))) (node (node (node (node (lf 1597573) (lf 1157564759124410592) (lf 1597573) (lf 1597573)) (node (lf 10847144907794660253702) (lf 1035953267681312868) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14161633475) (lf 14362001492) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 6051198665889813790732) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11476885643) (lf 3244337) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884109) (lf 1135019264605519900) (lf 130304812884109) (lf 130304812884109)) (node (lf 42336231399437) (lf 1135024762163740756) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 6125057700878335901710) (lf 8389533805) (lf 8389533805))) (node (node (lf 83417800140907063963435012) (lf 3309929) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1532083) (lf 16912449566) (lf 1532083) (lf 1532083)) (node (lf 12618104419557713788950) (lf 1022407284896333838) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1007735) (lf 7231817313704694988822) (lf 1007735) (lf 1007735))) (node (node (lf 1946378253) (lf 95666572001326) (lf 1946378253) (lf 1946378253)) (node (lf 16711622825) (lf 113261777895476) (lf 16711622825) (lf 16711622825)) (node (lf 8389304397) (lf 1022424878559035428) (lf 8389304397) (lf 8389304397)) (node (lf 13872496543863466033208) (lf 6936768495413189017636) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 565253) (lf 3178765) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 138546786844700) (lf 7046832169) (lf 7046832169)) (node (lf 1630279) (lf 125358956118106) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 6493974566855176880140) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918828891648401540) (lf 3506491) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524510375) (lf 1008923970718318620) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695943) (lf 1117019159478976596) (lf 1695943) (lf 1695943)) (node (lf 16980484301) (lf 1153049057485979662) (lf 16980484301) (lf 16980484301))) (node (node (lf 14429659287) (lf 3375481) (lf 14429659287) (lf 14429659287)) (node (lf 101716973740181) (lf 1026940568519524382) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 1022420479438716948) (lf 1777753) (lf 1777753)) (node (lf 2023603) (lf 7969849206241004863510) (lf 2023603) (lf 2023603))) (node (node (lf 34636831121431) (lf 15033475168) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399648923) (lf 1144013269855010868) (lf 103916399648923) (lf 103916399648923)) (node (lf 139653010899158) (lf 1022420481317765168) (lf 139653010899158) (lf 139653010899158)) (node (lf 9445854497302812360888) (lf 6936804530807277813808) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 598033) (lf 3227927) (lf 598033) (lf 598033)) (node (lf 11745468587) (lf 1008905279020367900) (lf 11745468587) (lf 11745468587)) (node (lf 5973286983) (lf 131956831289446) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063144) (lf 8560145011103226118156) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2214731791) (lf 3457359) (lf 2214731791) (lf 2214731791)) (node (lf 7010555477762724118670) (lf 1117018059967332380) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101173961) (lf 9298276025712291807322) (lf 15101173961) (lf 15101173961)) (node (lf 17114734831) (lf 7010483405318030360596) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416393367) (lf 3441023) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424645268) (lf 123156845821996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136903762043033) (lf 1044959918186889238) (lf 136903762043033) (lf 136903762043033)) (node (lf 7852564565) (lf 7969849208440028119066) (lf 7852564565) (lf 7852564565))) (node (node (lf 10625756950164750401552) (lf 112159112200268) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 33538661785629) (lf 139650460008506) (lf 33538661785629) (lf 33538661785629)) (node (lf 17248821409) (lf 1022425979681292348) (lf 17248821409) (lf 17248821409)) (node (lf 14020088513050675347516) (lf 1153049060304551992) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1646737) (lf 3260709) (lf 1646737) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 14630469660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 1135019264605585484) (lf 5302231115) (lf 5302231115)) (node (lf 1941731) (lf 7305586271203111387150) (lf 1941731) (lf 1941731))) (node (node (lf 1543675923) (lf 3490139) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 1026919677798285342) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107619411) (lf 1022405085738827788) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074417) (lf 7969840197942238478356) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85232590957988797898440714) (lf 117653515763717) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 855785096216887446) (lf 119858445107246) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510305365) (lf 1022413883174158368) (lf 6510305365) (lf 6510305365)) (node (lf 7986798679) (lf 8560118000500578123808) (lf 7986798679) (lf 7986798679))) (node (node (lf 88253503491431971867082756) (lf 125351037140999) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705583) (lf 13690896460) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474179749) (lf 1044959921408114758) (lf 128108474179749) (lf 128108474179749)) (lf 17249067199)))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 1117018060974129252) (lf 15503515811) (lf 15503515811)) (node (lf 55530505183301) (lf 15435874388) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 7231790286609372577804) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 42333143965709) (lf 3375413) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488486540) (lf 1135020364117164060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906480325) (lf 1117012562409111636) (lf 15906480325) (lf 15906480325)) (node (lf 7315693645) (lf 1153012773601722382) (lf 7315693645) (lf 7315693645))) (node (node (lf 99516071190675) (lf 3539307) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824083) (lf 1026933971449659422) (lf 12550824083) (lf 12550824083)) (node (lf 14564384967) (lf 1022421578547707918) (lf 14564384967) (lf 14564384967)) (node (lf 811091) (lf 6789122477532624715798) (lf 811091) (lf 811091))) (node (node (lf 2214830101) (lf 12080701492) (lf 2214830101) (lf 2214830101)) (node (lf 1116994424494424216) (lf 123157382692916) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101288663) (lf 140752723410980) (lf 15101288663) (lf 15101288663)) (node (lf 136905775325369) (lf 8560118002699601379364) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1613957) (lf 3293453) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 1035922479140667420) (lf 12416524455) (lf 12416524455)) (node (lf 98531217785703672605851654) (lf 139652607492186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 7305631306099873546252) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 25840603750411) (lf 3178821) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318524477583) (lf 1008926169741606940) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714383) (lf 1135043453861691476) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 7010438369321756573716) (lf 1957999) (lf 1957999))) (node (node (lf 1677910037) (lf 3473785) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447573) (lf 1144037459110920222) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769431) (lf 972858890016981012) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859795) (lf 1153049058022850582) (lf 1859795) (lf 1859795))) (node (node (lf 34636696870927) (lf 15436128358) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227824150620029098) (lf 9372080995515052818484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 1022435874480783408) (lf 1843297) (lf 1843297)) (node (lf 9445854496202495295672) (lf 7231970450385677025328) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 79791760605869320014184452) (lf 3162395) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452195) (lf 1116991671687872540) (lf 11745452195) (lf 11745452195)) (node (lf 7047159881) (lf 136355548954736) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052578913616040) (lf 5682263785514463297550) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3288604689) (lf 3408215) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 1117019159478976540) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174915729) (lf 9298185957018279116896) (lf 16174915729) (lf 16174915729)) (node (lf 16040911055) (lf 8560009907512451268628) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563877013) (lf 1089543) (lf 14563877013) (lf 14563877013)) (node (lf 12819308695) (lf 138550008840236) (lf 12819308695) (lf 12819308695)) (node (lf 1008925627905540248) (lf 1022407285701640218) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712114405) (lf 1153049058291286042) (lf 16712114405) (lf 16712114405))) (node (node (lf 15033704592) (lf 1035940073407561804) (lf 15033704592) (lf 15033704592)) (node (lf 103916399665325) (lf 9371873833230728282170) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892579) (lf 1130531062436134972) (lf 1892579) (lf 1892579)) (node (lf 9445872513900345131196) (lf 1153030368875036732) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7379454317793767374980) (lf 3260711) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460059301) (lf 16107044892) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893214411) (lf 9298140910026889052236) (lf 13893214411) (lf 13893214411)) (node (lf 1958115) (lf 6936669404126758780942) (lf 1958115) (lf 1958115))) (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328744) (lf 1026922976333217822) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698569923) (lf 1022418279878557708) (lf 14698569923) (lf 14698569923)) (node (lf 141303419347177) (lf 7969849205141493235732) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 119857170497674) (lf 136348502523932) (lf 119857170497674) (lf 119857170497674)) (node (lf 1107989974287171734) (lf 139649654702126) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6107603021) (lf 1022421579755667488) (lf 6107603021) (lf 6107603021)) (node (lf 2040055) (lf 8560136014899087638560) (lf 2040055) (lf 2040055))) (node (node (lf 99517413499043) (lf 136348502523988) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325179) (lf 131955086458956) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229092) (lf 140751984681048) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304359002361))))) (node (node (node (node (node (lf 548875) (lf 141304358904033) (lf 548875) (lf 548875)) (node (lf 8412490009117514285188) (lf 1008926172358901850) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4765294659) (lf 117661569302606) (lf 4765294659) (lf 4765294659)) (node (lf 65427989127239) (lf 5460875833932270125068) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 9597722763) (lf 3457325) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577765) (lf 963882476215304220) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698537163) (lf 1008919572671791182) (lf 14698537163) (lf 14698537163)) (node (lf 1859755) (lf 6051252710184853962766) (lf 1859755) (lf 1859755))) (node (node (lf 12013723795) (lf 3391845) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 14362001438) (lf 1466419) (lf 1466419)) (node (lf 5973385237) (lf 1022435872064864268) (lf 5973385237) (lf 5973385237)) (node (lf 141303419314353) (lf 8560262109091584475156) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 18143888236565) (lf 123154362794014) (lf 18143888236565) (lf 18143888236565)) (node (lf 1405189058262892584) (lf 1135002771931168814) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 8389353501) (lf 1044959918857977888) (lf 8389353501) (lf 8389353501)) (node (lf 2023655) (lf 1153025968949411872) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 1135033558995271782) (lf 3288670247) (lf 3288670247)) (node (lf 97926681115941660810297348) (lf 119861129461846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 1153003977374351372) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 3227961) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189316623) (lf 125351037141020) (lf 26941189316623) (lf 26941189316623)) (node (lf 1504262753983479878) (lf 1135030259721961556) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16175177957) (lf 1153024868229808142) (lf 16175177957) (lf 16175177957))) (node (node (lf 98966248267908) (lf 3457393) (lf 98966248267908) (lf 98966248267908)) (node (lf 31339638464533) (lf 125351037141022) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 140752723230734) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056437) (lf 1153009475603660822) (lf 2056437) (lf 2056437))) (node (node (lf 1946329101) (lf 12483338298) (lf 1946329101) (lf 1946329101)) (node (lf 94905178124558541550665754) (lf 139650057355316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114603727) (lf 1022424878693253158) (lf 17114603727) (lf 17114603727)) (node (lf 136905641238713) (lf 6936768496512700645414) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1171591) (lf 3178773) (lf 1171591) (lf 1171591)) (node (lf 12416589993) (lf 1135002771930857500) (lf 12416589993) (lf 12416589993)) (node (lf 7896134315035445444742) (lf 138553498501216) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404841) (lf 6789140486433576091660) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 783705509597364358) (lf 3211591) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015105904807) (lf 1144034160575987740) (lf 105015105904807) (lf 105015105904807)) (node (lf 15101190349) (lf 9372081014206750490710) (lf 15101190349) (lf 15101190349)) (node (lf 8523735143) (lf 6936669407425293664276) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410069) (lf 3416479) (lf 3825410069) (lf 3825410069)) (node (lf 103915996881045) (lf 98967589650476) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048106303450790821912) (lf 1022401787874983958) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8389599349) (lf 7969714100451206758426) (lf 8389599349) (lf 8389599349))) (node (node (lf 53328528793629) (lf 16912449541) (lf 53328528793629) (lf 53328528793629)) (node (lf 1548349) (lf 119859250413626) (lf 1548349) (lf 1548349)) (node (lf 15101272225) (lf 1022424879901212728) (lf 15101272225) (lf 15101272225)) (node (lf 1007675) (lf 7969849220534656024624) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1646727) (lf 3178785) (lf 1646727) (lf 1646727)) (node (lf 6862972516324592599178) (lf 1008908577555300380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646789) (lf 139654889193596) (lf 1646789) (lf 1646789)) (node (lf 909387) (lf 1153002877996924942) (lf 909387) (lf 909387))) (node (node (lf 10805715085) (lf 3227993) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 1135043453861691420) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080977173958426768) (lf 9372063007504822370404) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 9372026984762097385646) (lf 1153011674492731412) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269787) (lf 1089564) (lf 1269787) (lf 1269787)) (node (lf 12819259559) (lf 8486511174787770613804) (lf 12819259559) (lf 12819259559)) (node (lf 1794139) (lf 1022424877887946778) (lf 1794139) (lf 1794139)) (node (lf 1135043461982748852) (lf 1153011675298037792) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 11208532131) (lf 1026933973664432206) (lf 11208532131) (lf 11208532131)) (node (lf 1135011022429913260) (lf 9298122885732774887482) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280644) (lf 1044959920871243838) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1720444884832141422) (lf 1153040264614051902) (lf 1720444884832141422) (lf 1720444884832141422))))) (node (node (node (node (lf 1138821) (lf 141303956250849) (lf 1138821) (lf 1138821)) (node (lf 10846892702916925472774) (lf 1035951068658057312) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14161584323) (lf 136353267253326) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 1152999579327774732) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403045515) (lf 3457327) (lf 10403045515) (lf 10403045515)) (node (lf 103915460010125) (lf 1035940071326973980) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043708269824413548682) (lf 9372081009808703979598) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444023323630321834) (lf 7231844330904412749838) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7748434236364146507923) (lf 3424615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 15435874334) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1022399588314824718) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 6493947550754970746902) (lf 974965) (lf 974965))) (node (node (lf 15944730714125) (lf 1026915281966759980) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622761) (lf 8264979113515059462196) (lf 12416622761) (lf 12416622761)) (node (lf 8389402701) (lf 1022413883442593828) (lf 8389402701) (lf 8389402701)) (node (lf 66527500640313) (lf 1153040262600785952) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 106501) (lf 3260681) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 119852807471132) (lf 3825541157) (lf 3825541157)) (node (lf 1026930679425286276) (lf 138552827412566) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498665) (lf 7969687071156861091852) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918813498284261508) (lf 3391803) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 138546787287068) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893198023) (lf 1117018059967332436) (lf 13893198023) (lf 13893198023)) (node (lf 16980484325) (lf 1153029266276384782) (lf 16980484325) (lf 16980484325))) (node (node (lf 10256777027746147745798) (lf 3424627) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93091568025198314593222676) (lf 1117010363385823262) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430036119) (lf 1022407285298987028) (lf 14430036119) (lf 14430036119)) (node (lf 2056439) (lf 7969822184643240591382) (lf 2056439) (lf 2056439))) (node (node (lf 18144022454287) (lf 1089620) (lf 18144022454287) (lf 18144022454287)) (node (lf 105016045559987) (lf 1080962874132299828) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114521807) (lf 140752723427366) (lf 17114521807) (lf 17114521807)) (node (lf 141303956054201) (lf 1153022670817132582) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 139271) (lf 3326229) (lf 139271) (lf 139271)) (node (lf 3154485291) (lf 98961684070428) (lf 3154485291) (lf 3154485291)) (node (lf 8486466157489704943750) (lf 136354743648356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803273) (lf 1153018271025725452) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927837190347636870) (lf 3162443) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131404458746023) (lf 1135030259721961500) (lf 131404458746023) (lf 131404458746023)) (node (lf 16175079631) (lf 9298185953719744233562) (lf 16175079631) (lf 16175079631)) (node (lf 8523735087) (lf 1153006176934510612) (lf 8523735087) (lf 8523735087))) (node (node (lf 5973155865) (lf 3359103) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424759956) (lf 113261241024556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930391) (lf 1022420479572934678) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389566565) (lf 1153018271965249562) (lf 8389566565) (lf 8389566565))) (node (node (lf 87046200935750735069642768) (lf 17046741118) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 33539064438813) (lf 131953878499386) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821465) (lf 140752723574840) (lf 17248821465) (lf 17248821465)) (node (lf 2056379) (lf 1153040263674527792) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1646725) (lf 3178789) (lf 1646725) (lf 1646725)) (node (lf 33538393350157) (lf 13825064988) (lf 33538393350157) (lf 33538393350157)) (node (lf 1908937) (lf 1026932871938080844) (lf 1908937) (lf 1908937)) (node (lf 614443) (lf 6936651389728249266190) (lf 614443) (lf 614443))) (node (node (lf 1319057) (lf 3391835) (lf 1319057) (lf 1319057)) (node (lf 11216124826914795094032) (lf 11677319198) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 1022398488668962828) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171696) (lf 1153018271562596372) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 50029859659787) (lf 113258757996572) (lf 50029859659787) (lf 50029859659787)) (node (lf 16577454247) (lf 113261375242286) (lf 16577454247) (lf 16577454247)) (node (lf 14698569883) (lf 140754333941786) (lf 14698569883) (lf 14698569883)) (node (lf 8121147479) (lf 8560081971703559094304) (lf 8121147479) (lf 8121147479))) (node (node (lf 1351717) (lf 119855827861588) (lf 1351717) (lf 1351717)) (node (lf 138551150149804) (lf 9150611983537613340730) (lf 138551150149804) (lf 138551150149804)) (node (lf 130307766132901) (lf 140752723673156) (lf 130307766132901) (lf 130307766132901)) (node (lf 14093884496544902529086) (lf 1153049061109858372) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1138823) (lf 1157564759124345056) (lf 1138823) (lf 1138823)) (node (lf 11745435815) (lf 1080989263820882020) (lf 11745435815) (lf 11745435815)) (node (lf 8338874188302428700867) (lf 14630469716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 6493920523659648335884) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13624369291) (lf 3260721) (lf 13624369291) (lf 13624369291)) (node (lf 6936768500368374268044) (lf 1144026463994478620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5167996941) (lf 1008926169741606996) (lf 5167996941) (lf 5167996941)) (node (lf 7584194637) (lf 7305649321597894688782) (lf 7584194637) (lf 7584194637))) (node (node (lf 83418980732527781374738436) (lf 3359083) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466531) (lf 17046683678) (lf 1466531) (lf 1466531)) (node (lf 103367511405016791359471638) (lf 1022408384407977998) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974947) (lf 7969687076654419230742) (lf 974947) (lf 974947))) (node (node (lf 4093878299) (lf 963865986829303854) (lf 4093878299) (lf 4093878299)) (node (lf 16711622809) (lf 12080283700) (lf 16711622809) (lf 16711622809)) (node (lf 5704884253) (lf 1022425978070679588) (lf 5704884253) (lf 5704884253)) (node (lf 141303956299993) (lf 7231916400593078714404) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 1155205) (lf 3195149) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 11543085084) (lf 7046897705) (lf 7046897705)) (node (lf 56630687899719) (lf 131956025983066) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227497) (lf 6936696424625011425292) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 25840603766799) (lf 3522875) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155307) (lf 1117010363385823260) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893165199) (lf 1135033558256894036) (lf 13893165199) (lf 13893165199)) (node (lf 16980484269) (lf 5682272796012252938260) (lf 16980484269) (lf 16980484269))) (node (node (lf 14429642899) (lf 3408249) (lf 14429642899) (lf 14429642899)) (node (lf 103915996995749) (lf 1135026961187029022) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332287348821) (lf 855765299705135124) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056419) (lf 1153025968278323222) (lf 2056419) (lf 2056419))) (node (node (lf 34636831121423) (lf 15033491552) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399583387) (lf 9371954894725486215220) (lf 103916399583387) (lf 103916399583387)) (node (lf 139653010899150) (lf 1130506872374657072) (lf 139653010899150) (lf 139653010899150)) (node (lf 9445854497302812229816) (lf 8560118009296671146032) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 335897) (lf 3277079) (lf 335897) (lf 335897)) (node (lf 11611234467) (lf 1026919677798285340) (lf 11611234467) (lf 11611234467)) (node (lf 7047028807) (lf 136354877866086) (lf 7047028807) (lf 7047028807)) (node (lf 8855486620552901755048) (lf 1153025967607234572) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288473615) (lf 3375445) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651750) (lf 1135032458745249820) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174915785) (lf 9372081016405773746266) (lf 16174915785) (lf 16174915785)) (node (lf 16175194319) (lf 7231844334202947633172) (lf 16175194319) (lf 16175194319))) (node (node (lf 14563877015) (lf 3473791) (lf 14563877015) (lf 14563877015)) (node (lf 12819308723) (lf 125355869110316) (lf 12819308723) (lf 12819308723)) (node (lf 136904298930377) (lf 140754333909014) (lf 136904298930377) (lf 136904298930377)) (node (lf 7852564533) (lf 1153025968546758682) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805772432) (lf 963882479503720524) (lf 10805772432) (lf 10805772432)) (node (lf 68723570810925) (lf 918836584202731578) (lf 68723570810925) (lf 68723570810925)) (node (lf 827491) (lf 1130512370738184252) (lf 827491) (lf 827491)) (node (lf 141304224719037) (lf 1153025970828460092) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1384601) (lf 3309861) (lf 1384601) (lf 1384601)) (node (lf 97318390292645) (lf 15033171996) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107537483) (lf 1144026463994544204) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 1153003977508569102) (lf 2056429) (lf 2056429))) (node (node (lf 1812111379) (lf 3539291) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833321) (lf 12482723870) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698602707) (lf 1022407284762116108) (lf 14698602707) (lf 14698602707)) (node (lf 17248952559) (lf 8560136008302017871892) (lf 17248952559) (lf 17248952559))) (node (node (lf 120409073868947) (lf 117656804573212) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107989974287270054) (lf 123156980039726) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6510305357) (lf 1022418281220735008) (lf 6510305357) (lf 6510305357)) (node (lf 17114800375) (lf 1153022670414479392) (lf 17114800375) (lf 17114800375))) (node (node (lf 88255274378863047984037892) (lf 125353386082388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705567) (lf 117661435084876) (lf 69823216705567) (lf 69823216705567)) (node (lf 134706081079461) (lf 140752723689542) (lf 134706081079461) (lf 134706081079461)) (lf 17114783983)))) (node (node (node (node (lf 1204363) (lf 3293443) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 1135032459483644004) (lf 15503581351) (lf 15503581351)) (node (lf 55531042054213) (lf 16107044948) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394310) (lf 7305577262904345001996) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 42334217805837) (lf 3424565) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 1144027563506122780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758931085) (lf 1135026961187029076) (lf 13758931085) (lf 13758931085)) (node (lf 7315693613) (lf 6936768483318561112078) (lf 7315693613) (lf 7315693613))) (node (node (lf 810731505810817156) (lf 3285391) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482805) (lf 1117005965339246622) (lf 1482805) (lf 1482805)) (node (lf 16577667287) (lf 1022424877082640398) (lf 16577667287) (lf 16577667287)) (node (lf 811059) (lf 6936696430122569564182) (lf 811059) (lf 811059))) (node (node (lf 33537319477261) (lf 98961684070407) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 125356405981236) (lf 1531963) (lf 1531963)) (node (lf 15101288655) (lf 140754334023716) (lf 15101288655) (lf 15101288655)) (node (lf 141303956283625) (lf 1153024869706203172) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 122887) (lf 3162383) (lf 122887) (lf 122887)) (node (lf 15637749927) (lf 1135001672419213340) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821732469624815622) (lf 125359358771296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205353373736) (lf 7969714092754625363980) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 43433863667727) (lf 3195205) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221927) (lf 1026940568519524380) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893198023) (lf 1144050653250650196) (lf 13893198023) (lf 13893198023)) (node (lf 7584211047) (lf 7969669061156398088212) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214797335) (lf 3187075) (lf 2214797335) (lf 2214797335)) (node (lf 134702859493557) (lf 1117018059967332382) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526963769429) (lf 1022435872601735188) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859763) (lf 6493974574551758274586) (lf 1859763) (lf 1859763))) (node (node (lf 34636696838159) (lf 15436144742) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224227824150620029082) (lf 112162668904506) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288929) (lf 1044959919931719728) (lf 6510288929) (lf 6510288929)) (node (lf 2056315) (lf 7305757426680649449520) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1106053) (lf 3244315) (lf 1106053) (lf 1106053)) (node (lf 12550791339) (lf 1135006070465789980) (lf 12550791339) (lf 12550791339)) (node (lf 13490512069) (lf 138554572243056) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 5903624714399380570126) (lf 909421) (lf 909421))) (node (node (lf 9731956877) (lf 3424599) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959233624260750) (lf 1135033558256893980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079625) (lf 8855473106447699329120) (lf 16175079625) (lf 16175079625)) (node (lf 16040911023) (lf 1153009475469443092) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416458905) (lf 8925724700) (lf 12416458905) (lf 12416458905)) (node (lf 16577454265) (lf 139649520484396) (lf 16577454265) (lf 16577454265)) (node (lf 1117015867454570648) (lf 1022413882771505178) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712114357) (lf 6493992592248802672672) (lf 16712114357) (lf 16712114357))) (node (node (lf 123156108083344) (lf 1035940073541779532) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021045) (lf 1008908577555513402) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859779) (lf 140752723607612) (lf 1859779) (lf 1859779)) (node (lf 1153060609606975676) (lf 1153040264479834172) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1138699) (lf 3309863) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 16643981340) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980291) (lf 8855473095452583051340) (lf 13758980291) (lf 13758980291)) (node (lf 2056431) (lf 7010456380421731205134) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 3440993) (lf 10403094675) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 1144016568389681182) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698569875) (lf 1022420478901846028) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856689) (lf 8560145015501272629268) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 119859250946194) (lf 138547391594524) (lf 119859250946194) (lf 119859250946194)) (node (lf 1107989973884518550) (lf 918829987132964910) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8389353557) (lf 1022424878290599968) (lf 8389353557) (lf 8389353557)) (node (lf 17114783975) (lf 1153024869437767712) (lf 17114783975) (lf 17114783975))) (node (node (lf 125905692565667) (lf 138547391594580) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200551866543) (lf 136353133035596) (lf 140200551866543) (lf 140200551866543)) (node (lf 8707908163813707907236) (lf 140752723837016) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 141304359002353))))))
set_option maxRecDepth 524288 in
private def p35036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x124025837ea04f30ec6238577180138163ab8ddd927624bc39148e79266239a41fc93f107d375e4738da5926621aa470c7750a2623843064d9f928220da4cec04900960dea3dfcc9922461cdc397867f0e4e1c343da911b048e03c43df8d9f00fa41640268621133a289a3dfc7bf1b3f00ec01e8e051b3e17946f847bf81e21c9c39787b522361efa4cece051b62182c6fc47bf8cfe1cdc39790590c42091c03e804d0f9e26a44df87bf05ea26341e88da507260f9a3dfc7cb13a61dc436387cf13521efc4c983f504a60e4c4ce83cd0612409c1d24c99a2461cdc397867f0f9e1c9c64c9037223a192c38685fb0f6a17f412380f1007a01f482c804d0c42272c4d489bf1b4a0f441e6898d040626726d2cddd1b4a182c6eb51238e5e1c9c327912188da1eca88fc0ef00f9447664c8de1223a1f3c5e5511d98a20f4c53c503799321cec39787cf0e4e446c3258de1206e1edc6e8815d069e35141928b9ea06f192c628864b206d446e39787270f66058c3da5037a06e0f345e5510f8f9a1f2c2d84ca190e220aa64cd10f18a2446c3e68c990af2328264cc7cd1931446e3e68599223315fc55f51178a9620be02e882f11d1328664c8ca10b061364637511585f201f2889c7cf07d521ce4998872a21f1cdc33f87cf0e4e192c887870d0bfa0a0c1f3511181ca01f20c0c16300f905fe0c0801f02fd443e39b872f0ebe192c3da833b0bf9443617a86d905b5441e1d491070ad5442e1bf8377020a055409c5109a1de15cc34784ff09fa096c12b802aa1871f2c37190c2a20f22dc45d88f6a20b1f2c3bf86db0ff5437686e87fa91bf24ec46f510381e201f2880c8bb116d24464948910a1ff253c45687e98f861fa438d83a4a1fb13a44a150fb81e213b403d8304a1f31f3c3ee872d077943de855868e91a3254446850f58ee21b1c3f350f3843e0b62878c0e3019143be342873d0ae543b621c860ca1d70634764c19d1d9143a6123839ca16f14bc1bf4ff78f9e3fd41e18ff706360c7485b50e78d52206242ec93f10b9439643690e3905e01727fac7cf0d1a098c1328ff4914f24cc45348ab91f222aa870c4f50a29437e30c8658a1bb1cd41de50db8d821f9a86cc91b0ce1435e3568945890e4332411c8231289209e41389430fa9435612f868e91db254447647ed8f861fb2869c7cf04ca05e41e150d180ea01e40ec50cf888a0772801c6cd0fd9240636b905e904b2094480455f8f9e400a2adc5370a290c062ad80790abd0bf6180807305f9433636b868e89131224242802aa1971f0c3b886c70fd1432623e90a0a18f1d445d850c58ffe1fea861c3ff0ff5430620087faa17f08fc11c85fca17b17742f08220922f209c48b867091eb209447a50bb928e23ba85bc48d216d42e604b8177216f122c0154483890611fc01550b5804e05f2859c097082a043401550b187c21adc14c50af8c52183a856d09512a942ae2ef85e1005542a63b987e6a14f1ad43f050a5928a251c49150a39ff22482850c6b920bd427e360909d8f861fa284dc5db0ec21abc2fe509984be0b6a84bd08d129d425649d890e9233246433848e1922224a4470509381d20c0a843c7ef210e0aba848c4f10a251f9e3e187e6a11f058c1ce508d92a2250a845c929111d42263e1825307ea0acc3f79087911e24a44ab5085819e033400f80710271420e1c5805d115220be48f882ea1030c643a1810906f141fe2058448a0fb012c30982bf04410d5601d823903ce08221a5c34b0e5a0d5283dc0ed03c102b601b8289015941e64249077928221a283ac10302021d0a839c30f077941c63c48138a0df0c341bc411f80720c3418c811e9eeb00e43af812683bb1e1c0ee451f8a32147c3a14f6f9eea3da411b8f6e9eeb08cc11a8f74a0db04342b785008c37177430d868ea0d7079c1035069869e0d2c3af876520cf091432c4411809a104423e8446a0cb012c12a82570441418e11d8239053112fe25f8411088d418623084b50899417e3e782590d1d417636e847d0d1d416e01b8293094202c282cc04b047a01f282bc0ff023d41561198384a0a715c4347505181fe056c08f504f84aa1ae4296c4810d1d14a629685290e8541360af81d6a097118425a84eaa0930134232807ca08f0a2418250458bba1f2c3bf8742a0870a3c81c5041a07202bc35c8298a07f0ec40bd503d81ce075a81dc46f0f5a1c1432d5039806e02b2449c89310e3250443850378736192c5cf503582be077a462c93f118922be26a807c90c722bc4a38862a0670fcc05f81c2a0631f2435787610fb940be237807ca05b24bc49d88b0a05703f409250298f860fdc80b9027a0121fba812c0710ab9408e27885370a2513a64a888ac89c7138c03a84e8a003175c3ab869f200140861878352a03f176c2fd501d8f121d0a80dc7cd090215ca80cc7c90d6a12043f1872b0ae5405e3e183f702d20f3c12883a8a02b05c41d65013862a1d0a808cff911f5403e3a986a307ae1f52806c7cf062a0ef2805c7c30fd61fb4387865f0fa940264a99007928e22ba802c3090749400e18a825f077940060f985ec9233251c48c4fff8e8e1a843ea4ffd8816117c3ae842e9ff71f140b883a89ff325444a74ff78ae61d041e14ff58ae613f427f802a83bb177436f821f0c49076e0ed807103b9195603880770609194e329807b0ca9) (ReplayFast.packedGroup 6 0xa6a76bc47509513b363b887731989392e75582a71f650e561cb83948f7b3d3c0c48e4e8f771eec39287bc98eb05840f04a959c962a5463a858118f93b2e81b8025020a08841bf4395872a01f2747c77d0ca20e543da401b80ca006c1044e399c72069c76a4e559d1e3c8c0dc8f449ca7005c00c817c9c97392c2cb8585193d392e557857d1589392658a8c47038e2a02700c8b711763d8a6e8cff91209282634d874f13ff094c1fa86cf11ab1f0446a49ed828e420a4afc74f0d361f563e087d492bb1774249460984b20a6a00ac0150c1122163bb8db0895f12bc30d4015802a448c4e4803d0bf600ec18f89b913160f5c0f98885225d253e3bb90c2910f24a4443491b9f3e3be41938fd2910b005412f831f224619fc8964015802a27243428037007a128c4d587ef8b2a26ba365c18f1ab1005600a86099d2a266a2b4c5931369125e1299004892719143bc89e2802b3b8c00a405f84f21a3a00ac03d0bf600544dc402d9dbe390c0c78f48802b1df44e4831f00d201b433f802d05f6125c00a83e70076262c1eb81f31f3d0056034806d05f61a6c2eb8753063e0c5424989cf13160f5c0f98991137a1b3c1278771002a0fc489486830e1a189c2f489051212254449d890d110a183c1528272802b1a6c3e089bd0ee22644367806d00be004c11085d700d2003c0638981002a189c2f487ef120900564de805f002a00ec037870d0dae26b422480bf1c01125e32286d30e19124e1fe8db0805b272433f8493092e00b42b4899107ea269a2b4c69b0bae1d4c3e08037007a26444d386cf079a094c18483a5115a22cc4a88929120a246c4ff85ec805b19fc3be86090cfe272424984970d36175c3a987c100d200b4007805f0f160fc44ae8991134e0f341298309018e0e944f688ad12a2241444e85ed0bd20cac196845b028e08dc84144978efa00dc01d8259053e125c304899112ce253c2b446099b62273a2b4c039006e00ec724449780d2003c02f83b1018e00e401b803b1ece3b9c74d8e4b0c123d2a249c9c90d36175c3be87c1006e00f433f85691b62273c4c886cf0d96269c1e6825306120fd41d288b31252246c3388473094626ac24b84931ca51b2e01b803b04b20a6c4b3870913221b2c4a7c3f9130123563ea908d21fd209e49488d48d9700e401b86cb0bca3bfc72a81991f091b2e01c8037007a3bec7c081991ca515a62b48645137a15a431383f113921a6c2eb87530f8200dc01e89910d96209c4d383cd04a60c2450483a4904f00dc01d82590e120a6a3f7c951129e1fba2b4c77d139201ac0378569104e26f4369861f13c60d6c3dd89af084226ac26c851d0ab9209e1f8869b0ea61f044c889af12be269c1e6825306120e9441388ac92bf00dc01d8259053e0ec44b381131d9518260c781af12bd15a61f889c90d36175c3a987c1006e00f42b48609134e26441e6825306120e943658a09915a22cc4a88929120a246c2f389ff8ce2124c239892f894626aa447c5091ba1182601b803b04b20a7c1d889671dae00e44ff8edd03123b322b4ca0905c20fc44e4869b0bae1d4c3e08037007a44c44d38991079a094c18483a50d9622cc45889291276223c48d892f055e19c4304847309461c8c4d585690b1e11d44d989b50b3e26b2898c5e5006e00ec12c829f0762259c7658ed7822626ba765c039007a27fc76b81891d953d8e4ad90ca9dc701ac03481d69c933b8c7b181991c9144be1f38f9ea25b0c541fd912987de0ef2891c03700760bd412a829aa21f242449d88849d2b1d7c74a502da11622ca74cc3e9053d3a5e81687229d2b00e401d830d07260d42743c1f31b2538ce1128dac9c17443c02e4e019d2a3a643058e969bf301a403682fa93db27b401b803b1c16036474349ed806e00ec4f64db18daa1fea504c03700761c34341829a93ff00e401b803d1c42179470e49ed81aa034c71949e38da618824ecc77b0a9e1eca2fdc5db0bf5243e487893b11a5275618a83768bf71d7432585fa8cff19fc01b803d0d12128c3e689d913aa28242be89fe93ab1f342ca89d4921724a448549d993c627642bf89d593aa160c4f64da58d8e1832416c933105a0172686caef07ea2bda650c05d194207d264cc35506f524b63a7869b0bae0d441a781ef078e17a43ea890912762522428c15500f90aee15d82208f7f238c39dc93f10a11cbe4a3892d0e4519fe64c87bf2246343439787270e761edc38486510cfe0e5c03e4997839e369442a467f9c02370c39c872f0d1619fc0248047009601346ab8d291b620b646fc8533054e14444cb4dd19ba2045c892c8e5109325044244d0da24632643df873b01d603bc27084dd1a19375e6eb81d49ba311642a54d0d8bc638046c58dd11a19443e6cf882a9be321ac0ea4dd1886637c428284990b7e31b239dc7090bc61e2c3d8873b01a203bc27084d309ba443c2198dd10a3a37e26e8c0451ba2370c6f88d8b046600d4229911d8296420a6a2c57922511cee3d887090ca2351439d911c9a8b178c3c59125086637446e18df10e7608cc01a807d027605840ab815d1b16355c6a280f5033a142c08b8849128222941c5512b992e165463d51298b0615fc63651258992449439dc04b00921cbc39d837aa24f03d409651258f9a1f2c03e85550b6141de4538894906f41dc41b511d8ab2446e270807ca06f)) (q (ReplayFast.packedGroup 6 0x1d948a051b58f0a1d0a8d9c765203d46c6043802aa35f14ec28a51ad840617f28d5c30f077d0ac605f86d105613cd60d681b11e69439687281cca35301ec8d3c0770ac9156e278855aa34b11f42d951a380e601dc0ec51a18c4e17f249cc6730cf624e28cfc7250e5a1fec34183bca1ef05e40bb83bb21ed467683b82f0a33701c4276519982d20e9a8cbc30f069d46561d8817e85230a44347516789e2459a8c9c20323231acc301518f87be1f8a8c6c2510751462e372868ea31309641de5187861e1d0a8c2c091019d460e12c9072a303022c81c517f83fa0a628bec40f085544be80487ea88ef11dc0b8912ea2f7189c21a861ea12f425c3ea51798dbe187a8bbc1eb040945d607282daa2e7102c2235171835a14528b7c0bf1d49192636d877f0c4a187c11f865c8aaf155c32487b2a2db06b479b516b820a41c28b4c423117201728b3c53b0a25459635787610fb5458e49d879122c3236c49a515f9f1e3e342888f26a2bb1f0c1fb8309213a1cbc4a9515b87020d328acc08f018d455e4118936a2ab009c224515382c615928a8c24b0cad453e3a4862b0f254536415887f041d452e12f83bc916f0fdc45b9134a2930c241d35147811e033a8a2d0750245450e415889905dd41b634e906ca283080c1a6513f9e6e14447f3513d8ebe0d3a89dc12f0e76208289cc475095944de04780c8a25f09447715127810e0322885c3090759442635a87daa20f039406650ed8d6a1f7286ec0ef03b1436674981b51ced43163ad87b4a183092432b50898e9614fc3c8508790562264178508584921d7432b506d8842179a830c53d0f21411e12983aca083092432d503f81c60332496c53b0f211f063e0892ca02b1f348844ee38f8e441a765c7c3210d3696023912e92a3176c771494786323b2a470c5d911c1250681b910a927f00dc820493b8eea43b249cc7cb21b924ce367908892630134830492b8f8e4052307c5d90c1d24a63e590c0892f1f1c24b49278082449a48fc5d91b490aee02582ba923b012484249158f964312486c51920d92426044903e920f03a482343a98f8e0ea22f3c5d70bcd045601881148c1b176430641f7806607da0fcc03303f107d601981f4884b00d42124423806a108a213c035084d029601780a4814300bc05040a3805e028a097c041025d04b6020812c82570104095411980620462060c03f0181031601f80c4818700fc061421180860842109c0430425083e021820e823700c408d4429806a10a20fdc03303f508560218214822f00c408b443d808a10f221fc045087d10ee022843a8883011422047eb8f861faa481c947120d20c64a8883091b7254448648c992a2236a460c91f118121f648f887c90eb247c43a483b923e20ea44bc91f112d211648f88449177247c464485592662152450c8bb1141222645d888890cb240c43248f992524362475c929124d236649d8938913f24ec44f48cf92762362461c93b121122e645c88c2919b22e447548bf91722332185c8f90615226e47c8914913323e444c487f91f221fa43bc8f910ed20764a0881c90f3250445f447b927e11ea419c93f10f11c8e4988722906324ac3914671923a19c223dc8cf08f50c2e44d830a80bb20cc02e482b90620172414c82b00b92086414805c801b2084006481f903e003240ec81d001922de45b88bb12b64272857c6bf0bb242ba89ac3f702e20e9c39087c3075219bc38d8669213a254c477c94711de15aa801c7c320050e963e383a4875b1f1c1d643a78f8e0e9a1d5c7c707553ffe3e08ffe8ad71f142b545e98bae17a22f5c5d70bd517b62eb85ec9e47011c79148858f9622126d8c7cb1b6143c602390f093c717744f1467f8f9219fa886c255221941c60249070a0fb08ec83e40ad81d202b285fc5db217d41fe026907ea163096485850a78f92429a899c6cd215141ce3e79072897f013425f506b847241aa828c03920a1415e01c9056a0b703ac82d503b849640ea898c08920850886025822088970134225444f809a113a224c04d0891111e0268446889b013422647fb8f961fea103c03b040d0f163e783c48ae71f342b947df8f921f7a059c037016502be01b80ae83db17840f644178bbe105a092c0390249048601c81208197011c06540cf808e033a312c5dd0c4940ae01c902a8273012409c40cd808e0332063c047018d032602380c8816300dc05840b5806e02d2091c0390245049e01c81268bfb176c2fe46018bb61802311c5dd0c4518862ee86208c3f177430f420580760812104c03b0411082e01d820a885b00f4216442b807a10aa218c03d086110be01e842e886700f421943bd8f9e0ef21dfc7cf077d0f063e783c087871f3c1e1500f8f82403a2ffc5db0bfd180e2ed86028fc71f243f147e18f921f823eec7c90fb91f6e3e487da9ec7011c7b1401b8076006a2fdc6a70bf5448e3569122a1df1f3487750bd809642f27fec03d1ff944be063809101261a3a896c5a102fd44a675a81af1eb922b64568951126a1e4287fc44b0bbe104c3a1508d8e86043c7c250058d0e099413187431f6713e427d802a9f0b1a1c7c2488f829200d44474f858d0a02648554f81804e007c247460f8d8e183a7b1c0e509663c8a7a2c7290e621eca791c09301913bfe023804b05b1124e2ee821f09253bee34f81f304e53b8e2f086870412) (q (ReplayFast.packedGroup 6 0x117c30e499f80863a744cf83271d360d542f9875d1d6a1e3c4fd461da056399c20980451d623ff420589a30be2187475a50df847e437a50dc78f0bca286a4d1c40b085d268646088e88c3b104c0218e9d06c23a943c789fb134614241938eaf1d3617e4217444d9d360c9c2f289a083a721ac0e9441380863a740228eb11a52349c23084b524b214bc22684130c3a4972994d07124b94c9e73383271d494c960f38204a64703a481c5321862a1e1c1bc531f8c06091480f531d8d720a7a98dc15d20ad4b563a492d48e071c0c37d868ea63303b463a52cba59624d28f1c75b23c54c5e354931587be467a989d0970fcd24ee2ec893aa6231ffc8ef530f837e3a2a986c6d523bd4c2e0a98138a6131d042b78ff507894c1e8559012a60b1d6c3fe9108a2c71b0c2ec863122c54c0e4a5930191d61baa97fc1fd12454bf62b78ff69be320b46f852fb8efa404a97cc475094d4bde31a8790a0bb177482e50138f9e404a97ac7ff0fb94bce186878906f14b4e9698790a2c31e448b0860ca5e30c4c83a8352a5df427433483a4a5db236449252eb901a4422974c4392266255c41384a6a5cf1f2c3c1926aa5cb1b0434b86eaa5c709441d252e18f0e1d0a96fc6c10ed618d4961909ca2b7255c4aa890b11b217a43c981ef22b54b7639a834ca59f4b3c4ab52db8b322dc2491c30f12454b6624090d3094603ac81c4923a0420d340ad81209207240c49152d7a462255296ac6350bcd4b4e4818936a3af242c8eb52d182c24372967c8eb0dd94b363be839320dd4b2e7fc87e6a5931d4c1e687d4a58f428c3f352c582ba15728d6c6b3235946fe3e791bea587428c37552c1a57a055c09c851b06d21e6295fc651002a01f295ec10702121e6295dc5d103b149c6938842a8f331e943cc8742a5730ab410744118896111c2089202a56f04240838742a56b021c06f9039015e491c06392b388fa1b9494352b181c2075a931c15724c54abe28492ad81ea0462955c31b04c60f0a954c115070a4a9e455884ca50b114c2038117250a108a952c15902414a8e3058210a5431acc2fe48818c16084422088bf11014a7e419820f253b0a8c06345238c2a148c225529b81b200bc02080f5105221240cc81169baf016c02b80531bae15120f8c1f1084d4a663b28602a52f22fc42d52958a12101c211529381e213b2948c0eb09d54a3e03d80770ab94a3693b84eca3df01dc8f7528b8606091c12487baa513119422652878d72470a942c8b9109d4a0e419820ea50301ec03984eaa4ff03f4090527d88ae20b291ac30d246949ee3c386df043e188293cc6b70ec61f8a93bc49b09421a3a1bec22f006601040a090e286eb0df439a8374a4eb052407a8511025d49ce25b80caa4e315742638446a4df042c3a1526d81ea045a935c30d0e8507ae0f58208a4d3091401290750692499e2f9820880b3016402a805b03ea21dc426883d24cb045400180a0a4c7149409c526181fe048292fc36506b21d0a92ec36b0e85496e2fa842ea4b312d42978446a4af112432084eaa4ab02240575253812a05f2437c83310dd494642388330425210639d812e8187020406180a31b3e2102927c6b30d1e09fc2fe524d9892300c2c78c66a44f0c9c08a884b107621d4051800503f1224e18c802a83f7015402d81fb11260bc242fd2271085215607c8173025a215442f524b8a3a111a924c5f1085d217643f8214906b217441a5247810e037c06447e99ff213a43f452458e7e1cc41bd52438f8e48fc920c8f91166255c3f4523f8e2e1c7c91ed09d247740241d252398482082291bc243040d48d63be8376a46703b481a4cc9836604fc91480f9108621540964c9b9992328c2bc8c9a9993162c2bf8cc8a46323643c9522f8eaa1d5c3a48bb09d2f3a5c24b522d906224d2915c71b074948a604280c2a44f21540954ee5806200d40198ee4a44b089c10a52239be636ac3058dfaa443141c08b489b8f9a16d231fc82b113618fa90fc5370a7a308265fc6a30ea21f525ddc071018d2ed65da8bbb0eb232fa5dac74b0e9a2ed290ec8d912a9486e0f181f4a4330a141035217879e292a90ad21507920f2c51b521596960f54531503387b228da431c3f304a640cc43183a8a427096490691e2a4231f3c18a901ca41f0574093520d8e5a0f0a8f6c31523d9482e18e83c2a413039c05a520781c20332902c84910a5480e36e868ea40302240be51ff811e05f28fec0df016947ee367909ca3f306e474651f78ec60f7c18787dd0cf60f0a8fac0bf1d1947ce18a8378a3bb0c541fe91dd23bd47c618a83fd077d47be0388302a3db0fec12f83c4a3cb438c8f251eb8f7e151a8f4c76b0fd5479e0868501004605f28f2c8e90a8d478e35b83e10fb9472e3be91caa3c3041409c4947928e0884010817ca27b0e4c89e51df8f060ff43fd51dd8d060f128e5c75f2395476e0f784190c05476603881209d971b3c76551d783de17a2222c6dd0f0a111430f51d583e61d5c2f451d387f21faa8e7c3f9239d47461e68496a39f1b3c3f6513d861a44f28cfc7630fb924e68cf89390fb924a63c186e31251473618b822092570fcc129892aa3970e4c3db51c9861a0e4c1a651c784aa0a728e2c7650e85470e12a868ea383080c1a951bf861e401483951bd876a1d0a8ddcf8707623d228dcc1c714f946de244868ea283) (ReplayFast.packedGroup 6 0x17749bc863114f53b9609f812c9b57230442b4bab87c6176c2f081fb08da276c3c5856500ee08240b181570276483c2ef842f17561ca435b87db1dca4cec6d58a111b8e34cc285819d154d3b966c38d411bda4dac9bf4dab8bbe176c2178ee50d0a177413482371b56128c144933b26ee4dec2648449271e116c6a99387271634c41938d8e9aa701140208d52a71f08dc6f48db9008a115c9c5c0dd210d4e1e2ed937f1a5e4e062f28b9ea6ff142c0ce8a4ea677176c6bf8d2d1ae24cf42f2937e9b574cd434384ed0e160a6c05780890e7a1a142b98d7d970a1634649c57b182d2e16538857514e907ee5d589db0f160f8c2ed85e103f601e403d846f08ce0e74104812727024e1c3c7933a83f72eac4ed878b07c6176c2ee85df04d210bc5c2853f1b0a37ac01a8c930ca64dc432c824b047e09243748d9900ee088c6e58dab1b7a049c0a5804301ba34fc8438327083e07ea649c53f07c6176c2f08dfb26f6324c1048d7d0e1637fa6becdfb1b32179434385db0d6e0a6c2c685750a1625e455f8d3f176243ba649c3e300ee049c648c50b1a7d2e162ef85db085e2eac35b83e3266a276c33e8687192601b403b938b0a7a4e349c3878f19224e142df8d7f1aee4164123824306ba35cc6ba8d711afa0b5c2f282a517094e3635b89db0f16176c2ee87290ca61c143ed538b87c601dc0938bab13b6361469f938b1bf64dc41258d991b960c9c5cb538b87c601dc0938d3f0bb617740ce9389955218ac5534c938bbe176c217878b0bba17841048659192637ac6cc8dfb0bca306a649c53d0bba176c3c58659270e1e3c99d8c91073a05549c24c918bb61774649862b19214e1e2df8d86a67716fc6bb4bab8d6e0f8c99a89db0f16176c2ee85e10bbe4cec63a81e100f201dc0a98159041219642179385270214f429f8c9317563244315936aa7034e046fd53858e621cf42ee85df0a664e0e25a8448a703176c6f58d991b9634fc2f2832726ff142c5d6537d9c0637fc3c78dcea6f74ddc2ed85dd18aa18ac62653798bb6177456dcadb0c562b4a9bbc5db0bba18c431a8c4aa37346e458853758e621cfc2ee85e1044210041bc53738fea20629b8c5db0bc20914104536f9bde14246ff536d9afe14246c253698976491a9b2c5db0bbe10ba99ac06900e603ac0788950941b28346b94a5d8bba177c28e844a941b182c6c049db93b61ca435b87db141a202452e8a7e933b1cc439f899c976300e499a4a5d8b1a3082506c6b713b60f8c2ed85e1141a4d9499d9369265a078403b815904122ec49b6858d14b94db62ee85db0ca64dac2c69366976317742ed8653197232bc5d88cb50c524dae6cd8d41064e37329b4c06900d607829b3c5db0bba2b8e56a8ae30c522b729b2c5dd0bb6194c62b8a7f138a313c62e8629265528364ed8a0d26c7259c2c689ae941b1ca435b87db0ffa276c1f083e314194d460ad812694b7176c2ee8a5b15554d0e02e88b90851296e5548629154d29662ed85dd14b629643148a56941b28342ed85dd2686274c6298a8318b64d4463053438bb617749a1936194f629f453c86290d264d7e363935ea6870f1c2ee9343179e31545d083090af630dc8778167162243d41fb935d92a6401c1d353518c524cac9a887ad26b94d7e96190f4a68728349a186270f5a4d549a8935d851e4cc42c68127172e4cf40e38b04a6ab176c2ee806700ca195a9a1c5dd265616349a1862918394d0e2ed8c1a9c030fd47008496a657361c0c6819d266e35ac6a0806320ad276e1f083e30bb6177435b8c4526564d0c40489db14ee26dc61f8c411792310c3148a0d26a20a249aa935ba66e361a9aacc430bb617749aa935988de195a9abcbfb0b2e30629aac5dd1882176c61f867d0d0e08fc9aa83f107ea0b5c5bb53558c521a4c36392c321954d469a893370f5a4d52506d33b1419276e2ed85dd00de01b401b865713b54d56398872914161ee4998812726a706740d08cee941b1cc4394932d14194d466c38cf5266206540d38d5920ae34b2506ca0d03c24d3e99887b8a69b176c2ef934b88d210ba508cd910bca371a506d32d18e9282e5058cf5031a0674679931b19dd282e0d08195034e356498d8d2c93b71a142ed85dd007a28345058a11094618a44ed8d09093237b299dd33b02be01a40f05337831a4cda0e9c82d03a54d260cc8d40a68f0d6c3da534581d613929a1c72926831adc3ed51218e621ca42379120a67f090c104533d9aee35c41938d2ca6774cb481a533985ea1c3299bcd6b033a06846a08d09266b03fc999c08921554cc62ed85dd265f01e403b8656a65b01cc07680e712a14cae6248c450e521adc3fe87daa4bb11bc384925981e213aa8f5c7610fc546b6360876b2139437e3b291aca0ab119486f4ffd873a1e2c758d1eb025d104e02084131ced20be4178544943720ac455905493f711542038509087e151c45d88e8933f0d54992844d8d66407a209c0431d3a0114758841306c23a94226875f0eca187475989fb08ca117c75a899f1d5d27ee3b2875f00863a740228eb113463abc86f8eb5133f1e3c50d89fb1d3614241a48e668c3b055c29284630ac111360218e9d06c23a9420980451d6240ac733861d1d66055c29284630ac23ff43ae87a51d5e0d542268eb48c3b40ac73380431d3a0d847528413008a3ac44cf85091d5e)))) (q (q (ReplayFast.packedGroup 6 0x3bac18c83731e52088c0798025041217cc2fa87431f7a13ec0868f4d0c9a058c0af8fc11ed614240c381ad190519361b98f2900b6015c11180f3004e0e7432187b10c9a3f0422585091f7e14447fe4373844636d46db83731f6a0d841b28fa7045608947e194791f290dcea3e8db51b6e08a411782371f4e3e547e183732901521e00c801108ce447aa42c0e7015d5206a1292b6a8fb03f4a3e94811f863ed41148fa7063e3bac0828f4d00ae014c079813106da3eeca428f6b030e06c408a907903995216111846f29070064008911ea8fb52047e1947d044636d46db83610f0e3e9ca3c82251f2951f6a3e8fc3290308ac11b8fa706c23ed2a3ec2231b6a36dca3e92b70eca1d7c9bf547f81923a7aa3ec0fd020e1c941b2834ea8f702bc72654798212009495b833324cd51de0d981af1e5204147a654758a1251ce2158fbca38b0c348e2547188d21572a37c5cd1f8951b604180a2932f04fc0d68997025951ae125807ca40b058407081de990704f49028c82a8d311a403e54678c961a9c3865465a56e04e21b8c36906e21d0a442c8031109518e2318446a8c336d46db81b3256a3a7aa2fc08701be02baa2ec0fd0271516e1af83570e855166125839ca8af022449f541181fe504293ec04524f951563af830f0a3d514e008801900f95146007801700f93dd67ba8120a89f41d4090433386860ccc3a152659b3e4992953d2a70235513624c80a2a89701c403a8564a8934adca11440d881a10b2925c46d096a492aa23c1231eeb3dd483a5445808a101c8b454438496196219ac123066a0d143a154418dba1882a1fc33d20a1022e045808d0d1d50f62909430a87711b40ab94398a421572a1bc5f50859496e235925aa64b08e49925435804610aa9efc03127bd50ce5348a57079a2b5a21ec4070c1610f2a18c15723c150be06f9038a85b00dc073807c896712cc25e868ea4f311b42e784eca257114c203843b084621e4463502787c649e26a2cd45204e44ac2c5858f18d535166a29026952b2a54a16942f0b321654544542fa85a2a8c2cd8c6aa85b161c162c57f0b062a1215cc2b9058a1a3aa15c511025950a607b83270229509e03b80790c32196aa12c5f306a9508e0ab852102715086021941f905650764558384a83721fc109541980ea01cc21780290411505e09f80f9035a265c09554158a56042409c4f2389823c8aa09c22f070950460ae8120a81f1314223502580ea4092a06c5b9090e15ca0fcc22503c607e2a05c24b048617f2a04c4c5226d48169028116a80f1aac2515405839e41e408b540381e240baa00c2bd0442008406553ff806a116487140c1810a03029fec34526a14fee3b1876104114f6e9ed819f031633ca9fcc299053e03a405753f78a223552831d06305760de29facc3f0c5231029f9c39326a14fc60928121068205743dc53ef811e42aa9f6c0d519914fae6ed818b1ad54fa634393e89b8b011c03082df060534ce1fb8af286470c8c6c88dc5065234ca9f4c29f27a60a729f3c393267d4f1e69681491b0932ae3188caa996b04f4641c0f5025532062ed85dd189e4e846264c7f8bba31fc65a8421190618a46404c7f8c6a18ac63f8421196538ce9e38e331b354f9600481f4a7c71c1c32953e1829a051469f53dfa1c6212c08b53dd81be021c06349db93b607329edcd63031233fa9ecc03b006e0a7a9e6c6870e7e176c2f08729053a0a645d893cca7af03649eac08301414f4e2ed85e124714f460ae8564a79f04841a753cba7960d3a9e6c34f04114f2e1bc927f82a249fa9e4c15903c10c8e9e48d35064634ba9e4c325064e364a0fdc6b70e5207ec3f153c7846208ac6c653c5806a00cc6ca4ca183c632829e1d3c30336062c69553c39a6a061c6b153c182b64982932c84924c92a3e547862b15194efe00f8120a77b038c1608302a7634ec467f81991a694ec60cd93b0a777005c03080aea7730d0499f53b7808600fc68b53b5810e032a9d9d24705b14ec60cf8cee9b5b4ec46df82271b594ec611a822b1b4129762318a5ca75f35fc0c38d6683f71ca435b81fb0fb54eb63849150a757061c447c0f7111d4ea6039807107394e9e6d68dbf054e34929d2cd2d032635629d1c07900f60e720fdc5c903f5074e06e81d2a74318c462552df8d264b7a9cfc15303ad4cb6034932ca73b0564093539b8c52317265ac5db0bba32e4638ccaf0c5232d2637cc7318e218ac63747bf825a1efc2a253998c52315a9cbc6310c6a2b429cac80d0fb54e4e07f8124a6cf415c0318bb0a6774cec9b3538794da29c42108a78a34f2e5c5cf8421172520de41b81ce93b7219c39d812a83f7176c2ee89db0f164e1c0fd81db234e361a0fdc1fb13b6176c2ee938fa71e31029c8c46726c94e3e3158c3ea71b176c2ee824b0cb201e41ce533f8bb6178499f4cdf8bb6177466dcacb0c562b2266cccdb19b218d466f4cdb8c5618c466d489d89d222729c3d38d03f6276c2ed85dd14ee26d44db8c3f188218ac99b51a7a34e4dfe2378658a6f74d5c53b51a793b61e2c2ee85db0ca61ca435b87db0ffe08fc12585dd03f60f841f183c70e621cfc53b8b9d18822f24624830906ee0fc48658953200e0e9c0b48b0a9ac3007c0574bab9ac235741938d2a83f7276c3c585db0bba07ec2368bab234e19629bcc4b708914dde2f28d7ea677) (ReplayFast.packedGroup 6 0x9549398e9e9b57007c24880af0932393242fc509027a0104018811d01e6034441093df0e7603bc7b581991c9a2116a30812a86c70ccc2f985e31dd607c47df83451f7a142409e80410062047400f8011063e0c4c10192af069e212c46090e30852034424890490162057c72680d91ed50cce0f88fbf068a3ef42328eeb027a01040948031023a03cc0128209063e0c4c957884710961cec41990e301a20ccc834834f0c0a18643958fa7021e04ac10a80b706c50cce00880d1209200941048465004e36d46db815f07363dac32c80d50c2a3a7c19984b709f6111a05cc511027a0104018811d01e6007c01284070a12185c957831f0412178c21388bd10f2231439d80b91051185e2888041023a03cc00f88471096231439d90e3017310eca1580d1094a02e4a3f41f183e20d0e22983451f7907c6775813d008200c408e81f11f8211c41a28fbd080e185c02e88b90686178c2858426868700941a182088c2f007c00c801101a201f40b08f6b01aa17e674f84bb01910d0e1898eeb03e23f041a28fbd080e11c409e80f31b6a36dc1a1834f20d21d7c30283730a1e52421b9c12f06df4a5c21f4343862611c400f8019002200943d89481068619647d991b4868b009c92d41f1804a009ca46927510a6212409e89fb255e178c18f8208823b07c47da82371f8611bc0f88fb5046e3f0c1178f9504523e9c1b98f2900b6015c029822301e600940138db51b6e0d1407f810324d23d34392861725c20a8c3be878906de19642258fbb0bc617bc2fa8fbf03763ef4203812b10a6215c43c8845084a03042488e9f0592517c14e8205023a0394a29434583e23ed411b8fc3045e3e541148fa7044600940138db51b6e3bac92d8fbd2926082493385e3068a088418c85f910be1e643a187892921217e15181f11f6a08a47d383731e52015c02980f31b6a36dc399810d21023d341668e9f0372217c06045f983e23ed418c82371f860dcc794805b004e36d46db8fc113f63efc29485f893f7142420392751b56109a1a2c02703e23ed41178f95046e3f0c92d8fbd1dd608a47d383731e52015c30286191f7e523c7e083450a220e0c4fd548f804e07c47da822f1f2a08dc7e1925b1f7a08a47d386191f7e101c01282232926082432186170c0a499c77583731e52014c6da8db7291e158418081610b7a3daca4c8743021a525aa4cc3731e52014c08594979e9a061ca0b548f83e23ed411b8fc3045e3e540128223041217bc933820504523e9c1b98f2900b6015c079801f003200446da8db70a1e3ecc21f948f0e8622fc14e810b10b63d3409681ad1ed652560b0942ca927009c0f88fb5045e3e5411b8fc324b63ef477582291f4e0dcc794805b00ae03cc18f8313069e41a43af86050c323efc20383451f825244287843f118e21242858118a923170c18052e1804a088418c92e0a91f419430b947d86321d0a1a2c40700b6015c1a292af0a12178c42588c1084d0d16288805b00ae4abc2848847109e231446685470f160d129bfc01f207147164d0854491771eb47e2464d88c212be25a844686c7502474f41f1895e3e541128fa7004e08c47e181f10c3211949c141f1895e3e541128fa706b63eec1b182311f860c641b98f2900b6015c11180f31b6a36dc7df81f1072e0e4c3d387b120ea3f0477585111ffa1424a3e8fbc83e33efc2578f95044a3e9c1b182311f860c641b98f2900b6015c11180f3003e00640088025004e36d46db81f102c611c4a40850f1f6604bc3a18857249222ec7de8407087e181432c91c528b107c67df81f11f810d1602d8223080e10fc302937e83e303cc1b98f2900ae1444097885310f221242578f95044a3e9c1ad8fbb06c608c47e18319068a51f47de84070c9a016c02b92af0a1207c2a3ec3731e52009c6da8db708d610bc2f890750e863bac0868f4d037651f2978c18f28d90d162578f95044a3e9c1b182311f860dcc7948057004e36d46db831f25e21d941a28eeb255e3ef4a44c46b085d12be1b98f2900ae03cc01384af0f0e0d8c3c48fa704563f0ca408fc10bf23efc288812f10a6212443c9489063e0d0477592af291b496c7de548980b6088c01282090bc617d47de8407084e1424326d3511dd517e6232844a895f0c641b98f2900ae088c07980251b6a36dc326948906661d0c104875d27f6178c2fc8fbd095e143c097908f10b6233442988790a1e016c02b8fc10a0a10a42a284910b7a3f146a285ab102912be6db8db506321934a448743004a088c19982090bf23ef42f1875d1f8608ac7d3835b1f760dcc794805b00ae03cc00f908f1f8252347df84af025606d40df8f6b1d3e03842fbc4c5019112be0128223041217e47de85e30bee081402d80271b6e214c43c850508521264726846104fe112c2578446a91b101c288812f10a621e4213850927fa3baaa44cfc304563e9c1ad8fbb06e63ca402b822301e60094395810309f604347758f4d037604ac429884928fa3f04a469489089b08142268208a91b058c234948b8ac21ebc7e25489863e064c08a547d8a0e0dcc79480f30326320a326d47d0c9952060b187b1290151f66da8db724d23bac013831f06660e4c1c884fb021a496c7a68fbd28fa3f04a40c4710ac151f61b98f2900ae03cc01392af108e1cec93a812b1f7e06e4232940f1d3d19366da8db724d2)) (q (ReplayFast.packedGroup 6 0x514c06880e110524f7c74f8d9f0c2d358622e80f30f1e141c4fdc117224a151a460c0b91e5207c47e083431dd603cc93a88531092488245dc01f10bd185ea3a80810bdf124405140b99e5201040988fc303e23f0422e83431dd600c408e80f30bde3efc28880b91f7a185c068913a817307c47e081311f86117477580b91f2a17944fd46179dd6007c30b885f893e02ba2f7c4611dd606747b585ef0a1e3ca40988fc303e23f0422e83431dd603cc00c8507034e3934a16815f1f6a1e3c75845ef804e12ba168d0e310da073a0f8c1f105a23efa061c42b0922127c0618e4c85a3009c92541f1868604c47e18eeb0062047423682d11e52055ca2980d124fa21ac0f8943a85a3007c77584111ed60674236834302623f0c08e80f3003200440128db51b6e211442f80d101b2035403e8e4d02563a7c0b1885910a63ed443f8849022a0c7c1938f9520b6081413f84b3276a0a8c45d82d10bdd22ee236927709ce13942e7870c90bf10447b588451dd604c47e18457008a0d0c42f4845803e51dc74f879f897617c607280c88bdf3e9c2a8c60b0429149e7e287a10f2e4ada0f8c5bd08223dac1a18eeb03e20752208c5c703b50d8e23181610a3a171c2ae43439dd605140a48f6b1f820cce236836285430a8495b87a9026e1582150c79d0a4d04c67758019054204c40a281491ed63eec7e0413185420ccc0988f951dd6006400883431f8211c4208852381d601f2214c73b10ce073c2de8564882300647dd815702c63ca47da832701e60454423873b108a3daa1a1c34305420ccc775811d01e6141c08b8847109620cc46084110922127c7de8459252a10a42118fbf0bc6002c23290550cb23e9c302821288230a840758d6086870ccc0988f951dd60d0c817878b023a03cc834434382620ccc45d8eeb1f2a3ed41a58327149d0a8615083430f3e3f121a1ceeb06660d0c7268dab0542148c7e0814908de03cc08b884b023a009c2a885ef08224f7c9ff84551f7a3efc2f884470cba13242164411a8a63f0406c80d31ed6104474f45ef8a1e39346d5833301e63bac15085231f82052408b88470e761544a298133025e3ca22a8c0f30292045c4258343023a009c06893ff1f7a17c432e84dd0859148e1a1811d01e60064008802708e21e949248fbd0a463ca409e8117108e1cec2a8807d0ac203449ef84530a3a3efa2a8c13d023a05842a88f6b1f7e114c94d452388e20d0c08e80f3003200440ab807d01a2148c9ef84530c3a3efa291c471028a0d8c7b542a19dd636d46db82a1027a05240a38f291f823ed42f792b6854339346d583331dd603cc00c8011022e0a8406880d901a63dac74f846f06c601f47e0841182a6148c2088fbe8a473ca4423873b24e9104600f85f6854339346d5833301e63bac1a181311f2a047401393df08a20a84248841108b251ca208ceeb02623e541998e4d1b560a84248834301e604749ef8451022e211c39d80271f8251cc22880271b6a36dc2298fbf0a460d8c95b8f6b08223ca2426c49108a2178c20e842d1f790a861a180f3023a4f7c2288117109a22ac425883b003200446da8db70146001c04180811e9a3a7c082810d02163ca43a182a11f82039403e81631f6a18561939412854303cc08e93df08a2045c018802705423efc25b8615089136ae7758dab205d0d0e02083431e5136ae19981311f2a3bac08e80f3004e36d46db84710a163ef4924842f0856178c913878b257a1ec47948fb5027a36aa913c49108e20ccc0988f951dd604740798db51b6e495c794813d24b605840b18f6b1f6a0364913525b9b6e36d4238801f0032004401285611f661e24a3e525782ae46d695b85278a4e1582834c7b11f6a36ae1938115109a22ac1c443339dd60ccc6d5861700323eec817c5071f813eee238949486673bac1998dab833a3daa42fc031023a03cc871885702550cce775846f03e23ca409883330c2f069c72642a188aa185a14bc2970cf60a82199c13d1f2a0474079801f003250b4073903902c2057c49f82691f823ed41938119108e212c39d887524363e9c832861924ea3efa0f8c019020a3d340c3818f1ed639340a9942c82633bac0f88f29020a3d34199819302610cce013925b0a163ef2098ceeb03e23ca442f834302623dac0a98333023a03cc00c801127be0344817485f9b6a36dc0a481471f823ed4a3c85ef8a4e52021a1c027008a010c7df8fa7026e119430c844a8263009ca4681f11e520064008834308de04c403e43439dd607c479481051e9a061c0a28333023a03cc013807500e203441a18fc10a124f7c022803f1f7e3a7c297940e868707c47948db51b6e4af42908560866707c4794802708a20d0c7df83451f7a11647e081570a4a514c22384d10ab907c601381f11f7e0d147de833308b2492c7e0436382c2520a199c1f11f7e3bac09e804100620474199836301a2208439d841101de3daa1b1c13d008200c408e8011004a009c82481631f6a154442c88571156438c1b18209063e0e122a8c1611ed6104623280f3004e1474a078e9f28ee04aa1b1c1611ed6119406a8e9f096e111c2a89256866707c47df83451f7a3bac0128fc106660d8c102885f0bde178c2848465027a0104018811d01e6007c0138db51b6e36ac21488bd10f21cec4148fbb04fe02bc208850f025d3eee726829d01a6) (q (ReplayFast.packedGroup 6 0x3ca407e8eeb020a064c7a640c3808a04c40518f2901fa3bac01881051e9a02e4039811d003e12bc220843b0c16101c7e18fbd048a092c7ca8fb50542438c415884b10ee50a4061818f1c990a8605c8073003e034c15044af81463ca40828f4d010a011409880fd1dd600c405c8073023a03cc00f88c7118a2074410840701a63ef4150c85f1c9904c60518f2901fa3bac05c807700f636d46db8149028e3f041508fb4814702e403b807b1b6a36dc051850f095e04f40a081431dd63ed47e081310ac112be05180b900f6143c03b84af1f8215843ce87971f891e763ce8fb50146143c05c807b00ee12bc7e085610f1601cc08e80f3003e36d46db8837047e09143d28fa71f2a41d42fc81e31dd63d34193838911461cec94f812b03723a7a41bcfc30f3a028c28780b900f601dc2578fc10ac2210411c8855106e028c28780b900f601dc2578fc10ac204a442248559f2a3ed405c807b00ee15840138db51b6e03fc2fc8eeb06961d74193842f27023ef2420c79d02522104085837a908302e409480a30a1e01ec03b84af1f82158442088458e561cb43af8127021d2106051879d0a1e02e403d8077095e3f042b088378f6a17142ae479d8146143c05c807b00ee12bca458fc08c8f111ca20844a8bf3043493744af8146143c05c807b004e14442578fbe8bdf17540f040a3814615467b58333a8de0cca214c2ad0aa10cce8d180b885931ac42fe41d184fe1a3a099c00b03ed030e193921b04d240e2051c1331e9a03fc775810b021a04fc05c807300f603cc00f8027108a067477288531b3e212408b80c30a163ef42158491093e393406c80a3010251fa061c13f033a215c4228031008202e403b807b023a009c6da8db7094a12ec74f80d50186438c7de845908b63f047e18799085104ce07981ad1dca216439d887f10ce04cc74f818d066612ec06c8e4d027e0b240e8434983c6083a1a1d277015d0b262de80b900e601ec08e801f004e36d46db80cb2502139415186d90d56126c34782c90b7e3e9c7e08fc524961c1410a8fbf0c163f0a199c041027e03cc0d68ee510ae06340998e9f10a6367c05c807b023a009c4cb85bd06663ef401a90e308a6116c7df8fc3096e11243239280866716f405c807300f612ec2728491093e51b47264133831a035466484a5010a03cc0d68ee510a621e46cf813f017201ec0138855132e04047df84470a3a16fc7e041018b7a0214039807b09ca12440518e4d093e3ef420384530aea108a05cc0f3017203fc07e8f4d1e5204047b581ad027e0ccc74f80d5010a04cc7e081f101d639340c483431dca21544cb88531b3e15dc05143438a1e170c8124133868604047b583331d3e02e407e8f2901fe3d340998fbf01aa04fc0d680f3004e06342df81cf132e219c287883f088e1294914413382023dac1998e9f01aa02e407e8f29027e03fc7a681ad00820474079942b08aa215c87193ff005e3ef472680eb02650d0e0808f6b06663a7c06a80b901fa3ca409f80ff1e9a06b4020811d01e6118423684671f7e3f047de942b27fe215a199c0b91b6a36dc07281331f7a07c47e083331c9a0d0c429887906923efc203945f08b2124428284228693039400f802708c212dca2f8449276a126c36f928720710d0e05c80e503e23f0407e8f2902023dac09f80ff1e9a06b40798027025a50ac28788c11f7d0cce05c81f11f8204cc7de80fd1e5204047b5813f01fe3d340d68041023a03cc01380d927fe215c096942b0a1e36aa0f8c01900220574236807c826702e407e8f2902023dac09f80ff1e9a06b400f802708ce04cc7e0818d0b7e10ac42f84911c9a03640418837014504ce00c801102ba51a2098c79d0f5241d2080c0b902b203f47948041023a0064008833301de521c7e0807d1f7a050c228846f08c200d47e18fbf0a22101c09888bd104214140804131817203f479480f31081040605c81030202007c0128db51b6e108c21384910bc617947ca820906820d247da8743015e1e3c726809d15421dec55640b9823a03cc00f801900223bac01881311f860d0c0f88fc108ba02e40828f4d0bf204cc0a980ef290e01f47de84610a123efc022944527be12440c7947a82673bac05c81051e9a3dac0c385f902623f0c0f88fc108ba0d0c018811d01e6009c45d8e4d010625c4233813310524f7c6cf85ef28e904ce00c8011004e011401f8fbf1d3e12dc0728447026601f24b8c5f902623f0c0f88fc108ba0d0c775811d01e63ef4284897127bd22ee77580b9020a3d347b581870bf204c47e181f11f8211741a1811d01e6007c07588bb1f7a14249ef8045007e3efc2fb8e9e917703ac45d45f981a202e400c80110bf201f40a98f6b1f77035406c8e9f26d239322fcc079003e17e472680d126d23a7c06a8f6b1d63172c0ec45f981a2034c2fc48c188c2503a30bc52f0c9902e60f88fc106863bac07980271e5202e430b8fbd0a12230428785111b5719347df4d61898a491a460c1171082211a30bc0b91e5207c47e083431dd603cc46086171ed6141c08b88470e76211449348c1804e143c2888fbf08be12ba30bc0b902623f0c0f88fc108ba0d0c77580f3003223047df845f0c2e3934a16815f0a0e3ed43c789fa8c2f23047df845f01723ca402081311f8607c47e0845d06863bac018811d01e6009c6b08fb502be) (ReplayFast.packedGroup 6 0x475e31a87490d2649cc8d682e112ae475c14c52e9861e4ba407f9021246e0d3a974c30f1246081c03b8243279d4b7639292dca2ff095c8bf52e3843e49b41bf8377004e055409c52e1843e1e1c93d83770c4e0e043c952d58c4e1bb2967c25f20e54afe8a380cf01220f0a87bc4810d5643da95ec25d043607b295dc69b0e9e17a2957c21d03d94aae35c84a2a553120485052a38bba27e485548af89b622ba94fc6ad2537096414c5295a4b64aaa946d2d723594a0e35489150e4a1f72939c6c10d2646b431a92cea4e3093c77d526f900a1ddc3fd4ee384b2403238cc2550d5a1a3a333c1710fda1fac33486670e323b8a936c1dd24f649a6232844692031ab4243890083871b3c05f81c32139499e18a83c2a4731ae498e92390539496e010802502f943e635b825921f122261eb824f05c6403c77d88891299425e84b909ca237137c88d5257a59243f48e8519986120f2c8cc525186120f249714cab8c6a32aa927c0eb2519492e32792bea1ef1f3c87b442388b2108a924c145280927ee0a489faa47f114ca22433582b60cd26e2c0651b8948d633a93cca44f051c95451638eea458a910c5db249d40163e79004a1ff013487f49a188aa268290dc7cf28a9265e07c8996a43304fca094429845610a210cc76b0431485e36692e88ccb199491f49518cea2542430c04910c110f622d843c82e7164c0b952138b9a076a30ec48b0c3947ae0719400a38b08ac95151b58b02290a8d9c3c9242d40ce1eb90328aaf1de42ab514f8eda453a8d1c4bb220d22062378880a33f0914933519382a251728c3c5c3287545ce2359436a24b19d4996511f8cea4cd285bc69325a941fe33a93e8a0e306249eb506b872648d249dc6c9127541a61f09212a0b7090490c460f8ee2183a493c13d124d247e3b8891e857708ec15d49158daa2452486c40f1219241e1238906a0ab202c38a49a3810e50ba209c03f0825117e22f89a2a083037c9da502f8eca464a7e1c45f22e519fe33b867e9f83117c83f4fbf807641aa7dec6430c8220627ddc3fd201921fe189887e9f6b0bd48e34fa787c6467a7b5c6d526213d363c187fa895b02fc36883f9213a255c8458827056619bc2564f2988e2159274fc1dd043e42da0c0c247030126860a184070a22109c4d085469b6b056c6da42c988560b242174e4d81d602d26dbc6b50fc536d69fe944e9b5708148d9820683ef08ac2f281e303ed33263ae85fc992f039425d9136990703dc0a48193244131b60a7882c958b0484093801f28a6080481c4a8b81d2149a4b8c0e322b123a63248652818306bc06041f182ba07c409048e182122af4551858b1589231e12494029177025c04a868e91031c24820485f81d6217a43fc311005521de36b847d10eb1aac347486182a6447a211d1c5084521763c08db090ab1f3c8c347158eb6442216ec46108910b5616e868305a919c638b87150ce121363ef875b0ec62e8a422c6af23d521064ad87ec907715cc27b85b8906f0fe405f8e628c8f1f34250808921de022a0e1c64703851e76a0a91e10ae5191e43289588c3b008c01384fd02f615ca2b0c72d06f115460738527811240e2084c1090aea15ec2bc8aae895f2af464b84418b323332199c7750a76458a150c695259108663a3931283f305cc5528595151505ce2cd859918d904c621c862b11c1047607a8c8282130424567857f154904262c38581194d041e09e926c820341c4a0a8742818714bc09c40b9a1c623a42a440a39b6a36dc05c807b00ee028c79480c30a1e04047e085270ac104060518f2901fa3bac0808507020d040622a81011f7d041e09880a31e5203f477580b900ee01cc08e80f3020e3efc02282a127be3eec7b581df01463ca40838fbf0262011407e8eeb01e6047415093df1f7651bc7b541078186009c08380b900f6143c2258219017201ec01380c30a1e112c3c38646820f009c0518f29017201ec061850f0896181409880fd1dd60474079823f048a092c7d38f951f6a078c19392510231030e0618fbf01463ca401386168203028c79480b900ee01ec01381011f86117422d8fc11f7a14949384101804e028c7948055026203f477581051e9a02e4039811d01e6007c11f824504963e9c7ca8fb5064e04047e085070232212c41d8875243607e4134884d25e211647268fbd093e02c2080c0a31e52041c0848db51b6e1e6430e40c381463ca40838109017201dc03d80271b6a36dc061845508a6115c7e08fbd1f861e6492491b48187028c79480fd1dd604147a6819301463ca407e8eeb0062047402281310172030c7d382391f2a08f47da81051e9a50a442590e31f761542061c1011f6a030c74f813101463ca407e8eeb020a3d3405c8db51b6e05cc1228f95066650a40c792b51c990cce05c8173048a3e540f180c31d3e01cc00f80c705460474941884682e7030c74f80b900e6007c06480c70546129408e8fc30c16110442e88ca8203030c74f801f017201cc06382a30192129408e824304963e547e181e31101030e06184a50542028c79481051e9a0214022813101fa3bac01880b9023a03cc1998f6b28ee0354871882d00ba21b443088391172073c08081728187028c7948045026203f47758031017201dc039811d01e6030c005843b118e2314424882101aa3dac15081170a0e4aec7e042a18146))))) (q (q (q (ReplayFast.packedGroup 6 0x45ec0fd890118162c2c10d8b77017e0f8418a825907864afc3548a772552409c3f086d3173a4e4c3788c41022618ac7324dd1a2f61aa453b89b7136a1dac3f287c90e962d54a8e8b9d0226165c0f98bfb09022c2c6e884c9181620ec0bc817727260ec485590d516ee451c41b4dd196aa1a7c18a855f25b22ddc20c950d1ba217b2a8ec7e522f61e2ca8dc76307be439aa8cc6cd26b9544e1fb9250aa23310c8bd8a770ed654440fd9513173a0f2c1849518aa2b1e24a4b5513a2f6409ca88ca770ed6544aa84c6d30f0e144aa80d01f22f630cca808c4318923dac5e455018f8e175c8bd874b188629dc62487ff125254042d58b7707e230a4278876f2a221d8c5ce83cb06123a5a80fd50922f61f246218a77186630fc35485db0ec254545e483df2a1e2e7461481131ed631243b785db119e2554899950d18162ddc24390d4919f14ec278874b119e236480f850caa2b310c2ed917b0ec25444624876b073e29dc1e39515063e0c241f29519a47a2ddca6f9516a47b0fd4367825324795456a8a8b9caa2f165c5fd551594ee45ec3b0951118921dac813951396aa44bc585501fa03e24b2897c3f7225e405aa88d4ef22f5543e27b9210aa1b1b3c3f3550b917605ea9aec16907ee4d7484e5509987e21148bd43218c6a1a4c3b5874b12ae2554281890b11b217a419087928a0718d42eb876b0f861d2c4ab8955121623642818ddcaa0f190438655058da211d448b550387fa2f22a52c479294954066248c430f0636c2a7fc93d125953f6356829aa9f71b343f354f98c56183aa7ac6ad053947ee1fa91faa2f7311c2cc8a768a271dbc29d84f111be2364289917b12594cb61f980bf1d5132fe1e88cbe86671d2c6218c2918820ccc60545fd840a4cb42fe51eb847647aa9d9c3f324ad224e18b889283ff07ec35b87cd04aa524436c82f523863bfc14c829d03fe0d549d941ff83f61adc3e6876103fe1d0c18c94f4a9ef3f7c7f0878f1fa553d6346848b091a4f6401554f3816649cc0468572a9e349cc72154ef8d521ffc3ed54b1866e1d0a48cd00729622462983c31521a647c43c19306a9db1f3427b87891ed953ae01d803906a53db63b1926a9e571d8c9734ea19eda3cac0d98ea0a1cf1f7c87387e2a91f46b46e8948ea9d3039c81a52ef8f864bba12ed0ef04ba15ca7adcff923593cee7c78f3b035a3d6aa73c5db0ec2404a84bc6c10d2a425aa72c635216e538e2828790a9c3044c76f54df8f9a1b6482752ef8cca1c8c6ee910112aa4bba332c66d0cc9435636c90d4a9bb3f7c7ed85091df1029604080d301491c6636c87188883042422088e0a9b71f2c37190d4a9b305e40bb90aaa9af1f2c371904ea9ab3e3c75981b31e75534e3b19108a9a3135c217486382d2218aa5ad4b50789533e1db868e84bb13f427f825d0d1d532609494c8a99b119c21954cb87c23b8aa64c38120dd36d61a68db506a551b645d946ca98f0c541fe94c587c24622a43cf2908e2521aa61c3ff2295530636d861ea45b1dbc916892ca3871adc0fd91c288d311a421951af807a00ec3015153a746454a85cc4f1235d086e12f86d905ea3bfc89187cd07f647b416b817902ee086c85590b90e312a5e2ca8599152d52fe3c885050bcd04de09b84fb021d52f6320927aa9771e2480254b982aa43a22a1c08b01650b462a0854305a152dea3984a2a96b09641f754b390fe1d0aa58c66d0e3e0e92a56c627295952be93f92cca95b1df43af83930f710f061e283c1061e0fba212c5e508490c7612f83c507820c6c18e93b50d0212342459381009600aaa55c72b0ae54c1e0bb856f260d52a62bf8599158d407e3138419203d529e3bc861ea94b1b4447c45038f22140c85b54a380960134312487d90fa215aa50c1e70441527e35985fe8d631ac480f549d8d6217faa4dc2591f7552660b8945ca92f41d409252bd862e4af212ec26104ba00aaa4ac5f902f547263af91c8a9271a7c2f3531f89ee1d0a496c74b1259188e3c3862295c34c7c57054138e96504aa48c6e5090e1a3aa47c421216d523610f8376925b1dbc496548b80f2521e03b865ca9071a4c31a86eaa9031b0c31a8693084242dc481c9030dd551fe106947d87020ddaa3dc62721bd29ae2c08a6aa8f31f1c47888f71bba440433683aca64b11a42154185a64a0612a3bc03b006e0a5aa3ac023004e05eaa37c40f28dd46be3b791aea8e71354217546f88d610aaa36c5f9030947063b291c08a5b1aac29654698f0a278a352d3a9209909d604f86a504e902c607480b0a8c3096418783dd0785460e1ee9182a8bb13cc23c856aa8ab1b0c3775445811602ba933c25924cd4fe69fc8089053d50ee3498635216e240c376543790622412762c0e9016938e6762819d1c7150be321942b8ef218822afc3fb0abd4c46988932d085542d601190b4a85301d403c81d69c733b140c98f3e9c3738e40ce81a11c353b16762818d1da1504e3b7853b0f29501611e8220a80703ac2935401a4fe0d429fec15702714fa607681d699cb18c467253d7a4fe41ba9e7c0f10609105620a8500a79b039489b53b58e820ed42b9538185ae43c416f53358636496c1e245fd8cb617f2996d31100f611ac10285fca64b008c280531f8e960cca98ed3250c014c46301931f04094bc618a91ed09ee05e427e8941043600aa939c0890165) (ReplayFast.packedGroup 6 0x1cb4439c40328fa1e4a256c76b041a24cc05f84cf191110263b1922b067e2f8459583f70ed63144256821f081232dc84a86c7245912b612a82f50e4e1ca438c86d91ec60b62204c20d043e53e465b433f8ec6308c58281f50ec6555c19f8953104610242cd8a70867f48ac3b590f50fd6473c1f8833e88133144396895f078e12b42048bf4895b0fc41fc914b16e11026395901b02ce1204628922b12be0f1c3b587290e4e29c41ed81a318322d442cf82590d7230148eb81c3183e1c645b841f583ea102423dc59314e110260fa9564867f2dc4396914b067e3072178c76b1ba2487497b41f58b1a162c05ec763150102de21a84ac8017094c1fc922b0ed6314418f87450e4a1b4c4f1861f041a10d47658933095a02f405b82f1112a2244439847b001610240fa55658ec6308a55bc773156d55860bf925504b20a72aafc3f7075131ceaaf8aad0b3631ca915d5652ad655823f6c7ed0fd619a491554a584a65292a3cd4790ad549063e186cd08ea4902ab5c5990ebe29faab4c6c10fd9559e314893aaacb1d7c3b18c62aac703c427355618ebe3082aafc5950b322a4aaaecc210aea3112628c76518a2306aa64c58b066552361fd855f067f0cfc396872529191bfe37f868ea1ef43dc80d543b8d564352628cc510b321d9453c5315961a0fdc5e552d78a420c0228ac7450e4a237c46c851529921e52628c7630eca314265cc95712aa242c46c9314995b1a4c31a8cac99671dac96b8dd097071b0c3628b82995b1bb4a1d89250a0a236497b4cab995a32e43158cb298e332ac638555b8ec65566a9b9557984629c42c38c16aa6f54dc2cc857f14e9555603c80770cae1eea190c3211ba14c563b59314aaa7118c22555518ef61ee2aa7c4b90d1d51ae237946aaa9b1df43dc554b8ed61f9aaa4c8090fb5551e4009108a15324b490e90a899430894650554585122a2aaa1c75b0fb555060ac9056aa7f212c08c553d8d561c3426c8814aa77007c0388122a317097c8c551bf8db2095417a91bf05b14f7e07a93dea9230f345d35157a2ae257a333c3f70ccd3f1e2ed8fc6a1ab1f3c86a4f6d8f923db2212c45b0849413e3e6904ea66b098c99a52af8f9a5242296c7cd0a59470e3e491c2a0db1d548364317862e4aba8eac69f23a94a0e3ff9282a1f30f8487c45d38ba64c627fec1431ff9456e3a4915aa84300cca1054c18d561c3247bc14527bd23c623684e48cdb1dfca6043ab91e223dc6ee91010cda0eaa660c5810b2e2fe255cccc10b022ae266bcaeb0b02335aa9cc5750b1a29d2a9bcc3b0b022a02a92c0792a4954d605f8eb28a2f01140208516aa67162c600552daa5a1664a98c59514d954be2c6858914d954b66008597150154ae35791ae8c8319042ff4f058a0a3c12a94c6932a4f18d497b92eda5da548aa92c07109cd548e36186eaaa43314c31a8c60aa3f094c1d2551d8d2e5152a41c6c32905545e1e98a36aa231aa440687e0aa1b422449683332a0f167453953398d5a1b6499c55038d821baa546c7cd0bba1b7c82746a18d421a6c54651b78dae46da3dfc1430f7d07d60fa85ecaa031f1c367825311f153fe3b187de86570cac45852f78e924bdaa72c7c929c93e9e35b8fa68ccf44d48048666a9db18c449d4b818d9a4272143c6cf170109de13b82870d1d2e063668b80a9cf3b540d18ef0a9cb1b948e1548582da2cca98ac74b29c94afe00c92bea60f1ab4386510f8da6443a980c6790ae50cae44f832aa5b31b4c28952d38ce6128c23384eaa57f018c091526d80e20bfa491c30f06a603fc49144438886105a916c9552139476e012817aa37f517c14d510f8d4e541a85bc63525a642da822c6310c1937463b590da86670ccc2c08a7691af1d8c1ef91be8a1b1b0485443339ba2143446b833318521b043b58635259624b2795c3f123590cce8bd8c3306663cac46b8dd10a1a18d43498c4917922e7461494c716aa475448594fe9e571d8c4da89b718922f241ef93069ccb1d2c732433386661f1c46b8dd10a1a18d42eb874b173a30a41848e6589e248b2199c8d70a1a37446248c29066610045bb86c50c6a1a4c496930112790cce46b8c331ba21ba42d6833322f61d8c18688d71866411427e90271cc9235e3c5917b1ba21ba4619850d221e3cac46b86c10ed62e7419087e6a21f374446b86c10ed61f9428686350bc630cc374917b0f1629dc40c8fc729da2e741e5830926ba2c2a7e3c5dd0ca6380a795c76329da19d44da89b724da2f2269ecfbf06f5235e61985ab1891228634982e323aa443c77d472381125212286d17b1e563744374878b187e4afc7e3917b1866409c5ce830914ee0f2c08987c70ec207ec35b87c90e961e2c3c194970b5630a418084f10a761dbc69e87231062228446b832d23b61432795cf2b257f30cc6e886e922f61e2c4da89b714ee30fc5e485db0ec21abca878c29060214ec3b7926d173a044c95f8c491032233c7848955272654348f68b76a57f2f244db89b50f06540c98494e6a4db4c541ef93071031407e06e8df09e570e7c8bd8c3f1e560f944224f2ba2f63744374878b1e563f1e40c91649e5729dc2ed8c3322f653b43b08f2b09fa545c8bd91090fea3996614853b0f160c045aa8c331ba21ba42d6833324da2ddc17e8b0b05c60fcc7e34dd1a03e54046199511188629dc5e48dd12a2e)) (q (ReplayFast.packedGroup 6 0x1684199858b24560cfc00585a106661d8c2d6858d15390d2e915833f0696162c199800b0b420d2c19f859914e90d2e1a585148c4b3bd42858fd88a2b1d8c72483a124560cfc199875f0a1e0c0429d84f10ede002c0ed8f8f0fea145447f85c08697002c535874518a248ac19f83a10a760d2c3b187250b422cdc66992d9111a234c49983f1100e168436a930d08022fac5c582530da202fc159820d09b2189463e8435227129ae915833f00161d8c53583330b4230ea535cc5124560cfc1d0853b0ede1d8ca94858d15c904c63648130948f18d43158c5493ff3a9479881b31eed23ce0218ca0874323cc1d047218f8e1c82479c00b24560cfc47983330b4a002c915833f11e60ccc2d089e38afe309a1d0c00b24560cfc47983330b4a0e82499c8071b6123ce3b188f313c624cc61749e39266002c3b185ab187524ce2c5833e9257071c53a48f38aea0cfa45bc5790b262a8a459c4f502e215aa448d0fd12bd1c860b88479294a22cc479892b0e4215aa1a5c76f08721b241a5433f8ec6308c19f800b0b4229c42c98c188c371dbc830400b8016186c612487388ca112240fc6ad1f6919a624084a309b6149a30dc00b103e1d8c66b87630016207c575922b0c361634199461b98a21d8c334800b103e33ac349861b245616742cf8cc7191e4bb4496481f8b32207a334c6690b2a17ac334922b09b2532240fc00b15051d961e98a828c37186c0058c248c37186c2f585950cd1186e30d8669001652a4612461b98a248ac315800b18b61c94313861b0c3e1b4c3b2461b8c361d96915800b0eca54823f2c76f22cd186e24087250c4e278c39386ab0c361b4c3b2845f0ebe1d8c39584dd0d56120480d84a30a4e09eca9e46698ec6002c63345eb8ec630043b18a95001617ac9158669150a16840b946698b16168419945eb952e31da281c59912cd10261e3895e87431d8c617434b8c56458219fc7632aad0c2e2c988e0850f507442c41f58a7e0cca05ec30b103d002e1d0922b067e31443b1866918be0e8491581f5067e0ccc3b5800b017a43d43f386cf050e16045218763291a2b7a143c6cd0ec60a1ca468cd30b3e322a143c6cf050e167c5c540bd92aa23644ab89111216002c1d0922b067e1dac62887630e8a1cb439587250fca02f42cb85030c5610248a794f90f2252fc1c0820d0a0a1a7c1bd85eb24fe07bc1a583dd07622d9480d8b608a070cfc4aa87632a6e0cfc1d0922b03ea0ccc3b187250a064b6462c40bd874202f23f2c763067e159ca9b400b8742002c19f87630fca29ac5f547e58742002c3b1922b03ea0cfc199876b18a21c942cf859d17b62f9c36694fb0a7613c4098895525b22fc2334ccb91ba112b634d876b09590e8619f83a10cd2166453d4669a456314434d876b0e8a12b631590f512ae255448588d9297d102687a889112a902de36994690c3e083405b43a1867e48ac3b58c51001607d4199876307420fc43f5859919722554a9b922b0ec61cac3928409179e1b4c2ce85131789102653e896712d654b436990f687430cfc915876b0afe002c0fa833318a21cb41d0894912aa257c3f383c70d9a1b3c204859f16de452c5e04409978e52345ba43a1867e48ac3b581f506661d8c25685992a0e54da005d22b0ed631443a2872d00160e8434d895f13fe08644a489430d8e23647fc87eb07e20fdc57792e1161d0e863b1922b067e002c1d088df073e1dac3f28669080610240ee843522ce21cc58a8c2f1876433c45b86cd182121ce915876b067e1d8c0fa83330742237c3f2839f0cd2100c20481dd086a459c281c59d185d10263b1922b03ea0cfc199800b07422364281876b18a21fac4a9900710e618ac4968b15185e44d420448738ec63162334c763245607d419f833300160e843b5866910e624cc25688910b3a3312499d22b0ed61d8c4488b45116e334a448c8d9212a48ac628872d0e4a53e4a3f914e90e748ac3b587630cd2002c1d088d910e6140c84e8953200e2c545bd8253075205a45404873a4561dac3a2872d25c119a63b1922b067e002c1d088d90a061dac39687250cd21b1c36791e9095a254c80383a910e62cc45788e9f168921ce363922b0ed61d8c3a2872d02d221cc9708ade90e71b3c52343a18a0625548f4400b80160e841e895168a070fdc58a43a18ec6002c5ae83cf1501002e9158c510ec6002c1d08b1518be0fdc96f44ada45614ec278851487431d8c0058b1507ee48ac0fa833f06661dac5408169074110262ce8c3a87432a0439495372a5a068ca6f859f16f6070c608400b84d248ac19f876b18a2175c3b187290d3615fc1e983a10dd210243f5859512ae255448588d9145254dc53694df2a1a290c313862b0c7254040058a7a88130fdc51443a187a60cfc9158c5108120e841fb8b110a063742204c33f24561dac62887eb197229f219fd22b0ed63144204833f095a102419f83d314e10cfe19f8bc2895b257c4a18ff90fd60fdc5824409867e1d8c5958be108121d8c91583f716c61dac3f58953200e405c55744098ec62cac19f8be107ee48ac628840925be32ea204c76324560cfc5f08b2b03ea329c3b58c5108122e1c8e9895511b212b44488cb70c5648ac3b587e50e8a1cb4392887291231d8c91581f5194e2cac19f8be108122e1c256876b23a6255446c872513c6189c3b587e50e8a) (q (ReplayFast.packedGroup 6 0x242c3a7869b07ae07cc6cc85ed065e1424612417382e62a5c55850e1a1c244962ed8c530bba444662d862b18c943864e989cf05d21c2c857d12101e20e5281ec7310e7e17742f0837905764912816d3771ae13dbe343867505360bd42014ce99b3609b46844ce7864e489a646c6bf0d863232179c3fb07c90ba617485c905e50ba61748c610bb60bcc40b881903f60e4c9f387ad18a633a45af88db91b62e9a656cd310a1236e246dc1f31b350bce1748c6119d2380c2ed85dd08de4542174c7310e7e176c2ee872905d2194c99882f30f6e40b4238837b11b650e250dcd9d1b8209b468549059b3a373c1938d4291b7176c2ee86530e621ca42e187b68bcf176c2ee807500e6195a179c2e90bb6178417981fb0ec61774998862718c2314c62d86930d7e179c4818c2503f62d7c2ed8c530cea1ca4342873f23aa41b45d38c0306a2128c31bc12101d64dfa2f3c5db05d2177ca4442f38b92205a174cc610e621ca417487b50c6d0ba663082f31ede177450d903d19ca339c6e68d9b1bf632b46df8c25029e08bc67386930eaa141462d8b5f18ca179c3b682e903e61504482942111b642ba656c2e10bba318450d8ce518b6319435f876d195a309281eca1b0b8a2062672c5db18a5286e63082f319ca1cc4394878b0f72202c50d8ce98bb61774629862918b5286e50d8d2519d2076c6c3501796fa0b8c5af4ce9807e37341798d9b045e00cc06a814b083f176c20f8c52943737341798d9b045e00cc7b785db143636fc9028d870296037462989d1083f30948418451083e4d946f64a1b94360bf2673c6350c5233a2672c5db0bba40f44098e031b3a4e446f785e519ca339a7b7c7310e5207ec80b81fb1ede3182179cc610bb61784179820b03f63dbc81ec7310e52405e89c87b49edf204c31bc5db0bba314c62d86291f8d153639f873106ee0ec4047901708050bce01d899d0e7e176c2f08729222244a41a786370482081c0fd8f6f02a240f4179807d0e621ca48c99125102e204c2a687b8a07b1cc439f85dd0bc2088420183769edf1cc4343873f0cea17742f090e094371cc439f82c1057a0dda31bc73f0e5244a41a791110d0e176c33a863702b245847df903d053918de39f872922520d3c18f8c610d0e176c33a85df24fe49140258fbf047248d414e86371436127c21846378bb63dbc6298a830c6e4faa50dc5db0bba314c62d89d1139a30943148dcd1b7e361c6f6814b01ba107c50d5129a252452e2ed85e1050645061208206a2531cc439491290f6a0d1c8888c610bb617848a0820703f6452a8b0c7310e7e0ddc1bd81530cfa1a1c20192b105b1452e39f85db0e52314c6328c670c6a1f028a0c7310e521ed439f85db00e601dc11c820106ee075c201901718a6319454189a30c6a361c9a48d08a25344a42e48818a2531cc439f85db0bc21ca43dc912903f6202c1038fbf06f601dc03d9438a2531cc43949138a2233184398873f0bb6178488883dd068e081c7df807300ee09041bb81d707f60ec48945139902e17143dc512996fa2d7c54182e31c71444688891258e621ca43da85db1c06548463251118e52465c39f8687078603fc39893f10cea1ca43f18812a1fb449482650f783e63672870d0632489432e3169082a16f1edc23890c0a0c304149f7502d8e62176c2ee87290ca608fc3db901d88e2195a6f3cd251bce0aa46df50178cfa1a1c10b82d89ff7512c7ecc46d09d5228612788a09f6b11bc3894f778cf61a0c3864f679ece3d240ca8e429ecf06340d08e3099af335c76f81a11c45335e0ce8cd69e6330f4541858718cd3a7e236911b0ac939962369110993f1b0434a821891c3201c31a923112910c2e185810911c2163464f4db59ece390c1368f7099d70ccc6224cd7834e390a663ccc514e2324e6498c18998b54e453b858118652d4e5ba82e316a532eea5a83be843b00a410e844899430fbc2af497f92fe0f544d24c8f8d66190c6644c8b936626be4d78c898b02259a63ec1f50f293156449901c98a3193c328807c984f1dec2b24bf180ce018c2ae4beb88ea485a5f3c6cd2a952f868948f9097b71d6c97d4bc5a32644f25c5d0ab0f9a002c3a184fd25fe00aa0e1c3f903852e1e4d789b100f92e0605780b50d5a022a5b2cc4503ea2c925b1c6b70fc52d861e7918c968b05548f04b318796199a473c8e70a952bc61e8825107ea1c3e367870e953b1adc1f08259241a1f8a535d0cb215a183a4e3c461089523563ff892891a7002c3e68685091a52ca426c3c707922132446c253056240b47fd46718ce22e02389c5dd0bb61962387c8d50e1e1c4c91d470fa13a1c3c46a48078d2a1f52195c30923a20f343a9832a8ec70914103475f8636098c1e246d19e6606cc75345eba0560de228bc7d923421bb228ac7712625106e3ac811306590e86092939324150d2e1ee9461061e47049e09140867f022401541e58f9a4c7a0b7c3f7213903ee005803b00720d4205ecdb500170cfc1a5857f245631443b18515001618d462f400b8a2a0d2c915833f0742002c62887630e8a0c7c278853b0ede1e4449a88c90a2e24f448589372176175c3e28e65138e2c5462f8693216e15d487085e908360ccc07d81e5017a51742d38c10817b05bc0b880bc8a2b0d2c19f857d0bd648ac19f834b09b215d4199434b8696556c915833f0016) (ReplayFast.packedGroup 6 0x1d968168d868bdb32b46de42e9a756357a0b0c5db0bba11bc9d6413785d219d409b87292a9205821cbd45120710d062f6829f8332062469541738bb617848a04161826e07ec2ed85e118ca1774629911102c205cc3b18b5f05d21cc439f87051f6a092c11f837b21c243dc5d341738bba316c3b685db18a61d2409b81fb16be1a7c174867d0cea36fc386880d18920a7c0b985350f2224f448585e904da342429390ef150615ec61e4173826e0ba440681731bf50a7e2ed85e100e603ac1038ce882c305842ee85db18a6444409b86750e520a7c3ed89cf13a62a0c2e9935a853f0ba438581610bba176c62991111bf6319409b81fb16be273c4e982e90cea1ca43ee937d2296091c6cd81f3174e0e4488d817383ea30920b0c5db026e177433a872927c61f6a09bc161053e04dc4e789d305d20e5c6288c6709c213740b9429f82c204dc138c24b1f6904de633829f02c204dc2ed8c5316be09c499f88da84e3177462d85db18a60a7c138816107021cfc2f0872907260e3c632820706a6453c1e39156853f04dc1388d41053e2a0c1a083dd0352376a1a0c1611506273c09b90fd26550a7e1388161070204dc39f85db0bba1ca46298c5b053e0e4c632914f127a24dc48588232576257c0f783c706a50a7e5ea813729220fa46ed427182c209c409b833d267e366c2ed8c53174e07cc5af943f1ad62c5c87e902b1b0e06b46aa4271826e1a1c39f8ddb053e09c49b383c318ce52445ea4271826e058499f8d9b1bb61a1c33a8270853f04dc6ed81610d0e19d41a08c671b361d94138cd09053e09c45af476593a61a1c39f8bb107861d945ea46cb80ea135c057462da6de350a216c675002a42ba20eccf51aea09b46b841cb840e0cec14e4161962e2744922873f0e620de454181cb0e521b2c1a88161083a10b44ce813705d218b41f58bd508063dbc0b482cd176228366a38d11036635624e8c1cb0e7e1ca4a0086ca939b08fc11048619aba357c1368cf28d97273c0e58161083a10b44ce81370d0e19d45d383e907de0a6c58b862d20564cf43658bab020a4cca365c18d150518b6398873f0bba17841bc924507620fec110823f1b0e35540d68d6a8a9b230c4a4900e885b1cfc2ed8729069a314c8658c66883b072c81e841d0e521cfc1a6902b06462e9a20ed03d039604dc174841d085a0f74815854d174d17b63658d2c8a9b1c249b5452388e21c4a216c2e9083a072c743441f847642f220ed03d03961cfc394940107dd05860b0903d02a64fa20b0d213133a0ba4398873f01de05849cf837a82c319d433e870d08de1cc42ed85dd0e52107411f81610f6e196220ec67d0bb619d42ee870d08de03bc11f924b0cb10cbe6d98d9104da33f20e5c99d026e0ba40e5832f27a64dc401d841c865f00ec4ce82e90e621cfc2ed85e10e520cbc1a7841f207a090407e820721560bd485e83770806434c798441f8e7e0cbc0e581ef0076267409b82e90d0e176c2f0841d0ec6091491a83c30bb6314c6338bd52576230c4a4876512bd107633e85db0cea177c6e6870d1b7e54f440a84df046610b42de841f0b9e314c4e889cd180637b46c38dfb266e10740a6901e883f19f433a85d50e1910265418387984a160461e432f868e04dc39f85db0e52314c3e08c6683970ba4176841103950bb639887290f721c143db41cb85d204dc0e5878b133a1cc439482ed1b9a1ed40a5870b1b7e27444e6823301ba107a176c1ef0bb617849b887090ec6314c63392bb11862524204846d0e7e1ca41a7815d0a45072e3c5803b133a1ba42ed85e11b0e35dc9b887090ca21d8c18f8d7504d208cc17685ed054642f4922413785d21cc4394862718ce0cbc892878b0f721ed44078ce50e16284409b846d05d21ba4398873f0bb617742f08c5b0c5e0e1c1038fbf00e6072a1c3c03b133a17742f082690a9a0c7c10085ed248a088415192d105db35dc6ba838720ee0bb22f6c46d02ae218403e8d771aea03448ce83868a9b11b4398873f0bb617841048355223e072e03b837b0a4a077c50641378e62189c39487b908da0ba43da870b0dd21cfc2ed85dd0bc204dc104820b06aa088c134837b0a4a316c4e889cd0c5a072c0a5938b0a9904de0f787310c4e1ca43dc846d05d21ed4385874f0d36203c3c5873f22720d3c1e3895f1296242c2f6803508b604da2a6cdbb0c1636820e5cda30c16372209bc73f0e520d3c2ee8c5b189218bc09b89d105d21ba41348a830396072488e938b1b6504de01d87310e7e176c2f082071f7e01dc1bd854d284604dc2ae454d8e621cfc1bd899d0bc2177c2a68105005544e6236899d0e621cfc2ed815d068e148c7df837b225314848c9452380761a1c33a829d0402148a865c6870cea0a645d38a9716bd284650887310c4e0cbc39491250f720ba43da880f25a1284617487310e52189c19791250f6a1c2c67287b90f1617749a693c5142240b411b814b2252037462d89d1219544a66c785e51b7144562ed85e10076090488a82068a4b17742ef85250895438639f872928013a1e398873f05ea0bdc14490bd1ede0dda197c5dd19ca0cbc8884a9787ae3a1a197cce50c4e19d4174867d21c21c34633868727ce0e4c40787af174e0cbc4af900f078e0a645af432f85d2274c4e78393174e4f9c1c0832f16be447c1ca84d724990cbe4a4889f1296)))) (q (q (ReplayFast.packedGroup 6 0x11546f788f30e1609a417e400380ae044439f872906a236546e381471b72000c00294031a050016018826d014249944c4800500b220a2001c1fb149e162c52f400180ae04442ed85e120ee36e4000820b06aa09a488f8da705d60a8c15391591a3d000602b81111b8e051c018873f0bb61784394834f070a489c45480f30002000c07a90e3121235442928d031bda02841348762822b015c08a8dc68183015c6e3886b10da225c0608d9504260c7c0b0421380ae371c08890771b7208cc0a380310bb617742f085df26e2082c1aa82091bda09a46d3807b24fa0bac6f482a7089212dc68f416180ae371c08880c11b2a41dc6dc823310d60456453901e818321ac45381470c2902060db822480af37bc0408d7f033a29c42ed8a790bba29ec81d80571bda29dc314862b0b1629f453f88091501015e2de80571b7202046bf80dd033a051470580310bba40ec2e78ded046a33946f8408181de020202bc0f100ae0674870408182be432a02bc1611bda030402b884902221cfc2ed85e10e52020468180370112416caa28d951ba60d4c19482131afe051408a80f301ea42ac0248d50842719d4aa287290fc6057c8748a5912c610b2040c0f10102036487040818182015c6cf821301420204112cc971a3d02e616880b8842709a417d40c180ae367c6b380c11a06063c1128db9085205841098dec8853015c6b380c11a06063c07b8849022a052409e8deb230e3542109c0571b3e359c0608d03031e08946dc84291afe057c109814908a237aa112c0db044a4f52109c4291afe0c7c99f8d950c4e084c077815f1ace0304681818f1c16015c6cf80310d0e19d412390e90f1610dc0698d1f008e174c0fd842d060647b474c442d8e1610b22e9c15f14221c2c7a284518ba241ea21bc23127aa09a40f98a110dd218fa109c4291afe03bc6b380c11a06063c02b8d9f00aa4f5413482251b72091c10944299ace030468180571b3e41c413482251b720bee12380f104270c143858dee8183359c07b8e0b00ae212417d8d7f275e051408a831f267e365410980c1045a08c421b42138852083c6f68525042510a607580371bd6339407684551bda05546f4824b20910bee0758057109240d42e88c831bd503060758d6701ee015c4248d7f275e051408a831f267e36541948dd3018236e4123828905f647b41f240c19afe05146b3803101ba20b442193691a3e030415382a91b4e0d6c6f1436381ce4132112c5db0bc209a413692371b2908560af93e880af19f4343885300ae08f41b0835b215e42f46a88de3196a0b6c0dd90f6842717742ef845101da083c6f68457270637a2107c24b0f623ed2076c4510e621cfc39b85dd0e5237ac22a9385202d015e6d380ed06ba378c43d85db0bba083c02b8145029235fc6f58363284637a400f82131bda1ec42389442842710a43058d1f042a038494e420f86ba378c43d80310bb6178411288330ba637b429290a5041e078c6ca803b267e090c103833b2306374c1098d1f01ae034c7584213809217742ef90611ace0e8c5e6860b1bd21314297844e841f4ae4109820f1a3e182c15180cd098a37a22e9c22506ba378c0aa804310f6092c87e8d9503c64ae41078d1f05460a940638db9001e021ca288d0308a2174c41450fd84964f9c7da4eb19a06416c6dc4833844e08ac21bcdb9106637b2112c1550092176c2ee8075086e0894113822b1b2a36e46f6911522a110de068807506ba378c021887b0bb6177441485251bda510c9f38d9503c64ae40728d1e81db369c021887b10a600c4398873f0e6e17743948d5106fe04f407a8cb5025e143c0768db9044e4444758807501a2039487f88291a3e37a4153843724493ac687e8eb11a3e06cc6bf5111827a03d4097850f0e621cfc39b85dd0e5201e40b190ff1bd649d46f450fd9d6235fc0d690f7992e359a076c0ed1a3e038c16091591ace06b4870d04d1afd03b60d98d7f02be03b4865c1df216f17346f750af848e0d6c85e8361057a378c6a88d1f037e32d2852c043045620a2705c0430082369c1b08d509067176c2ee8def0f5a4f8a2e9c0d31a3e011c46341739bde05cc0a5814f1afe174c6f541738702083492290af106600e41148043009203f4855807f214a42dc6bf81731b2a4f140f1914c82e7176c2f0905b1a0600bc7058172a16f20cc0a893e8a14b083439f873107020ddc419815101a242942f78d7ea15f176c2ee84511bde067c6f68ce508ae03c438585cf209637a2419c38120ee20ca852c0d501b2347c68182c1010e0344063452588a2339422b85251bd141de39f872922960d3c9e948339a72051c1148d9503c60c9c107883311460e1280fc147070909261c0820d025249120cfc2490e0e195a0b9d14b02e6374c134819f0141405e87f8de89edf035406e8d189e6326e48ea898a9d0f08fc7da4dcd8c564e6a6b5cd6b035a06bc6874dc9808e012c16f4dbf8dda42944034daf878a0faa6cdc7310bb6177439490b70f69364603b81d69ad735240dc8d129abb00e42f085df011e03fc0154d47976201842934cfda02e3182674cd811ae6182c6c34b5f96be380a672c45b08ba37aa656c5dd0bbe112c2d48448975743bc6a245098bca36642848d2e96bf36bc3058df69423091c9e749d3a6da34b24e8c33d26a124de2f28d9891b7380c6f785e51b39) (ReplayFast.packedGroup 6 0x17842ed905b1a2a179401b80d10bba11b48c389891a2e182c50a89709313012c4b84975896a22a24b8c1812079258e25b88a891e7021c23884bb21e122a62ee85df05b9031e16080c6914f11bc08a443b880e10ea238c47126d23dba44bc19d031a34c45d88d5e8397088c11a82370462072c6d940058bb6177400242258bb6177411240058e0a001244ac70509d5220622b90e290db176c2f08dad20b638ca0e5c6870bb619d42f08d8f03964cfa42dcdfb04623662021c04306c2354a000d3910001195e2ed85dd0cae1c4a421c4dd0bcd195e1768656907b19f434385dd0bc208f4110905906b603c48ba4833954e446456b463795422aa421c8a988c2b06340ce8d2a8ba7067469f45498bb6177431a8631142914960c681a31ac511c606e80d919f51146288882e808701140218da8889f052c6e544379bf64fdc6fa442d8e16206a214c73f0e620de21c2c9e31571067e2ed85dd033d0bee1a39370849305640794213827a4f7a08ac5db0bba0452096c45518d9045638490c0822335640ca8cf481e7172c86e40ed82a6478205cc049020a0162002c7ab0ca5000e69681a719e9000600080050b8a37ba000c005000234e400180ff1ace02e40c68114817337ac0008d3924fe3544088800301fe359c079801f01da001405c81158b9635fa088c50f0a22044205cc249028600142de85dd025a265c42d80d101ba03644668db91a061524057878b09b2220417d40038e7a000469c927f01da35446f580050b7a1a149528121024a35fc03c8249270a03046f485110006359c2b980f9031a2acc3df857d0afe2a1c55c85c929a5000e6f580011a7249fc6a8812100f24e140608de90a22056c6e38003254a35fc12480ed0286010400285bd022a084c68f8aa112ea035405c42fba67637b20b9c7310e7a012402685328143326c6708cb70aea334a04dc047236100160b980a10136000469c86850e7a17742b981151a3e00fc0ed8d7f01aa00142df8deb1bde2974a1e87ab0f5e37a46a88ded1b8e04fc1248457046e0bec5d8804b12f6182c6d342fb9a0600bc872400583b635fc0008d3901361cf43428573022a347c0b98a31036600120b9c09b000234e4342873d0ae605cc109c0011a72068c0d08dd31a0650fc4ce8bb08143084c6f480a1008e000469c8d5d21de026a109c09b08c232b2050c2fb1afe347c04d80011a7202842d491931aa206cc1098deb0b7e2d92109c15d08da158a050c2130b7210d40008d390e621cf4050853308da4f4217dc00102c234e2168cbcd17ca10e45ec4213842637ba124c0011a7206b40d98d67022a347a109c09b0b5617740008d39232635443fa8de303b635fc0da8b0f013616ac2d687f51bc6000469c91931aa2076c6bf81b5160e17742ef844f1bd2084c0008d39232635442ed8511087237ac58e815d0ac618ac2388dec84272d0c5978439163d026e0008d3902e637bc17d82490136084c62287fd0211084e6f782490136176c2ee857b0af216fc6f582d10ffa200c3d58ad715be084c57242d1849237bc3fa82fb01361cc42ed85dd05a22b7456a89151b9a194c6f642fb8bb617743c58def044a37bc124809b000234e46f683851bd633943c78dc71c164ee46ca93c504620bec3fa8de3000234e4374870b02c236e46bf80dd029a4e2c8a1826904da0aa468189a31a3d0e1623680011a721e2c9e842fb8f164cec2bd82fa849309246f742fb8bb6177466c424984921e2c40c82fb0e0a37ba17dc2490136176c2ee8ded05f60e1466f857915ae18ac56f43858bb617742bd858719c218ac66e42fb9bda092404d80011a721a142ed86750bba0bec68184a302c235fc0d0833f0aee336a19fc5db0bba2a3a17dc1fb05d7393426485b6849309246f742d1988a15e42bd8ae68493092416888090212026a168d55d0135092612488191bdd092612481370bb617749b04249849237b404d85db0bba15ec61f8c410c52310a124cdef0f561eb46f58dc7029e4cc42f39355000234e401c85db0bba11bc82588c7000613ac32b8de91b7212ec122804508aa347c9e280d7210508963828652842718a46f6409b800234e404d8abd042607ec0ed8d7f031a06846b38d471a05084e257809b8616000469c81fb03b635fc2df8deb02ba026c31b8d02839b4efc81c409b83b635fc33a8685013606842518a890b122a8a0b9cd7f02c3056486e4115808e3572088cde9018317742ef89c68143000493f8d38800b49fc6a84001800200140ce8d7e80b317842ef8037067d015e11d82bd217900060008d6701ee015c6e38059063e028202cc0570002359c07b8dc700b2028600192268103020c06d80a080b300046b380571b8e000c0a3811100621cc439e873f0e6e176c2ee85e10bbe1ca419383251b2a374c01d907704124dc400d820b06aa0a3c6dc807b1bda09a46d38d0301b6010c9ea8839105a49f42928de926f24232000c0011afe001685b81da8003000406a82248003015c6e380030bb61784000831f064e0c946ca8dd30076006c1058355051e09a46d38d03000a028403f90ab020a09246a84005907220f444c82128007176c2ee8223046e08cc6f68db90e124d62000c0571b8e051c06081cd0102378c0ea80310bba17842ef8115107222540008d9500060aec6d38173054625c468f81b31aa250f430b8deb1bd2)) (q (ReplayFast.packedGroup 6 0x1a401b803d00de20ca43dc4ad10fa01a401b8013007601bc12a9123138221ec4dc898f13561ae491c829b078e0b844ee89c90f9207ec82a92b309d5277634986c112be252c47586ee90f700ec01e887a93131df493d81dd043e1ec4931837a8427010410944ad896e279c43e89c7138a1d1c4c484ad12863fe46e88be713c6189c93d8a2113d213242ca89dc93c721f44e389c50ed626244a488d91296242c4f3874713c6538ca4949e790fa26244a18ff921ea26244a18ff914be279ca5e89bc93cf271443e898912863fe46e88a590c4e2f9c4a488d913e6284c4f3892d219e28024c4c9c713c61a8c4e287470faa0f1c2af81331311297e43e89c51ba2270252cc03b007a49ec5108a13142f1a9c2ff49e39316448c4e0825510fa271c4e286c10d2a278c9ec83c70431278e25b89c70d7216544d549db8d821a5498949c79392265e4c789ab19161ad401b803d132d2666099899a932f1204251498f80de263c035806d00d22e1a4c7c59712cd262680787d507a226624b8c0412275249e8f68315219e087c3c38940906720cc25149178bae3812479c6910d361a548d78a1691973d0c8fc8f2090fb273c035806900da01bc5c38c891366259c2d0858d136921ee3ae9190906711f4275481d887242422f6cf070a163faa25bc06b00d201b40378b86895f0c3407d44718d361a8c4c744258b5605f220fc5d7122e220c77d43739012550a1a4c80b2a850c2e3c4800b061a0792108c7612a5504ce005830d29d5045602580490e821ccc1bf41098096011c346868105bd02ee2f28133084902b60728461096e139a04ec07700e617ba04dcb7d00b30fdc5b54057a41e002ca274055835a04fc4ed40538f921f3c1f4405199d62a92004c00900a20dbc0ed8d4880a30dbc4c480098012172c0ed8008809f0c2c006c109095d00261b7800900a2015c6ac80f9001a1f440278d7501ae4da4689404f8e7a1a1400f85731ab2000420c85db0bc2416c45380ad0eca35e40cb8832801b0dbc6ac8009006e03442ed85e100aa344c06b80851aea416c4538d71009e003402680c108c225c431e404f8bc2176c82d80010832229c3b28d5900aa35ac01b867d0bbe012c20f802b23da2bf451983d302da35e459a82890c8e3932006c00106de36042038d87009e014c01a8d7319d2078c006881d117e21ec21e80bb0421015e004836f000210642ed85dd0bc2015c02c80550096013468980d71aea416c453876519d2285202bc36f0012176c2f080ff192e344c06b8d7520b60004696850b0832176caa288a71af21d940d48aa680a3002406880510a4e07ec1b7800108321cfc2ed872900ae03fc696850b013632c455781a91af20a3c3b2820f06a24cf45d9405786de177402c805500ce012c0268a271a2633a406b81151ae90146004836f00a2014c06880010832176c33a85e10e52356407c809d00aa344c6b580d71aea416c4538d710eca015c0fd87db0e160bf418282a3047635cc095887d0691027600480d10d0a1cf400f903903f615ccaac409b8002361431e8505018232542888d8080af35646b585db1681015601b85e10bbe026a004c47101b623cc493863d018200246dd8d4d01b636f4288836f1aea03449e480db01a634640688001083234c42f68aa1031e02746af912b094a44da004d03d11e611c4069836f01a2002402b90351a25002681e88a7124e18f406088f306de014402a805301a200044cb90351b0a35cc6748d81080e144421f837311960024a0d4997a07a23cc1b780d1206a352231ec7310e7a18f4299492791e6034463a892692c712ec940492788da23cc23880db01a60dbc0688d131aea12ec275870b1b1123ce2e187310e7a23cc29985a3115123ce238836f0182249c4b188f31313172c6a449638b963612493c0010832244e3428675094523ce2de80db01a60dbc02880550002176c2ee85cb1a2635d46c088a700ae101c2888ce9087e31e466188c50842238c2a2463d88c24e12238c36f19ea0e8e2e581da86df015400080d901aa11c431e8ced114e015c6848cf912c63414203860b074633c464b8cf301f206b41b788f3087e4a5c77248f392c6341428785111a0e170c3c7c46d25890dbe31e80d9074633c402a80d519da11c402b8cf9114e34244b18d050c16325c67981ad0f1e0004203804701a233bc1b785111a0e11b44b8436f86de249a1d1c0d90c7a11c44538d0901aa33b402b8cf912c63414305878f008e41841d1478f8002176c2ee803b1226284a1d1c63d01b211c406a8ced00ae33e44538d0912c6341430586870e7e177467988f319fe0f0c5e683a30f1d244e2f28cf691e718f406c847101aa33b402b8cf9114e34244b18d050c1600042ed85dd229633dc2f28c4a8f1f340416091a28c7b178423885db20b6035400087310bba1ca445388f31a4a34542f289751312348c31e82bb1a3a244c05c83611a221ee468d81b10f1e2cfa489cd1d1a463484398873d0bb6343c2998511036a2cb231ec0d511e626244ba8d21000211c44538d250bc2176c82d8d150bca015402980d10e6217743948d170c16265c4e38ce30c7a1ecc489870b10e2284413481f6938f091c33e86870f16349c3858a11060607ec16f84011025265e6918d250e62176c2ee87290f72346c3c78ce29313035447989751a42000423888a71a4a) (q (ReplayFast.packedGroup 6 0x1cc32d44af8ede1b0c21c8631095b183448784a688e30dd48e683788577003c46387090ca909ae3b5877119a107a63a38753218d06065178b230b322cda02bc15d00ad04ce349876f0a7a549a07dc4a50b92138a061c699049e0b8c139406f9df20664728406d8d72096c054829a80d725948724069a0f2075201ec6b7052e0a740f482088077003c07888c703021ed201bc6a70c963322009c37905760dea008c00f00922142007c011095e003c4d380130e3624bc01e40138702004c0088133078e27144e380370e9e00ec47089c08077271c035806900da01bc01d89b50b162e1a01dc0fb139e00ec4e3403d802204cc1e3800f134e12b44c88253138e00dc44883a48077168426c89b30b0626aa01bc00f134e004401e8037205e26e201bc011007600f401b9299137100de4c5803700223a544e383d113ba271c008800b13722714353874713821f5436282e304d6252a01cc5a7088d00de4e38011007600f4348929908e1003e07d89cf002212b40058039007640841ee8df900d2003c2b4899112ce26bc4d985ad019626b44c08037017e030a01bc01100d201ac0058039007640840eb8569095a0f746fc8037002915a61fe80110f06002c01c803b20420f744e384ad1322262c4b382e3138224cc2b440c3807200dc70681991cc1005671a81a71da1004e74a8011932e272400889ab002a262c25689911336004c31389e7018622244dc4013802627044ee80111336265c36289c913561d4c34a801513160f5c1718dbe802b12b4034806d00260c0c4cb89e30029180633987fa85571a5c15482ab2a3a5414490401180d201bc00980110922139a20fc2e324e10046008841e8187004c4e04011802627044e38011133612b44c8869507e2495c1fe89a6802316bc4e386e10f06169c3fd85ad018600422a6c1b7037e3c6a061c99b0026265c256803b007a27044c88981103626cc34a93b30f5a1e8c2c189a70c0226ac4f189b91112262a008c783002201ac09c899b002612b41bc872d062a23cc4c889812766269a00ac3e928ed004e4cd80fb139e01b40358015073a12b40348011002600ec01e806f138e1d4c4c889c50186189c2a689b90d4e19043018b87044226f4392872d0eda1fbc1bd8377134e04e41f885a523a207d4456454d8186189c2f1897f134e4c3438386fd0c12262c2a68f308c1300dc01d86088187030c44189a681871e0c36a806b002226644de861f07fa0c540618378933312b4009806d0c0a08843f74883910626e44bfc69b095a264492b892f895a26441f98980910700ec01e8a168fdf1e0c1fe89d4802b265c4e487ef132e03ec4e789ab100600523f4c95d0c8a1df4401934711091c3e9a083e4883f03ec4e7427580164b9a108c6a90daa1c3207dc7c3095a01a401d806d13ba1b3c07d8a13060609d44e0841f07ea269c74a90b11316093c1718210883f277407d8a1304ea270436787c30e1e262c12782e31d2a084610889b9095a01a403683030076266c0f98f9b083e3e541ea8966883f0f1c3ec841e8e1f277407d8a13138212b4034806d060600ec4f494772162266c1e389a7092e12de880895b2ad109d64e2876b04ea255c47584ad00d201b407d8303142608444ee86cf007627044dc86930c6a1bb4171898b13d251dc858899b134e0f1c24a427593ba474c4c0426b91d600ec01e91af0c021a4496a40fb896e272413a870f00d600e401b803b00da03ec1e3826b04de04cc4f98e1513360e741928e4681f703ec4069363136903ee387821113721a7c35487c904ea0b844ee824f04d21b3c2568037001e004c01d8a1b1106266c09983df04ce269c1fa87e9248624d42398e95061a1a3c4e280fb0da60e048a789bc910708444dc870f00d601a401c803b00da01bc0f98ee712ce044c5c342758e1e09d41e38883042204cc4f9892f04d212b40358039007601b46fc89b9073a07cc7c983251dc124be13a83c71331220e13a83c7096e220c09989a4910712dc13a870f063e25fa13ac4b704ea272224ac309247909d613a89dd0e1e093c36787c30d52107e1088269095a00dc01d803d1bf2266c4dc869f03e6107c7228f9708e61254497427593ba1c3c12786cf00d601a4036806f0016284c108813307be26e44b389a707ea1fa444189351d2a0c3413a89c501f626ac3b5874907024bac3ca81f5170d1c3e25b8a0113921aa4510870f131528864ee8a01144204cc4cd89c506121dac91e83cb12cd288650084b7139227ce354875b13e5280625b8a011391284e25b89c8940328044c5837307c20f1c4d3899b13ba0c2491e876b138928061f1898a93e720243ee49e9895a01a403683e3060651da4f3c03b007a52724f1c4ad00d200dc01d806d0d720964181829a93bb12b44c8450387ea140a387d3d904b2269a281c2530e1d12de28184b68c831a9c320498f87ea4742320c03b007a190243ec4e91ff20fdc3f640158d560052321c95711d6540a256c4ad1d2a190a43dc6c10dd90dce35483728c8712dc256887d007600f44cd875910f6262c4c789b9042217ec3ae86010c06190c4e489c10d2226f41eb86c10a29263e4c581f313ba27244f186b5131d278e25b84ad00d200ec01e806f135610847d0880b101213b24eec98b0bc621f41eb895f1296250c4858ff91e62189c93d90f51379263e256905506e6) (ReplayFast.packedGroup 6 0x34166828d1c9a4b3c5c0da8f549a47370c6e087429a0b34140d781ad1cb5341675c81b91cbd338666f8ce1036e06d47344b0396063a240698e3491a73d2474981b91e4d046e3be88d280d30514034811a99f3341467c8e5a9a43090412383509607036406a8e0c81f703ec5814833906613b25bcc2e316f126364c982e31319347e119838c9a130514684438d828e4a9c1c64d1d9cba3b0c0d98eb69a37127c8b94d17807e39d268ac0d701b63822688c0f5025d114602084509a0703746814d0f9e7a06cc75a4d09829204f47924d07827e053475f4d05836606dc75e4d0381ae3a4a680c5e10cea1cfc6d58350910301144404cff96aa0b8c5bb4cf9836a398a67bc63b1be133c607584ec99db00d48b44cb58e7632d244dc7cb1135339e3fa881486d340ac005836881630a1405848a5914a339c11a82271f59339e4528fa504563eda452c229046e08cc7d448a39f5e089c7dc412b845e486445188a50e7621c49f2812a850f04f41438cb494b30c5452c4ce39d163d040dc8f1e99c33c4c7a181b31cfd337e66f81bd036206ec7354cdf919606bc0d68e7086d3146c1b441898312061c7114cdd94c628a40b88a7499b72bcc5ce81c714952a162858499034e2a123efc1db0ffa1ddc3ad87db0fbe19cc35b926f0b8e1edc1c983fd07c9336611782331f35334e536857714e9129e23984a699a329dc664ca710b162a02661c1ab1c8532de0c98ede9963002c2ee878724d532be24190a0995b0f84853464182be03bc3204c9b801652c264ac6df23852bc63518af0955f03fc9004895808e2aba136ce3b04da3d92235c46f11291036078870908de139a13bc1e720fa012c23585f51f7e09dc241840c93f7144407a89fa9917002c8c74c898dbe50ba62ac07724d92fa673d8f3f03663c3a57dd20f18a923763b990288e5f10e439788dd21212af633a87da94cf299c518948515f5299e55e8a6702d62fa255ec16902e22af263fc04900960dd263ec51b06f131e6025823f00f931b60e3886283a7052c0e94c55a92e4d4409387792aa913463ad87de89971344265807c98a319ec3398dc89897179422d863e85970b2c7b1868e892b0f2c24a4be5a0d63efc5c548d380160e4c3da43a984a60fd41d4448b8916234a5ecc75b0ffa43b25dcc0bd001601dc121944f069d2ece406931697170c341c98350970f1d2c63e44f98e92230c46c85e90f2607bc1c0834c843f1b7c12f83fb043e47b427c9381011e0b7a5c1c07923352dce122824b06a12896a518a2496d70c2448b433ba45e2ee43ac8cae840b0cec1024b658ae6040c0914297848e090c14b4b4381ee339a4d6c0eb04fe0d0e045834281c30384a0443a5879a0e92099c6350d2626b40998b7d0ed6190ca7d4133826616845a18b74935b04cc5b789ad0b4e2df24d6cb6f026618d45b889ad0b462dca099cb6516de520c099892116fa3fe46e84b6596e207d45a182f116ea16b45be413396ee04cc5b98b430b562dd25a1d1b516e12d062ed875d0e852cfe186834c966b0574a384b2d84820d32594cc4506662c92590c23929412c7e3e486d30d521a3a58ec46f09d92c3e05980b5003e476257ec79700ad2b963bb87b695bf192c86f4ad588ce03ac2734ab9811205ea559c46709cd24ee49d90ad226520f63f89496801f003c41e4aaf801e3992551c00f20c12a3e0078e9e9517003c6284a87801e2e2a469c00f11a529860078c5494bf003c8db4893801e224a46bc00f11ad0976007825c94b3003ca5d431d801e0c72510c00f25e122be00788ae9437003c9514a17801e446a43fc00f10fd231e00788c69427003c9954a01801e4cda4fcc00f261127a600792fc93cf003c7d949e3801e40124a8c00f12a12776007908c93ab003c7c249cf801e42ca1cac00f072927260078ff4938f003c80a49c5801e3fda244c00f0911120e00784829383003c85549bd801e4162015c00f005501f6007807c93731f3c3e6817e88a3050c22849b587620fa2247c097091d26ce9fd87dc935f003c2369102933343640df81b71e4d03e6005899880ab03e402a40bb846202ea096c045025914262848000911b0fcc44649ad8d8242a2493c6ad237d195e3e7918a80b30fe402c45f788de195a0b7c6cd02dd10ee07285f681c7114c21d40c781c6031a27cc3fb124d08463ff8210888713e422149ab8d822e0a4d3c00b232d21560058854869b002c1a6435380160d4a1a7c00b069d1d9e0058766934b002c8cf47278e4e1ca439587250669266e005915a93330c349e5499780164ba24c8c68125a5262e3b9917093031e1c97147c180161f02491c00b124525fe3b9912e92cf1dac9464933806a48fa497c04b1b89243e63f800083a708cc0e948f380165092470c28515150f5e1ed83d714c1182630483db07b22d1a456d0132929198e622833318310e96411900706124b2433183a491230f8442248898d6a4172441c00f29b243ba43ac58b13f121463ad87e28f47142c07a813d25091d3e392872b0a651c6e1ef88448dfb05340a5879483bf018c03081de86d30da43a1435180160d42362c6c503ea311429b8b2e8d8b2c94590853d16511a9e0aa941524bd196e7b180cd019213ac27280910db221d2320c00f28d518360719159019211f415c4609a066292a213c40708a6109a301ce4d015e0a34045456980ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x493c30a93a49cbb33145384e199c3240e2481c9030bd108b61168f5f045e3da2709c19d1c2538a692393dd28be268c23e94e4996f427c851887a866f38a465b8337032e3b0a714ccb7066e3b4a6b2c1a3031a35926f3c06124f109866f382e304c1387e5008d869c27068470f4e0d9c1a384c71481a71d85384e0ca81931c25396e6698a769cab3864a0149ed806227b2377d2c70ddd09861308b569c67390c24c8f8a8907128c34681ed090506060c085810b0e2caa710c3eb07d20a3c1a84d9f9b3e38cc76f4d9f833a38826c7cd9f1b1e3b726f6c2cb1b4906260a28df080df01bc7bf402d805a06246f68ece8e1f1c3c1f44b039a2a2c0a723c7cb0ff239121e7c3cf07a62d72368c6d11efd39163a183b928d9390643f83529c771fdc3a14d0f9a1e3e42719c1a31df138860d48f7e9c2b0c8c5254dc982c615726cdd2b3269a37220c2c56f0309351e18d802a99df02241da817a8193170c0644cb783520cdc0c98f40832332dc0c8818d1d9d2f662d09558946b28d4517857f145903266a380c90dd20c048128fd90b5a2f642508e14821f02a40878e18916f22dc6114bd988da15740b180c906021ba4812928f1a8e2f646cd91ee97b30c0437490251fb216b46a38cef17b2013a677c3010eee11b42ae80c90dd240947ec85ad02c611f4370928f1c421e9467794d3009d38b666b8a2899df11f4370910919dd38863da90c5001633ba70ec4812349386635c82810d1d366e3e58d9b060a4acca6b85b29c2f022c81c4e15aa86013a6b5c7290e7e1cf44ee4cef99de0fba506cd6b1419225e44b8d749c2336240c68d6c9c1b06740c681a11c21345606e8d14996f06740c8ccb71e91063e0c781911ca1381635c829c9bdb066471843358f6a41d419a4dc5a8b61ed2160c2c1207d36fe6df8f491e4e06ec7c34dbf9b7e3d5c0da8f189b7f06c48b64b41835e3aaa219c15d264a10cc8be802716820ce40914d478b86351a66fce5519be06bc0d68e72945728bc516857d145531d61448ec491a7234c63a8e8503663c626d7c5a11529351e37490251a4f11b42764c75835e06b473b4be997d231d40d781ad1cd931d674481b91e3503ee1c980fa947b349c7a746bb87820faa19bc19d03460634763431d866e45da16bc123288e007c81c8912858b162c53841f18b1615d461d40c98192169c2d681f1009d09863148a3c83e31ff4400830081f72e2c1868d3c81930324a0885c506021ff406481f10f5e1fc43fa9025287a0c0463a85271b8a351a064c5c506021e843d787f10fea03243e585b3203643bc3a0944906f103260f885c5204a1ba4947830506021ff43d087af0f562fc43f987f50f9602d407d80c902ba483c57e812106261a1c6d782c481931ba43e58d451e4603340648573063a097401182610e820fac35d932505ae0d3c98e40fb8b8a409418087fd18ea1e843f887f50f9637e4a2480fa9933068c6f649c1832e06ac7144015802a06840ce8e16925f0ec41f54805946e0b8c5214429861a0d3a0f8ce05125e36fc0558805251e07c44978dbf100a4a3c2148e0d0fea2702087c73f0e7a043a4e0c6e108fa02ac3d786b90dd2461c25d89c10f9609ec849927726ea0b7a4e0c7ab0dd22014825866d230e1e843e592210f5e1e5c64c89c09c1b1ba44978dbf100a02ac7ec4c9984aa326414c4e0ba786378a6dfcdbf1c0b17141804de99bd22feca998bf49bd337a46238595183137a62c4858f184536fe3748805204a49e2035c96900d524be21486e90b8a1fd43f98301251e1ebc702873f0d0e36fc83f892f069e05744d742c582ba409463a92611bd243bc1624e058b8a0c043e58afd0b8a0c0421487fd204a31d46a3cda919a110a68c38d470b8a0c043d787f5085137e68778a949a8f17146a34d178082345a6ddd25b02fe0f741044d4786021e846dd87f506021ff43cb87af1b8903ee46580fa80bf0a2c02f482d9a8e20b47c982311f6d36ee0ab8dba9bdf2bdc0e38bc8868319cc341867d19360a6a14fc341053e33d2148c743052201b443f4cef87d22544850429f853e33bc0c38cf29bdb06840c68e2c9bd718d45cf4de9a7b6378e6bc81971ab1374e5808b090b062c526e4c47d25550b1653a82c5150133e60ce8cf89b8f0f2c1ec8bd2993344f40f58c989b8b4b3414983e89b8309ec146868e9b7f19d4343829c9b771f2c09c8783256d36e66dc81a3033a3bda6dccf7d03523b726d4cdb91b5206a40d58e129b73068c0ce81a11c3136a671b81a71da52b8e3748ae29b4f1f2c2fc950a95c74e5c571429184fa0a426cfc19d034238826cac30d06a1363e0d38e4096f32de45ad4c8d8d823232149c3fd23e5074614981d096df2dbc1718b4e9aff1a5498188078ea6201a6b3c031006a00bc70e4d4d889a07ac6a64d17808a345a6a8cd512742313a6a3c82d1a8d357657782e315d933862368832883b1d9420e8b569197338446549c18f0611c2087c10f1381354631a939881f71ba407d4cdf9d0206cc78a48cb9196337c73c81bf1e1908b611682331ec120b611a822d0466267c7ce4007806a20b441c8499289a001c8b44d47933e351a6a6c5e10e85267e111899f1149351e11782371f310e361178327071900ce01985e508b64d0a69cc04b047601f2695cf711d4606cc7964d279ee206b47964d1d93323aac7c381b31e6d) (ReplayFast.packedGroup 6 0x1a14343873f0cea0c740fd865514220bf469c88330f42268c1a882f305bd0c76453800108321ba440b8e0311b6320445385db0bba1ca43c28861009a2d7c50a42c384820c72087c6e9013211b492c929308fa043c35a85af0caa211c3e484b90a3e017c34793cf076601941f282c3076a2062161c46d108e21842b242b7856e0b0c34746558caa53948f748618ef615541a0410f8dd20264236810f24b1211e3ad85648f531cb41bb478588da1cc43948555001e1ed2152ce4b054a0aa474e473b862a398a370c6e10e7606ec0de8e768e773a140df8f188dc33aac79b81b91ead10fe2038453087d1b261188237114a0d547c9467780021064948891309c5185693f8cd68133148404c4607820a480228ec4f72035041e0838847088b1cec25640998132147422286e9021e3fea222c46d0c2a4f448b2846d03b61ba4a258ffb290e13b42d484450d6a181c85a817f085e43e4a018ce08c2b11b49e8916503b61ba47fd94870b5211148ca8607832228b457184bb1a1d153644983788a3b02643748ffb01321ba42d788188a2f04f495644bd821633ba256c13d1a210a4e3c1829288d30514683444d8bba2c7a102c2430409110e0238aa288671d8428b434188da00ea05bc785016d0cd61fd8a2086631b24256425d8f9a0972130cea10a9a39b40da8e8881330cc42a986e904c2155486e80990f521ec43d7877b0dd20d043e684f70b52138c73485211cf6371468e83351c590d0602783318ef602643d487af0d121f2428c874306624bec38740998ef60264a0883410f9a43bc02b43418ef602641a0804f0f921a2402b43418dd20d0427185a90aa61dec04c85551ce2104467884ed00e601840728d4528221f2402b87d9086617842ed89d503f636ac07e841d141a2bb4430818d14550d0604c86e90aa60d0407592910f4212f21a0c0990aaa39c42a986768593550c6f442919cca05fa04dd21b07dd026604c85530dd2098404c809b00160fa41f782590eba154c374810f09d6138c35c829b2832128c240804e813702642a986e901360986087929081370264374810f0136138a087c5a9009d026e73d8099021e1dec2a986e909d6018404d804f03ca12049da409b87d61c3c02787cd09ee120430e83410521026608785530dd21f248b286890e2a550c3ad846919e213b427186790cf6110c03080e50b52147c18a870f02fe026443f4059813601641f98bd4821f1ba44cf877b0aa6098407592910b52043c0c184bc821f1ba42a98261252216a402782c90aaa1ba42a98261252216a4678849b01d6076c71481fb072e019433e87370aa61ba42908a0d021e28b2164c6e90aa6098467884a12522126c075844d102e1f2c37082c8889b1ba42a98261252233c4250849b01d61f2425c82c981163862130c5551ce2154c3748261089a0b2433a85db0e7e4d3448983511066138c03985a91b763402164c44d04c21ba44cf85551ce21dec2a9851d07be0b240bf85a909c5147622686e904c2205c2d5921b02fd0b264dc87d907be51d40bf84f70902326c16484a2889b1ba44cf877b0aa6113433a87370e7e1cf49a6883300c2039429089dc889b076c706844d04c112f62d78816889b076c37483b5102e16ac37485af1cd228ba1dac77b0a323db2130c1db0dd2267c2aa8e710aa6014c25e851d09da138c03980e50b5211140bf925b216a0ec421585af089a205c84d83e1076a19f40008a0b2132290c1308cfb150a34c21dac5a902fe1ba41da899f0a3d147625e80530dd2267c3bd8e7b0bf21474734808f0b5205f228ece7b097a1ba44cf877b0a3a0fa44da8e65076a31f228ec4bd00a61ba44cf877b0fb214742d4847d0c2a128a28ec4bd0ffa1f640ed86e9133e014c3bd8e7b0bf2059c2aa8e710aa614d41e385190a3a14842db851f1cca15c4183861d07ca05ec25182c9269622ec0f786bd146a363c57e86071c3633e444e85c118920fdc5e4489d91fe23ec44f8ff9113a309420d8ba6913b0fdc02c90f5151a2f32303c30707e20d9c201889d1912071c7098def18923104303935c913b23f45c7956919522fb45db83a7113a106a5c7c95512a6227c80383a717be106c5c748fd8b8239d447f88fd113e401c1d38be308362e4257ecb050b1a2c2a51aca29150628c653184b787ee12dc1d344bd80a6076c37484bd102e0fbc1f48a310b5e138a518c2590dd239ec35c8a31096639a2518c6e9102e16ac7068a2f8a421fd44658a34897b014c37487d9145e3d8c73480e5097a349c73d8da50cae366c1f24a2f8ffa1f640ed8e0d0dd21dec5178de70dd2138c02981db133e146429084b1097227746b5868f07660f9412a8a290806232a517c7fd0fb2076c374899f1cf62bf42d4847d00a6148425c851f0d1e0ecc1f292b30806232c516ca2d145e15d45184afd8a32406c2db4abd87c6268a3d0c15d241e0f8c0e646898e522af233bc7a102ba483c0908347004e0b244898afd0cee1a242514e7ba69a244a73ac5c1202255a2739c0ef09d539c63d58f289cd729c42c48a769cd303947ec4c6b8af616442c68c6a933f1f5c3d0881a905b267c4164e658f9e46f2712ce25034e3ae2704ce09034e397a731d06f07c9398653b890daa5e29c230ac4b90c29060ea0181fb030518569a6890d237a51b20c1c7c90bf2022429383e10305043e706810f2302)) (q (ReplayFast.packedGroup 6 0x1aa43f048c18efa26a221dc43b004623023d3c0f10e122c723cdc7a70f361d0a595cf491d2606f47c34b258e16205a591c1af035a39ba58fc70309c52bf679a8d2495d72bac7aa81af1d512bae0d881b71d052a8e59d85871665266e31a899a950b38dc0ca8f40948b06847bf449d893a553a46ec6c111b9189631285050a0e3bca520c50b1e1128d679c81b31d5928be0d48eda941303c45044a2b828628aa516c1d1140f03ac5038e4c9457053c78e4a21829604fc7974a098c063704503d18124ed191e323903893df068c66145618e4a15824f2c6950d3228fa4eecaeb07ae29024eac481090e138a321c6432ad126de07592549353002c935499f82823c924caccb510cd26163b385f890871b6412e47998d964d123a0c34d25ba1d0424585728f271dac96587928eab37fc2df8d888c1318243cc87551866306467588510d6a15f45fd47558f3218243aa89c5130a211460c8a7719d6214435a884313291d563cc8609108a2614331885113e61ad43aa4841a4fe21024cad39324e636a23aacc29179231246218c3f18322fec5aa84f10ee61b043aa8421130e2e743f38957121652b483649878bae1f1c1849437200126165b1875b0cc51e862c68c248f3318243d087850f3125863e38b6a924f30942c08a8291fb23f42bbc5770b12305a47ecbf90aea2fd247dd21f182a14fc61648b7a42a46cc5a3489d87962e52430c309096d210e5e28841861a0e4c8e4877d1a791e963f0885110311e863d08819214e1e623d0c8510d6a1e66730858d0b222fd23c2c4c90b7118262bc8c4714ee166460c43db873621821e8c60915022d741ea8ba4879f0f441e78b4b07b62f4a1e8ca63146e0f4454044dd89ba135c03e473b8462312a12bc25700551c067f385bf1f0d196e92f954c8cab03fca8545799992164c2c68c228aa71f3486b451983fa02f2272c6f724ed084637b821088f71ab48664033800200cc4998d9688830a049a2849b0d1d0a9e73382a71dd10f9e355868d04ca128c26e903887671bdc34743af87ee494480491e8863b039432d42118e021a3a0f8c1f1116d07e6000845b08a637d201dc03b01320dcc3c2409b983e31342108bfc80770c744db831d0422154c04d936500021cfc2aa877b009e43bc441941100761ebc0ed8e21122607e46538e490a1634b201dc03b06cf3064623859517f50c7604d873f0ef6013c877831d002e00640bd83b1206d0c7604d804f21de50442a993650e7e220c18e87af1c42244c6f4431d8aa61554108804f0136220c1b3831d2a5a11ea01dc72900760c7633e86750e1a210c92542118132310c04d804f013216ac40b81db2372362204dc8fb06e6026a07dd1011081026e44e809b06e6026c07d82110aaa1dec2a9804f09ee215418e80610b52139437d901b076e14b218ec2f707dd026e07d809b0eb6543c32a42c38ffa253a04dc0fb0f9e08443bd8099009e13dc42a809b0512015c98c85ab102e0ecc66b8aaa8137026c07dc21105c215543bd8553078e0c743e583e70daa200c6d885ab0b5e0b04290907b075e1d6c354946d01f60bd417b89a9058626144f789e5111a2652161c8d30b1a258207dc7cb0eb6147c3bd8521058600dc3e5805701f60f921f3c57906390ebe18e83e9009e13dc13a431d863a0dcc18e82110aaa154c1e3884707d60bd414182f7006e272c4d48993141226ea1b3c3eb05ef0bdc17c807c863b026460f80990b1a29f2108c77b06ce1f2c108873b0daa200c6d885ab075e146428f87990eb61e82108c44106ce15543bd873b100636c42d585190a420f9c3ad87df0d5208447238651112a249c40182110ca222543ef831d11a62cca18ec7df1006234c36a8987063a15f458c43e786ce1cec29085190ef6200c6d886d50b5611042aa83e70e1a1e9432892d11c8e225447e892791a62c9247ec8fd140e33342ca924b09ba31ea47ec8d30afe2cea44ec099188511061b387cb0ef6110444e87fd0eb61cec6d883af0a3d227622083670f961dec39d86d5100636c42d583af0a321e643d0d4c11a891cee1b385798b561952220c44106e615e404c8c1e8af30d9c2d5844106e602642ba8c3688830d9c3e585550ef6026422081f1183e1b544018db107ce1464290870d0f4a194496888951c8a1cec469857916451cee4698b2a888316ac1b343e78a321ab413a83e686cf227460c88fb08821dec3ad84f720261dec3d0844111f61aa43ad85a903ca202444e8555078e0d9c39d8b05178629c46028c6d16e123ee44e8c1908f711ec611473b8db21c343d88651112a443416a836b0e7522763d0837311390d9e3bd875b03ca2024884840306ce0c2c74786d907ca519c0f58926913b45ec6f487a10882227426488fb0b1611043bd84f710aa1f3402b81db09021e84a1d84c918222e947248a8116f6044c05f91071cbd23ee2c583c717a630447248a8107d6218ca6f8b7a913b162c58a44418f4211041b9889c88831e841b98440914b15f45df444183e2110244ecc17184615e460c431d90120c72430c39900f9211e6248c250b1a2a0a3d0c0990f0b307c53e858d1885195604c83b5998a307a1d9c1db14fa310c5d091b929c10c76a6084dd15150bce5278a651552380452242df86125462087c02123b5026604c846d0dd249642d786e9013211b492c810f01e2000420c914b0cfa) (q (ReplayFast.packedGroup 6 0x28c3ff842d292e1ccc2b984871c7910b61f4831b03f6028c0ed8e0d050236ea18dc3e903f6014c05181db063610b409380791ece0a0492784b9193110b605181db03210c6e1f480530146076c7b386b703f60a0418d8e47194a022c93b84b10f310c6e4c28e628147028c1f281db28062a120e8c1db02934e4c6cf40a3a72605fc0ed831b1b52028c6cf88190b5a206c42288190fe61fc40ed80eb08d6187c5238db8814705fc0ed831b1b522ae408280190ae215bca3a89b90882028c0fd884516c61ffc38c8725029218242d4845f0e9e07442168a2f28ea1c1416e8db9113a1b4c29f878d184a2dc405b8b04885b100c72a862500b22c120e8c40303b62e446628e5482931ffc20187251572042c082915306f1028e22086ad02fe076c18d8da915720414044857128ea26e41ec88150b5616b43f887f30602052442f842d136e1c143658625014612446dc8447046a07440008009126637520e8c1d10bfd11060ed8d9f06370fa40fd86b7063611043eb8819089b1fc43f98da688830c6c1f481fb02fe15c44dc870f0e4a1cb47348ab9194a041422085ad0ff203ac57e89bc888339a455c810502fe15c44dc83e903f63294387872d0e4a0c6ca3a8441192a53942dc8ffb05ba1d3a220c441274612e4948444188060de218dc3e903f605fc2b8856f28ea26e422087ff0fae0c6c55c80890502006423d8b6a863726e40bf857107d207ec22087190ffe100c3eb856f28ea076c70d8b9118ee1c64108870504b609f453092a106361252220c17f0ae226e41f481fb0e32043ca3a870f0e4a39a455c8089050232940828e37089a1b5422085b908061d3c8d48bde9cd3076c66b449d89d613b424e92aa9cc752ac3ed4e5f9e2206cc73e461f81d6412c235861e9cab3bc40ce8f78945f068c5174e3d8f1216e2709c7250e664c043ed4df3824a009c2a64c69819e54ec06649d58f9a27546528a06974b114c22c8df296d312e47394495974a31a45b485910b1a1dcc24a4b6b94c216e2408c81119ad28ae7098ed9034e38f218dd4d1063526160758b6a88bf4d2c22f45ff8bfe2612510c0eb21de2e3a4cfca2b1442267c7b94e4b8bba1f3424392029c9303fc55c485d8b6621742db4e478daa1b5c2db4e3f8f120dea717ce3f1c5e06847a34e3f831a065471f4e4591a62a8a71bc4d31c3b13240574d75851a03a444d94451c3a37026afcd311aea061c6af4e35852a226c6528e1d28892cde25c8a0695472a8c2bd8593166d38b64f183c49c5708bc11b8fa29c330ec41f24bc19faa3c2c1938fa2913b2e8c1e58bd08da722745e0444188c211043698448835738640d581a91c45381e703819703523b3a714c2592301386672881a71df1381e7a981931df125c60a089708e733bbc0ce8f70855b1cac39c87330e7a525a152c2a51f923eac1568ea29c0318644e64dff8d521f8a6f3c06313cd36ee35487c91b75371e093812500e24dfa6e2c1a1033a381a6ddc6f7068703ac1a14db18dee281a6cdc7cf1b364a6a6d5c78908e1366e9b881d096671f3ca67446988d22cca665c68516d5329614082950d1d2de65bc8c5c99332bf40934a859b524e4c4e0cc9913822a125a4cb49194a16046654d979e86064c76a4d098d6e1ad49394b5f8346067475d4b339a122d7c0a18eb88ad32ccc30c8568945705345154cc5973a0f2c5e44149998a3b4c0a48f7a998b05340a28ef488bf117c2994c9da6a2049c907934f292d324e6628c9298ff126c72a411fa75240ac0ad811f13792f5e1808608892b12545eb4c7780ca018c1ce8c7e903b1dd440e4c698b2216346344b7f8af6163464e449598ee12545bf4915922a1c94a774d6b8b1a2e5a69ec58d17e934e69c9812509fe406a336cfc30cd9349e1fa80fb2a3d3496609843918b534462c68c14916f485445b8b8c97532d4c61b4ba58b1a16445d44b698b22300a5a4c57b186d0f666e38b8d07a62e921ebcb6907ae0f645a449038d26240a683c76f0a764bda67dc321186933c61718b7099df33bc0d0818d1c5533be79f81951c6926f61bf8379274626f2675d3931b51338670683b11c35112e014844a999b52bc5c54bbd8dbe529a5b4cbbd07aa2da2664ccd726363d9a65accb5182d330e35493949983165c5a84be38eb62f8a65ac58517e932a664d8597194f161460b4c9b99822fd2616c7731859323e12983f52485231e8f788c6991318c465b4c818b32166c5fa428782260a1a63ec4f10f8e0c243ac8e9687db0a6c1f64c7b8b32309263cc203191d1b763fe86628ad71b74a1543ab875615aa636c3151975312ea02837e822b04544fc40f987260f8c07c4bed88720cc21d5c7c707552f8e38784d088831ab42204bdf88e20884847830d06fd0bde17b8a8b29811ef63de8f7097a7007c0578f66978b33fc6214bb78eb62e561f08b62948b291472843a9875247ea245c4c927750ea680483a886371204a034263a776122a0f6c263063607b25c8cbc918920fd45bb4b8f8ae62dae3e686790d021204a22454d98fe15325afc4691a123b6a5aec22904663eaa0dec1bd1da92cce232942718f11b2611a86c8830b27e42b9410d821a0612523cd51189a291c62e4afd80f201c427541bd9cbe06f476141bb95fa3d1c7c181bb1e492bae39487310f7102165758f8315d63d1c0de8e908107020c0428e0e963b) (ReplayFast.packedGroup 6 0x47e0a482790516047c02983e307ba3d9c40880ff1372025ca8580f10972264458f41498c3e047c02981db07c6204407f81010d722e0c090411f8c3e047c13c814883371f34829414983b6335c07f89b9012e1c0a08fc61f00a61ab40ed810187ba26e466b834701fe0a6c341950a80a7014c08f81010e7e1a1c0a483c328060404343873f00a605241de811f03f6339c39f868707864d9c0cd42eb9b361c320cdc1db1b12377c0cd8d4282930404343873f023e014c0a481fb076e500c1e287f50292040408f81fb280643bc175859a876f0404344814987de040408f8289051e05241db87f51036040408f80530e7e32ec05c87310bba1784223c379192e44321dbc11f0202014c144828f029219f48ef42ada1de013a0a4c1db0cfa19d42cd88150e1a36249c68fb519b601dc48290571c2104060808149023e111c029814924ce040624a83b700a60f8408f87cf055a1f5c3ec87f30fe21fd4045903900e24ea43e783150526420408042ad892a0ab4029449580a60edc1f0811f09ca371c24a44e587c21f3c6d88818892b076c0a4819088e32d744514441965606dc0d88e84876f0edc0a48053023e1f3c95a91f103b60cdc81588151c8a4afc4e243b78292014c2208053029247740a483ef00a60edc0e884b921910ede08f805302920edc220cce718d90ede3e792b503b6064481588d308bd0ab60a491dc83a316dc28e85b88293047c0e88d0900a60edc15681490fc21fcc1df414983b620640a443b783a20edc35487e30e5a047c0298441298a500a220c1d1076e2c7408f8053077636ea212c6d524ed0ede08f805303a20ab61f0940283a3076c1db81d1103605220e8c3b7023e022402981d119ce205436a84250a4e01c49d482ad05251096356905f2312042c04b41d1876e07421dfc7cf280626dc12c9276876f014c1d883bf10361104882811f07de10940558295076e02243e792770a9a4a043fb86e309d62bf49d182ad08e1110608f8053077e0fbc21280ab052a0a3c24f854d09d616dc2dc846f088112160ed881b1a3a2c542c98494877f047c02983b70f9e0efc08f80530f9e0ec41db83ef052a109493b86d50da621dc42e828f093e1bcc220d49f00a61d9ca874425936e047a1dfc4e5136d0ab6082842523c10aa62428c44853f3b040d98e66823f014c154811f0e7e1a1c1e281db053e40ac1fe90ef141618f42da411f8c1a076c22082ad0552014c18a8cbb077e0f8436588190fe2383408f85ea8d9747b417e81db0f7a35745884441888240ac3068053055a1b2c40c87f1023e0a4a365c2a9088240ac0ed8dbf0c1b0ab49b9860c88830aa40ed8e0c855b0aa402982ad08821ffc3fa8c6c88830ab49868052855b0aa422082a900a618340ed88150d5238343eb82ad0f9e16d42dc86d3090e1b2a156c2ad24211b4e2da89450b711b2e4e4806316c9187e0ed8f668c1b076c7b382a983b617fc154459b8bb617743298819148e380a0d2d3b119ea35e40d28d2c86f3312c1bc454d896212e459942a983b60aa4675449d902a12264f78a448553014c3e782a9091212742a687f10fb21f5c3f985f9012e2cca2a6c49d03b6166c66b449d83b6206423544898552014c1db81db0f9e206c66b80ff20ae122404bc0970ae205f2244c07100f212741f742a980a60ec4154891505521aa402983b1076e076c3e7854d1ca6496c72385b7166613242598489020a03fc0df8c6b1651153602982a90d5215c459986d70b7215343eb950e8a9b076c23542a980a60ec40ed87cf07de1ab42a686d5166622ec2b8817d020a03fc670861f1f020aa430681bf15450aa60ed8015192e028c0df910d05522bba30fc3ef0d5a014c3e7854d0daa22ec599857102fa03fc08283b1076e076c26484b3037e374a2a6c3ef0d5a014c1db81db0f9e205466b80ff20ae018c2a6925b14be16da2a6c1db102a335c82b807720a218541f786ad00a60ec448085710b7243542a645ffa726000e9a9800284430dd499082208b37414481582928a9b4c846d5445f88be16442c98b1a892b311468e848596722cec64f8b3c88d74e4c66b445f9632166c59d41bf8146386c0db81bf1c4910b615480a39b8a3822029c053085a0f94051844783b6371c19b442d80a60f9422340538146076c029846b085a07ec1ec8d631af2299c6f781c70a7d10b6216902b090a1f2435b845f092a153440c87f50fe61fc4045811f1be5153624a845f090a1adc3e4842d08d61ffc72385b70116049c0388e1c892b121435b80530fc11216216902b08d6014c05181db07b2117c24287cb256a125467388cb154514fe0b68b08892b117c051805308d610b481583d9090a1f2c95a81db1c8912160ed88150b6a16dc6f08f7f1ea63ccc28784a5256a4fb4753446b80a6028c216812509fe11ac510907e88d710b409284ff024e01c40518b8f08bf014c223c0a30883076c4e0442d80a6028c0ed833686371ab436a80eb2889014e02983e903f60c6c3eb842d2a2a0fa418d86b703f6014c05181db1c1a0a0422087f3068511060fd8dbb103110b621683e906361f5c0fd80530b6a20f402983e903f61adc18d87f303b6028c706808b194a1fc43fa842d0fae16cc71a848500e24ea4a32854c885b0fa418d87d703f6014c05181db085a20643f887f3292e2754706442d87d20c6c3eb81fb00a6)))) (q (q (ReplayFast.packedGroup 6 0x4ad4080801300a6002c0c390e7102a0c2c72241499aca356c0cb8d7a820300fc080805300160524557950f0b721b5c1df4187802616e42458bd68293004c029800b21ce20546cf4101807e0224009805302fe05ec00c830b17ad00fe009803f138101fe35492f4807f014c0058013007e36a403f93c1092901fe0098053001600fc3fa8488807f439c24e401383b600fc009807f0bb617743298049148e387a03fc101007e004c03f81fb00a6002ca7780b91c9a13240e8407f807e01fc0094101802600fc03f80b9055901fe93f8002802700fc029801302020cf403f8907000501fe0298101067a00fc009807f03f619f4343868900064dcc55e940305b628348778d5f1aba2d22080c053007e004c03f87310d124dcc837407f8bb6177440d8a471f8d004e029800b00fe53bc0298013067a00fc08080032a8a0ab2080c03f0026031467387310cfa1a1c39f85dd0bc204041e28c97026f0b6c1bc4101807e004c0628ce707d61cc439f85dd0bc2111c15640c58cfa19d4138870c802701fc01f873100a6004c3ff8ce720dd028e03380650e25004e01f87310e7e17742f08013007e19f433a870d1d0e491203fc03f00a601fc051833d0e1636246a18187033235b4aa28d0a814700fc81e807e812306340d08cf280ff00fc0298091102a07ec03f833d0006500c87787310e7a17742ef8e4d01d6132416e90390b62005c29991a902c62a3a03fc03f00a6024440a81fb07be0894398805320de04dc3748009000200d420c87310e7a1cfc2ed805307e2100c4ce837b0546085c70f820d059a3efc680845b014618f406085b90b6a13246a984a509a6133487794f300fa03fc0e5813b02f620ac410807f113220fc06282ef1a31028e0008e1f08b6014c20c8d01001200d42ed831f14ba11b40ae8d5300fa03ac20e81cb031a37bc05181c703922bb4a0f832e8147176c2ee8c4523d2255c4a98911200e2d845b394f916ad024633e86750e1a3a1c1389244807f076c080803f0f92444a01fc091089a024408080a3134600fc1548053102a0f7c3ec8e0d067a0ce41a380531032268c706814924fe4bca0a4d27f04c50246029800b055202443f8803f0202028c4d18e0d06721d0c3fa87f3008e05243ec944f192601c42b6825d1b49052602383eb08561aea048c1010146268c01f82a900a6002c40a88190fb2383402385b50b72078424380910292210c5dd40a3807e0aa408080530016028c163830f07be117c28f852919ce20543af83c10fe209944f1842500ce01940308063072e3832163c2c7014611362d58c92858f040415488191b620aa408083eb0fb2028c01f80531c1a0cf419c834724fe014c40c92f304c7002c201830b0f1238fc95e85b720ea012c1638a5e814700fc154810100a6028c1ef8ce707be0f041318e2900c210ae4e4804e84c70c04706927f04c5099e80d94f281470aa408083eb0fb200fc029800b0602099c3f987f10fea10ac93f944f119601c470b80a288570aa408082670fe600fc5038e0c84cf0c04154810107d61f6401f88190b6a16e424386d7099215cc2a184ff1c1a49fc09080631086100c131c8cb01471b14717403f80a614c41ef8263192e0aa4029800b0a620f7c3ec844d10321534029853107be0aa43ec800b089a2064080803f0f0a49ca01fc053055214c41ef87d902020c04029800b089a206408794750b72078426486d7012a542c1338105054611a4051803f0dd21c2c38284b5099a2c0c00a8d8f145610ac11a84571ace450a2a6c11f03c114c6154810100a60fac40a87f110aa15bc027452d8ade479a24ac78320dd121693f8190884b14cc6f3944e87c705ac0b48bc68553014c1f194d305510f8e1f18425020247741f542a9884a0404154445f8a6214ac42a43e3820210947b383e305530aa40c84425890a1094029833d24fe117c2d58781232a41ba22fc053090a117c1ef826288bf014c005848502020fac22f950f0b6d1216029800b090a12541ef817f0b5a534c272d4ef09c512562bc8662890b10949308053001616e422f94d30fb61aa45c1445f884a49fc08083c7125e117c2648c970909117e080892f084a49fc64b8d1d08bd1096080940319ad0f8e59b81d0876f1bd437f42a9961e3d9a13cc4bb09c5098e185817e83c3226c36941498d1a1a2c1db8572823f1a0c345867b0ca904060ed805307c6040440d88150daa1fc408f82810f9632940a483e3009d0526296856d04c5047e02983e30202205400587f110361b5435683dd1b4e383419e8ce727ad04060ed805307c6040414a8281023e07841ee81490f96392493f92b511a62a8c3e58053001616b41a18afd0fee513a0a4c0530016064425e87cb029205fc2fc87f7033507863e584250635047e02983e302020f7408f80e729d207840ac830d1c41047e02983e302020a0414a83c7023e09e415443b78e66513a154c3bd00a60aa418583b6877b35bc0c68d8a876f49fc95a8e448553226c3699193256a234c2bc82a884f3014c08f810107ba392208fc10100a60644140829507ba05fc0cd830b097216e2080c1db02020a2c08f805307ba002c66b83391ece03fc0a4c7cb02fe542c2b78e3a8203076c7b3805307ba047c66b80ff02920f740bf81010b5a1ae427141498f961b54356950a823f05241418053023e41ec91981591b29) (ReplayFast.packedGroup 6 0x420c867500e611bc41980770332073405cc00715d617dc122801b0f1602e457585f7048a229c00d878b000216fc69f8dcb1b3236f428583271a3d066600084190cea056c00382ed15d617dc039846f106601dc09b81cd0f16056c0038aeb0bee0bb409b823f114e19f43438263041e2f1418982d8826f43bc0fd804e818308a41138db2817334b409b8d77071a35c2019c707102d001e9f9801b0002069410281990f5a00cc6c28d2d026e361c22c80c101720d842218cf51ae6344c9db822b01a6001a060c0011b0a116400d878b0c7a352406089fb1b0100ce00d800108321a1433a803309460cba019c15b034a08140cc80b901d619d401988510f5a006ca0193e70c7a030417486870e7e176c33a8353053208c41568247164a1c2c181833105d6530c284943280671eb419e940303f600ca19ec00108321a1433a84a30397006c197403386de006c2ed85dd0bc203ac05c81cb24aa18f424880c100860ab4198833d00662aa43178aa6867b006c2ed85090b162b5a198c5bf1bf50bae5508a5b086d0ab62ed8aa515922ad428484368333056c3aa8198855326344e1420582b619d487782a905d61d543d680010832176c2f082ad03f6081419881370eca306a198c01b000210642ed836f0b7e216c69f8d691bf6366428580f719ca179419842ad82b60ab2198c9f511ed0cbe00085db270d083e107800084c7006c3c5826300010bee2828c9085d7056c00d8a768333006c00084190c5a2a920adc15b0e521cc417d415b82b60662132c0010bb6275c4f58421140506662e4800108320bac00d878b0e62176c33a85dd0e521ecc890832f0332550c453824b22a205541cd8265099e254445483d105d237546ec8d351a9e18944fd415b82b61724197c01b0e62176c2ee87290f664484313824b22a2133c26c8a1712f605cc4bb896f12da1dd421c847506610bae398872905d60bee2e487b685ef25e44b9842112d90bae39885db0cea177439485c90f6644848a884d92a8637e2174cba500010a16191873f069e292a118c009000210646ed8d351b26353c31282310425098e6c28d2d111e3562107cdbd05d234c20a7c14f089e36120d2d3e1278d04de000841913a502ee1fc8a2880370a1405d801b026e5044088c5251bc502ee09b801b02ba11b4088803b0ab9006e13181a5026e11b408880bb1c1619d4428804f0b524a44374832f280609a405c8009011203ac000803508321a1c39f85db0e5229746a982c708a6083c3d787ab0e160d3c416893f210e006c44b420f826e297405d855504c60694705940301d64954044846d022219f439f85a925220bdc00c817b05d60d4c1a788e1041e4c1a175c67d04c606940758e0b24aa500c09b80bb0aaa11b417b804b00ca1ba416380b91aa60cbc287878b0d0a176c33a85e104120bac4538a1310da0bea197c1a51c1602e41978d2d027a3522197c13f16bd0bee0048001006a220439d88571a9612b469740bb84c60694705940304d203ac92a84910172002409b846d0222000401a87310d0e1cfc33a85dd0bc2177c394955317e24a3c2ae8dc91aa60b1c91a813b08a641dc45390630f6a387c436870b1052017494880bb117e129421e8d8c84c704dc088803b00061cf417d81fb0d121ff4a01826285f704440278137022211b401d8dc90e7e000c5f888831c410b1e6c0819d1a75099e14481cc84c7099c2da419f848a0d3209bc285026e1cc439482c704c60cbc3db8aeb05f603fc39f85db0bc217fc0c38121069a01e403b8763033e48d217dc32f15d604dc17d87290e621edc163826301fe044434386750bc2177c0c38121005601e4998819f06e60a6c1f58179009d0cbe09b82c707264142189caeb05da258c2fb42c7858e0242177c5ad102d0b1e1638aeb026e0444877804f03f60dcc2f3933103990b1e09b81110cea43bc4e882a990a2013a09bc137050b04440ed41378222000c142940303f6013c1548003050a02e464b940303f6022408885df058e200c2d687f50cee019c44181372a8a238472083d91af2067469a41378e6219f4343873f0bba178409b42c7817218f44db940303f604443c288168553000c14280b90c7a26dc07591211b3e176c39887290f6617743db91510992092ca0181fb0cfa0aa43fd8909136a0e6ca2942a9822216e2142c11121de324a0a7c14f029a35da132c95107dd02ee43888790175098e0c38bb0842f174c6c241cb851e0812088c1110b96172470841c989b22a52088c5c90222170c0ccc7310bb6177439487b30f6e11bc4db84d922a104462e581990123024408841998b96000c0cc880f0b8a49849e0933115d5066600187310e5250449e087b68317019c03084ec820334243f1408b8026014c01f808b00161f2c080408b807e004c029800b01161f3c93f86a7134d022e01f8013011603a40c58013007e014c0058101a4fe1a9c21440e9820a2ae2045d27f1b5100fe01f81010332014c00986d50f9607240748b81066e1aac0459323050a37046ba847f0f02061c43f80bc839304043e5803f0332014c00986d501d6281c5c083370d5a45fc05484c90936061c4e385b30f02279c4d4419980a6004c36a83bf01121b543e5817f02f639242b88313145a0d4a0c5c7c9102a362c6f0818b1add065e9c78c44830f00640318120820304040098149007e)) (q (ReplayFast.packedGroup 6 0x11b42488003000e4f440038001235215940488157140235046aa87a314ba37d2028c00300a2010c0018007000210642ed85e10602512c8d4809108da23c42b285a902ba058c6a281fb1a02082c9b591a68123001c29140438006001c00084190bb619d42ee87290086065c0488913017216342c585750a0a003c5d890ef01421f8c0c48937157d028600385db0bba3354050862b199d02e600084190122244c00180070bba176c0218197017207eca0190ef018203142ed85dd271103160018c928183001c5bf8aac8173000c00385dd0bb6010c2bc8196813b001c00985248123000c0218051800e17742ed819700a2164473040518122163419f80071525010e0218003000e387c6c3833100a1010e00180070002176c2ee85df0ca6010c24884d70992089445382711d0e11243aa814f018231141998ca3190e37dc203893308720dbc2118d848087000c00382250d121d541b340038006170c00380a3009a01242de80010bb61ca40b9804309b202741328437017216542108cc3143d02e600c8017000e176c50d89fd0c5627da021c00701460134025804900021064398867d03960694489886d0086006c2a4850524462892021c1f90012000401a8dfb1aaa010c6fa409d809a012400380a302e6099421b804b0bba27844ef80910a76488a001c0030b921a22001c5c30b92000a048c0070bb617746374003812213646d78091000649fc31e84df099e136400385db0bba16ec87793c124c201dc32c81de8007133c26c84e1026e25d42dd90ef24aa000c05c4091812225d434285db0cea177c04e85a50b42056c93f80c5041e52dc5d8811082b702742d0815a813b027493f863d03e2031654a8205278243ba048c7310cfa03142d285a10b4e1fec8ca815b13a249fc0e48975041e08140c0809109b6449a0c0c20f141a0602107c0070bb61774329933b05d610dc1c2415b83920272062c97505d2001c2ed85dd018a274493f863d1aa607c410286e9099e137c2dd90ef24c24e4c03b83470cb2056a102c0070bb6177432981dfa6fa077a0f8c6850bb619d42ef94b7098e2ec487785ba83bf31cc6428ae70b2e32f2062c975013a138426c84cf018a31d400180b9026f167454a40c5813a001c33e86750e1a03147da8245152a43bc4419255026d072e024804d000e028c0b98265086e176c0e581a4839b05cc00380a3009a01242ed85dd12ee25f44bc897b0c5610da0e5c549121e28720d2c173000e028c02680490bb617745028a191446373421b4199a9720dfa0add37d029e000401a84191b12373c70188db06de38ac31f40c1818236841198da2826f1a1c39f8675033102e600084190bba18b431b8df6813b001c00084190c5a3f1c00dc0070bb6177463880070bb617746554007800e172c00d81df000d010e28284508037001c20880070e621ca4077801b0f723d140af85ee8037001c39887290c821edc04e85f6801f0bec0004007801e010c39f80b902b60d34003801b02ba176c2f0905b0cea214409b926100021064342867509462eaa0adc01b2056003c021903c8037010c00780b9003641dc1424043800e010c9dc87af0f62006c00084190bb6236c53c40438726003c9e980b9000e1ebc00d8a4b1bbe350c1948d9c801f02e4003800108321cfc0e5891308da03ac0078043069e0d340ae8ac48087001c02185cf017219d4428801b19a1010e05c800f0396000420c891301d6001c33a801b0e621a1c39b87290f6a4dc414c8e1502ba0b5a007c1cb0002106448980eb000e11b433e86870bb619d42ee87af02c61ec4007870d00860e641ed89c3137626fc44a8eff0c524e9c4c94043800e058c0e580010832244c07580b90cea1cc43438737267e0a6416b80b9000e1ec499f86870cea0a643d7867d0e1a072c0008419122611b44288043252237242d481f10349010e00387b102c611b40078dad0f5e006c2ee85df0b7a153caa9804303f236240ad8d42834b176c5ce8c47187e2a5c5aa40b9800e000420c80b9039a05740d2891301e2099a0d2c1cd000e02e4102803b034a40949478230839b02e4003803b000210643988729039a244c07888a70512083c3da870b0b9e4a3c182420f88da372426c8906839b001c01d80b9039a1ebc1029025251e2fc4118914b041d08c60fd83730609083e39f835107d2220c0274205839a171400341cd8172001c01d87310e5207345f882050f6a058c1a04205914e02e20e6c0070172156400d87310e520d0400085db05ed06262ed85e1051e062205cc0b9000e04dc01d81cd100620243c28de8839b001c01d813708da409405c801b0002106433a8677106607340fd940321de39720e6c2ef009d02e6003846d026e00ec3988729017237243da40b9800e11b409b803b258a001c3d886752a8604dc01d8001083240940e68913009e43bc89880011a86142c05c41cd826e19d416441a5a8222eaa0ccc35107d906261a3820a82b7000401a836f031104de2e180068077153c01d40b980361e2c398873d0e7e1ca46918d431b9e241468f4007817204dc0038aeb24c201dc2fb40b98172001c575815b00361cfc0cc834f26e20c8c52a4199826e001c0ad83c715d6189c00d800108321cfc33a85dd0bee0bb4237807316e620cca018acb159a29540fd86bf1afe2b3a09bc15b000e2bac2fb82ed026e) (q (ReplayFast.packedGroup 6 0x2c2225aca8314ea199c531444b9f0e2d047ab44498c021f6a1e6c2fd000d0e0e002841c847f0d0c8e3420f80161ddc3e5888507260c3408d91cb0c9e08fc107837b0a1615720a2d44b00764092003c007028a3dc21b4c15d286245ac1b443658c22130c944436188ca380430c844a86b312ec18e4145828a076a115c86b0706239a0a2c5cb0289068e4ca81ce828b001c7b840fd896a3f0a003c00701fa28a209fc3cd14c5001e0e28739034606340d08fc51e9e393c003831f2725001ea1f80ff121249fc79680fd15e60d1c7cd8fb91f92001c134940281fb071407e8a3d192e34aa07ec13f1f9e16fc09f8fcf06ca143c2978fcd24fe3bbc018822b08aa011407e814504e3141c417422b81b2035472793691d4505161b2852b028a370c1158fb908e208dc66c8fd111e604d4138422b86ca14ac6e1815506e20d841ac800b1f5608ac7e8844928b10d9609f8fcf23263bbc1b2851b0976468c21d8fcd03ba141c31b451b827e3f3c2ac9193028a04e41b281551dde104c75180d5036e3f241b684710b7e146a2acc45908aa3f2c7e6840b0c2d146e01880fd1be10d960e28738828b04147a781af1d4612ec0828f4f035e3a8c00f85f0827f50f4a118f4f003e06bc3cf8ea281fb370c0a6814b027e05147e78fb91e5a3bbc07e919306ca0d64393851b03f50df607a837d064e54fa0e4c3730b3a07222aac04911a5154e540854f879a292a1fac3f51505153601d95508a931b8c3fd45438dca1b7c7e0453fa346234a158c2b108f223bc44545318a9e0322294c4b505b900e62d280388a4b18c43148bee88b732b422d452388da173c2b2451f80ae0d3a28cc11b227a472c32792c48a1705745908b8a83cb1dec0f24509a3d24b644aa44ed8e8e1dac84b44d78ed6266c8d644b387ee0f3443e83a51286254c80544ad8ffa478a24ec7fd1f4d024e8c28093019d125606481f088671fd46f2425b8d461f5209dc13b15761dbc574425783de10ca09bc25b04ad04ae09b812a891729d414dc57f14e107ae57a81131465029e44981eb014e0a6a23fc2ef1ec64432049c09304090c6e18d8e4c88f742d492d931088bf29b453a857d14e1116e1f0845a87170f7c94a838a88b74a5435b825920d24fe44d9824180e60904ab0438ba062265c8fb416d82d605b457c42d39eb62482165c233233a0e2a0cdd10705a60b2a000c0010335114e000845e876f00041db434380020d0a18dc0010635078600081e0823f000408f403f800200fa045c001011511460008b32889f0004652444d80024512224c0010f35111e00088c08887000450444418002146221ec001140d08460008210886f00042a9442b800211ea212c001135110760008bda88330004a8542b780020ada1d9c00107650a46000829087db000473243e7800251121f1c0011bd9017e000805e877f000463f439b8002369a1b4c00106d10e660008cae85970004165438d80022bea13bc00104ed0e160008bb886ff00044d6437180021a9a1b7c0010c050d9e0008656863b000418e4341800222b2185c0010615015e0008056867f00045c0433d800229820f2c00103c902f600080bc866b0004a4b433380024352198c0011ed90cbe00094de8653000445d43238002536a189c001209d0bee00092b285ef000495742ef80021c62176c00125510bae000887685d3000442a42d7800212ca15cc00105710b2600085f8858f0004a2742ad8002516a142c0011ee909d6000870284e3000499442678002404a132c0012569098e0009286848b000413a423f80024b02118c00124ed08960008da48437000483a421780024202109c0012141083e000851e840b000434741fb80021d0a0fcc6952a050216042891d037507c6494877723be47741fe83150db6496c4a09405139a1eea0efc00b061e38b20e6c75114e1072e1f181a58a7e2bda0cbc21b194104460888b04826f1fac8e791e9026d04ae09587ea82e71db40b94189a4fe31a4469418381fe47fa0c0d0c3148505ce35f904482b7000432d414f80020a2c15b413b8ed62ada09bc773171104ae3b58773165d0446589853b160d031651483f714c50306000837081730004a8740a39486087c53d40a187ee2f0a04ec3f1088102463678c8e80d71b3c69340518eae261a021c25907cd001e09f8006800b1ccc002401b8b962da2007c709118d00261878a86800f06d4095400589fe0cd2001c22f1685000600181db0001000e2e58001800e000420c85db0bba1784001800500ca012c02680a3001233a46c38a0f142a40b410381fb10ea289a004c005030e001403180670006001c2b281cd001e085c2df89f0800b010c2368003000e4f44000806b000a361c22d804300a211b42488003000e17742ef8d2d0aca142c09d816302ae006c6bb80091a92132411b893305ba0b1c109400580d6010c0028d8880d7010c2368003000e4f44048862700021064028891301d6010c2368003000e1cc439e86870e7e1cdc2ed86750e5246a42b2816302ae01ac3f1834f009e3534877903d28ad01ae021800700021064028846d000615940ab8163027602442ed91a908b6189c1b7891301d61cc439480a1009e07ec344818313463404506809d26761c2c364806a8143001c18080010832189c48980eb0cfa43bc32385ab0b5255147fd81fb102a4c1a048c0510086) (ReplayFast.packedGroup 6 0x1dac3608bc716120c249ae418796260fdc5e8414594fe29c4091c32114f1026624880f901320742053c0a9051e00ac95e83170dcd026604c80a71cb9026635b86e9092203e405587a5078e15bc0b380a7028a532c81380c5145216e4a3a9569037a1e2404c89591486219454682dd0a6604a40e08cdb10c2298a053c14529961ba424880f9204e1adc3e481db00a616dc2dc875b0efa120430e84f70a3a07946db82c9031612f404c8419026e128c4c8928115fa03c4053812300da17d40c3815b04ce150c29941458dd2124407c835507c616dc81384030d6e1f242408053151a0c4c3d2883b0eb61df41648ab9132205140d285b887c70d5420186b70dd21e941f88491015629dc514956912b2219472e848101f220ec0b38a8d06aa187416e86e90f9216e42b7878901320694299875b0ec21f5c094865315c63fcc2df81c086ab1ba42614329817e29ba055c0f906aa02ac2049027108e41542ce8bb517aa304c62d8ba7184a319461887c7061214ec26541d7a4fe015c09381250a6601e48aa40ab95061ba435b87c907c2096418a83c30abe1b9c10982ed06524a540be8049020a03fc20e83e30e4a002c3b08653247202ac0eb8d511b710d5607c84fb0a3610220ebc3e10abe0c5482681d706f647bc1aa90b08a372a0c8138a8d0a362f542aac5c91959146e24081db1076451c029875b172a2f745b68def15fe100c02c91f489f713ec8138ba689f703e454184fb08122a3418f83cb00a6146c1cf84030b3a34e461281131a6e31945be8c310ede31f228dc39f04cd13ee54183cb20aa312458b8c13038e16dc4318a8d16f9132e27885d90eea1cba0d2c61d09ee0b74060853281f3132c0d284c718922a0c58b87c905f6131c0ed86e90a3620643ad877d176e100c02c80f90af613ec61e451b838e076c3e482fb1f4e14048f180528a03100c02c8f86834b132c26386e9034a130e1f08bb71032429a0d2c4cb098e1f2417d84c30eb6100c13380f9034a290c51491cf037a0f1c5b140f98efa03e20d2c1db0efa1d6c37487c9034a13ee69c81878c3a386c054818703f613fc0bd84eba1d6365a0d2c1db0efa1d6c3e48c9d02fe1f2470682650349130e26386e910321f2417d81db0806099c33184c30b520c0438044c383b63e1c0bf8f570986071c66e44c3898628a20dec953200e298c24b8a4a834b13ac0c9818d037a0692275cec91e85137620182671c35132e5368d3d17f6167c5fa8a6d0b022fe21adc35b167d099e02c8d0d162d079e18a826706f6079c0244483871e080459f440f8f1210921ccc39912510f8e1f08db687b7305c0bf816d1ea10f0607283e280971e040258fba873b2ea41e643999002014a1cbd4af2279042e18585b8802f005c0854395802e146a1c1c017070504de00b8136814f005c053433d802e1902007c017001d061600b81848647005c1ed42ff802e1822174c0170e810aee00b84828553005c1cc4295802e132a12ec017135d085e00b82ba83bf005c54741d9802e2a2a004c0170011062e00b833c830f005c4494121802e235a084c01704b901f600b8a58800b005c0024067802e22ba032c017142d018e00b942c80c3005c4f4404d802e279a025c01713c5012600b89ce808f005c1ca4043802e271a015c017005500fe00b807c803b005c98687cb0fea1fc417486ab13f200748c187ff00161b540219073007e0f02021c01705d2002c021840f0a02085c1c8838f09b900fe22882c90829007600b82e90daa1f2c00e81de805b28d47c4401d89f60ca40be40198902081200bc983005a018c0308019002e011c024806500ce00740ec803f0096042427584b90962062c2d6821302fa0bfc1548be8809700740308067005a012c72984eb0972062c031801903b2005c01f82ed20720482025c02d1386018c030801d03b2011c02488d3005a205c40c875b009a012c5f4404d80c200fc0168065172a0c12025c03f003a00b4030806709d612e4258818b04261ad41b3898c807f018c4b58061003a076402380490032005c0bd88cb00ca019c0c38d051c1a0cdc0c9819d27760e5c14a82811ab60c8c3fa81d109720d0a00ec5c9007e012c1918e530b3e45940168061003a019c21784e70d6a0e72025c03f0096018c0308019002e05ec02684c7015e048609085548647012c191403f92d600fc4e5455592d6006400b8e0d02f625ac02380491c1a36a41d881be873b32b4334404d8b92170c1ce802d00c20134024806709ce4424395874f203616ea1cec5a10096005c00c817d008e01242b288ca8097018c03081d6805b25ac016803f8b3226c2016c9cb12d60064016801702f6018403181d700920dcc01f896b030e383426c93ba805b00b41ef89f300c225ac03181d71766022a016c06300c20194033802d0096532c1cb404b92d600b40318019024601840eb8047009206fc4c1402d80c600644b5812300c2075c00b804b13e620248f183b1207200b2025c0630032048c354804b009201941ce831506f61c942aa83b10fc51556030896b00c6075c706806300c2019403383971c520f841e143ff8d821bba084c3ff02110c8e02385548213042462883228acb1fd4469410b8216351c0bd455985fa33f4003451b801621fc0fd450b96f20f3209fc3d915020f6409f850a855b0ab43db450b87b2292a261cb0b0af6))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c5858a7723c62f1417e826123ee07c2130c75b0fbe16bc3c0914705b224e4130852b07d90b668ca84d082d72c2c53b816b18650aae15585ab0fa20032155cb77188e1b74494426d878e0f4c3ee8c4683bb201453e4181972e2cc4582403d807a1c2c58e403d863e049c03b812500e2007c9ce93930ec227cc01e80af20322c74406808b1cb902462bf8a38805b29c40168595150100b60168a7f012229bc42281dc8123024453781810ec2077653c948114e106060168a7e812300b453781dd14ea0f1c0488a7f08ea397440085a50fb645945148a730d6e29e425784f5146e18d453d877f220a0fc40c083df08ee298a0c0c3c714961c3c450818083bb29bc01683c70122124437485a109c5024653f8a830ed611d434b8be707fe255c04888eb2a06189c31882e2805b29bc36184910eb600b43ed87e306921ff41e38a77150609b497c843503ba23f2136c4750d2e209c4688957124243d4972945514f6189c93d809083bb1f0c361869704da189ca91935f0c86248453d8ff911a2436c76b871705560774521426d878e1d6c3e484750d2e09b4539877317d60ffc0488bbd14f502464028a43172a0244531426d8ef600ecaa884f706e214ca016ce6b10161abc53c86b70cf619e4339875b14de11d42e1802d08de155c4ec87b314f629cc3b48312805b170c2e58a7914e2108424894cd1c9a1ba4a92956309ce0344072857d14ea16745398a710b7a28a43ce8cdf24c200b4234853904da141c776426d946e25a44b2880505ce0b646f88fbf04d90c4e3148bec85c749ec53d42d19c4e383c0d98e42859f249c563420f8fd2083a161c4ff0055062e31a818a85630fcc23c81710e421c7438887170e3e51e2120ca6f087229ea104c831126a2e1a0f9cc131812168460541f19c7233bc81589a317d103ee09180fb00160f7c6ff40fb81f6307a091c0fb183e29c41b98053182e161426c8bf481f703ec1f0949b03e2178c07d804302461adc1f08a9d04b24fe494a8241041107c607d83e1108a306a091d02701f703ec0f98a7101f6306c09186e905620b0c3fe81f085631d840918cb52a8e014a091cc25059e305c09180fb18361ba453886af0ec21f2418a82d102660b8c6108b51160a2dc43c3876b0d3205ac12783f903f63b2c65b84ef041a189c158944118090b8e0998c2116a22c145b88c1d0ed61a641fc8c8885a30c548f683fb043e496c2fe8077217e502c1ba916b06ed048e07d8c1b14e20b3c09182d103b61d6c37487c90efa47b419a82fd026638e2168c80b0dd247b40f841238d5e1d6c16781231832415423d42cf8e3603ec60d41f38e36306a07dc0fb184a048c60c88011252200437481f185fa04cc00341eb9002169429881f083a320041c5413399e22d42091cc170af629c2090c75b0eee1ff422440fb824603ec0908b510c5230743498b0503a2255c84581330aee2fd20e8cb05239e087c5b841338d6a1de431386c10f92209c475813305c62dc412f86df22f222241028435094e3012099c6b50d821f24a2a8c0508fa22242b58367049a08345b883f9055d048634981d1124a24844618ff921b655a4286876907e204cc0908c1483a31b0497286ed2a462fd435a8b51180a0b8c23e836716e1070623e836682672d448ea8b9681f703ec61041238d2630640918c210ed61d2431a813310f6249446185e903822e5c0f98b5083830f7c18784f8826730843b5869316a20b8c09981a5172e0f7c18792cf13363caa0d2c6350e921b040c5c1f31205048e60b905517ea161453840fb8d261b04aa58635258502ae3a5874d0e922eb2053d51307ee03ea050c30d03c9026635483c08087124435b80ab01324154021859d014e02841f08259299622441f8812323ae306c2c08c34824730842c08c388143124404c80430b3a029c813905501560284589818b0b022c12050c4910132010c2ce80a7204e415405581231ba2254c80380a10317305c0c583c7108a33ec5cd40a18b02069405091991785048e5d181872ad2254c803919917a1029e04c80430b3a409c82a8491015629fc07c86b71ba2254c85d80a707c20964a658a9d11220fc40b38a7123ae2afca2e8a9a814f37444a990bb145229c40538321024621141e384b482472afc54d949914d1029e5298a4d29322922021c099204e415424880ab0d820c4c021813b14e21f9c4aa88d914fe048c52b8d0714a1010e04c9055092202ac021876b1859010e18981c10902026435b8043296e1724656861c8087026402187250b924422021c7c90382120404c83130dd2124407c90271a72029c02181770632041418b844f03a2325c82a80ab05921d143eb85cb059e25042b0820d07020b445e68a8d04ce2f4496f8d1d1e0207ac59342d18d8214943078cb3212a061c91642cf8d820fc420182cf213a2a341bd8957179a0e044888525123e259c16843178b92429a053c0a9008615540bd404389021adc80d9019008613fc27e80a7296d07461898099038212048139055092202ac07c86e90d6e0e7c30e94b7062e07440b3901b2032010c27f80a6862f0e7c0c38d3307ee4c541908b0483a31b0484e895512a623648038317174637ac0e8431787964522189c09905bb17248b241d1973224b45cb41c1892203e42dd41bd850208c209bc69314f1029e09b80a6834b16045cb418b9736) (ReplayFast.packedGroup 6 0xf5c4ee40ad99c236a2055c1cb19b900261ee8008810f1cb40b5406f90021b72034c3d30a9d0176055833a80b70cc40ff405593720d02020c37f087900d639287a880631dec01d87b6803701cc6c840038006006c0a18f7e8037000c0688de100623a9c06980d71ca23f142e580350082434400d4041887a0dbc13d8230806b1bec19f849b088500c66f084bb0b96434418e40038082000c79980351df2021c01886d11b3e0472018c2ab0061010601880411fba01547ef80031e6616f401a8de10976491c1ac8e5108ce11bca6e805c808300c42de8de108c20d62018c0551fbe00d40018f331bc201a402d85111fba0104018806f006a3be46b080e10159010602a8fdf00063ccc2888fdd0a1e1164063403180d2016c2878055000603747538fdf1e6614447ee8087006a3be409e80310082378406a8fd306fa3e7c06c81b91ea606ac391855111c2124435c827f000e24c482e82331f86445c7ed94f719da101493440d980d203742e58b0a81ab01a401a83630355016e03480551fbe000c79980351df203d409e805b01aa036411180870a8a1efc472884902320c7c06f86d102be3ff206fc0351bc209940d540d980d2016c02a8fdf00063ccc01a8ef9027a00c4020827081ab01a402d80031e6600d477c80f500623f4c4b880551fbe000c79980351df204f40fb94dd0a8a1114471405b80aa3f7c0018f33006a3be407a813d00b6116422e82e31fb63f846cf833d1fa604bc42c88531156212406a891b0a2e15041c440d59a3606aa034c0551fbe00d477c80690a0e000c7998035020e3be2034c0551fbe000c79980351df203d409e80410a1e14447ee8087022e212c03493ff018d01a60018f33006a3be407a813d010e045c42788cd00aa3f7c2888fdd0a1e378402d854b0f1601a47bf80d51fa653dc119822908ca3f147d884bf06c215a415a83b681ab0cf47f08235042a3f12034c08700063ccc01a8ef901ea49240e280551fbe000c79985111fba1b440d681b5098a3d4c7eb8069228d021e02a8fdf006a141c77c405580063ccc01a8ef9027a01542de80d51efe021c06c81a301aa037601a8d9e81b303547bf80031e6606b406c8f5281ab171c02a406f84ca01ba02ac0d51ea610447bf80dd00063ccc0a1805481bb00d470340d98006325c36840d5806a03549688d9e81ab325c0018411060900d6124803480d30b041668069000d031e07e8fda806b000c7998f7f006a03547a980c70b7a021ca0b40c7806a031c7bf8fdf0b7e29da06ac003192e1b445148035818e3f7c7bf80031e66010406a80ff27264f047e980d90b7a122464b89b701121b4424f817b1fb6248c01a845911c2074c00340d9818e3f7c7bf80031bc212242df82650da22c2a06acf7f031a3d4a063cf7f02ba0b9c0638f7f010e16f40018f332822505c7a940c79bc20574236826d00ad021e06e80d901aa031c7e28e511d4e131c04340c79bc2037406c80d51f8a3944753945f2082126c25082b8815b063c7a94069844e3ec2001c003008b054c07940039efe01a400185bf1fbd000e03485bd01c63dfc0a180df1bc2055ca1e8f53015a44a40f88ef9284650547ee8025003e01140a58fd3145206c40018fd71f3e0db406080c7134a11c47f0845713da1e2c96b414ba87a3d4c06f8f7f03aa28a2056cf7f287a3d4c75381af015901a67bf80e300d22d147a981d5015b037c5144069829a3f74071843b029a3f740a58fdf015a3dfc071814301be104c8c9806882973dfc7e9814b029a3f74071814301be50f47a981e3039e219c41f81f11d4e48a42529463004e498a0f8c463281e009ca1141e3a87a3d4c23180e31efe06bca1181f11d4d05368c380e323263f7c22a8f7f029a0114071814301be3be40348b451ea607540e788691092320a0eac1b103c501a677c8fdf00d253740ea81f79fa608bc0fb41d59fbe3be40188f7f029a37c2034cf7f006205346f88fd31efe05340ea822b00d107de13b8f9e83c70d747eb40e381be3dfc0a1850f0a4214bc7ee80451fbe11540718ef900623dfc7ef814d0b7e141c6eb882e8287036406a8e5126d23a9a071c52b1bc2103c81540dfa4fe367a06dc78b01630c7c02940ad85c6185a02ec1430a223f6c7f08457005e01040588fc5015a109c4d088bd1172231421f80e30c0a182c31984a51f62036c02e40ad80823f847ed8511028602c47e28535080e115c01780df118a238c2a394f70c72208406c80ad1efd037e0588fc508ae00bc21f80e30c0a182c315862f094a3ec48f280dba3d6034c75340b188ae00bc06d8235105220848f28879118a109c315843e815b050c7ed92330b7a12642114087a3fa09a404380df1bc202c413d828d1f3e0b5c820840d05460bd415e8fe1156602b47d88fdb1fba078c0fb886f238909de7e98de1045208cc11b8fb11f8a3f841a28276860b1b4451442e7831a49847a9400f801e085c3d382fb24b90b8e22a84591fba102c7ed42d988ce127ca1a885e855716f40ed426d984e1572008c24708ce03c400841a9a9ce06740d48f7884c3348418241f1804e503a0b5c73506721132006c6630b56013c1b982ab054629dc00686dd02d630cc0f8817f04c22f1424e8be284c31d6c3ef85af05462c2c1308f3f207e39e405f8c0a84c32c2c6f78c0b05622234348826c83e30aac00686dd0fbe)) (q (ReplayFast.packedGroup 6 0x4cbc08e8bc081a7010c35a85c90902398c16e940301a5010e35a85c90902398c853859d00420b743e48cad01a6113c35e84d902c6010c5d041638222010c6268bcf1856175c0b141178b92172c08b40198f921ad400c41318b922a0c02c802105ba16f46018c53214e1c542cf859d18ca00940f98c310a7613c40988c5b09b231840218559043e0f920d1c6a90b921f241268253148611fc17a93390db2026426f834329fa43cc833419f8b9200820cacb5706422d1a0c9c57d14d9063e34c83c7110e23ac12b82728303305c612818114e1061eab48dd1030d058e3b984f102c506363be82ac82d7204c03c881a82c71d648ae416184a211e43e19251123244044a9867082a3127c56a40a989021ae405494b6829703b41bc40ef8bda141c0774103879e052a077c5051e0503960108be2819723b427a88b30cd620c203bd1e100ee251a03cc80117b101ae176925b055101960938071024a007c05790551a724e4c81c8a9d241e1f248159109214e126c26c84c70e4a298c1e381bd00ca032c521806b14521fe4465406b94960c2403582ce80cb4594093948b00f20494013842f02061f2464a811d0a52075c7f78ff31fe2141431b40578f2e1ebc28f404ba04e0cdc58789c080932a240168ac0803b012400e804b00c20c3c86980650f9e015c26784e109b2172c057848914de29b45418a7317d632c453d40578092007402b80ad83b60bfa032c01d0092015c03285c905fd01fe3e78f6301ca0ccc0564065861e17540778161206a0d3a025c5b5099e16ea00ec7830f9e002c18781fb00c2002c03f801d15290126187800b0096012426984e1001602e42db4049861e012400587cf0f1202e41c28065007e13342db407d861e248c1e14049801601f4024807100f20c3c00587cf20e60f0c2af815102c605ac3c480b906b6269c0f38b21155e09d4a7a910f1f7d058e187807900e2064c0a8d07306ba05444d34049861e002c3e7807d081e02e494a83c3009208420aec80315c9015e02b913d061e015c1a7816306a6090c0ef405782ba015c0ef830f02ba063402b818f0a463ddc125819e831f0c3c1e187cf20e60da40c7807302ba015c23681930b86158a0c9c16b1c7d063e11e8239069906360bd825c80af1df43e7805682f7091c596416d82ba0bfa0b5c38f072200fa0afc95511b22e1c538415784ca234a0a6c2c514ed052e1f5800281c30fa4070414385aa0a94521409d813a112a088ca2902222c042cb8b0482232c140888b0b0b1a28a2088cb0502222c5c2d081428223044458281439612160451441118b3a044458a8b050b3228a2088cb070ee62c1435a9055162604443a584d916220bc46e88b0d12aa1d8446f88d9119e42e4a098791046e0a1c5144141aa5a04bc611413d827a06540c98e22827b3b3c0d38e30825f54b46408a70823b2b8c56d8c5c823744b453b411988d63d9a08bd1090e56027c35a9165203619a430e9472820f203c08386450232170c3dd410786e6041c08b8c228233138426f8046822f041c26c8bf50b06305c2cf85a1190207245548ab115422fac54c410789b20dcca9640fd8a0e3c1207ac2d104de001a071c04307c903862a9800281a705fca3a8481296d027e0698f6701a60084656809e81bb0adc17e40d3995a500c010846a804b01640108bf501a634e40128cd701a6008402c8bf50e2a014c2d086b50fb61cac80d940309b2010c60f4025804201645fa87150049034e02c8bf50d6a1f84010812307ca0084091817f0f92034c815939d1ece09944698b0481a7008402c8bf50e2a305c2bd8663024605b40bf86b50fc245943e481911d9e006ca1486a5034e0f6c718826505120a3c0318e8509b2001c7a5815301ae19741938f191eba2ebc5d1863b01a501662cb80590d6e1f8406e828109221f244db83430d02398c65340dd81ba0e8c66b40dd892200849ce9393024e04940388bd281b3099c20184ea80b312440108059038a036402c81c519ae01640e28f6700424e4a06cd273013f371c0c840598922330404f83a300b253c40c840598042371c72140258b96014a010c0250042002c3ed86a929a62ff42cb8c1e804b009401094d319510096010802529fe0f7ca6990270b42167402c8b4d177e2fdc60188dd160101660109027198253fc1ef8025004216742d080590b2e3054582897f184901662cb8bc28043534c53680d929fe0f7c8b28a7914e2016454180dd004229fa06ec0c5291d0166813800b0fb61aa449480de804b016400587db0d52409ca7f802101ba100417e800700260772010c30d00161f6c35494d3204e53fc8b287c90efa0e4c08d91cb00ae00c45b9901d1716081c7df8021004a0dec05989892616335c06fc2fd03ba001a06ed02729a6002c3ed86a929fe004c5368a7700b2076c1f883df22ca396c30e80dd237229e454192df14fd037672684311c65036600587db0d5229f202cc0df0f92459481380d900161f6c354867b0ce653fc1ef94d301ba28a40bf856f048a32c453e865315c63fa402c90fb04f20b6a06fc7c922ca409c06c801329fd0376a7f80dd0026002c3ed86a903b6534c3e48a2914ee36fc06f84251706505206fd4d31c26334a06ed02722ca1f2406cc77d2396015c5f240ad819a1b5c1124015815a10b400a40d591a628a2069c14106f903463e5831a818f) (q (ReplayFast.packedGroup 6 0x3aca024c78b003e07d447d85ab182d00f600f8567198d00e65148029803e036a013c78b063e007c0298a830222009c014878b063e007c0298a37075e298a014c78b063e007c02980390e9a044400f8027018a47a44a990070052298c184878b063e1adc5c28a710602512c907804909ee1e241e383250f4a16a402d8a6f019a290c20188368073009c06291e912a6401c0148a63061200e43a68b8514e201241e383250d6e007c5b187a50e4a1cac01e805b08063bf2024c76b25de0e9c27781670b12406c53640398f16007c0fa8a71003e02c2013c78b063e007c029802680531e2c18f801f00a61dac00f8029018a057c8f4402982221dac00f8a71170e24d47fc8038804f009c088876b14e229d401c895511b200a48448a730c4e02e43b08a790c6a18ac53e80a314f602dc2d48a6e8053007c3b581110072255446f8a7103ea1e2c0ed850f060200a42ad881902523e3c79d81b5015a0ec43804039a3a643d4051402994e2237c811801f14e2542412084c91cc1009e2b3857501f5007e2e580270f92007c33986b70879007e028805d0052169c0138065009228a42d2803900b2517c2e491650f920d2407583e7015e1fe436d8023003e232c329811d08624ff4077406581a200a202ec0270b92014401480211496459482a90a700ba0f1c03285a70b4a28a404f85c3093e02ca013c5c922ca00a42d0802700721ad488490a70e4a42d48ca94b70d021fea01cc051005216842de807b0b4a169c08d90b50192123c04d803880f71724010939322ca014401485a10b7a169c08d94cd216a123c03d809b8d521b542289510804f009c02c85c922ca53342e1809a813f014401485a1182e2a6407d8a6515422ab40b884f508f20c243b783aa8137014453885c9016501ee0598049955600b60168bf480730124555857d1521009e2e490a7078e4424263916520aa1ad402c80510052008452585a100f6026c26a84d90b4a170c5148139125247740138a4314c629cc01c842f296e0fcc24b864911d211cc45a811d11ea03bc4598c168137172402880d50b92442439286b500521f248d1819b0a9101ee3928a2900f60554494853e80f7170c26c948b02ca24a404d91a300f5026e36d910506da188203dca29023a2f8202cc0510b920084514902b024a007c3cf88d280a300a42d085c900f6136402c805117f101ee01485a100a230dc01485c91252172401485a100f605fc02885cb234612144698b0880f700a42e485a100a201ec22d839d03a20e6203dc0290b4217240f580e480a31724028404387ca22dc00140298052249c03d809b14fe00a42b3804301f615f40cf809b14960b7453c8a6d09b20c8453e409b8052159c021858101f5010e01485c90086298c028c5810049010e2e480d30b920b74014819f00f6010c35b87e1078e249c02884f30b02292c53f876b12c222c489a811080a301442c08a7880a3009455340438052249c014805100862f0c5e784d91149010e02880430e8a01ec0cf82dd0d822f2c5e88b8d03162d2a028c19f0052159c0c0805105ba01ec07e819f0052172436081110cce029c0c3884d19722e7a028c0fd013e01ec0288c0f099e3172028c19f00520b743b58051183e133c602405189e6014426c84cf0afa2fca028cc4d1742303402884c7013503f604f807b033e0b745ad8b51169e06542678b58813f01ec0cf802905ba027c5ad8b51032a15f45ac84d91699027e04f80fd033e0b745cf40fd80f6067c04f8ba30ed60944366802908f21f142eb869f11f2255c0b78110813f00a403d82dd013e0fdc088409f87921b34928809f22021a7c4ad909d0ed6313a04fc6cd02c1010e2e4819f00864e4c81587db0d6e330c8848dc7024e4e74a9284bb11a63d9c5144043833e00a42b380430246027a021c0430ba2067c2e487db0d6e44240148e4d1992064a021c2dd0b924424a6685c9008602ce07e8a411fd9010e2e487db0d6e330c03d819f05ba30940128042813f06045e1407ba0aa027c03d8a6c813f01ec538857d005101ee82a80290ace326c2e48058805300a42e4809f08b601ec53a84d90165027e2e48029013e02cc0148a74813f172c2e4802100520b7438a90a709b20f9404f8ac714962afc5608a3b034a2b0a05ac6c105a61baa03dc5c9004200a461b807b14ea02ce02c8bf880f7172407190a6805301ec09885c92a22045c01482dd299a172c72680210166046453640b39c9a1aa401080591c6628a41f2807f0166126470781b7035e395c1d88e3081673abc0db81af1fc60ec47ac407b816604c2039c07b00e6139a059c029022e058c2e480210b96068c05981270b3e5492059c5c9004a044c2e4811119ae268c05a92730166023468280710b3a1e720d1c0290b3e069c53e4163805217240108162822f00a42e48021022e058e52580591725045e2e480290d6e167c3f083e1078e550c08b811102c61dac0d181a7805a29b208bc5c905ba00a435b859f0fc20f841e395430222058c3b581a314da298c0628a7d14f2045c53741a380b22efc16f8bf282c729fc02c8bfe822f175c34e81a3248100a62e4802901a700945384043949e28e45538aad034a2aaa014c5c9214e008435a84811cc64e4c64b859d0e2a0b7402184d92806034ca5b83b102ee11442e58029022e082c5258a291a3a037c09c8b450dbe) (ReplayFast.packedGroup 6 0xc8ca80270c2a335c0c18d1c804f491c3038d1c80430f1c0104025800a30ea010c9ef155e367a00fc00502050036494800c800b007c0028cc680330c44220400f903a29ea002c00f000a00a400f837309c5003e00f866303b60014014890d0116138a002c0050616003a002c00f0042002c00f80050cc6076c00c84810d6a0444014830111f616e43fa87f10fe60e6c0848084801f007c02d80058052120400f93051076059c35a885106e61d6c0888005001e292c53e8a83007a0092007c0190c3a1ad442880290902007c982883b03b60dcc3ad800f0f9216e42b781e50ef600ec25e8afd010e386c21280271c31006635a801f000a00a46458a4b00a64c1401c85b8801f00640258065001d012e00c804b07e200a400f85ab00ae1cac399856d021a11243fe87d90fe6198c1808109022223ec0ed808480af0fc4090801f0096004c002824514950066025801f07be0064009805680330fc400c404b87e201641cb80590016007c025856f048a439a025c01f03b601640058db707e246ac025805c80cb00a400f810a80bb01640058db707e200a406281a715064a0c53e4059803e016402dc05300ad016601480592032007c4f984e280b3007c02b805303b61d6c0808cea80af001452540519a4a30c2024c0bb150500a62d6801f022216a400281db0092409c014805700a229da02bc48700ae15cc27780050b52007c088804903b600a4813805914e62a0c53880250ee614dc06287eb12aa256446f88251316170202cc7a10b1a30545a8897f1785015e00285a9003e044402481db0052409c0b3802500a21e84688902700ae25fc2c68b5080af16345e14051803e30a45e48c4912fe2d52012c01f03b600a4813800b14e62a0c5318a37018a1dcc3f5825112a6401caaf83ad078e0c1c01290e68093007c5258d6b17390096010801f0f920092014c01f0042546c00f87c907be0c3c012c05705fd006608a841c801f00140888ba707ee2e32006c00b041d001600c831f003e00a400f80051cc20014012880914fa00345418051009216a4539850d12ae221c360875b0d6a36dc00783c7172a070451b8a4303ba107c127818f14f101260128005001a2a0c028880914fa1d6c0d38db7009229cc01ec1e5060e00f2024c01f004a20240028a7d034e29bc0068a8314ee1d6c3b9850d12ae255447588df001e2e5451b869914e25154a91902303ba189c21a8bbd0481003e3ad800f1b6d00f61e3877b09ee147408883ed02ce28c2007c005001a00944048a7d063e038a002c01f1926003c002831f004a00343be801f10121d6c3e485b9193a121c00f81db007a0cdc1f294e501b100f630e801f03b61f2408782c900562ae404a8da90fb20bdc26e400f863e0094404875b0f921dec64e8025101216a400f800f0a3a138a007c31f001a1d6c002877b03ca16a430e84f7003e04440ed87c90592005c55c848d011e36a41f2803b004e386c0df826706d6056c00782d4804f1dec3ad87c9080603041ab8c950a6621ccaa84005863e0014012875b001a02e400f81db10121d6c3e48b95004e1df42dc8487007a061419b87d906ce037471c858d0266307a01ec01f03b614b41f681011b51009e00f875b0f9232749c987332819001600f800d004a2024621800507aa2d545db8026800b007c649800d004a007c4048c43004e1d6c05c800500920094006801f1892310418f90f512ae2444443890b1852202462180270d821d6c3e481130efa0e0c19a8b77007a2e545aa8cff05fa093c0c78eea807b007c6208c3f27ea107cab3906d16aa03e46054005801a009400f88091886009c62486c10eb61f243bc803d18521dcc3f3895712aa221c02484f100b20c1c0fd800516ee017461f841f00b5017600f880918861d6c7de909b03de030c02dcb9516a9016644f801f18921f0c20d81ef122e30fc7de909a8093007c60c403d801a009400f88091886009c01cc75b0171009e00f8c49063e04446628bc9061205a425b4025a2ca0dcc18f875b0f920e3400f802703b61d6c88481110072071c76f8113004900e600f9356804f007c3ad91091cc1003600c801f063e003401487fd01c9003600680270eb616b4982801f09c9009e00f8019016229fa006cf6b003e0ed400f8019004e3114006806f0929009e00f8019063e009c014c05314fd009e3fe894f095a009c0148b6f0b5e1252014c4ad0ffa253c1e64027803e076c0888019004e30e449587fd095a253c17e8b7516a602fc8d18e88804f129400c857b14fe4c140d340198f16007c3318027005200642d58b84803300a4539802914e21e2c0138029007200f43b7801f11f600643a68795127a23ac49a88c90092016406484f10ab6076c53187c7061208246fe8d83036a10ca02cc6e914e2408c18a83fd298e16b451b8a6f0482260434c81dd28a901263b7874d14ea01242ba80fb178501263e28048803301440148a730ede14f401e8039004e16b453780192a521d8453c4019803e39845388a730ede14f43c183810e9a29bca94916314f229ec36d8513003222c447f824d0b8201642ad88c9126a1e44313866d0d61016609481b5035a0a4c8858a6280a3007c66340498612032a01ec029007a29f40148027009229d401386d50ffe00e4014878b003e16ac18088d50b5a290c53780bf1e9a1b543ff87c90132)))) (q (q (ReplayFast.packedGroup 6 0x1ba404740c18df2013a05ec6f7009d02d6356804e815f1ba437340ad8dd20c0a055c4d9009d02a63748652812b133c0274085a5b60212049c01f001d01e603c8cc6811b3544687401987ba0062045c48b00c901f635583b2809f307c53e8599009d01de06688d280eb0a7c76f4057a27e3f92026c75304324c4c3b8821f15b900de37480948063338c5918e5e803f0ff4013401984b21f3c207807d03fa0132006c00d14e5003e0608c1901ae16640608074801b003453180651506003c521801915e228da00cc01f14ea003c5218a6300ca0034541877323f6254c803898f14961b3c1fa80d70032175c2ec87110e3e199453c8a7b208e0f1c86f820318f2059c31382e914fe0e043c9401980ca034c00f8a75001e290c5318065001a2a0c3b991fb12a6401c4c78a4b1046255446c88df07ea006428183a912be1a540b38a7914fa167c56f8a71011a29fa00cc61d00ca0f1c3e9859f001e290c5318065001a2a0c3b991fb12a6401c4c78a4b12aa237c3e38a7109e2377418380190efa1e1c53f82410fc900663e68019017a036410180a8803f0a6c032400f80ca122c006800f14ee007c0558057011600da00fc00d00ca003c53b87cd011e00c400f86e5090e098c049400f8f9a0034541877300ca003c53e80310dca121c538807704c654c203bc06514e21d445418057018a425a018ca7d001a2a0c0328a6314de069c899895310460a845258031146e32fc5384031a266255c4888a8d14f624ecab380dc801f00c42cf800d14fe2a0c537913312aa237c53895090a76003a006c077001a168453b400d80ee00340578a7d015a02ac00f40ad80ee00340578a7d00ca200c53f87470a7a02ac02b8a3704b6252446f88d90b5a186c537862724f629ec40e8a708157019419780938b1e29b203bce5d00ee00365148a43001a05fc0558b8514ee01e42d38a6f017e441c742400d815e29f428785a1012602b40068300815b168440183008127290c0578a7d0b4229dc2878093100629fc29e8a2914c602b42d680e114dd024e51480af14fa168453b8a430daa1f2c0068a7f0a7a007c35685ad012654d453740af80ca28a4531869501aa29dc0578a430b4e02d2057c0d5015d038625282a3265a24748a3920703750376a3d8a7881af29dc06ac2c500c9032e03c8a82815f01dc53b408d8d361a54496853b0c4e437c56986a11536406c40e87330a122b4201bc08d00631df4018400d8eee0032018ca63001a203c4018a770062015c0458037148602bc1fa8497220225340708064806f0034018808b00ae203c401849300ca00dc5258753146e2a0c53d86a30d8e1452057ca4b006f44f4420913d072617ec06e80d5166900c6032800d101e29dc4018a630062032c057830b1af900c6006880f100600c401b8047015e011c1c9800b0a9a1914313830b001a011c1c9830d101e29dc4018a6301ae1f0488c8aa681af0e4c186834724fe33341bd83f1041a035c4af89431ff213a43f68ac70aea2ac206bcad914d62b4201bc0310d5a00344078a771006298c06b8a4b01ca1f3401b8a430db20bd412a823e806f0fd401b40e5801a203c66340d7815e03561858cc6806f495c34d858b154d00c6134800d10061e2c3748a63006e2b7c0f78a4b06121d4c018895d09260834521825307ea547c1959257074a22c432f888b113e0abc159832d01ae051c165403195be011c2fd803105b2207a018c00d101e29dc401858b05e6211a006c01f020e298c06a867f001600348e5830d072600c428f40b594de0ac42d08a7481231a5431880b480df28ec048806e81c729fc02585991841027613486e901c501de200802780f224a401340458f761edc2379084804f044403c85a70b7a441c2d08045004e027468e811b00f216945a28783220a01dc3f7404580f2168407285a7220e05fc02286e081cb1e0c03c91050b4a4cd418a814b23b9038e04a850a81c3403c2c58a3881b7036c8a383c4804f009c04e403b807602e400140dd8eba192caa640af811e003404c408d8132000a011c13d0322039c057808d0046381c904828f013615cc06e80e10b1a02cc2e3937a81c306445fa85910b964dea06ec72b086251bc95040db84be461206cc7cd05860e52002c0050281035600280e081a7001409740d1800a065a065c0050aa50326002813e818f001406340c3800a0f62060c0050af102ee00289e4817300141e840b7800a3882058c005125d02b60028ce6814f00144da40a3800a351204fc0051d99026e0028a948133001440a4095800a05aa047c005102d022e00283ea810f00146004085800a2dea03dc00515cd01d60028c4680df001451f4065800a2a02031c00518b101760028c1080b700146174059800a319a027c00518bd011e00283e8807f136c26a804680670d748c98428801b0e4c019803f085209f402788030019013e35681e0807f00cc1a38519100608043be86ad0016013c163803f0d1601d417c9025053a018c17f403f872600cc100800b03b200fc236954c809f05640b64033800a01648e583930efa002c3dc86f10ca219140ae8033061a0d44356927f06f64194a7e804f088e0a1410d820500e2332c20a404f800a1f34027405987260c343c7835080af00141e7404b800a318a01ecd8b1aae06cc694403b800a0fba01cc59d00530014aac40278042) (ReplayFast.packedGroup 6 0x964011801b00020f0c1e380090132032c2ce812b12a6208c53f80651ffe29b412c87cf090201f2004c01307f6006c521801502220ca418a825900020f0c00d80091496008c00a801307f604441cf801f031200649d4835d00ed006618a8259078602d42b3839f00fe0064742401f9496159c35292071d0a092400cc269264e399c74d80f7051e0a0c7078083000e020441a81748003004c1fd801b14860024525801502220ec48a380190d4a5504000800314de02fc73383251d4900660049393002600541fd91470762006c52180091496008c0888001004a006406b859d06ba007a012c003064a0ca4733401986523a92000c023016a096400c80c10001006600983b1004602f400c401b8036172401a401b862a002412c803d078605dc01280350026008c055801a807b00d400a801307f6002405385cb022206240c840358012014a011c0090046014c049801500260fec4d583f10222290c0d38a8305da55a405789572116209c53780bf095219bc33084ab0566190c21a820d0c4e188a011c037002a004c1fd809302220c5400482590b3a008c1e183c70b9606240c88a4b034e011c17640238b9605dc00983b1006e00240118025824a367a011c00900260fec00a80370b3a0ec401180030ade05e48a381670b7a0fc4049811104b2292c521813b034e2a0c35c82ed025602bc4aa803d11b2009406990e920ae27fc1928074804b29fc3a680370826001c14c8d0305ca29bc4b28145017e070c2f98eb50dfa33da011c003228e0444815835d06da47846cf80d31496290c00382a714de0c948b74015802a167c014401b81e60564038802324aa0ec40d54015812600542da82590206024c00983f10012014c5258a83028a1acc725806514fe024453d40158b52331a009c009006a014c01285a30036009401a831504b20f143e7859f0026005401b80e1013500560888d1d04ca47fc07f8cd68027009400982a3006a0c5412c83c500121f3c815810523c2181c04b91ff002a034c080401b804a004c15180090d4a006c07981530442167c99a402580260a8c01a831504b20f140888009004a0fe4024805300960714352942900361044076804106ea0884603821d0b9a015a025c009022209648068315078a059c01a80130546036c01283f900a6172468e91bb2056067478040498072014a012c093004a0162020c3150546036c08880bf1d1a484c7554025812631ec01a4013806a01040428035004a161c00481e9043e096480683c70126004c024859f04d6276c03480c4809307a410f809501a21a5464689db04321dc462b4025843e00d412c900d012600243e780130072027c024802501a2167c64687e712ae244402e8063009653b402d40498ace025417d8585010d010601a8093070e024c5be809300b2024c632800903d2096480683c70126034410f8035002600e42cf8c5b0d2a1f544a5891100a205ca01ac259201a0f1c18a83c50126002401a8179008201240338a4280930a8c02480cf02062a0c03284ed14fd010601a80930012292c12c900d078e044402a80671486012475580bf1506473c4a988230082040c5374067949603445418065009b1b0434a804c80ab024c2e48098806b015453b85c9011a015453b8093062a09641e2900d0012172c01a85bb098e117a01ac1111a3a04140be8789026a14ac148809b00ce01b411d803480db050c11c806c811b0c5412c8c97078901a618a8259078a47fc3e780b500d20b5c0558f8080d309643e7810101ce036a02ac0930b7a02642de81db062a09641e285b700aa16f425c82130145015608880970982041468e40478d7a04ec54187e712a6208c020c80700c900d63928199006900860598a7080331f3c05a80e504b20104084400987ba002401b801c80130e8c1ee801d0126096483983f1061e0d2c3e784830012099407e806901c500261ee848302220074001809304b241cc1f8830f0696518402380e300d2022400c803300aa00840bb80090f0e02a40464055826e0152034c29d09121a4402aca8309ae29e2023c55f003a03c4056403d8f0e0152018c0b9006200f4023806901864e4c4dc81111b5206a4074826519f24c3c78f4069808e00f4061806901ba00c44dc80c902fe15c420180e728050376018803d008e032472480dd1b3e044e2e4808e81bb00f4061804700d1032601e80471b524e4c018c04701ba02e4064803d022240ac01889c10292099206ec0b9066e00f205cc04703b617340648002812b16dc01c85ba80d31fd4001403d807a00342d2809514c6044403280690969025601e80438b3a003201ec0651496044453184b31cba2a0c2d5800c803f044404a93cd1a3a00f40558043003e0eec06e80030b7615c405c89b701aa0422021c111012a4f3468e803d008605fc2b885a10225007e04a8111003e0ec49e68d1c803f025408888d3003e441c06885ba822b0c2c006411381ce100a022c6e9008901ce3748150809f1ba4039401d803a013a083c107009d01fe03f804e821b1ba413040df8dd2037a068c0d1009d042e3749524821353d40274103886e013a080c42b009d01f603e804e81fb1ba49de40fb8dd2315207cc6e9279d03be3748a1081cf0bbc02740e5a53e013a070c2eb009d0376986804e81ab09d402740d38dd247ba066c6e925150316886804e811f)) (q (ReplayFast.packedGroup 5 0x464db823d009e0a5c0a1859f2329002614a81a6800700042e485c3239600ea000c0170046009404980012806001c2e485c30006167409d8a7314e228dc0328a8314fe1d444ed853b04de3962001c017000e008c00080250126004426385c9002a500c08882e1192e172c2dd806f08a603d4004801f000500460d3859f08bd001e2e480070036005c01185c90b86007400880138b3e12e425880128023005c01180f1020e17242e1801107f60332008c0f1002e008c4dc81110b92325c2e185cb1a3a041493f8097019a1df47718315043e5514145805f0506011415f8011057602cc016401d820e03bc10b87ba803726e42e4801b01fe49fc04b801d24a6009c06a8006804f005c01180010222172464b85cb1a3a001c00f83b901f205ec00a401d802e008c000859d0b4204ec01280bb07fe2a0a00dc0170046172464b85cb0036009c00e859f0b3a15c4012813b0002044405d83ff1a3a001c5748a9f15761e7407d8ab1043e2b8200ec027002e008c00081110b92325c2e5801d1a3a001c08280f124a600ac01783c7201900be525800100de0b3c00080bb07fe1dac03d804d013900ae186810c8037005c01180010b920ee400d801d000e03c40868014803b02ac04d401b802e008c00f80010b92325c2e185cb0b3a168409d801d003600960558004803702ec1ff801a803b04ec0008111003a00cc05d83ff00ea53542838ab0804700c408a817e803f46541d88042802f17242e5802b003e008c66b808901d6410c1d8810f28ea00c48ca80d9002e0d7c1a84023807200ac00f83b128ea193401891950b4204442e48c970b86172c93f943f1c920d1c01182d11a2a0b844cf8d170b7a00bc0d0822d29aa27fc6da8e9322be3e3422a812d105e20e42cb80a48047044464b82d1232a15c40d083b1137204440038501029e02c200fc5c3003e172401291cb0b9600ac00f8023006a0e82012c02b003e26e42e485c3006200940bf40358776047a00fc5c90b96367c2e485cb000627bc00f89b6805717242e5802b1b3e172c64b85c9006a0442015c1110b92325c2e5802b006b49fc68e402b804e26e401c85c9192e170c2e58035136e0efca01828f0112217c24d80eb097a02ac26384d50a5a16ec01e804102ee011c3dd8365082e00ac0f68613257a02ba023c111168a3472020c031064602da01ec1110012000407440358b92172c66b40258ade002c0c640239372008c8ca83b10ade111c01840238b92367a00fc4db0b92122472480010a4d006e0638002803312140ab8f66802b00c4000803a8027084c04d4009806e3472000c001002a024c04a400180260fec1f88093062a) (q (ReplayFast.packedGroup 3 0x2a0c0038773029a0014006800300120f1c18a855f01be096400083c2801307344ed400794e6001601480650b3a0532001c00300160014049800d006e028403c800580ca000c0028a73011e032c2868953104600dc00687cf0d2a022c53887510faa0f1c0308446800b00e404740038062024c08940018002041c00280170046001c2e480090002170c3dd8627000609642638011020a49fc03586bd00260f1c1ee8a4b1afe0192009c2e11c0a01cc0104011802e008c04985cb0b92002400085c30f76189c0888c97133229bc0328a832006428c0fc4009800200fc00b8023192e1724003800305c2004400480130215) (ReplayFast.packedGroup 1 0x2003c2e585c9002e04441de8018800301941628a77004a0194002800d0126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35036 : (runProg 6 (evenMask 217) (s35036,get4 s35036 0) p35036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h91 h96 h104 h106 h111
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35036 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3293,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z901,Z4598,Z901,Z901⟩,⟨(R u91 Z1597 91),(R (R Z5596 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2610,(R Z6688 u64 64),Z2610,Z2610⟩⟩,⟨⟨(R u1 Z176 1),Z3506,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1110,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1110,Z1110⟩,⟨(R u117 Z1905 117),Z5699,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2744 117),Z6924,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3762,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1232 u96 96),(R (R (R Z4979 u32 32) u79 79) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2131 u106 106),Z5994,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 Z2899 104),(R Z7144 u64 64),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z4070 u32 32) u79 79) u96 96),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1394,Z5266,Z1394,Z1394⟩,⟨(R u46 Z2355 46),Z6322,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u121 Z3037 121),Z7453,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3327,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z966,Z4694,Z966,Z966⟩,⟨Z1729,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1729,Z1729⟩,⟨Z2661,Z6746,Z2661,Z2661⟩⟩,⟨⟨Z249,Z3570,Z249,Z249⟩,⟨Z1128,(R (R Z4859 u78 78) u106 106),Z1128,Z1128⟩,⟨(R u104 Z1966 104),(R Z5768 u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2761 53),Z6973,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3826,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1290,(R (R Z5012 u79 79) u106 106),Z1290,Z1290⟩,⟨(R u111 Z2222 111),Z6074,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2928 57),Z7193,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u46 Z667 46),Z4291,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1448,(R (R Z5348 u32 32) u96 96),Z1448,Z1448⟩,⟨(R u111 Z2430 111),Z6402,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3090,(R Z7545 u64 64),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3384,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4767 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1790,(R (R Z5633 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2693,Z6791,Z2693,Z2693⟩⟩,⟨⟨Z302,Z3637,Z302,Z302⟩,⟨Z1163,(R Z4879 u78 78),Z1163,Z1163⟩,⟨(R u111 Z2018 111),Z5794,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2808 53),(R Z7052 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3868,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1328,(R Z5045 u79 79),Z1328,Z1328⟩,⟨Z2256,Z6162,Z2256,Z2256⟩,⟨(R u121 Z2944 121),Z7297,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z728 u47 47),(R (R Z4454 u32 32) u96 96),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1497,(R (R Z5510 u32 32) u96 96),Z1497,Z1497⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),(R Z6490 u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7647,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3446,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R Z4798 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z5649 u32 32) u96 96),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2724 53),Z6889,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3721,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1182,(R Z4897 u78 78),Z1182,Z1182⟩,⟨(R u104 Z2076 104),Z5845,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u117 Z2846 117),Z7083,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z3976 u78 78) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1375 91),Z5136,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2292 u106 106),Z6250,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2977 121),Z7400,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4504,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1535,(R Z5549 u106 106),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6568 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3208 u110 110),(R Z7768 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3301,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z914,Z4642,Z914,Z914⟩,⟨(R u1 Z1666 1),(R (R Z5600 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2622,Z6716,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z206 65),Z3534,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1116,(R Z4841 u78 78),Z1116,Z1116⟩,⟨(R u117 Z1913 117),(R Z5715 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2749 117),Z6934,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3778,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z4983 u32 32) u79 79) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z6022,Z2151,Z2151⟩,⟨(R u104 Z2904 104),(R Z7166 u64 64),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z654,Z4127,Z654,Z654⟩,⟨(R Z1418 u27 27),Z5282,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u46 Z2359 46),(R Z6346 u64 64),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7463,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3351,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1738,(R (R Z5618 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2667,Z6764,Z2667,Z2667⟩⟩,⟨⟨Z264,Z3585,Z264,Z264⟩,⟨Z1137,(R (R Z4863 u78 78) u106 106),Z1137,Z1137⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5773 u106 106),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u117 Z2781 117),Z7004,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z493,Z3830,Z493,Z493⟩,⟨Z1305,(R (R Z5018 u79 79) u106 106),Z1305,Z1305⟩,⟨(R u111 Z2226 111),(R Z6100 u64 64),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2932 121),Z7228,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u46 Z671 46),(R (R Z4372 u32 32) u96 96),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1471,(R Z5353 u106 106),Z1471,Z1471⟩,⟨(R u111 Z2438 111),Z6422,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3094,Z7576,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3413,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4785 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1814,(R (R Z5637 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2700,Z6797,Z2700,Z2700⟩⟩,⟨⟨(R Z329 u79 79),Z3647,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1167,(R Z4883 u78 78),Z1167,Z1167⟩,⟨(R u104 Z2059 104),Z5818,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u53 Z2818 53),Z7059,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3876,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1334,Z5087,Z1334,Z1334⟩,⟨Z2267,Z6174,Z2267,Z2267⟩,⟨(R u57 Z2948 57),(R Z7306 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z771,(R (R Z4462 u32 32) u96 96),Z771,Z771⟩,⟨Z1505,(R (R Z5514 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u111 (R u104 Z2488 104) 111),Z6506,(R u111 (R u104 Z2488 104) 111),(R u111 (R u104 Z2488 104) 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7659 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3470,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1076,(R Z4820 u78 78),Z1076,Z1076⟩,⟨(R u68 Z1859 68),(R Z5663 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z6901,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3729,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1198,(R Z4902 u78 78),Z1198,Z1198⟩,⟨(R u104 Z2080 104),Z5867,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2859,(R Z7106 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z602,(R (R (R Z3999 u32 32) u78 78) u96 96),Z602,Z602⟩,⟨(R u91 Z1379 91),Z5192,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 Z2300 46),Z6274,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z2999,Z7423,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z843 65),Z4534,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5559,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2582,Z6602,Z2582,Z2582⟩,⟨(R Z3233 u64 64),(R Z7796 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3311,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,Z4658,Z940,Z940⟩,⟨(R u65 Z1698 65),(R (R Z5606 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z6732,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z213 65),Z3545,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1120,(R Z4845 u78 78),Z1120,Z1120⟩,⟨Z1924,(R Z5755 u106 106),Z1924,Z1924⟩,⟨Z2753,Z6941,Z2753,Z2753⟩⟩,⟨⟨Z440,Z3789,Z440,Z440⟩,⟨(R u121 Z1270 121),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6038,Z2198,Z2198⟩,⟨(R u57 Z2916 57),Z7178,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z658,(R (R Z4202 u32 32) u96 96),Z658,Z658⟩,⟨(R u91 Z1423 91),Z5339,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2363 46),Z6358,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R Z3073 u64 64),(R Z7488 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3357,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4744 u78 78) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1763 u106 106),(R (R Z5624 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2671,(R Z6778 u64 64),Z2671,Z2671⟩⟩,⟨⟨Z277,Z3593,Z277,Z277⟩,⟨Z1153,(R (R Z4867 u78 78) u106 106),Z1153,Z1153⟩,⟨(R u111 (R u104 Z2005 104) 111),(R Z5777 u106 106),(R u111 (R u104 Z2005 104) 111),(R u111 (R u104 Z2005 104) 111)⟩,⟨(R u117 Z2785 117),(R Z7021 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u91 Z522 91),Z3841,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1315,(R Z5027 u79 79),Z1315,Z1315⟩,⟨(R u111 Z2234 111),Z6122,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z2936 121),(R Z7247 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z708,(R (R (R Z4432 u32 32) u96 96) u106 106),Z708,Z708⟩,⟨Z1476,(R Z5379 u106 106),Z1476,Z1476⟩,⟨(R u111 Z2448 111),(R Z6448 u64 64),(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3098,(R Z7596 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3422,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R Z4790 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1818,(R (R Z5641 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2710,(R Z6847 u64 64),Z2710,Z2710⟩⟩,⟨⟨Z334,Z3680,Z334,Z334⟩,⟨Z1174,(R Z4889 u78 78),Z1174,Z1174⟩,⟨(R u104 Z2065 104),Z5829,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u53 Z2822 53),Z7070,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3881,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1338,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1338,Z1338⟩,⟨Z2275,Z6202,Z2275,Z2275⟩,⟨(R u57 Z2952 57),(R Z7352 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z781 u32 32),(R (R Z4467 u32 32) u96 96),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1509,(R (R Z5518 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u104 Z2498 104),(R Z6532 u64 64),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3158,(R Z7687 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3489,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1093,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1093,Z1093⟩,⟨(R u68 Z1864 68),(R Z5667 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),Z6908,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3737,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R Z1208 u32 32),(R Z4935 u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2086 57),Z5962,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2890,Z7128,Z2890,Z2890⟩⟩,⟨⟨Z615,(R (R Z4011 u78 78) u106 106),Z615,Z615⟩,⟨(R u91 Z1386 91),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u111 Z2336 111),Z6294,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u57 Z3010 57),(R Z7433 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z879,(R Z4564 u106 106),Z879,Z879⟩,⟨Z1553,Z5579,Z1553,Z1553⟩,⟨Z2600,(R Z6628 u64 64),Z2600,Z2600⟩,⟨(R u111 Z3243 111),(R Z7832 u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3315 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z952 91),Z4680,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1712,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1712,Z1712⟩,⟨Z2649,Z6738,Z2649,Z2649⟩⟩,⟨⟨Z225,Z3550,Z225,Z225⟩,⟨Z1124,(R (R Z4849 u78 78) u106 106),Z1124,Z1124⟩,⟨(R u46 Z1942 46),(R Z5762 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2757 53),Z6957,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z464,Z3803,Z464,Z464⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4995 u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u111 Z2216 111),Z6054,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2921 57),(R Z7187 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z663,Z4258,Z663,Z663⟩,⟨Z1435,(R (R Z5343 u32 32) u96 96),Z1435,Z1435⟩,⟨(R u46 Z2367 46),Z6382,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3086,Z7510,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3375,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4758 u78 78) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1782,(R (R Z5629 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2681,Z6784,Z2681,Z2681⟩⟩,⟨⟨Z290,Z3613,Z290,Z290⟩,⟨Z1158,(R Z4874 u78 78),Z1158,Z1158⟩,⟨(R u111 (R u104 Z2011 104) 111),(R Z5783 u106 106),(R u111 (R u104 Z2011 104) 111),(R u111 (R u104 Z2011 104) 111)⟩,⟨(R u117 Z2789 117),Z7038,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3860,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1320,(R Z5038 u79 79),Z1320,Z1320⟩,⟨Z2244,Z6138,Z2244,Z2244⟩,⟨(R u121 Z2940 121),Z7267,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z716,(R (R Z4446 u32 32) u96 96),Z716,Z716⟩,⟨Z1485,Z5405,Z1485,Z1485⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6462,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3102,(R Z7642 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3428,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1058 117),(R Z4794 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1833 4),(R (R Z5645 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2716,(R Z6877 u64 64),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z345 4),Z3710,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1178,(R Z4893 u78 78),Z1178,Z1178⟩,⟨(R u104 Z2070 104),Z5838,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u117 Z2836 117),Z7075,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3885,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1370 91),(R (R Z5123 u32 32) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2287,Z6234,Z2287,Z2287⟩,⟨(R u57 Z2956 57),(R Z7376 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4482,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1519,Z5539,Z1519,Z1519⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6550,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3199,Z7743,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3498,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1104,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1104,Z1104⟩,⟨(R u53 Z1885 53),Z5675,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2740 117),Z6917,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3756,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,(R (R Z4969 u79 79) u106 106),Z1224,Z1224⟩,⟨(R u121 Z2123 121),Z5978,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2894,(R Z7136 u64 64),Z2894,Z2894⟩⟩,⟨⟨Z645,(R Z4028 u78 78),Z645,Z645⟩,⟨(R u91 Z1390 91),(R (R Z5244 u32 32) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 Z2351 46),Z6310,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u121 Z3027 121),Z7444,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z888,(R Z4572 u106 106),Z888,Z888⟩,⟨Z1573,(R (R Z5590 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2606,(R Z6652 u64 64),Z2606,Z2606⟩,(R u111 Z3257 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3295,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,Z4600,Z908,Z908⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5597 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2611,(R Z6710 u64 64),Z2611,Z2611⟩⟩,⟨⟨(R u1 Z180 1),Z3527,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1113,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1113,Z1113⟩,⟨(R u117 Z1907 117),Z5702,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),Z6927,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3763,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1233 u96 96),(R (R (R Z4980 u32 32) u79 79) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2138,Z5998,Z2138,Z2138⟩,⟨(R u104 Z2901 104),Z7150,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4072 u32 32) u79 79) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1409,Z5267,Z1409,Z1409⟩,⟨(R u46 Z2356 46),Z6329,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7456,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3331,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,Z4696,Z970,Z970⟩,⟨Z1734,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1734,Z1734⟩,⟨Z2663,(R Z6747 u64 64),Z2663,Z2663⟩⟩,⟨⟨Z250,Z3581,Z250,Z250⟩,⟨Z1129,(R (R Z4860 u78 78) u106 106),Z1129,Z1129⟩,⟨(R Z1975 u110 110),(R Z5769 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2762 53),(R Z6981 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3827,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1299,(R (R Z5013 u79 79) u106 106),Z1299,Z1299⟩,⟨Z2223,Z6082,Z2223,Z2223⟩,⟨(R u57 Z2929 57),Z7194,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u46 Z668 46),Z4303,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1450,(R (R Z5349 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u111 Z2432 111),Z6406,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3091,(R Z7566 u64 64),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3385,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1802,(R (R Z5634 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2694,(R Z6792 u64 64),Z2694,Z2694⟩⟩,⟨⟨Z303,Z3641,Z303,Z303⟩,⟨Z1164,(R Z4880 u78 78),Z1164,Z1164⟩,⟨(R u111 Z2020 111),Z5802,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2809 53),Z7053,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3873,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1329,(R Z5048 u79 79),Z1329,Z1329⟩,⟨Z2258,(R Z6166 u64 64),Z2258,Z2258⟩,⟨(R u121 Z2945 121),Z7298,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z4456 u32 32) u96 96),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1498,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1498,Z1498⟩,⟨(R u111 (R u104 Z2485 104) 111),(R Z6492 u64 64),(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7650,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3462,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1853 68),(R (R Z5650 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),Z6892,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3725,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1186,(R Z4898 u78 78),Z1186,Z1186⟩,⟨(R u104 Z2077 104),Z5854,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u117 Z2847 117),Z7086,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z3988 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1376 91),(R Z5155 u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2293,Z6254,Z2293,Z2293⟩,⟨(R u121 Z2979 121),Z7402,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4506,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1544,(R Z5550 u106 106),Z1544,Z1544⟩,⟨Z2560,Z6570,Z2560,Z2560⟩,⟨(R Z3209 u110 110),(R Z7775 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3302,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z915,Z4650,Z915,Z915⟩,⟨(R u65 Z1689 65),(R (R Z5601 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6717,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z207 65),Z3538,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1117,(R Z4842 u78 78),Z1117,Z1117⟩,⟨(R u117 Z1914 117),Z5745,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),Z6936,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3780,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1256 u27 27),(R (R (R Z4984 u32 32) u79 79) u96 96),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u46 Z2154 46),(R Z6026 u64 64),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u104 Z2905 104),(R Z7172 u64 64),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z655,(R (R Z4138 u32 32) u96 96),Z655,Z655⟩,⟨(R (R Z1419 u27 27) u32 32),Z5290,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u46 Z2360 46),(R Z6348 u64 64),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3052,(R Z7467 u64 64),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),(R (R Z4739 u78 78) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1760 u106 106),(R (R Z5621 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2668,Z6767,Z2668,Z2668⟩⟩,⟨⟨Z270,Z3586,Z270,Z270⟩,⟨Z1143,(R (R Z4864 u78 78) u106 106),Z1143,Z1143⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5774 u106 106),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u117 Z2782 117),(R Z7008 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z514 u27 27),Z3833,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1310,(R (R Z5019 u79 79) u106 106),Z1310,Z1310⟩,⟨(R u111 Z2228 111),Z6106,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2933 121),Z7229,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u46 Z672 46),(R (R Z4422 u32 32) u96 96),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1472,(R Z5373 u106 106),Z1472,Z1472⟩,⟨(R u111 Z2439 111),Z6430,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3095,(R Z7577 u64 64),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3417,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1815,(R (R Z5638 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2703,(R Z6805 u64 64),Z2703,Z2703⟩⟩,⟨⟨Z330,Z3649,Z330,Z330⟩,⟨Z1169,(R Z4884 u78 78),Z1169,Z1169⟩,⟨(R u104 Z2061 104),Z5819,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u53 Z2819 53),Z7060,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3877,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1335,(R (R Z5102 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2268,Z6178,Z2268,Z2268⟩,⟨(R u57 Z2949 57),(R Z7319 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z773,(R (R Z4464 u32 32) u96 96),Z773,Z773⟩,⟨Z1506,(R (R Z5515 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u111 (R u104 Z2489 104) 111),Z6514,(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7666 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3471,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1087,(R Z4824 u78 78),Z1087,Z1087⟩,⟨(R u68 Z1860 68),(R Z5664 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),Z6902,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3732,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R Z1203 u32 32),(R Z4903 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u104 Z2081 104),Z5871,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7108,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z603,(R (R (R Z4000 u32 32) u78 78) u96 96),Z603,Z603⟩,⟨(R u91 Z1381 91),(R (R Z5222 u32 32) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2321 u47 47),Z6286,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u57 Z3000 57),Z7424,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4556 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5564,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2584,Z6610,Z2584,Z2584⟩,⟨(R (R Z3234 u47 47) u64 64),Z7810,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3312 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u27 27),Z4674,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1700 65),(R (R Z5607 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z6733,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z214 65),Z3546,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1121,(R Z4846 u78 78),Z1121,Z1121⟩,⟨(R u46 Z1929 46),(R Z5756 u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u53 Z2754 53),(R Z6945 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z459,Z3794,Z459,Z459⟩,⟨(R u121 Z1271 121),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u47 47),Z6042,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2918 57),Z7179,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4204 u32 32) u96 96),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u91 Z1424 91),(R (R Z5340 u32 32) u96 96),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2364 46),Z6362,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R Z3074 u64 64),Z7501,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3359,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4745 u78 78) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1764 u106 106),(R (R Z5625 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2675,Z6779,Z2675,Z2675⟩⟩,⟨⟨(R Z279 u78 78),Z3594,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1155,(R Z4868 u78 78),Z1155,Z1155⟩,⟨(R u104 Z2007 104),(R Z5779 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2786 117),(R Z7030 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z523,Z3854,Z523,Z523⟩,⟨Z1316,(R Z5029 u79 79),Z1316,Z1316⟩,⟨Z2239,Z6126,Z2239,Z2239⟩,⟨(R u121 Z2937 121),(R Z7256 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z710,(R (R Z4438 u32 32) u96 96),Z710,Z710⟩,⟨Z1478,(R Z5380 u106 106),Z1478,Z1478⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6450,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,⟨Z3099,(R Z7604 u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3424,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),(R Z4791 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1822 4),(R (R Z5642 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2713,Z6848,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z335 4),Z3683,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1175,(R Z4890 u78 78),Z1175,Z1175⟩,⟨(R u104 Z2066 104),Z5830,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u117 Z2833 117),Z7072,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3882,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1339,(R (R Z5119 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2276,Z6206,Z2276,Z2276⟩,⟨(R u57 Z2953 57),(R Z7361 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4468 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1510,(R (R Z5519 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2499,Z6538,Z2499,Z2499⟩,⟨(R u46 Z3177 46),(R Z7696 u64 64),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3491,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1098,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1098,Z1098⟩,⟨Z1871,(R Z5669 u106 106),Z1871,Z1871⟩,⟨(R u117 Z2737 117),Z6909,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z387,Z3738,Z387,Z387⟩,⟨Z1211,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1211,Z1211⟩,⟨(R u57 Z2089 57),Z5966,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u104 Z2891 104),Z7129,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z621,(R (R Z4012 u78 78) u106 106),Z621,Z621⟩,⟨(R u91 Z1387 91),(R (R Z5238 u32 32) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2346 u110 110),Z6298,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 Z3011 57),Z7439,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z882,(R Z4566 u106 106),Z882,Z882⟩,⟨Z1567,(R (R Z5587 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2601,Z6634,Z2601,Z2601⟩,⟨(R u111 Z3245 111),(R Z7848 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3316 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z954 91),Z4683,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1720,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1720,Z1720⟩,⟨Z2658,Z6739,Z2658,Z2658⟩⟩,⟨⟨Z228,Z3560,Z228,Z228⟩,⟨Z1125,(R Z4853 u78 78),Z1125,Z1125⟩,⟨(R u104 Z1954 104),(R Z5763 u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2758 53),(R Z6958 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z466,Z3806,Z466,Z466⟩,⟨(R u121 Z1279 121),(R Z5000 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6058,Z2219,Z2219⟩,⟨(R u57 Z2922 57),Z7190,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z664,(R (R Z4262 u32 32) u96 96),Z664,Z664⟩,⟨Z1436,(R (R Z5344 u32 32) u96 96),Z1436,Z1436⟩,⟨(R u46 Z2368 46),Z6394,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3087,(R Z7511 u64 64),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3376,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4760 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1787,(R (R Z5630 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2683,Z6785,Z2683,Z2683⟩⟩,⟨⟨Z291,Z3620,Z291,Z291⟩,⟨Z1160,(R Z4875 u78 78),Z1160,Z1160⟩,⟨(R u111 (R u104 Z2012 104) 111),(R Z5784 u106 106),(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,⟨Z2805,Z7043,Z2805,Z2805⟩⟩,⟨⟨Z546,Z3861,Z546,Z546⟩,⟨Z1325,(R Z5040 u79 79),Z1325,Z1325⟩,⟨Z2245,Z6142,Z2245,Z2245⟩,⟨(R u121 Z2941 121),(R Z7286 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z717,(R (R Z4448 u32 32) u96 96),Z717,Z717⟩,⟨Z1487,Z5416,Z1487,Z1487⟩,⟨(R u111 (R Z2453 u79 79) 111),Z6466,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,⟨Z3103,Z7643,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3430,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1059 117),(R Z4795 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1834 4),(R (R Z5646 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2717,Z6884,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z346 4),Z3716,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1179,(R Z4894 u78 78),Z1179,Z1179⟩,⟨(R u104 Z2071 104),Z5839,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u117 Z2843 117),Z7077,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3886,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1372 91),(R (R Z5124 u32 32) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2289 u106 106),Z6236,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2973 121),(R Z7391 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4486,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1520,Z5540,Z1520,Z1520⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6562,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3205 u110 110),(R Z7747 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3500,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1105,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1105,Z1105⟩,⟨Z1893,Z5680,Z1893,Z1893⟩,⟨(R u117 Z2741 117),Z6920,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3758,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1229 u96 96),(R Z4972 u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2125 121),Z5982,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u104 Z2895 104),Z7137,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4032 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1391 91),(R (R Z5245 u32 32) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 Z2352 46),Z6312,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u121 Z3028 121),Z7448,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z890,(R Z4579 u106 106),Z890,Z890⟩,⟨(R u91 Z1590 91),(R (R Z5591 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2607,Z6682,Z2607,Z2607⟩,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3296,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z911,Z4608,Z911,Z911⟩,⟨Z1659,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1659,Z1659⟩,⟨Z2613,(R Z6712 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z186 1),Z3530,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1114,(R (R Z4839 u78 78) u106 106),Z1114,Z1114⟩,⟨(R u117 Z1909 117),Z5705,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2747 117),(R Z6931 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3775,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1234 u96 96),(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u46 Z2147 46),Z6002,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u104 Z2902 104),(R Z7151 u64 64),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4084 u79 79) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5271 u106 106),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u46 Z2357 46),Z6330,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u121 Z3039 121),Z7459,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3337,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),Z4700,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1735,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1735,Z1735⟩,⟨Z2665,Z6749,Z2665,Z2665⟩⟩,⟨⟨Z251,Z3582,Z251,Z251⟩,⟨Z1134,(R (R Z4861 u78 78) u106 106),Z1134,Z1134⟩,⟨Z1977,(R Z5770 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2763 53),(R Z6991 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3828,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1300,(R (R Z5014 u79 79) u106 106),Z1300,Z1300⟩,⟨Z2224,Z6094,Z2224,Z2224⟩,⟨(R u121 Z2930 121),Z7197,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z669,Z4306,Z669,Z669⟩,⟨Z1469,(R (R Z5350 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u111 Z2433 111),Z6412,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3092,Z7567,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3386,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4774 u78 78) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1808,(R (R Z5635 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2697,Z6794,Z2697,Z2697⟩⟩,⟨⟨Z304,Z3642,Z304,Z304⟩,⟨Z1165,(R Z4881 u78 78),Z1165,Z1165⟩,⟨(R u111 Z2021 111),Z5809,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2810 53),Z7056,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3874,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1330,(R Z5049 u79 79),Z1330,Z1330⟩,⟨Z2264,(R Z6168 u64 64),Z2264,Z2264⟩,⟨Z2946,Z7299,Z2946,Z2946⟩⟩,⟨⟨Z758,(R (R Z4458 u32 32) u96 96),Z758,Z758⟩,⟨Z1499,(R (R Z5512 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u111 Z2486 111),Z6494,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7651 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3465,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R (R Z4816 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1854 68),(R (R Z5651 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),Z6899,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3726,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1189,(R Z4899 u78 78),Z1189,Z1189⟩,⟨(R u104 Z2078 104),Z5856,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u117 Z2848 117),Z7087,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z595,(R (R (R Z3997 u32 32) u78 78) u96 96),Z595,Z595⟩,⟨(R u91 Z1377 91),Z5170,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2294 u106 106),Z6256,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2981 121),Z7403,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4516 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5556,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2576,Z6581,Z2576,Z2576⟩,⟨Z3211,(R Z7781 u64 64),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3304,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z4654,Z917,Z917⟩,⟨(R u65 Z1692 65),(R (R Z5604 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z6719,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z208 65),Z3539,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1118,(R Z4843 u78 78),Z1118,Z1118⟩,⟨(R u117 Z1917 117),Z5746,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),Z6937,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3784,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2160,(R Z6028 u64 64),Z2160,Z2160⟩,⟨Z2907,Z7173,Z2907,Z2907⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4140 u32 32) u96 96),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1420 u32 32),(R (R Z5327 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2361 46),Z6350,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨Z3060,(R Z7473 u64 64),Z3060,Z3060⟩⟩⟩,⟨⟨⟨Z35,Z3353,Z35,Z35⟩,⟨(R u4 Z982 4),(R (R (R Z4741 u78 78) u79 79) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1761,(R (R Z5622 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2669,Z6769,Z2669,Z2669⟩⟩,⟨⟨(R Z275 u78 78),Z3589,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1146,(R (R Z4865 u78 78) u106 106),Z1146,Z1146⟩,⟨(R Z2003 u47 47),(R Z5775 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2783 117),Z7011,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z515,Z3835,Z515,Z515⟩,⟨Z1313,(R Z5023 u79 79),Z1313,Z1313⟩,⟨(R u111 Z2232 111),Z6110,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2934 121),(R Z7237 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z706,(R (R Z4426 u32 32) u96 96),Z706,Z706⟩,⟨Z1473,(R Z5376 u106 106),Z1473,Z1473⟩,⟨(R u111 Z2441 111),Z6442,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3096,Z7586,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3418,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R Z4788 u78 78),Z1023,Z1023⟩,⟨Z1816,(R (R Z5639 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2706,Z6819,Z2706,Z2706⟩⟩,⟨⟨(R Z332 u79 79),Z3651,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1172,(R Z4885 u78 78),Z1172,Z1172⟩,⟨(R u104 Z2062 104),Z5821,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u53 Z2820 53),Z7066,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3879,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1336,(R (R Z5115 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2273,Z6186,Z2273,Z2273⟩,⟨(R u57 Z2950 57),Z7333,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4465 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1507,(R (R Z5516 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u111 Z2490 111),Z6526,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7672 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3472,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1088,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1088,Z1088⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5665 u106 106),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2732 53),Z6905,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3733,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1204 u32 32),(R (R (R Z4908 u32 32) u79 79) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u104 Z2082 104),Z5954,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R Z2881 u64 64),Z7110,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z609,(R Z4004 u78 78),Z609,Z609⟩,⟨(R u91 Z1384 91),Z5234,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 Z2332 111),(R Z6290 u64 64),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u57 Z3001 57),Z7425,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z859,(R Z4558 u106 106),Z859,Z859⟩,⟨(R Z1551 u78 78),Z5571,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2585,Z6622,Z2585,Z2585⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7811 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3313 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u27 27),Z4676,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1703 65),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,Z6734,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z218 65),Z3547,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1122,(R Z4847 u78 78),Z1122,Z1122⟩,⟨Z1931,(R Z5759 u106 106),Z1931,Z1931⟩,⟨(R u53 Z2755 53),Z6946,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z461,Z3799,Z461,Z461⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2212 u47 47),Z6046,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2919 57),Z7180,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4216 u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u91 Z1429 91),(R (R Z5341 u32 32) u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 Z2365 46),Z6370,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R Z3075 u64 64),Z7502,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3372,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4749 u78 78) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1765,(R (R Z5626 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2677,Z6781,Z2677,Z2677⟩⟩,⟨⟨(R Z280 u78 78),Z3595,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1156,(R Z4869 u78 78),Z1156,Z1156⟩,⟨(R u111 (R u104 Z2008 104) 111),(R Z5780 u106 106),(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,⟨(R u117 Z2787 117),(R Z7036 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3858,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1317,(R Z5030 u79 79),Z1317,Z1317⟩,⟨Z2242,Z6130,Z2242,Z2242⟩,⟨(R u121 Z2938 121),Z7260,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z711,(R (R Z4442 u32 32) u96 96),Z711,Z711⟩,⟨Z1479,(R Z5381 u106 106),Z1479,Z1479⟩,⟨(R u111 (R Z2450 u79 79) 111),Z6454,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,⟨Z3100,Z7633,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3425,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),(R Z4792 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1827 4),(R (R Z5643 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2714,Z6854,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z339 4),Z3684,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1176,(R Z4891 u78 78),Z1176,Z1176⟩,⟨(R u104 Z2067 104),Z5835,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u117 Z2834 117),Z7073,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3883,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1340,(R (R Z5120 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2278,Z6226,Z2278,Z2278⟩,⟨(R u57 Z2954 57),Z7365,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4474 u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1517,(R (R Z5520 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u104 Z2500 104),Z6542,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R Z3180 u64 64),(R Z7732 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3493,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1100,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1100,Z1100⟩,⟨(R u53 Z1874 53),(R Z5670 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2738 117),Z6910,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3739,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1212,(R Z4946 u79 79),Z1212,Z1212⟩,⟨(R u57 Z2095 57),Z5970,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2892,Z7132,Z2892,Z2892⟩⟩,⟨⟨Z624,(R Z4013 u78 78),Z624,Z624⟩,⟨(R u91 Z1388 91),(R (R Z5239 u32 32) u96 96),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 Z2349 46),Z6302,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 Z3013 57),Z7442,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z885,(R Z4567 u106 106),Z885,Z885⟩,⟨Z1568,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1568,Z1568⟩,⟨Z2602,Z6646,Z2602,Z2602⟩,(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z958 91),Z4684,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1724,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1724,Z1724⟩,⟨Z2659,Z6740,Z2659,Z2659⟩⟩,⟨⟨Z243,Z3563,Z243,Z243⟩,⟨Z1126,(R Z4857 u78 78),Z1126,Z1126⟩,⟨(R u104 Z1962 104),(R Z5765 u106 106),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2759 53),(R Z6970 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z469,Z3809,Z469,Z469⟩,⟨(R u121 Z1280 121),(R Z5006 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2220 111),Z6066,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2926 57),Z7191,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4264 u32 32) u96 96),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1446 u96 96),(R (R Z5345 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u111 Z2428 111),(R Z6398 u64 64),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3088,Z7520,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3378,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4763 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1788,(R (R Z5631 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2690,Z6786,Z2690,Z2690⟩⟩,⟨⟨Z295,Z3632,Z295,Z295⟩,⟨Z1161,(R Z4876 u78 78),Z1161,Z1161⟩,⟨(R u104 Z2013 104),(R Z5786 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2806,Z7044,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z548 4),Z3862,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1326,(R Z5041 u79 79),Z1326,Z1326⟩,⟨Z2248,Z6149,Z2248,Z2248⟩,⟨(R u121 Z2942 121),(R Z7292 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z719,(R (R Z4450 u32 32) u96 96),Z719,Z719⟩,⟨Z1495,Z5417,Z1495,Z1495⟩,⟨Z2454,Z6474,Z2454,Z2454⟩,⟨Z3104,Z7644,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3441,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1062 117),(R Z4796 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1838 4),(R (R Z5647 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2718,Z6885,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z351 4),Z3718,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1180,(R Z4895 u78 78),Z1180,Z1180⟩,⟨(R u104 Z2072 104),Z5841,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u117 Z2844 117),Z7080,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z3923 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1373 91),(R (R Z5125 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2290 u106 106),Z6238,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2974 121),(R Z7397 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4494,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1531,Z5541,Z1531,Z1531⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6564,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3206,(R Z7753 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3503,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1107,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1107,Z1107⟩,⟨(R u117 Z1900 117),Z5685,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2742 117),Z6922,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3759,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1230 u96 96),(R Z4973 u79 79),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2126 121),Z5986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2896,Z7140,Z2896,Z2896⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4040 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u91 Z1392 91),(R (R Z5246 u32 32) u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 Z2353 46),Z6314,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7451,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z895,(R Z4580 u106 106),Z895,Z895⟩,⟨(R u91 Z1592 91),(R (R Z5594 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2608,(R Z6685 u64 64),Z2608,Z2608⟩,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3298,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z913,Z4624,Z913,Z913⟩,⟨(R u1 Z1663 1),(R (R Z5599 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2621,Z6713,Z2621,Z2621⟩⟩,⟨⟨(R u65 Z202 65),Z3531,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1115,(R Z4840 u78 78),Z1115,Z1115⟩,⟨(R u117 Z1911 117),(R Z5710 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2748 117),Z6932,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3776,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1235,Z1235⟩,⟨(R u46 Z2149 46),Z6010,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2903,Z7165,Z2903,Z2903⟩⟩,⟨⟨Z653,(R Z4096 u79 79),Z653,Z653⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z5275 u106 106),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u46 Z2358 46),Z6342,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7460 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3341,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),Z4704,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1736,(R (R Z5617 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2666,(R Z6763 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z257,Z3583,Z257,Z257⟩,⟨Z1135,(R (R Z4862 u78 78) u106 106),Z1135,Z1135⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5772 u106 106),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u117 Z2780 117),(R Z7000 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3829,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1302,(R (R Z5015 u79 79) u106 106),Z1302,Z1302⟩,⟨Z2225,(R Z6098 u64 64),Z2225,Z2225⟩,⟨(R u121 Z2931 121),(R Z7201 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4370 u32 32) u96 96),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1470,(R (R Z5351 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u111 Z2435 111),Z6418,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3093,Z7568,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3412,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4782 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1813,(R (R Z5636 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2699,Z6795,Z2699,Z2699⟩⟩,⟨⟨(R Z328 u79 79),Z3644,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1166,(R Z4882 u78 78),Z1166,Z1166⟩,⟨(R u104 Z2058 104),Z5816,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u53 Z2817 53),Z7058,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3875,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1331,(R (R Z5075 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2266,Z6170,Z2266,Z2266⟩,⟨(R u57 Z2947 57),Z7302,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z762,(R (R Z4461 u32 32) u96 96),Z762,Z762⟩,⟨Z1500,(R (R Z5513 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u111 Z2487 111),Z6502,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7655,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3469,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1070,(R Z4819 u78 78),Z1070,Z1070⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z5652 u32 32) u96 96),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2728 53),(R Z6900 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3727,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1195,(R Z4901 u78 78),Z1195,Z1195⟩,⟨(R u104 Z2079 104),Z5861,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2857,(R Z7094 u64 64),Z2857,Z2857⟩⟩,⟨⟨Z599,(R (R (R Z3998 u32 32) u78 78) u96 96),Z599,Z599⟩,⟨(R u91 Z1378 91),Z5173,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2295,Z6262,Z2295,Z2295⟩,⟨(R Z2998 u106 106),(R Z7410 u64 64),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u65 Z840 65),Z4530,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1548 u96 96),Z5557,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2581,Z6594,Z2581,Z2581⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7790 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3307,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u27 27),Z4656,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1694 65),(R (R Z5605 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R Z6730 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z212 65),Z3540,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1119,(R Z4844 u78 78),Z1119,Z1119⟩,⟨Z1919,Z5752,Z1919,Z1919⟩,⟨(R u117 Z2752 117),Z6938,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z436,Z3787,Z436,Z436⟩,⟨(R u121 Z1268 121),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6034,Z2189,Z2189⟩,⟨(R u57 Z2914 57),Z7176,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z657,Z4166,Z657,Z657⟩,⟨(R u91 Z1422 91),Z5333,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2362 46),Z6354,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3072,(R Z7482 u64 64),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3355,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4743 u78 78) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1762 u106 106),(R (R Z5623 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2670,Z6774,Z2670,Z2670⟩⟩,⟨⟨(R Z276 u78 78),Z3591,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1151,(R (R Z4866 u78 78) u106 106),Z1151,Z1151⟩,⟨(R u104 Z2004 104),(R Z5776 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2784 117),(R Z7015 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z517 u27 27),Z3837,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1314,(R Z5026 u79 79),Z1314,Z1314⟩,⟨(R u111 Z2233 111),Z6114,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2935 121),Z7243,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z707,(R (R (R Z4430 u32 32) u96 96) u106 106),Z707,Z707⟩,⟨Z1474,(R Z5378 u106 106),Z1474,Z1474⟩,⟨(R u111 Z2444 111),(R Z6446 u64 64),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3097,(R Z7587 u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3420,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1027 53),(R (R Z4789 u78 78) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1817,(R (R Z5640 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2709,(R Z6828 u64 64),Z2709,Z2709⟩⟩,⟨⟨(R Z333 u79 79),Z3661,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1173,(R Z4887 u78 78),Z1173,Z1173⟩,⟨(R u104 Z2064 104),Z5826,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u53 Z2821 53),(R Z7067 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3880,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1337,(R (R Z5116 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2274,Z6194,Z2274,Z2274⟩,⟨(R u57 Z2951 57),(R Z7342 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z780,(R (R Z4466 u32 32) u96 96),Z780,Z780⟩,⟨Z1508,(R (R Z5517 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u104 Z2497 104),(R Z6530 u64 64),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7681 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3488,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1090,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1090,Z1090⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z5666 u106 106),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2735 53),Z6907,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3735,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R Z1207 u32 32),(R (R (R Z4924 u32 32) u79 79) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7117 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z614,(R Z4008 u78 78),Z614,Z614⟩,⟨(R u91 Z1385 91),(R (R Z5236 u32 32) u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 Z2334 111),(R Z6292 u64 64),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u57 Z3002 57),Z7432,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z864,(R Z4560 u106 106),Z864,Z864⟩,⟨(R (R Z1552 u78 78) u96 96),Z5574,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2599,(R Z6626 u64 64),Z2599,Z2599⟩,⟨(R Z3237 u47 47),(R Z7817 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3314 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z948 91),Z4678,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1706,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1706,Z1706⟩,⟨Z2648,Z6736,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z219 65),Z3548,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1123,(R Z4848 u78 78),Z1123,Z1123⟩,⟨(R u46 Z1933 46),(R Z5761 u106 106),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2756 53),Z6952,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z462,Z3801,Z462,Z462⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2213,Z6050,Z2213,Z2213⟩,⟨(R u57 Z2920 57),Z7183,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u46 Z662 46),Z4220,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R u91 Z1430 91),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 Z2366 46),Z6374,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨Z3084,Z7504,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3373,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1773,(R (R Z5628 u32 32) u96 96),Z1773,Z1773⟩,⟨Z2679,Z6783,Z2679,Z2679⟩⟩,⟨⟨Z289,Z3596,Z289,Z289⟩,⟨Z1157,(R Z4873 u78 78),Z1157,Z1157⟩,⟨(R u104 Z2010 104),(R Z5781 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2788 117),Z7037,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3859,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1319,(R Z5034 u79 79),Z1319,Z1319⟩,⟨Z2243,Z6133,Z2243,Z2243⟩,⟨(R u121 Z2939 121),(R Z7264 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z713,(R (R Z4444 u32 32) u96 96),Z713,Z713⟩,⟨Z1481,Z5402,Z1481,Z1481⟩,⟨(R u111 (R Z2451 u79 79) 111),Z6456,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨Z3101,Z7641,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3427,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),(R Z4793 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1828 4),(R (R Z5644 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2715,(R Z6855 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z340 4),Z3707,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1177,(R Z4892 u78 78),Z1177,Z1177⟩,⟨(R u104 Z2068 104),Z5837,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u117 Z2835 117),Z7074,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3884,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1368 91),(R (R Z5121 u32 32) u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2285,(R Z6232 u64 64),Z2285,Z2285⟩,⟨(R u57 Z2955 57),(R Z7369 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4480,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1518,(R Z5522 u106 106),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6544,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3197,(R Z7740 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3495,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1103,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1103,Z1103⟩,⟨(R u53 Z1879 53),(R Z5671 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),(R Z6916 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3741,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1221,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1221,Z1221⟩,⟨(R u121 Z2121 121),Z5974,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2893 104),Z7135,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z644,(R Z4016 u78 78),Z644,Z644⟩,⟨(R u91 Z1389 91),(R (R Z5240 u32 32) u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 Z2350 46),Z6306,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 Z3026 121),(R Z7443 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z887,(R Z4568 u106 106),Z887,Z887⟩,⟨Z1569,(R (R Z5589 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2604,(R Z6650 u64 64),Z2604,Z2604⟩,(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3325,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z961 91),Z4688,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1726,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1726,Z1726⟩,⟨Z2660,Z6741,Z2660,Z2660⟩⟩,⟨⟨Z248,Z3566,Z248,Z248⟩,⟨Z1127,(R Z4858 u78 78),Z1127,Z1127⟩,⟨(R u104 Z1963 104),(R Z5766 u106 106),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2760 53),Z6972,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3823,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1288,(R Z5009 u79 79),Z1288,Z1288⟩,⟨(R u111 Z2221 111),Z6070,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2927 57),Z7192,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z666,(R Z4275 u106 106),Z666,Z666⟩,⟨Z1447,(R (R Z5346 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u111 Z2429 111),(R Z6400 u64 64),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3089,(R Z7530 u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3382,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4766 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1789,(R (R Z5632 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2692,Z6788,Z2692,Z2692⟩⟩,⟨⟨Z301,Z3633,Z301,Z301⟩,⟨Z1162,(R Z4877 u78 78),Z1162,Z1162⟩,⟨(R u111 Z2014 111),(R Z5787 u106 106),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2807 53),Z7048,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3866,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1327,(R Z5044 u79 79),Z1327,Z1327⟩,⟨Z2254,Z6150,Z2254,Z2254⟩,⟨(R u121 Z2943 121),Z7295,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z722,(R (R Z4452 u32 32) u96 96),Z722,Z722⟩,⟨Z1496,(R (R Z5509 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u46 Z2467 46),Z6486,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3105,Z7645,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3445,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1064 117),(R Z4797 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1848 68),(R (R Z5648 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),Z6886,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3719,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1181,(R Z4896 u78 78),Z1181,Z1181⟩,⟨(R u104 Z2073 104),Z5843,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u117 Z2845 117),(R Z7081 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z3974 u78 78) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1374 91),(R (R Z5126 u32 32) u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2291 u106 106),Z6246,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2976 121),Z7399,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4496,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1533,(R Z5544 u106 106),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6566 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3207 u110 110),(R Z7762 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨Z175,Z3505,Z175,Z175⟩,⟨Z1108,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1108,Z1108⟩,⟨(R u117 Z1903 117),Z5698,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2743 117),Z6923,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3760,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1231,(R Z4978 u79 79),Z1231,Z1231⟩,⟨(R u121 Z2128 121),Z5990,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2898,Z7143,Z2898,Z2898⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4042 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u91 Z1393 91),(R Z5248 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 Z2354 46),Z6318,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 Z3036 121),(R Z7452 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z897,(R Z4582 u106 106),Z897,Z897⟩,⟨Z1594,(R (R Z5595 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2609,(R Z6686 u64 64),Z2609,Z2609⟩,Z3292⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35036 ok35036)
