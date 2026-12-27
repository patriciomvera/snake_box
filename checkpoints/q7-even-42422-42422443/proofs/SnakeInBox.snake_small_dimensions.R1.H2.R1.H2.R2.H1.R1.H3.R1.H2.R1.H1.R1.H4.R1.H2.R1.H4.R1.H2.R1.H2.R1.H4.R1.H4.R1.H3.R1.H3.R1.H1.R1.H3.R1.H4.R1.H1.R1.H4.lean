import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s42207 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309863) (lf 999917875270238296) (lf 90117)) (node (lf 10805821592) (lf 1144027564110495822) (lf 10805821592) (lf 10805821592)) (node (lf 11953832472922519257092) (lf 9297996778346138517550) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273252903) (lf 1022431476971077688) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1646737) (lf 3408225) (lf 1153049060572987452) (lf 1646737)) (node (lf 12550791339) (lf 1116987273641295900) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140421) (lf 9371981919621785370682) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941709) (lf 1153011673955860492) (lf 1941709) (lf 1941709))) (node (node (lf 5436219409) (lf 117656804573212) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 1135043453861691420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858316945) (lf 1135024762163822678) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121147479) (lf 792721505279934484) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008776339) (lf 1026916381478387758) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178115550791936065562) (lf 9371972897029367824414) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725987057741) (lf 1022408384810631188) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153061708849987774) (lf 999889287967916068) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1597573) (lf 3391803) (lf 1153024869706203172) (lf 1597573)) (node (lf 11342749859) (lf 138547525812320) (lf 11342749859) (lf 11342749859)) (node (lf 98531217821735768226848774) (lf 9150548926545760272430) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 1044959921273897028) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13624270987) (lf 3359083) (lf 1153043563685855302) (lf 13624270987)) (node (lf 97318390292621) (lf 927843783054671900) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 1117010363385823296) (lf 130306155323533) (lf 130306155323533)) (node (lf 2089199) (lf 1153035863212032012) (lf 2089199) (lf 2089199))) (node (node (lf 10134659219) (lf 837756401169678366) (lf 10134659219) (lf 10134659219)) (node (lf 11879702673) (lf 783713200876404766) (lf 11879702673) (lf 11879702673)) (node (lf 52232775721031) (lf 1144050653250650208) (lf 52232775721031) (lf 52232775721031)) (node (lf 66527500640313) (lf 1153042460818767892) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51131384569877) (lf 1035930175722176517) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 8412553061706957799468) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418639) (lf 1044959918186889238) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211529) (lf 936845490254381104) (lf 3211529) (lf 3211529)))) (node (node (node (lf 565253) (lf 3260741) (lf 1153024870511509552) (lf 565253)) (node (lf 8486285992611741450374) (lf 1144040758115811430) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 1035930175722225722) (lf 5436416069) (lf 5436416069)) (node (lf 16712016073) (lf 1022439175968505948) (lf 16712016073) (lf 16712016073))) (node (node (lf 774698310208405636) (lf 3375485) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 139646432968732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104501263) (lf 9371873843126332932172) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906709681) (lf 828750301896310798) (lf 15906709681) (lf 15906709681))) (node (node (lf 10256777031044749778950) (lf 1116979578067157022) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16577454265) (lf 9371783745845017919518) (lf 16577454265) (lf 16577454265)) (node (lf 1108007568621101254) (lf 1022408384273760268) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1153058410315186392) (lf 7305658333195195957270) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 52231030431759) (lf 126452763508800) (lf 52231030431759) (lf 52231030431759)) (node (lf 69823350956079) (lf 9150503889449974857772) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690051161) (lf 127558583844968) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326223) (lf 891816091050360892) (lf 3326223) (lf 3326223)))) (node (node (node (lf 335889) (lf 3211601) (lf 8117540271112959230008) (lf 335889)) (node (lf 11879653541) (lf 963857187447488540) (lf 11879653541) (lf 11879653541)) (node (lf 8560262142083443769540) (lf 9298086856935755857978) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958115) (lf 792721504743063564) (lf 1958115) (lf 1958115))) (node (node (lf 113809185431691) (lf 86863432089607) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318524477583) (lf 1026938369496236060) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439662223) (lf 9372062994310682837068) (lf 122609439662223) (lf 122609439662223)) (node (lf 958547) (lf 8117423154432903200782) (lf 958547) (lf 958547))) (node (node (lf 5973155865) (lf 1026915282100977708) (lf 5973155865) (lf 5973155865)) (node (lf 1405158271937216536) (lf 9371864810638310735902) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 14564384921) (lf 1022399588314824718) (lf 14564384921) (lf 14564384921)) (node (lf 140754468831420) (lf 7010555466210603302938) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 122606218076311) (lf 1135019265344110668) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738356260921) (lf 1144008871808598060) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876069) (lf 1022424878693253158) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 972885282389688388) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155655) (lf 3359023) (lf 1044956070567280732) (lf 155655)) (node (lf 1335331) (lf 1035945571099918422) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 1135002771931004974) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777095) (lf 1022431477239513148) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7379454317793767374980) (lf 3514795) (lf 8117540274411494113342) (lf 7379454317793767374980)) (node (lf 6862972516324592599178) (lf 95661806960668) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59929625468941) (lf 927853678659469376) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906676909) (lf 7305739392490930634764) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940559) (lf 126452897726492) (lf 14026940559) (lf 14026940559)) (node (lf 35737416605737) (lf 6862963501421172195358) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027432081) (lf 9150621006130030886998) (lf 14027432081) (lf 14027432081)) (node (lf 17114800375) (lf 891800697082265620) (lf 17114800375) (lf 17114800375))) (node (node (lf 12550660251) (lf 1116988374025961518) (lf 12550660251) (lf 12550660251)) (node (lf 105015911211163) (lf 9372062969021915398174) (lf 105015911211163) (lf 105015911211163)) (node (lf 1567320846287601692) (lf 1022439171136667668) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 17249067257) (lf 855775199403425830) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1597575) (lf 3522875) (lf 6789194543922755797030) (lf 1597575)) (node (lf 15369347237) (lf 1035953267547095140) (lf 15369347237) (lf 15369347237)) (node (lf 127007486173379) (lf 1035923578652721198) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500738601) (lf 1022439174492110918) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155085) (lf 3482023) (lf 1153042464845299792) (lf 1155085)) (node (lf 103915728511141) (lf 1035930175722176540) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960629901) (lf 126450683084864) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 1153042460281896972) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 918821194462494750) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 9150368773764572102686) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151174) (lf 9372063007504822370404) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543862660726840) (lf 738678309885607958) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 85837127663780156267462668) (lf 1116994971095728186) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570745373) (lf 918828887084367916) (lf 68723570745373) (lf 68723570745373)) (node (lf 12913153249393488019486) (lf 124805576917028) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326217) (lf 1044931881311469616) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1613957) (lf 3211591) (lf 1153029268558086192) (lf 1613957)) (node (lf 3825541159) (lf 1144050653720461432) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 7600977394952135344186) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 140752723886174) (lf 893027) (lf 893027))) (node (node (lf 918828891648401540) (lf 3473789) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1433647) (lf 1026932871938015260) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 9150548943038434689100) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248886993) (lf 936836692953399310) (lf 17248886993) (lf 17248886993))) (node (node (lf 14429659287) (lf 1144001175831429150) (lf 14429659287) (lf 14429659287)) (node (lf 12819161239) (lf 86867861569566) (lf 12819161239) (lf 12819161239)) (node (lf 1108007568553853078) (lf 1022418279878557708) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1024123) (lf 8117414151631694954518) (lf 1024123) (lf 1024123))) (node (node (lf 88521357615255) (lf 138547525812288) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705567) (lf 8412643133699505373228) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 1022418281489170468) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277077) (lf 999902482107449404) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598057) (lf 3342673) (lf 1153025970828460092) (lf 598057)) (node (lf 15637815465) (lf 1116979577059786780) (lf 15637815465) (lf 15637815465)) (node (lf 5167996939) (lf 9150548933142830039098) (lf 5167996939) (lf 5167996939)) (node (lf 1859755) (lf 882793497290637324) (lf 1859755) (lf 1859755))) (node (node (lf 113811198828687) (lf 95666437472284) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221903) (lf 1144031961552699420) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 8486466157483194499150) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811091) (lf 7969885230639977381902) (lf 811091) (lf 811091))) (node (node (lf 14563877015) (lf 1135001673158066220) (lf 14563877015) (lf 14563877015)) (node (lf 1515689) (lf 9371873817837565493278) (lf 1515689) (lf 1515689)) (node (lf 16711884953) (lf 1022408384407977998) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544902529118) (lf 1153024869035114522) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 105014031999119) (lf 963883579015348302) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806208975238779568176) (lf 9371972904725949218860) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 107598678076773038304280612) (lf 1044959919260631078) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408159) (lf 140750643003460) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548875) (lf 3244337) (lf 140753058922600) (lf 548875)) (node (lf 11476983971) (lf 1144031962157006934) (lf 11476983971) (lf 11476983971)) (node (lf 15369609413) (lf 9298077843139431333934) (lf 15369609413) (lf 15369609413)) (node (lf 128108608413863) (lf 1022431477373730878) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812062219) (lf 3359079) (lf 1153035866970128452) (lf 1812062219)) (node (lf 26941055082509) (lf 95663954444316) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 1117004865827602496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 7305766414088694906892) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 138547525812252) (lf 11879587985) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 7895981169550786134046) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564237461) (lf 9372081014206750490710) (lf 14564237461) (lf 14564237461)) (node (lf 17114783975) (lf 999887088139354132) (lf 17114783975) (lf 17114783975))) (node (node (lf 15944730714125) (lf 1144009971924451374) (lf 15944730714125) (lf 15944730714125)) (node (lf 103366643761306) (lf 7527055302971760164908) (lf 103366643761306) (lf 103366643761306)) (node (lf 16980353229) (lf 1022408384944848918) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 999890387479543846) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3408193) (lf 1153022670817132582) (lf 1335443)) (node (lf 10846892702916925472774) (lf 1135032459349426276) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486466154191170060422) (lf 9371972905825460846638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257893) (lf 1022438075651555408) (lf 15638257893) (lf 15638257893))) (node (node (lf 42334217805837) (lf 3375481) (lf 1153049062720471132) (lf 42334217805837)) (node (lf 130304812916909) (lf 112155286831132) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132620) (lf 1144039658134208576) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040714415) (lf 720658413281001486) (lf 16040714415) (lf 16040714415))) (node (node (lf 1243008891927830532) (lf 963857190736281630) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 12416491669) (lf 7527109338470707314718) (lf 12416491669) (lf 12416491669)) (node (lf 122610110881943) (lf 9372081032898448162936) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956299961) (lf 855771900197453846) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 34636696870935) (lf 1144016568994218042) (lf 34636696870935) (lf 34636696870935)) (node (lf 139100906021037) (lf 1026915279751872556) (lf 139100906021037) (lf 139100906021037)) (node (lf 17114587343) (lf 124807187529788) (lf 17114587343) (lf 17114587343)) (node (lf 3260685) (lf 891813892027105336) (lf 3260685) (lf 3260685)))) (node (node (node (lf 581639) (lf 3342663) (lf 1153035865627951152) (lf 581639)) (node (lf 7046766629) (lf 1144052852273938439) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 8486421110491804434490) (lf 14564270279) (lf 14564270279)) (node (lf 909355) (lf 720657313635139596) (lf 909355) (lf 909355))) (node (node (lf 43433863667727) (lf 3383707) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770711055) (lf 963883575726948380) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945543) (lf 1035940071327137868) (lf 122609573945543) (lf 122609573945543)) (node (lf 1153052362330144976) (lf 1044923084010487822) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 14429708439) (lf 94566925991980) (lf 14429708439) (lf 14429708439)) (node (lf 104465954029718) (lf 1134993975837982750) (lf 104465954029718) (lf 104465954029718)) (node (lf 53332287348761) (lf 1022425976460066828) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020088513050675347548) (lf 792721505682587674) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88521357582479) (lf 927853682484691020) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325179) (lf 8412679162496524402732) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401323098192) (lf 1022431475628900388) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211543) (lf 936853186835775550) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384583) (lf 3227993) (lf 1153030368875036732) (lf 1384583)) (node (lf 3154485291) (lf 837764092583575580) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1035930175722487866) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 990879888347725836) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600842271574581174406) (lf 102263641554972) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105872015) (lf 138546787385372) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 1035941170838765646) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 1153035863346249742) (lf 2023651) (lf 2023651))) (node (node (lf 12416458905) (lf 95666437619758) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 9298122870339612098590) (lf 16711622809) (lf 16711622809)) (node (lf 14832722075) (lf 1022425976594284558) (lf 14832722075) (lf 14832722075)) (node (lf 115457101795695841518534718) (lf 1153042461221421082) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7010483411371519295630) (lf 1026933973798649934) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1597507) (lf 9372080991117006307372) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 1022424879364341808) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227941) (lf 1044943975939375174) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227961) (lf 1153018272636338212) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 126452897726560) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687948871) (lf 8486430111093989425198) (lf 56630687948871) (lf 56630687948871)) (node (lf 8781695141208057757862) (lf 1022431477776384068) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11476770955) (lf 3178857) (lf 8117504250012521594950) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 1135002771930857500) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301381) (lf 113256140750912) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735119) (lf 1153025967607234572) (lf 8523735119) (lf 8523735119))) (node (node (lf 1204243) (lf 774706006252159006) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 9150359766565317345310) (lf 97318524526761) (lf 97318524526761)) (node (lf 14765719700) (lf 1117019159478976608) (lf 14765719700) (lf 14765719700)) (node (lf 2023655) (lf 1153024868632461332) (lf 2023655) (lf 2023655))) (node (node (lf 51129237069837) (lf 963872583899070522) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026781) (lf 9371729710346070769708) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690001951) (lf 1022431474689376278) (lf 53332690001951) (lf 53332690001951)) (node (lf 3514795) (lf 846773497706807344) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3547567) (lf 8117396151526836600880) (lf 1089541)) (node (lf 11745435815) (lf 1144039658738401380) (lf 11745435815) (lf 11745435815)) (node (lf 4899528773) (lf 927843783054721082) (lf 4899528773) (lf 4899528773)) (node (lf 16712016101) (lf 1022438076188426328) (lf 16712016101) (lf 16712016101))) (node (node (lf 81000834017453136196747268) (lf 3473785) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739076749) (lf 125351036977180) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232238784583) (lf 1144052852273938496) (lf 52232238784583) (lf 52232238784583)) (node (lf 17248936145) (lf 1153003977508569102) (lf 17248936145) (lf 17248936145))) (node (node (lf 1237015) (lf 1026907585519583262) (lf 1237015) (lf 1237015)) (node (lf 12349374612) (lf 8412553054010376405022) (lf 12349374612) (lf 12349374612)) (node (lf 135804653068487) (lf 1022399588180606988) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303956185305) (lf 972865490509299734) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 52231030431771) (lf 117653516058629) (lf 52231030431771) (lf 52231030431771)) (node (lf 35738356244527) (lf 7600977387255553949740) (lf 35738356244527) (lf 35738356244527)) (node (lf 122609976598687) (lf 124808529707088) (lf 122609976598687) (lf 122609976598687)) (node (lf 3211535) (lf 999900283084193848) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1630343) (lf 3408207) (lf 1153043562209460272) (lf 1630343)) (node (lf 11342766245) (lf 837756396002066460) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 7896134307331279798330) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 7010438364923710062604) (lf 1958125) (lf 1958125))) (node (node (lf 81605370723245044590043142) (lf 3506559) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524510375) (lf 1117005965339246620) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967695) (lf 9371972922318135263308) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153052362061512880) (lf 1153018271159943182) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 3825410071) (lf 94567060471852) (lf 3825410071) (lf 3825410071)) (node (lf 135252682260630) (lf 918821191845249054) (lf 135252682260630) (lf 135252682260630)) (node (lf 12691900403601495359512) (lf 1022439170599796748) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 114852565098911132447113276) (lf 972865490777735194) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122606352326799) (lf 1026932874152804428) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325167) (lf 1026915279752134700) (lf 17114325167) (lf 17114325167)) (node (lf 1876195) (lf 1044959919126413348) (lf 1876195) (lf 1876195)) (node (lf 3326231) (lf 1044939577892864062) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384581) (lf 3342685) (lf 8191345264005464424508) (lf 1384581)) (node (lf 11611234467) (lf 963864884028997660) (lf 11611234467) (lf 11611234467)) (node (lf 1663171) (lf 8486529196882861523002) (lf 1663171) (lf 1663171)) (node (lf 8389500973) (lf 7231862344203410636812) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473615) (lf 112155286536199) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651750) (lf 1135032458745249820) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553310987325458780586000) (lf 9371972923417646891086) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389566565) (lf 1153049057485979662) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 963865986695086126) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 1116979577060327454) (lf 34638710399003) (lf 34638710399003)) (node (lf 122060556288154) (lf 1022439170734014478) (lf 122060556288154) (lf 122060556288154)) (node (lf 140204310257855) (lf 828752502127525924) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8191210140627843072142) (lf 1117005966346223694) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13624729795) (lf 837765194645454894) (lf 13624729795) (lf 13624729795)) (node (lf 8707908163813707907236) (lf 1022438073504071728) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162407) (lf 999913477223727184) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 1044953871544025176) (lf 155653)) (node (lf 10805821584) (lf 117656670437462) (lf 10805821584) (lf 10805821584)) (node (lf 11953940559313576148996) (lf 9371783754641110941742) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798918) (lf 1044959920468590648) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1384601) (lf 3440993) (lf 7969885257028256448574) (lf 1384601)) (node (lf 11745452171) (lf 1135001672419213340) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 9298276008120105762874) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941677) (lf 7010555458514021908492) (lf 1941677) (lf 1941677))) (node (node (lf 9731956877) (lf 9060483100) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 1144050653250650140) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 1144031961552781398) (lf 14027448521) (lf 14027448521)) (node (lf 8523800679) (lf 828750302298963988) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671579283) (lf 1026916381612605486) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559979) (lf 9150620975343705309214) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332555702301) (lf 1022424877485293588) (lf 53332555702301) (lf 53332555702301)) (node (lf 1148553160883421374) (lf 140748495519780) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1138823) (lf 3440955) (lf 7674701308757696561188) (lf 1138823)) (node (lf 11611185315) (lf 139646903238752) (lf 11611185315) (lf 11611185315)) (node (lf 118211393167559) (lf 9298122879135705120814) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273498665) (lf 140752723673156) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476885643) (lf 3391851) (lf 1153049061244076102) (lf 11476885643)) (node (lf 103915460059301) (lf 963872580610506780) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960629957) (lf 1135024762163740736) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958095) (lf 8117540246923703418892) (lf 1958095) (lf 1958095))) (node (node (lf 10403094675) (lf 86865713807365) (lf 10403094675) (lf 10403094675)) (node (lf 11879686313) (lf 7895990176750040891422) (lf 11879686313) (lf 11879686313)) (node (lf 52232775720983) (lf 1144052852273938528) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164312) (lf 1153043560330412052) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 51131384569869) (lf 1035930177802911802) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 8486340038001930223660) (lf 35738221912093) (lf 35738221912093)) (node (lf 52232641437727) (lf 124805308432410) (lf 52232641437727) (lf 52232641437727)) (node (lf 3227913) (lf 972874287273410608) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1155205) (lf 3293509) (lf 7674701315354766327856) (lf 1155205)) (node (lf 1384489) (lf 1144040758250029158) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 1116994970222854202) (lf 5973286981) (lf 5973286981)) (node (lf 16712016041) (lf 1044959922884509788) (lf 16712016041) (lf 16712016041))) (node (node (lf 918813498284261508) (lf 3391869) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488486540) (lf 927853678659469340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465414) (lf 963882476886474828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248919761) (lf 846764700405825550) (lf 17248919761) (lf 17248919761))) (node (node (lf 10256777031044682629126) (lf 1134993976442454046) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416508055) (lf 918821190502973470) (lf 12416508055) (lf 12416508055)) (node (lf 999917878962077846) (lf 792710506875322380) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1153058410315186360) (lf 8117360108436166410262) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10551960982613777399830) (lf 136348368306240) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956063) (lf 9298077842039919706156) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690051153) (lf 17181728928) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178773) (lf 936852087324147772) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598033) (lf 3244369) (lf 8560262128882793775160) (lf 598033)) (node (lf 12416524453) (lf 86867861291036) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 9371873833230728282170) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 828750301762093068) (lf 1958091) (lf 1958091))) (node (node (lf 96217938927759) (lf 86870478536732) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221927) (lf 1035945568885194780) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491791) (lf 9372081008709192351820) (lf 131406606491791) (lf 131406606491791)) (node (lf 958515) (lf 8560145012202737745934) (lf 958515) (lf 958515))) (node (node (lf 10268893333) (lf 1035922481221517356) (lf 10268893333) (lf 10268893333)) (node (lf 1405189058732695592) (lf 7896134291938117009438) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 136903762043081) (lf 1022401787338113038) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104060407996) (lf 8117360110635189665818) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 105014032031887) (lf 1144026464464650316) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356260913) (lf 8486529189186280128556) (lf 35738356260913) (lf 35738356260913)) (node (lf 57731139018789) (lf 1022425978204897318) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391773) (lf 990899680899203140) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548871) (lf 3457327) (lf 140752253616220) (lf 548871)) (node (lf 2617548835) (lf 1135024762768031830) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 1144009971319963694) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777063) (lf 1044959920737026108) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1138699) (lf 3391845) (lf 1153042463637340222) (lf 1138699)) (node (lf 1417261) (lf 918829986595848220) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 963882476215304256) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484301) (lf 8117396131735627300876) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715085) (lf 136348368306204) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605713) (lf 774706001621647390) (lf 35737416605713) (lf 35737416605713)) (node (lf 941365585509941392) (lf 9371981935014948159574) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130791) (lf 936836693356052500) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 1135002772535476270) (lf 12550627475) (lf 12550627475)) (node (lf 104466222637226) (lf 9372080983420424912926) (lf 104466222637226) (lf 104466222637226)) (node (lf 1810637) (lf 1044959918052671508) (lf 1810637) (lf 1810637)) (node (lf 17249050873) (lf 936839992696242214) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1204363) (lf 3309885) (lf 8560081975002093977638) (lf 1204363)) (node (lf 8412490009117514285188) (lf 1035953267681312868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023109831) (lf 1116988373153349678) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282128667113555558440) (lf 1044959921408114758) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42333143932939) (lf 3359091) (lf 1153043564356943952) (lf 42333143932939)) (node (lf 97318390243469) (lf 1116994970222805020) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 136347495694400) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 1153043559793541132) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182728842672787832836) (lf 927828393583034398) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3959840787) (lf 9297942726354516951070) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151126) (lf 9372081021903331885156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496542763149099064) (lf 792721505414152214) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10478164998020038557708) (lf 1135009369605242938) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11658630518499585654812) (lf 927836086473326636) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 14967038159) (lf 124805711134758) (lf 14967038159) (lf 14967038159)) (node (lf 3178765) (lf 140749300826160) (lf 3178765) (lf 3178765)))) (node (node (node (lf 122887) (lf 3227975) (lf 8117459201921619902512) (lf 122887)) (node (lf 7046766631) (lf 1144050653854679160) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 7896125300132025040954) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 140753059471464) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 34637904994343) (lf 1035940071326973980) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644899552838074382) (lf 9298122895628379537484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17248886961) (lf 972865489972428814) (lf 17248886961) (lf 17248886961))) (node (node (lf 10671546515) (lf 783720902088310828) (lf 10671546515) (lf 10671546515)) (node (lf 16577454247) (lf 1026907583170478110) (lf 16577454247) (lf 16577454247)) (node (lf 1777753) (lf 1022420478901846028) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 1153024868766679062) (lf 1040507) (lf 1040507))) (node (node (lf 88521357615247) (lf 139646903238720) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216607263) (lf 9150512896649229615148) (lf 69823216607263) (lf 69823216607263)) (node (lf 1585320401457348696) (lf 1022420480512458788) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293461) (lf 140750106132540) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760605869320014184452) (lf 3424599) (lf 8117450201319434911804) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 1134993975837704220) (lf 15637881001) (lf 15637881001)) (node (lf 13893214411) (lf 9298122885732774887482) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 891800696545394700) (lf 1663147) (lf 1663147))) (node (node (lf 6420178585566483398790) (lf 95660598853639) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105904807) (lf 125351037239324) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125297806) (lf 9150548944137946316878) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 811059) (lf 1153030365788028942) (lf 811059) (lf 811059))) (node (node (lf 10805780629) (lf 1144008872278605868) (lf 10805780629) (lf 10805780629)) (node (lf 1515673) (lf 963857188119035934) (lf 1515673) (lf 1515673)) (node (lf 1117012018962432152) (lf 1022413881966198798) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14093884496544902529086) (lf 7969849208440028119066) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 122606218043535) (lf 113258623926350) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441187619047702584) (lf 9371981911925203976236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 107598678076771388835266596) (lf 140752723427366) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490079) (lf 936857584882286662) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 1153012775078117412) (lf 286739)) (node (lf 1017906985415508131) (lf 125353251864672) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 8412634141899923931268) (lf 9371864819434403758126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941383) (lf 1044959920871243838) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5033385995) (lf 3408231) (lf 8560262135479863541828) (lf 5033385995)) (node (lf 33538393350157) (lf 1026916379263352860) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082829) (lf 1135019264605519936) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 7674701295563557027852) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027071633) (lf 139646903238684) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 774706003769131038) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832672917) (lf 1117018059967332448) (lf 14832672917) (lf 14832672917)) (node (lf 17114783959) (lf 1044923084413141012) (lf 17114783959) (lf 17114783959))) (node (node (lf 33537051025429) (lf 102263507386426) (lf 33537051025429) (lf 33537051025429)) (node (lf 104466155389082) (lf 783720899605282860) (lf 104466155389082) (lf 104466155389082)) (node (lf 1826911) (lf 1022413882503069718) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 1044926383753330726) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3440961) (lf 1153024869840420902) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1144039658134208517) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093574) (lf 9372062977818008420398) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835916005) (lf 1022439175163199568) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 113254932676636) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 1144040757645852736) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248936169) (lf 6051207674188580175886) (lf 17248936169) (lf 17248936169))) (node (node (lf 10268876947) (lf 86870344859678) (lf 10268876947) (lf 10268876947)) (node (lf 12684927125) (lf 7600896314765679738910) (lf 12684927125) (lf 12684927125)) (node (lf 135804250415303) (lf 15235022971) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456473) (lf 882793497961725974) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 52228882915351) (lf 112159112134720) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091053) (lf 1116987273641459756) (lf 16980091053) (lf 16980091053)) (node (lf 14966972575) (lf 124807321747518) (lf 14966972575) (lf 14966972575)) (node (lf 3293453) (lf 936849888300892216) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1171591) (lf 3391821) (lf 8117540266714912718896) (lf 1171591)) (node (lf 3825606697) (lf 1144052852877934716) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 9150503897146556252218) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 6051198665889813790732) (lf 811051) (lf 811051))) (node (node (lf 81604190059559036492267526) (lf 3408255) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169894) (lf 113256140750876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 1117004865827766348) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153052362330144944) (lf 140748226936846) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 7895918115861830975622) (lf 918828890909671468) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135252682408102) (lf 1144001175226941470) (lf 135252682408102) (lf 135252682408102)) (node (lf 66526963769417) (lf 1022431474018287628) (lf 66526963769417) (lf 66526963769417)) (node (lf 14020088513050675347516) (lf 828750302701617178) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014166282391) (lf 963882479503720524) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015911243935) (lf 9150548925446248644652) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859683) (lf 1022435873675477028) (lf 1859683) (lf 1859683)) (node (lf 3227927) (lf 972881983854805054) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646727) (lf 3277145) (lf 1153035866433257532) (lf 1646727)) (node (lf 3959791659) (lf 94562295316508) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 1116994970223116346) (lf 13893198019) (lf 13893198019)) (node (lf 7315693645) (lf 999887087602483212) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842271574514024582) (lf 8926003228) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384938639) (lf 139646433230876) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 1117005965339394126) (lf 53331750412365) (lf 53331750412365)) (node (lf 2015458) (lf 8117540248023215046670) (lf 2015458) (lf 2015458))) (node (node (lf 14563942553) (lf 918829990421299246) (lf 14563942553) (lf 14563942553)) (node (lf 16711622825) (lf 9371909846634584522782) (lf 16711622825) (lf 16711622825)) (node (lf 14966939803) (lf 1022431474152505358) (lf 14966939803) (lf 14966939803)) (node (lf 141304358953183) (lf 1153043560733065242) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8191075032088930599054) (lf 1035941172919189582) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4765294659) (lf 837765192497971246) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 1022425978875985968) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260709) (lf 140750777221190) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 8117396144929766834212) (lf 1138821)) (node (lf 10773096719422698307588) (lf 136348368306272) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 98530627489893313900199942) (lf 9298086850338686091310) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 1022435875822960708) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624254603) (lf 3228009) (lf 1153035867104346182) (lf 13624254603)) (node (lf 90673421238057828838834188) (lf 1144009971319816220) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724033677) (lf 1144027563506122816) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 1153029266142167052) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 783713205506916382) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526737) (lf 9297933719155262193694) (lf 97318524526737) (lf 97318524526737)) (node (lf 14497120404) (lf 1135033558256894048) (lf 14497120404) (lf 14497120404)) (node (lf 2023639) (lf 1153025968144105492) (lf 2023639) (lf 2023639))) (node (node (lf 51131384569883) (lf 102263641866298) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311931) (lf 837764092986343468) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701903) (lf 1022435872735952918) (lf 69825498701903) (lf 69825498701903)) (node (lf 3547567) (lf 855780696961564720) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3178821) (lf 8560118009296671146032) (lf 106501)) (node (lf 11745419427) (lf 1117019160351539302) (lf 11745419427) (lf 11745419427)) (node (lf 5436416071) (lf 963872580610555962) (lf 5436416071) (lf 5436416071)) (node (lf 15638241481) (lf 1022439175700070488) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000834017453136398098436) (lf 3539321) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304812884109) (lf 126450682822684) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523106831) (lf 7896134317226884448332) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248936113) (lf 720660612304289806) (lf 17248936113) (lf 17248936113))) (node (node (lf 10256524826167014998022) (lf 1035914784640122910) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12617810068) (lf 8486340030305348829214) (lf 12617810068) (lf 12617810068)) (node (lf 122609976533143) (lf 1022401787203895308) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956185273) (lf 990879889018814486) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 34636696838159) (lf 117653516058631) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738356244511) (lf 7896125292435443646508) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202699579551) (lf 124809066578008) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244303) (lf 1044936279357980728) (lf 3244303) (lf 3244303)))) (node (node (node (lf 139271) (lf 3457359) (lf 1153049059767681072) (lf 139271)) (node (lf 11879653543) (lf 86865713807388) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 927843784262795322) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 720660612170072076) (lf 1941731) (lf 1941731))) (node (node (lf 81605370723245044522893318) (lf 3539327) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015240155307) (lf 1135020364117164060) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609439695047) (lf 9150621000632472748108) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153051262549885104) (lf 7674674275065304383502) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 5972893719) (lf 1026915279751708677) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 8486421095098641645598) (lf 1515577) (lf 1515577)) (node (lf 12691900407449987383320) (lf 1044959917515800588) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141304224653501) (lf 990879889287249946) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122608365609119) (lf 1035940073407561804) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325151) (lf 1035922479141093420) (lf 17114325151) (lf 17114325151)) (node (lf 1892579) (lf 140752723410980) (lf 1892579) (lf 1892579)) (node (lf 3162395) (lf 140750240350270) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1646725) (lf 3318163) (lf 8560280145480326545468) (lf 1646725)) (node (lf 12550774955) (lf 94564442800156) (lf 12550774955) (lf 12550774955)) (node (lf 1663115) (lf 9371972912422530613306) (lf 1663115) (lf 1663115)) (node (lf 7315497005) (lf 7305649320498383061004) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957263) (lf 112159246352412) (lf 5435957263) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 1144039658134208540) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396576851988690042896) (lf 9372062995410194464846) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 720658413683654676) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 963865986829303854) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665770) (lf 1134993975838244894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14765605018) (lf 1044959917650018318) (lf 14765605018) (lf 14765605018)) (node (lf 140203773386943) (lf 846766900637040676) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8191210140077751713934) (lf 1135020364721520718) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1017924579749298371) (lf 8412553062806469427246) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 1044961022799544484) (lf 1044959919931719728) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3211559) (lf 1044949473497514064) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3375405) (lf 140751985180760) (lf 548869)) (node (lf 88521290481808) (lf 117656804655190) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953940561512800755716) (lf 918829986595995694) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563847118798886) (lf 140752723574840) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1646745) (lf 3473761) (lf 8117459209618201296958) (lf 1646745)) (node (lf 12550758563) (lf 1144008871808172060) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140365) (lf 9372062984415078187066) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484325) (lf 8191147079233580695564) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805715087) (lf 125353251864604) (lf 10805715087) (lf 10805715087)) (node (lf 26941189365801) (lf 1144052852273938460) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448465) (lf 9150611998930776129622) (lf 14027448465) (lf 14027448465)) (node (lf 8523800663) (lf 846764700808478740) (lf 8523800663) (lf 8523800663))) (node (node (lf 102815008776331) (lf 1035923580733145134) (lf 102815008776331) (lf 102815008776331)) (node (lf 105016045559963) (lf 9298194927933650157598) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057693) (lf 1022425976996937748) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304359002361) (lf 792724804620124198) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1204359) (lf 3473723) (lf 7969849213937586257956) (lf 1204359)) (node (lf 15369281699) (lf 139646433230855) (lf 15369281699) (lf 15369281699)) (node (lf 127008023060679) (lf 9371909855430677545006) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755017) (lf 1022431477910601798) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624369291) (lf 3457387) (lf 8560262142076933308496) (lf 13624369291)) (node (lf 95119232770189) (lf 102261024309276) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 1144031961552699456) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958063) (lf 1153040261258608652) (lf 1958063) (lf 1958063))) (node (node (lf 10403111059) (lf 86870478815262) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 783713203023888414) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 9298194966416557129828) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164280) (lf 1153049057888632852) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10478164998020038606868) (lf 1035930175722176519) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 68723839311917) (lf 9297996777246626889772) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364418591) (lf 1022424877887946778) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260681) (lf 990888685782925360) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3342661) (lf 7969849220534656024624) (lf 1220741)) (node (lf 2751782949) (lf 1135043454465704056) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 1135009369000771642) (lf 7047028805) (lf 7047028805)) (node (lf 9150634525732254580904) (lf 140752723869788) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 963882476215304220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364581849158054887438) (lf 8412679180088710447180) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17248919729) (lf 855771899660582926) (lf 17248919729) (lf 17248919729))) (node (node (lf 10268893331) (lf 1134993976576671774) (lf 10268893331) (lf 10268893331)) (node (lf 16577405095) (lf 927828389891932190) (lf 16577405095) (lf 16577405095)) (node (lf 1108007568621101206) (lf 1022413881831981068) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1153058410315055288) (lf 1153018271696814102) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10551960982613777399822) (lf 136347495432199) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576082975) (lf 9371864818334892130348) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332690018385) (lf 1022408385884373028) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195157) (lf 972880884343177276) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335897) (lf 3260753) (lf 1153042463234687032) (lf 335897)) (node (lf 15637749925) (lf 1026907583170199580) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 963872581281824826) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 846764700271607820) (lf 1958059) (lf 1958059))) (node (node (lf 113810124972175) (lf 94567060045852) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015240155279) (lf 1117010363385823260) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092566125297862) (lf 963883576398102606) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 1153025967741452302) (lf 974947) (lf 974947))) (node (node (lf 10805780631) (lf 1116987274514333740) (lf 10805780631) (lf 10805780631)) (node (lf 1405189058262794264) (lf 927828391100006430) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136903762043033) (lf 124805308334094) (lf 136903762043033) (lf 136903762043033)) (node (lf 2089087) (lf 1153018271965249562) (lf 2089087) (lf 2089087))) (node (node (lf 122606218076303) (lf 1144026464598868044) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738356228145) (lf 9150611975841031946284) (lf 35738356228145) (lf 35738356228145)) (node (lf 59930162274341) (lf 1022431475763118118) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490077) (lf 999906880153960516) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3178801) (lf 1044957170078908510) (lf 155659)) (node (lf 11208532131) (lf 1135024762902249558) (lf 11208532131) (lf 11208532131)) (node (lf 13758963909) (lf 7896125293534955274286) (lf 13758963909) (lf 13758963909)) (node (lf 135805324288199) (lf 140752723607612) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1006739467) (lf 3424613) (lf 7969930296323065118788) (lf 1006739467)) (node (lf 26941055131685) (lf 927837185984806940) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344237589254090412032012) (lf 112156629106752) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484269) (lf 8191201122429109239820) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456909) (lf 136348502523932) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 7527046288075924013086) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832836805) (lf 9298276023513268551766) (lf 14832836805) (lf 14832836805)) (node (lf 16712130775) (lf 972865490375082004) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627467) (lf 1135002772669693998) (lf 12550627467) (lf 12550627467)) (node (lf 104466222637210) (lf 6862972516317008347180) (lf 104466222637210) (lf 104466222637210)) (node (lf 2072797) (lf 124805308399638) (lf 2072797) (lf 2072797)) (node (lf 141304291885304) (lf 972868789715271718) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1335435) (lf 3350935) (lf 1153018272770555942) (lf 1335435)) (node (lf 1368103) (lf 1117018060839911524) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 1135002771931267118) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757367775272) (lf 140752723689542) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 42333143965709) (lf 3424627) (lf 1153042465382170712) (lf 42333143965709)) (node (lf 130304007577765) (lf 1135009369000722460) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 138546787385408) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718415) (lf 1153049057351761932) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182728842672787832836) (lf 927828393717252126) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685090981) (lf 9371729702649489375262) (lf 12685090981) (lf 12685090981)) (node (lf 122610110881991) (lf 9372063008604333998182) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303956300009) (lf 828750302433181718) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1302559) (lf 1135009369739460666) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 963864884029161516) (lf 12685107373) (lf 12685107373)) (node (lf 17114587351) (lf 124806382223408) (lf 17114587351) (lf 17114587351)) (node (lf 3195149) (lf 846777895753318456) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3260743) (lf 1153030368069730352) (lf 188423)) (node (lf 3288670245) (lf 1144052852273938437) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 918836585008037946) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 720654015100207116) (lf 892971) (lf 892971))) (node (node (lf 43433863553039) (lf 3539325) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189316623) (lf 1117004865827602460) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300615) (lf 9371909871923351961676) (lf 114912858300615) (lf 114912858300615)) (node (lf 15638077617) (lf 990879888481943566) (lf 15638077617) (lf 15638077617))) (node (node (lf 118208171532435) (lf 837764097616855084) (lf 118208171532435) (lf 118208171532435)) (node (lf 16577454231) (lf 1035914782559436830) (lf 16577454231) (lf 16577454231)) (node (lf 53332287348809) (lf 1022421578413490188) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007675) (lf 8117423158830949711894) (lf 1007675) (lf 1007675))) (node (node (lf 105014166282395) (lf 139647037456448) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325103) (lf 9371873825534146887724) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401457348688) (lf 1022424878559035428) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326229) (lf 882809991307231294) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1187975) (lf 3178841) (lf 1153029269363392572) (lf 1187975)) (node (lf 8560118009301034123428) (lf 1144001175226662940) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980291) (lf 9371909862027747311674) (lf 13758980291) (lf 13758980291)) (node (lf 1071986468854513834) (lf 936836692819181580) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 7600770206283894702214) (lf 95666571690012) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 96218744414351) (lf 126450683084828) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125265038) (lf 9298122896727891165262) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 679987) (lf 8117504219226196017166) (lf 679987) (lf 679987))) (node (node (lf 12416393365) (lf 1144008872412823596) (lf 12416393365) (lf 12416393365)) (node (lf 2039993) (lf 8486466131094915432478) (lf 2039993) (lf 2039993)) (node (lf 14967087307) (lf 1022418280012775438) (lf 14967087307) (lf 14967087307)) (node (lf 14093884496544902398014) (lf 1153035864151556122) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 122608365592727) (lf 113258758144078) (lf 122608365592727) (lf 122608365592727)) (node (lf 1441187619047702576) (lf 9298276000423524368428) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 130307766132933) (lf 1022418282294476848) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178789) (lf 990900780410830918) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548883) (lf 3178809) (lf 8117360116132747804708) (lf 548883)) (node (lf 1351717) (lf 125353386082400) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 7896134300734210031662) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 140752723623998) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9597722763) (lf 3424615) (lf 1153042464039993412) (lf 9597722763)) (node (lf 33538124849165) (lf 1035923578652311580) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 1144026463994478656) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 7969849200743446724620) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 139646432673799) (lf 14027202705) (lf 14027202705)) (node (lf 11215908654132681310224) (lf 8412490003615593103390) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14765719748) (lf 1135032458745249888) (lf 14765719748) (lf 14765719748)) (node (lf 2089207) (lf 140748226986004) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069845) (lf 918836587491065914) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548349) (lf 8412499018511429255212) (lf 1548349) (lf 1548349)) (node (lf 53332690001999) (lf 1022424877619511318) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326211) (lf 140748629737510) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597603) (lf 3473729) (lf 1153025969352065062) (lf 1597603)) (node (lf 10847144904496058220550) (lf 1144039658604183652) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466157489704943750) (lf 9372080992216517935150) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 1044959922079203408) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 117653516058652) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 1135043453861691456) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040927441) (lf 7305586271203111387150) (lf 16040927441) (lf 16040927441))) (node (node (lf 1220755) (lf 86870479077406) (lf 1220755) (lf 1220755)) (node (lf 12617973924) (lf 7896044219945569435678) (lf 12617973924) (lf 12617973924)) (node (lf 119311441649815) (lf 1022395190134030348) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456441) (lf 891800697216483350) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 34636696870927) (lf 112159246352448) (lf 34636696870927) (lf 34636696870927)) (node (lf 138551150198956) (lf 1135001672419377196) (lf 138551150198956) (lf 138551150198956)) (node (lf 17114587295) (lf 124807724400708) (lf 17114587295) (lf 17114587295)) (node (lf 3326221) (lf 972878685319921720) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1237127) (lf 3457357) (lf 1153040263674527792) (lf 1237127)) (node (lf 7046832169) (lf 774706000279355420) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 9298077849736501100602) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 720658413146783756) (lf 614443) (lf 614443))) (node (node (lf 81605370651179753903570950) (lf 3441023) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169870) (lf 1026933971449659420) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 1135019264605683788) (lf 114912858267791) (lf 114912858267791)) (node (lf 1071986469257216176) (lf 1153012773601722382) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1253401) (lf 963864887183458348) (lf 1253401) (lf 1253401)) (node (lf 135252682408086) (lf 7600977379558972555294) (lf 135252682408086) (lf 135252682408086)) (node (lf 66526963769369) (lf 1022435872064864268) (lf 66526963769369) (lf 66526963769369)) (node (lf 14020088513050675216444) (lf 846764701211131930) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 122606352326807) (lf 112159112298572) (lf 122606352326807) (lf 122606352326807)) (node (lf 140200551866543) (lf 9298122878036193493036) (lf 140200551866543) (lf 140200551866543)) (node (lf 827491) (lf 1022438072698765348) (lf 827491) (lf 827491)) (node (lf 3277079) (lf 990896382364319806) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187973) (lf 3293529) (lf 8117540273311982485564) (lf 1187973)) (node (lf 3959808043) (lf 918828887084204060) (lf 3959808043) (lf 3959808043)) (node (lf 1695947) (lf 1135009369001033786) (lf 1695947) (lf 1695947)) (node (lf 7315693613) (lf 1044923083876270092) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 9060220956) (lf 1187857) (lf 1187857)) (node (lf 131404458745999) (lf 1035953265466703900) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412361) (lf 1135020364117311566) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389599349) (lf 8191345238716696985614) (lf 8389599349) (lf 8389599349))) (node (node (lf 14564139161) (lf 918829990555516974) (lf 14564139161) (lf 14564139161)) (node (lf 16711622809) (lf 1026907583170740254) (lf 16711622809) (lf 16711622809)) (node (lf 14899970250) (lf 1022435872199081998) (lf 14899970250) (lf 14899970250)) (node (lf 141304358953151) (lf 747687708834709540) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8191210140627843104918) (lf 1035941173053407310) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033730115) (lf 7527109347266800336942) (lf 5033730115) (lf 5033730115)) (node (lf 1062977070778040516) (lf 1022431476434206768) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3309861) (lf 972891879459455056) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 8117414159328276348964) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 136348502524000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 963865984212058158) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1022438074846249028) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 3309929) (lf 8191327255104513048646) (lf 10403045515)) (node (lf 97318390292645) (lf 102258876825628) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960662733) (lf 117654187327552) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449731119) (lf 7969885229540465754124) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111379) (lf 783713205641134110) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 9371720695450234617886) (lf 11879702701) (lf 11879702701)) (node (lf 14765555860) (lf 1144040757645852768) (lf 14765555860) (lf 14765555860)) (node (lf 2039929) (lf 1153035863748902932) (lf 2039929) (lf 2039929))) (node (node (lf 33537050976269) (lf 1026922978548154426) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 7527109346167288709164) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332689936415) (lf 1022438071759241238) (lf 53332689936415) (lf 53332689936415)) (node (lf 3383707) (lf 882802294725836848) (lf 3383707) (lf 3383707)))) (node (node (node (lf 172037) (lf 3195205) (lf 1153022671488221232) (lf 172037)) (node (lf 15503515811) (lf 1135033558861054054) (lf 15503515811) (lf 15503515811)) (node (lf 5973286983) (lf 102261024358458) (lf 5973286983) (lf 5973286983)) (node (lf 15638241449) (lf 1044959922616074328) (lf 15638241449) (lf 15638241449))) (node (node (lf 95117487743115) (lf 3187075) (lf 95117487743115) (lf 95117487743115)) (node (lf 6936768500368374268044) (lf 136347495432220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784527) (lf 927853679867445324) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040730801) (lf 747685508603494414) (lf 16040730801) (lf 16040730801))) (node (node (lf 84023517438318590189256710) (lf 1035914784774340638) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819308711) (lf 9150422816960100646942) (lf 12819308711) (lf 12819308711)) (node (lf 135804653068439) (lf 124805308317708) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303956054201) (lf 999887088273571862) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 52228882882575) (lf 117656804573248) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823350956091) (lf 918828888426643500) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202699514015) (lf 124809335013468) (lf 140202699514015) (lf 140202699514015)) (node (lf 3260687) (lf 140749837697080) (lf 3260687) (lf 3260687)))) (node (node (node (lf 139269) (lf 3490127) (lf 1153024871048380472) (lf 139269)) (node (lf 12416524455) (lf 918821190502694940) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 8486430117691059191866) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 7969687071156861091852) (lf 1941707) (lf 1941707))) (node (node (lf 87420906365067) (lf 138547391594503) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524510351) (lf 1144027563506122780) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439694991) (lf 9371981929517390020684) (lf 122609439694991) (lf 122609439694991)) (node (lf 974965) (lf 8117396132835138928654) (lf 974965) (lf 974965))) (node (node (lf 3825410069) (lf 1026915281966759980) (lf 3825410069) (lf 3825410069)) (node (lf 66524816023593) (lf 9150503881753393463326) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564384969) (lf 140752723214348) (lf 14564384969) (lf 14564384969)) (node (lf 141304224522429) (lf 999887088542007322) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 87421577519247) (lf 1117004866700378188) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551768223) (lf 1116987273641721900) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859779) (lf 1022413883576811558) (lf 1859779) (lf 1859779)) (node (lf 3244315) (lf 891820489096872004) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1253521) (lf 3342687) (lf 1153042463503122492) (lf 1253521)) (node (lf 11611234443) (lf 1026915279751708700) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 9150620990736868098106) (lf 1679437) (lf 1679437)) (node (lf 1941733) (lf 7969732107153134878732) (lf 1941733) (lf 1941733))) (node (node (lf 3288473613) (lf 113254932381701) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 1135033558256893980) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396644407632502259728) (lf 1035945568885276758) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 720660612706942996) (lf 8523817079) (lf 8523817079))) (node (node (lf 10404098780955983101962) (lf 95666437881902) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 94905178124558541550665754) (lf 1144001175227203614) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14899822746) (lf 140752723230734) (lf 14899822746) (lf 14899822746)) (node (lf 1153061708850118878) (lf 855774099891798052) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 88521290481808) (lf 1135020364855738446) (lf 88521290481808) (lf 88521290481808)) (node (lf 1613893) (lf 8486340039101441851438) (lf 1613893) (lf 1613893)) (node (lf 1062975421309026468) (lf 140752723509296) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227943) (lf 140751448309840) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3457325) (lf 999920074293493852) (lf 90119)) (node (lf 10805772432) (lf 1026938371710943318) (lf 10805772432) (lf 10805772432)) (node (lf 13490495683) (lf 95663954591790) (lf 13490495683) (lf 13490495683)) (node (lf 108203214782563297027211302) (lf 1022424880169648188) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1646761) (lf 3490145) (lf 8117504245614475083838) (lf 1646761)) (node (lf 12550758539) (lf 837765192095219740) (lf 12550758539) (lf 12550758539)) (node (lf 51132458639373) (lf 9372080998813587701818) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 1153018271025725452) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456911) (lf 125353386082332) (lf 11879456911) (lf 11879456911)) (node (lf 35737416622125) (lf 6420241643651337650206) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432137) (lf 9371972927815693402198) (lf 14027432137) (lf 14027432137)) (node (lf 7986798679) (lf 855771900063236116) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579275) (lf 1035923580867362862) (lf 10671579275) (lf 10671579275)) (node (lf 103916399583387) (lf 9298275992726942973982) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718491165) (lf 1022431474555158548) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249067261) (lf 828753601639153702) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1335431) (lf 3506491) (lf 1153049058962374692) (lf 1335431)) (node (lf 11611218085) (lf 139647037456480) (lf 11611218085) (lf 11611218085)) (node (lf 118211393151171) (lf 1026916379263762478) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500754985) (lf 1022435875957178438) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 8191345275000580702288) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 1026922976333217820) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886822541) (lf 125351037239360) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 8191345237617185357836) (lf 17114718439) (lf 17114718439))) (node (node (lf 84672462880915) (lf 918821194328277022) (lf 84672462880915) (lf 84672462880915)) (node (lf 797232803100295312) (lf 8486285987109820284958) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232641372183) (lf 9371981942711529554020) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466033208) (lf 720660612841160726) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10478164998020038606860) (lf 1035930177937129530) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723839311901) (lf 9371783753541599313964) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364353055) (lf 140752723329050) (lf 69825364353055) (lf 69825364353055)) (node (lf 3293449) (lf 999895885037682736) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1351813) (lf 3162439) (lf 1153025970023153712) (lf 1351813)) (node (lf 3288670247) (lf 1135043454599921784) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 1144016568389730362) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 1044959923018727518) (lf 909421) (lf 909421))) (node (node (lf 918828891447050372) (lf 3441021) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 112156629106716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465358) (lf 8486466156383682871372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906513073) (lf 891800696679612430) (lf 15906513073) (lf 15906513073))) (node (node (lf 10671562903) (lf 1144001175697211422) (lf 10671562903) (lf 10671562903)) (node (lf 16577405079) (lf 963857187447767070) (lf 16577405079) (lf 16577405079)) (node (lf 1108004270018969750) (lf 792710508485935116) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1121531562716496056) (lf 8117396137233185439766) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10551960982613777367054) (lf 138547391594560) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216705583) (lf 7896134299634698403884) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555800657) (lf 1022413883442593828) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227925) (lf 990895282852692028) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598041) (lf 3293521) (lf 8117423179721670639676) (lf 598041)) (node (lf 12416589993) (lf 1035914782559158300) (lf 12416589993) (lf 12416589993)) (node (lf 5167996995) (lf 8486466146488078221370) (lf 5167996995) (lf 5167996995)) (node (lf 1859787) (lf 855771899526365196) (lf 1859787) (lf 1859787))) (node (node (lf 113810124955787) (lf 95660598853637) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458762415) (lf 1135024762163740700) (lf 131404458762415) (lf 131404458762415)) (node (lf 8191291231262545068174) (lf 8412679181188222074958) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974899) (lf 7674728318260832927758) (lf 974899) (lf 974899))) (node (node (lf 12416393367) (lf 1135001673023848492) (lf 12416393367) (lf 12416393367)) (node (lf 11511308769138242289688) (lf 9150512888952648220702) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16711885001) (lf 1022407284896333838) (lf 16711885001) (lf 16711885001)) (node (lf 69826975227999) (lf 8117396139432208695322) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 122608365592731) (lf 963883578881130574) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738222010417) (lf 9298185928430976794668) (lf 35738222010417) (lf 35738222010417)) (node (lf 107598678076773038304280644) (lf 1022435873809694758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359007) (lf 1044942876427747396) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286731) (lf 3211569) (lf 140752387833950) (lf 286731)) (node (lf 11476967587) (lf 1144031962022789206) (lf 11476967587) (lf 11476967587)) (node (lf 15369576645) (lf 918829987938271278) (lf 15369576645) (lf 15369576645)) (node (lf 135805324288167) (lf 1022424880303865918) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1812045835) (lf 3457381) (lf 8560226106682844512324) (lf 1812045835)) (node (lf 33538393350181) (lf 963865983540641820) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947084) (lf 1035940071326974016) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 1153024868095590412) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 138547391594524) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681343016) (lf 7600833264370896437278) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832836757) (lf 9372062999808240975958) (lf 14832836757) (lf 14832836757)) (node (lf 2040055) (lf 990879888884596756) (lf 2040055) (lf 2040055))) (node (node (lf 837756402512576650) (lf 1144009971790233646) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855787295844155546) (lf 783720897457799212) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16980353229) (lf 1022407285433204758) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 990883188224786470) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3375425) (lf 8560118003799113007142) (lf 1597579)) (node (lf 56628003282983) (lf 1117018059967332359) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486430125394151096454) (lf 1144009971320225838) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757233557544) (lf 1022435876628267088) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 42334217707533) (lf 3252619) (lf 1153043564893814872) (lf 42334217707533)) (node (lf 103915728511117) (lf 1144016568389681180) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 139646433230912) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718383) (lf 720657313769357326) (lf 17114718383) (lf 17114718383))) (node (node (lf 1243006692703223812) (lf 963857190602063902) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12685090965) (lf 837756396404949022) (lf 12685090965) (lf 12685090965)) (node (lf 135804653084887) (lf 9372081023002843512934) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303956299993) (lf 846764700942696470) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 17044242358287) (lf 1144016568860000314) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091067) (lf 94564442964012) (lf 16980091067) (lf 16980091067)) (node (lf 14967038111) (lf 124806919094328) (lf 14967038111) (lf 14967038111)) (node (lf 3244301) (lf 855785095008075832) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3293511) (lf 8117504237917893689392) (lf 319495)) (node (lf 3825541157) (lf 1144052852743716988) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 8412634134196832010298) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 1152999579327774732) (lf 909411) (lf 909411))) (node (node (lf 43433863536651) (lf 3359103) (lf 43433863536651) (lf 43433863536651)) (node (lf 34637904994319) (lf 1144026463994478620) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 1026932871938179148) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248690353) (lf 999887087736700942) (lf 17248690353) (lf 17248690353))) (node (node (lf 14429642899) (lf 837764097751072812) (lf 14429642899) (lf 14429642899)) (node (lf 16577257623) (lf 1116979577060065310) (lf 16577257623) (lf 16577257623)) (node (lf 66526963769431) (lf 1022424876948422668) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 8191345243114743496726) (lf 2072701) (lf 2072701))) (node (node (lf 122606352326811) (lf 927853682350473292) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325087) (lf 963864884700430380) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457315920) (lf 1022425978070679588) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162391) (lf 891817190561988670) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253511) (lf 3211609) (lf 8117459208518689669180) (lf 1253511)) (node (lf 1400875) (lf 783720896249823260) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 1026922976333529146) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 972865489838211084) (lf 1941613) (lf 1941613))) (node (node (lf 7600842263877932630150) (lf 102263507337244) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105904783) (lf 136347495694364) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092016033906830) (lf 9371909873022863589454) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111830139851395718072385586) (lf 8191291195521168441358) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877013) (lf 837765197128482862) (lf 14563877013) (lf 14563877013)) (node (lf 16711622825) (lf 9150548917749667250206) (lf 16711622825) (lf 16711622825)) (node (lf 14967087259) (lf 1022424877082640398) (lf 14967087259) (lf 14967087259)) (node (lf 14093884496544365527102) (lf 1153040262198132762) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 122608365592719) (lf 1026933973664432206) (lf 122608365592719) (lf 122608365592719)) (node (lf 1441187618913452080) (lf 9372062976718496792620) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 130307766132901) (lf 1022420481317765168) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195173) (lf 999907979665588294) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548899) (lf 3211577) (lf 8191147092427720228900) (lf 548899)) (node (lf 55528357404707) (lf 126452763508832) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687899719) (lf 927837187193028654) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 1022425980218163268) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403029131) (lf 3457383) (lf 1153049061109858372) (lf 10403029131)) (node (lf 90673421238059478307651620) (lf 1116988373152940060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849485) (lf 963883575726948416) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927727) (lf 8117423153333391573004) (lf 7449927727) (lf 7449927727))) (node (node (lf 7674638256168252850316) (lf 139647037456412) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11215908654132547092496) (lf 8486276979910565527582) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 120960776175764) (lf 1144039658134208608) (lf 120960776175764) (lf 120960776175764)) (node (lf 16577781975) (lf 1153018271562596372) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537051025421) (lf 927843786880041018) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026797) (lf 9297942734051098345516) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701911) (lf 1022425977131155478) (lf 69825498701911) (lf 69825498701911)) (node (lf 3416479) (lf 828759099197292592) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 1153049059096592422) (lf 7158066364012550996100)) (node (lf 10847144907794660253702) (lf 1144039658134208519) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1646665) (lf 918836583665762362) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 140752723771472) (lf 15638257833) (lf 15638257833))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 6442975260) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 1144050653250650176) (lf 1695823) (lf 1695823)) (node (lf 16040927409) (lf 8559964868217642598414) (lf 16040927409) (lf 16040927409))) (node (node (lf 1253525) (lf 1026907585385365534) (lf 1253525) (lf 1253525)) (node (lf 12617973908) (lf 837756398552432670) (lf 12617973908) (lf 12617973908)) (node (lf 135804250415255) (lf 1022398488668962828) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775325369) (lf 936836693490270230) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 52228882915343) (lf 113258757996608) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564735) (lf 1144008871808335916) (lf 1564735) (lf 1564735)) (node (lf 140202699579599) (lf 124807858618438) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162383) (lf 990893083829436472) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1368199) (lf 3359055) (lf 1153042462697816112) (lf 1368199)) (node (lf 7046897705) (lf 783713199668314140) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 9371864826031473524794) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 6051207673089068548108) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81605370723237347941498886) (lf 3473791) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943849737030778894) (lf 1035941170838618140) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609573945487) (lf 1144026463994642508) (lf 122609573945487) (lf 122609573945487)) (node (lf 1153052362329948336) (lf 7674638246268285353998) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1677910037) (lf 94566926254124) (lf 1677910037) (lf 1677910037)) (node (lf 135252279607446) (lf 7896125284738862252062) (lf 135252279607446) (lf 135252279607446)) (node (lf 12691792317210438467608) (lf 1022438071088152588) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14020088513050138345532) (lf 855771900465889306) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 105014166282383) (lf 112159246516300) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819226783) (lf 9371909854331165917228) (lf 12819226783) (lf 12819226783)) (node (lf 843875) (lf 1022439172210409508) (lf 843875) (lf 843875)) (node (lf 3293463) (lf 999903581619077182) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253509) (lf 3342681) (lf 1153040264479834172) (lf 1253509)) (node (lf 11745468587) (lf 927836086473162780) (lf 11745468587) (lf 11745468587)) (node (lf 13893197963) (lf 1144016568389992506) (lf 13893197963) (lf 13893197963)) (node (lf 8389501005) (lf 140748226920460) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140973581) (lf 112155286536197) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 1117018059967332380) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395921) (lf 1144027563506270286) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121131109) (lf 1153043559927758862) (lf 8121131109) (lf 8121131109))) (node (node (lf 7969822190145161576596) (lf 927837189810274350) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1531963) (lf 1035914782559698974) (lf 1531963) (lf 1531963)) (node (lf 14899970202) (lf 1022438071222370318) (lf 14899970202) (lf 14899970202)) (node (lf 141304358756543) (lf 792723705108496420) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8191210140627843104910) (lf 1117005966212005966) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13356277955) (lf 7896044228741662457902) (lf 13356277955) (lf 13356277955)) (node (lf 1062977070778040484) (lf 1022435874480783408) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3326245) (lf 990906277968969808) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 8191201135623248773156) (lf 1335429)) (node (lf 10773348921001831055364) (lf 138547391594592) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217821732469624815622) (lf 8486466139891008454702) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 1022439174357893188) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476787339) (lf 3342697) (lf 8191345269503022563398) (lf 11476787339)) (node (lf 103915728511147) (lf 918836583665713180) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510062301325) (lf 1035945568885194816) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958119) (lf 8117504218126684389388) (lf 1958119) (lf 1958119))) (node (node (lf 1812127763) (lf 837756401035460638) (lf 1812127763) (lf 1812127763)) (node (lf 11879702697) (lf 6862972508620426952734) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 1135043453861691488) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 1153040261795479572) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51129237020685) (lf 1026922978682372154) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860077) (lf 837764095133827116) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701855) (lf 1022439171270885398) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178761) (lf 891809493980594224) (lf 3178761) (lf 3178761)))) (node (node (node (lf 303109) (lf 3227973) (lf 8191201142220318539824) (lf 303109)) (node (lf 15503581351) (lf 1135033558995271782) (lf 15503581351) (lf 15503581351)) (node (lf 7047028807) (lf 1026922976333267002) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899593) (lf 140752723837016) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552835723) (lf 3219847) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486564) (lf 138546787123228) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 43435743043599) (lf 9150512914241415659596) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906709713) (lf 792721504877281294) (lf 15906709713) (lf 15906709713))) (node (node (lf 10256777027746147745798) (lf 1116979577932939294) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308695) (lf 9297996769550045495326) (lf 12819308695) (lf 12819308695)) (node (lf 135804116066455) (lf 1022407284762116108) (lf 135804116066455) (lf 135804116066455)) (node (lf 136904835801273) (lf 140748227002390) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 52231030431767) (lf 125353251864640) (lf 52231030431767) (lf 52231030431767)) (node (lf 35738356146207) (lf 8412634126500250615852) (lf 35738356146207) (lf 35738356146207)) (node (lf 1144036915261587614) (lf 124809469231198) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3293455) (lf 855787294031331388) (lf 3293455) (lf 3293455)))) (node (node (node (lf 204817) (lf 3178833) (lf 8117504242315940200504) (lf 204817)) (node (lf 15637749927) (lf 927828389891653660) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 9150512904345811009594) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 747685508469276684) (lf 1941675) (lf 1941675))) (node (node (lf 96216999387275) (lf 86863432089605) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015240155303) (lf 117654187327516) (lf 105015240155303) (lf 105015240155303)) (node (lf 131406606491847) (lf 9298276018015710412876) (lf 131406606491847) (lf 131406606491847)) (node (lf 958563) (lf 1153024868229808142) (lf 958563) (lf 958563))) (node (node (lf 5972893717) (lf 1026915279751708679) (lf 5972893717) (lf 5972893717)) (node (lf 66524816023577) (lf 9298077834343338311710) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711885015) (lf 1022398488803180558) (lf 16711885015) (lf 16711885015)) (node (lf 140754468831452) (lf 140748227035162) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 105014032031895) (lf 1135019265209892940) (lf 105014032031895) (lf 105014032031895)) (node (lf 1144019321196232862) (lf 1135001672419639340) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859747) (lf 1022418281623388198) (lf 1859747) (lf 1859747)) (node (lf 3277083) (lf 936856485370658884) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1384593) (lf 3375457) (lf 1153043563014766652) (lf 1384593)) (node (lf 11745452195) (lf 1035922479140667420) (lf 11745452195) (lf 11745452195)) (node (lf 51132458688525) (lf 9298194943326812946490) (lf 51132458688525) (lf 51132458688525)) (node (lf 2072813) (lf 8191093036038052151308) (lf 2072813) (lf 2072813))) (node (node (lf 5435957261) (lf 113258757996572) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 1144040757645852700) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448525) (lf 1117010363385905238) (lf 14027448525) (lf 14027448525)) (node (lf 8121147495) (lf 1153006176934510612) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404224882845061103626) (lf 95666572099630) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 94905178124558541550600218) (lf 9298185920734395400222) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 124805308383252) (lf 1810525) (lf 1810525)) (node (lf 1153061708850118846) (lf 990882088713158692) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 88521290481808) (lf 1144027563976278094) (lf 88521290481808) (lf 88521290481808)) (node (lf 55530505183301) (lf 9150422825756193669166) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 1022424879901212728) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 990910676015480920) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p42207 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x86a92cc6f90ce2175419c8337042a0e542f4875324af223445b88c6a4ab0b7c120523da47a48ec3a2525390da1f3e45e87cea47705c491d5251897614944f4486f90de1f1645f87c4a49f1eb43d0524d823604f2925c8191021492621884eea48f491c1e383bd1811491e61a83b91971491602a805706b121c64578870a48722f43db5241912e2092430c8610f5b22fc3d6523f83da0d5a91ec173247704440445239876e0d4a91bc05500ae0d5a91ac113011148ce2b48744a463284c50a8088a45f1fbc3d0522d8ab61e9603587a510e5489e91387a2a45705c4103522990e2489e4578862a44b0c9404447f1915e1fc2911ca3514720222910c1090111487e0ba8088a43b0abc1da521b84e60e7c1bf5219863a485e35282fca42b05640b0852aa4270d641a9812502ce054a908c24d0435483e2c285cca41b0e9c7e3520b8cf20e943ab52098e221a9c3bf52078b1a1d7a902c111040921ae45b886a90bb222442e520382ea099c41cc115011120a641c8828912f22a444b5201860e0b528ffc42b0c29207e467881f0ed71d2c3b586e706f547f688788c0a3f719648fcc3db216d47de0e78200a3eb45b433651f390a647c64628880a3df21fc2e648579182234442b46078bae181a8f6c7030d261da28f5c10701d947a6333857aa3cf106430151e58402402a8f1c5830cf602c424751e18cfe1d8a8efc4ff09d147761d291db860e0fb28ecc4590111475e237858b0af547568e883908fb722f43ed51d38f4a01aa8e8c66b0af520664578818a39f06248cc48a39146231442c481d90f620728e6c6110c89472e34086d0a3931a9436b48a5914a195a8e3c6a10ef9471634191c388ea46228e0c6a505f146fe389877ca37b1d24382876ca37719ac2be51b98cd615d23cbc797118546de140866ca36b0a041ea8392a36703a427551b184f6456a8d7c68d0ec50fbe1ad83eea35b063423d857c8edf1d2c3b751ab850e06341c851a9810202140ff51a78856080a8d2c6990edd468e46188c51061442e8858856a3431a8c89c48878d4242da3ccc799110d46468c8919f879e454e3359152a33b0a1c0c2919b879e0e4a8ccc3cf071945ee33c917b0ed1465e38d8548a32b09a4193519387a242da8c8c1890af9463e1e88782a31b06248b5518b8e3605441ac51898d4619b28c3c47708e600da8c2c74b0ea2460e8af91818e961c0c349876aa2ff176c354842b0e2e186a8bec46b22cd45ee8af8756a2f31e1c3bf517787b21dfa450c5db0bbe09023cec79d1142195a8bac75922e7195c46088d1114145c6341913f057e0c741204471814a062c23c803688db11c42368036a2df0ec434682be912b225446a516d8bba177c01b516b8b5e15f28b4c7050b421da242ac8a910a9459e3479138a2cb1d2c3b551638bb21a142fb51618e3605441aa515fa2a2233a44ac8b71129457613a82d2a19b433432b46078832181a8adc3cf0715456638d85af22af05442a447698e961da28aac5470a96173a8a9c1890725454646888c0901722a4405514f901622a446b514d87ca0d823d2c8a70f49182e1fb842e85c7015c30582e30481452e08882068183010c15780c0a2931c6c0a942038e32080a297c52f0de5451e8a38f9704ae3ea28a3c25304aa3eea8a2c04502da02228a1c20d04550fe602c83f908d610b28a0cfcf087e3f6289fc25b04b20afa7f3cdb7087636e27eecfdd1fe210e47f34fdd887e11147ee44db89b60fe421642eb85d60e241088288a27b42e489d8433086213441fb84aaa277113422784aaa173136c85c513984f619b289bc17508be44c289ac6a908d619b27bac24b04a23dd2899c04305721284062513180ae0974044512f84a60f9c1b0512d831e0e24895c5730cd944a613b868f224f11bc33651258a721bca891c05908a60222890c5db0e221bca88fc2b51155447634782bea2370e140c748ad821607f2455c04301811fbe45f87ee908f05c41024821917a211a3f4c821118a1fa2411c3c501a20712377c45d01111926324875911821e7440f88ab06f6194c37746498c921934377837b115a22dc41151198e960f2487a90df0ee1445e2a585caa22b1ac427751138306061c01b511188f210ba887c8d1103d443687885c8a217234443f510982a207ea247c4f308ca123a883c583220b13cc2e651038afe15ea861c30721850a6e33d829aa20308a416050ff8e960f1c34d82750ede437c1bf50fd83ea0b940f950fb8bb217d287cc71b0de543de237857aa1eb1d2c1e4817b073a09cc1bf483791b60fb43cdc79b106d43ce22b8740a1e3431443f50ef8eae19341bd50ed844e0222875c5ab21d311d42ba50e78b56433a872c22921c7176420885fca1b71d2c86d879d1182434c410879711a61db43b786dd0c8e1d4a869c37d0dc6434a870c59f0e9605ec2c290db0f3a23043aa86dd0dc61db41be90df91a643764628820a1b71d2c40f88cf06fa1b9c3b6429b81620a6a86cc2810715435e2c68762a1ab13cc2e450d386fe19343a950d18f6e22f442f50cf88ea15f2866c8c51145432e37a86770ea54326183869b07820fa43b590c7905e431646888cea1870e8c1f650c1874642fe05881a6a17b164c2ba50bb82f215ea101c5db0d5608fc30d4201840201f410150b987f210d285bc7150f0542d62c68574a167165423284190985) (q (ReplayFast.packedGroup 6 0x47f41be489188022114035463f912222c22fac63f0be94bde1ad8334a5eb027407552f38f2e22ca8bac46522e94bc637b861f0e494bbe40087a0a5db027407952eba02240143908fbca5d31e844008314a5cf08a419a52e58b16104428a52e38f221ee2970c13f25bf1f3c3ca52dd813a03b296dc125031d4b66384877ca5ab11bc96a52d788ea42d296ac58b0ae94b4e2c092d18cee1d42967c687082243ea45bc4f3116d4b3613a83a10eb24b2e8fe837ea593042407850af8a9e42ba963c68b0b221d7a95dc11303fd4976296856aa4b31e642e451758e9209d41d09174a4ab1e844008316a49f0414044524d8cee16048c2523b8ce21d6290dc54f0e45484e356877ca423041c07844e78cc6139a906c3f70861482e30f8722a25b079c89651e78076493a8bdc74924b145c63a4917a8c931d2432450ef8e9243ba8a6c053258d11de0118476a27b491490950e180ae45c2869c74921a543263a590c88beb17642fa50b38e0e479a468c58524192316129914c917f016489e48bd8742438245bc695216522d62eb92ba915f013492648a98bae4972453c05724a92296133923a913f1d3490d489d807e484244dc74924150dfe3a6837e8bcf17542f346038bae180a10ec03f0439087e01f821e843700fc10d440180821002201c041080502de01d80b6817300ec05c40b3807602ca05ac03b016902ee01d80ba827f013409f413d809a04f20a1c04d0285050602681408277013409d412f807a04ba069c04b01a5035e02580d681ab012c06a40db8096036a06cc04b01b108ce0278232846b013c11a4231809e08c2098c03d026110160208404846f013c11b412d807a04b220ec0510839107e028841e8837014420d442180a210823b6c74b0ed918162eb86048fc723143f14853918a214a445c8c51115224646888908fcf23443f34793914e1e4a420c8a710811ffe45387fe8fe7229c3f947b1914e1ec23dec8a70f7921964538864909b229c4264889915e226a41fc8af107d1ff645787fc8fa722bc3e947c7915e1f1a425c8af10951fae44487ea8fcb22243f2488d9152229243ec8b7116921ee45b888c905b20b443e4879905a21e2422c82d108921de416889e90d320b443b4851905a21a241ec82d10a120ae43d889c902721ec415480190f6204a3fcc87b10011fd643d87f48f2322fc3c847a9917e20f23c7c8bd0f1d1e9e45e87f880d71ea403547a18f4e01aa3cfc7a100d51e563cf806a80331e5400c47938f2600623c8c791003146963a591a486f71d341bd437d8e9a0df21c0c74d07011d463a487508eb31d243ac47578e921d5a865c74921951dc63a587708bd317542f445eb8baa17aa888c05922214ade02992b6a06b1a0c81a51eb80a647aa932c5db24c94a9e27f92a6a53b1a0494e521984ee486295cc5b121d1452602a914885c7096c17140c1821a0302305c0590c1545be13d916ea2d31a648b450b980b242e226dc05909b5450e12c914285d7028c1755133821e44ca88fc097223d090602b824088630164218443580b210d2217c059085d10b602c842c88670164219422b808e08aa063c043018d030e02180c28427177c10943fb8bba0fea077c05301dd03ce02980f28c37176c30d415380aa054a078c05301e103ae02980ea81db014c07640c580860312064c043019117de2ec85f68bf717642fd46198bb6186230bc5db0c2d18562ed86148827012420945f98bb217e22fec5d90bf949d602992b8a3df19f48f748a38d0649d2450c0571141195e45186569d030a4c1478e808f1f1e3c00c52c781d6027c962c0a10cd904ae035812b0f8a1e82961c4310bba1bca960c6f3024e4af295fc6690de54af63348667014e45b291fd23f06a54aee3498604a573042426792b6a223133488852b7814203b295ac281079a0bf2959c05300ae0bea943c5db047e4a1a958c6390e8147fe38686a30bb618d48ff52af80b2150a879c46509e6131a81ac32525353b9677282cd20690dbe1b8836e8beb43cc2fa52ad8e1a157c3a252499fc6178c7bf4477805e11dc92452ab82e6081a954c16902ce1d12953c6a308d613aa1b7c36f01114a96387864306de1d0a951ce671e0e067c7ea52a19f9e3b1425d8fd0a53f3aec72681911d5d4a7635184ff0dad4a6e35185050dad4a663878371028e0d528f8c6f904ea0f1c94c48c3a3e2230a94cc69b103f1d2440f52978df219c43a9c7490ea54a562ed9286a5271c2493448079152201a948c045009215fc28e528f9afe34f4946c1911b454a2e20c8e28a18f431c1f547558e921d52944cf15032239da943c6350e164992942c29f0cd94a0e78a8e7703223d7a940c63522a31a7c369481f8ea6454440f485b9152216a93fc3c1077a25ba93ece6503223d5293dc8cd0f360fa28c1c74923061d4a93cc70f0de549de1da833aa4eb010c023831d04ee0b02169c30705a549ce33286d6a4e30114023927090132344404527186da0ce2937c2451bd1493e035924f017549b63528281079a0c02935c07500f20c9a934c6a10efd499e33282c0a4cb1a7c30b5263a21e20ba930c0450092146c28e854b0afe1722169c27105a547be2ec86390be9233e46788d123dd223e454888e8f6f012c45e87b701a9497e1eb8326a4bb1a4c30147a3915e1e8c0355227a44e01aa92dcb21078e2cba917c06b245e) (ReplayFast.packedGroup 6 0x4fde2b093f31fa210dc97e93f122814fd603e850aa7e710dc21d84411f9e4bf47e653f18d923f6a9f7c08d01ad4fb641187baa7d715ac39c8fdaa7d3047c0be813d0fa61f729dbc437096e36cc21d84491f9e3f649db860aa7cf025408180ec8ed74314887876aa7cb20c441790dd218a1daa9f1c6f106ad4f863a693df111a209446b876aa7bf1b9437593dda2ca4f6e86f837aa7b3026408780c2a7a711d42d9857ca78b098c11553c38e1e0d4a9dec111108d476602491d8802b474c03587d5107a04fc00a841a80bb01749e753b78c1a1bca89dd2570bcd3dd6373837a9b030e841d38c409133047c09d487581f23e82433c09101a920ae07d8ebe90471f4c09d4775848e08da1b7c7190c350176235868109fe1a8c2ed85d900ba1cec135864508a64f4c272405d8eea13fc340846b0d461b5402e836f03de4ef2316c69b04ea207a1b7c6a309fe1a043ba86d500ba176c19e82670de217642ef846b09d213ac4118777089a44ec25793bf06de1c749e2436f89fe11ac35184e90bb61bc4411844d086e3dd4275405d8bb60cf423593b708fa12dc1b78059113213ac3bb93d910ce12bc9e4920d089a1e3428f853b114a1c746c6804d02b6017422584471c6901762ac887510e620ac432805d00c213ec6f2824b1c690176316805d1c69219e25b846b067a0dbc44c84eb0eee4f6413385d90bbe11f408693bf1b021c7443388471b82013c225824b0c5a22244318db900bb13ec02f805d27b5219e6e28de51bd235a4128844701f618b427d882b10cd36062ef85d904ce4efc086846b113213ac3bb8059067a4edc23e84b70f1a4f0c452808902aa36046e28de51bd235a401f8251088e012c9ed4d8184ce11ac44c84eb0eee1e349e1810d00b2451428c84a5276e02240aa85df0bb24efc23e84b7009e36046bd8e211c6a376407d8041088609149134d81809e11ac9db826700b2043427587770f1a4f0c044844b049636029e1c46b2785360619e847d096e05540b681710a3212946c0803d1b724f6e91380fb1ac94f6613385d90bbe11f47178de71c7a092c2248d7501f613ec43187fd111218b438e878d27924efc6e9820b04694f262c884b091331bc42ed846b09c2041c17293c901d6483404a84ae86df0cf4133866908d64edc25b84e909ca014c08382e527761ddc1ef92f507220ec415488470f1a1c741b784371b8236ac125862d113220843d38235002e082c20e8dce8eeb13fc340846b0d4617fc3ba84e909ca07bc9e785d927a61b5419e8107108e4f5e6e093d59b5618046db53d38eee1cec135864508b24f142554f7583da076c6dd8db91b5636d46e08f751b5236346b2804f0082178c0ad80fb0c5f1e84415862ea7a3348430f8d168eeb13fc35186810eea1b542ff836d08a609ac32285d9279f0d0437953cd8e06460444a88a8a797049c01b477586da13fc340846b0d461dd4083810d09d612c43bb93c58b221e323bac5ff0d0213fc35193c508d61ddc3ba84eb05ca4f2490684af012a0f6c075520d889a48329e4c26700b211ac9db84230112059c2a253c790fa23529e2c36d0f1a099c02c84ff0d0211ac9db836b01124f0e2c8913aa783082c10d53bf855608aa6c0cd811abe360c6c3804f01f6010491352c380b24b0a9dec1e30af94eee1728107064d4ee637c9184a76f012402184ae9047177421885b909d607a42a247e9878a09d441187e906fd233e467876ea76b1c3c9a953b387524ec633c8756a75f457c3ab53ad81a239329d5d15f0ea9493e92782fc9cb33cc472c93a9821603229d3c10501e14e96354823d0c354e8e09693a18f8a1f429cfc10301914e7634d8770a73706bc762539981a23b129cbc25123a54e5637a8754a7270f441c653918f621f229c7c3cd05020e4a9c5d1d327154e3637e876ca71721cc2ac5389847e0d62430c861016d4e1e33b8756a70b04940a9538386da0cda9c0c71507a21dfa9bfc39b21a54df61d78760a6f71a343b053698e1e4da29bcc21507fa17f29bbc6a90e2e10ac30a537587961db29b9c3cb26dd4dc63738770a6df1a6c3b7536d86b60d528bbc7150d5e45da9b5c6e30c9a0e029b4c36d0e894d9e1b68334a6cb09dc161536384ee0bf29b0c2770cd94d7e30f85e8a6bb1abc1ea8782a6b34d647ed535b874e3f2a9acc3851ebd4d5e8c3866c9033204440c8366a6ab1d448af876ca6a74afc1c853158d524c529a8c095006d4d3e11485f6a69b0a1c1c7534b845217f216ac0d10d3a0b529a4c7a30f7543ce068869d21e54d1e37a92d2a68b19ac161534380fe020c0ff51f5831a062c1c491f4a6830204209533f8eea1bca99ec08104094cee2048514a673492c18b533789e2173215bc2b70cd94cd63e2879ea66708a434485fca6630ebc3b1532f872e4cb6139837ea6571ac433653298eda4c9e87885caa64b14740b984570ad522f61e488bca647230c2e55227a44e13ea990c3c30ed94c7e33886f90ea14c7604f80f2a63709ec1c55319813222aa98bc223057d4c5621584e4a62718cc9675311a16a1974903530f8e221a9c3be530d8cf20e943a9530ba2be1da2984c54f0b954c1e440887f0f2e43143a886470ed14c161008fdaa607152c3915301a2be1d4a97fc10905f94bf61fb842ca5f7162c97292cf0822117c2b5816f0a3949662c092d309e6496446552f98ea6))) (q (ReplayFast.packedGroup 6 0x50fe1688230a87b025408188ab01864f9c075846b0d624d82a1dc83d0f8150e60b19149a2921bcaa16d42d0f2950de08d812e896b196433184ae895b12d432e84ac895312a424b866ca86b0a141c8543388720fcc09693b70801210e3fa8842a8630bcc9b0542f8c0208caa16c7cf0f4e04ec11881ad28570b2407554298cbe19ac25846b58d7e1ad433654278e7e117c32294270bf94fae22c868127d5509e39f867d0c89509641e87d889db0fcc20044e789ce13b2a11c7a110020c42a10c401108a1ed2a0fc0830ad5506e03e856aa82b04ec00982308f031c543c0540d88a610caa04c17322ae4fee0408206a7ef196433184b0a7e7171482853618d1e4d829f8c4990a314ede42287cca2af05cc2b55141810a081a3dbc0910f6d3f668078ffd0b86402a7e6c10b25553e2638d9156901f1c64355823f0c2d1fc624984a10cd91336127803f009a05648e940a982be046c292813e80cf018c03393f727f63f4c0548f9b099a0454083810d1fa23b14733843b088202347e78fcd276e14442868f0725463f544078485016a1ebc3d587c7248604b406a8119023606b40a98f30899b02a47cd84cd1f9a11142208fd90d9a3f42266c0a91f364fdc02484cd1fa210ec2248fcf1fb209a489144cd81523e6c366914127e611f40548f9b086e01249fb8059011209847be825b1f12082c2668e671fb24fc49fd8fd300ce018c03485111e0e1fc4a0481310c421f0c3e487a70f6208cc05a82c901160234762940189aa03ba9f9c0a91f3610dc02493f700b202241308f7d04b63e2410583f727e24fec7e984130a22178478387f128114fc69fd850d1fa51fc67838fd5281a06547ab40a981523f3c21d87f11fa102a69fd8fd31b661fc47e880a907fe4fca9f5c5ed082502a69fd8fd30152399c26693f7086e4fc429693eaa7e34fec7e987f11fa211047e6850d21d11fc60548e6727e21332280c50f0ae9133621b8db31fb2450422484451fa23f34087849b07ee104c28584d3099a500406443ff8a661bca054c50107fe3df405493fb1fa610dc3f88fd9228211242228fd11f9a1434951941504b2506c76284d525fa182c2999264a8373f642228fcd228214047838437101e483497e86a90e32185aa0bc11b025950568a08fd9088a3f342248fd100b23c1c02393fb1fa64fdc21b8db301120424762880f241a503e2b594038e161bca407d3fb1fa6019c28f852d0a6a3f5c798811b037a4fe23f8c3ff1efa09949fd8fd327ee10dc6d987f11f9e10e47e685f10de61ccc32287170ad51fc69fd8fd327ee10dca0187330a6615aa280c3ff1efa1fc49fd8fd30a22143c7e68fd5088a10e422084871fb23f3c7e893f7008e099489193fb1fa610dc6d983311f5e0ccc3798fbf0c1a14cc1f38ab10a0210ca3f8d3fb1fa60ccc2878fbf03463f521ffd3fb1fa6018c21b8db30522503c1ff8f07282e3f3421c84411f9e3f443f8850f1faa121c05b808d1d8a1bcc26a860d0a6610ca3f8d40f0522203c1ff8f07282a097c7c4820b0f5e1fc444e541787fe3c1c9fd85111fa5505602293fb1fa64fdc8918fcf087214447e643ff81524fec7e9812907fe4a8ca0a850d1f995056a07844127e23f429c8c12d001a02ca1ffd40f101e0a449fb941727220ffc7e784391f9a476402a80531e623b1408d808d28294e460338063001e004c9c843ff901e503c9fb80590522505c8ec8fcd00ce0ffc3e4813087ff018c03487b10fe602ec1ff821ca82f019c034825f1f12082c09894050435503e14880a927f63f4c033806300d210dc7ec9141088a3f341fb85110a1a3c1c951940f0f5e02cc05d800d001e11f409684130f9217843f9821ca81f02a49fd8fd3088a3f34286851125463c1c033941a901f0a444078fd9228211242228fd11f9a0424762808d07ee4fec7e984370a225054a0b8f070236178479884130a6a140497e480f852208549fd8fd3086e507c7e6843908823f3c7e881091d8a503ca11880f059a5082a11cfcd08823f4421c8fcf042a4fec7e98069086e087410594219f121844a1086bf0bf9503ea0f8fcd08823f440848ec508723f3c14893fb1fa610dc2f083ff284217fc3088f890416503a407c06300d21fbc4078310a84301fc32285050abe10caa0fc291283e00340468ec502123f4405493fb1fa6019c03185110a1a3c1c9518fd5025a12143e487b10175507e14880a927f63f4c03380630a22143478392a3016650763d7941b8f8e04c2a0cc3470de5505e05493fb1fa6018c03485110a1a50549518013016608743d9c7f50f65505605493fb1fa6019c03185110a1a3c1c951939181664e4409654138e361512a08c11d032204b2a07c06300d20b340468233016e1eb43fd53f7a7ee3f4c9fdc4471fa2112c9fd540da546126ca05c097018550260338069043e501409854078f4e1fb2a02c7f50f954fde2b093f71fa211047e6843b1f9e48342248fd90c1a500e6d986f2a7ff023406a80b527fb1eb43dc53f7a7ee12dc0b48f3102de3c1c08d807d00c610dc6d993f11fb2450422284d109aa134c2668fcd1fae3b1428683f7037a4ff420993ff0f760354045808d1cce0314a00c6890cda0a942fb53ff8236019c41153fd9e0e019c031847d0936399c951808d025a4e4405a53f78ac24fcc7e893f71f9a11149fdd3f11fb14fe609693a10279) (q (ReplayFast.packedGroup 6 0x2a6ca33937ca95752a43cb934715161bf48719481259e2a5454994a123d952a6469937da3da520454a518f8db61a84389918ea37f1e1c8df40af8cfe02bc54b878b26f9529e2af8740815f528c1d88a6f0e3a520454a80af152652962ec90f8a94719fc86b547f8d3e18d436846db8db62a64a25c67f28951b6e544947f1536164c36d8a8f29022a548f688d30f2e438c47488ed28f24c34537827b0d060e2c1c8871b0de6199c33091f4a94319c430f9460a93b146c2528518a92f1ef43ef547f8db616b454754478cfe4df236dd47f14ae1b6c2da8a9a8db71b6ca3f8a570b261c14548876911a61e5ca2394971531511ea23870515221b6c2c9876928fe295c4698797075e5272a4fc70f06a95276a4b8a990cfe1d82a4bc189292d526e9808768a88f1c1436d947f14ae164c3b488d30f2e2a4487181892936511c54c549b8f1652548cc5497a1c6511e9699446a92b1d941d7878c8db751fc52b85b515361a642d98a8c8db31b6c32c86d8916b234c3cb90e3116942ce2eb90b2a9271e1c9c0547fa92a06b428f94930b7e2a6c382859329362a64a4b88c1218a51fc3b6549ba92a526633f9206a92f11d43518a91035a438c9698a8b0d022a24100930d1b8644e45375495951206b428f94930b7e11d43518a9b0e0a2a442c988e911da0f0c100876d11a623643cb8799292a525c545868123ea475aa4bd0e311d223b49698a990cfe1e2c8fa8a9722064c22a4ac4750d46164c8718db3292a2a2c9698a990cfe1e2c3369139152e0a1c063854f2612399c24285cea92b36cc23a86a321c61a048b3866d14de4c3454c858f0af60e1c3b15493952206b42c990e311d223b435085b1151a52443c387890eee2a6454b8a890402153c92c8a8b08de1a04a4994950b1615ec0c692ed22da459c3368a6f070e0e947978fbf03763b0aa49c46f1512147ca498153292b062c8eb5493810601f40b381691b763f4c7da916707ca0c9c7d154918d424e02a47c751291b4bcc391548b8c061c8c20a854b0a8152262d68782a90f45b437954859f423f441f28fb2a9071ab485b48b5916a1d42a40c5db21f151fe1e18a88a2a7454c8c6547d8d1616443b15477812e0e3aa33c59b0b3e2a344738a56a26b176c89a535f87fa179a475c8d510fa1c8a401c8030ce219dc33c8a931516439453748e783124f4a401c35b0e061a4c54490e310060e6c1f08a8722ca461445ad35f11a5200e8718753230623041db83c3218a295c8f69161151e165c54840af8cea2a248718a970dfe187c40192f10e460d6c45a8a9b015e2a641d2930d2306232446083b70786225c8628a57115247b48b08521151d22d68718a89152e1bfc30f880325e20d6c391867505161c5445a8a99261a232444788970bd2085447383b50669239e35087150dfe0f443c18353045a2a44302854f0d2a2a3c2db8a8c916b2a5c548854f151e519c10086f30f0e370a401d0e3151222cc3cb930d153202bc54d82178e2a1a843c3917907b608046e186f2815f02bc1de8a87075e51da057c6931522187c37f867521c623ac4739165279a235c46a888f10aa225c43e85e90bce22d497887230432085c1fe843907e608c41af854b0a9e1fec40187a70f5220f43ca85150802106c057857f091d51ee1308326a6bf1e5ca3c91ab11da23a42bf91d5031645b444590e315124c34537827b07161bcc387871906822a5c54a8335042a08a4549867126bd51e687183ad15124c34537547787860ef452b91cf150d18fe391863f0c0551d6318869f0da151ce38a91c6a37f1a848df546f8f3a2012871d0e3152151a622c8412a8a31c3c3a15403883245a42d088d710b6130a871d4511532438c54d86f92805514633f90e31536514454b8785240d51468718a9b0dee500e54985d921d31c5437950e3a1c62a64a018a970dee2a4c34290d728062a5c8718a99075e0ecc54390e914dd500e8718a990f1619fc3b094510766500c5375451a1c62a6436e878b0ec20ebc5448a87077a1db48c085970b362a5454791ff1519500e46990dd21c62a643c586e30ec20e541d78a89150e0ef4139837aa1c7438c37a86f90b022a5c549940311a61e5c33e86390bee08a4537889b1511500e37c8a930bb21bd454b945123da500c54a54518b2e2a3c989c70d0de5438e545946911a6438c54c86f50df22a5c5499313152a47b42cb8a8f0abe5142871ca8b0d1651bc3c590e2a8df4b1c545546995164374a378a990d1616443b19469075e0ecc543947184e629baa34c6e30ec60e541d78a89150e0ef41bd50e3952e1bdca3490e3152551be37a86f9152e2a4ca36c41123dd51ae30e92cea8d31bd437b8a9915261a141148a6f21d22a1ca25c3af21ad43a6139944b0dea2a6437b8a930d0a1b8c36e858d0ec60e541bd882911b645949c686990b2643a4546546786b60f6c8b050e58d1e4392a32c4790825518e1fe84b2a8c3235c46a888f25ef21f42f48725042a4bda9a5c17921b5309e613828b2696303aa2fc4110d0e17f4199851ca8bb0f0c41b9164a6971a1c208934b1725516e44588b2a8b305cc95d5457a18a4592a2ac2c70586088c13e8036a8a716141d08756a8a34b94549544f8bb21bcaa26c70f06da0d52a25c3bd151151260c491d6a88f475c545534f8d124d3aa22c64324e20222a21c7330de551060cc81af27fd) (ReplayFast.packedGroup 6 0x5302b09c0f701695846152866cabb30fccaec45a98b8616a2b07c7d5027d58361058230ac171fc4061560988b60222b03c4510111581604895aaac071214a205601836a56aaaffc1d503fd57f627081d927cd21be096886f0ab157ee24d80c2aa63043ca9855f98c0208daafbc72f0de5508625e80d4a81f11440b9852d281d0b1e24194212bb90af615e865f058d503ea078430abeb147c09f55f3827e509420f55f1a7da555aaf7c1732b3157b62f88644abd7072ca1e55db8322576aaf4c4530861579e22f856aabcb129406155e38216030aaf0c347066d577e24d850aabbb03fc24180b4abb7023c05a45b78e2616dcac955d98876106aaebc26b011157560b9954d820a081240ec81d0fad4e8e0ab93a32a99574e07b8483097a4ffaae8c1c92709573e04680f701a9573631c867d0da5572e1a686f2a5271e2494955c988a210b2ae3c1e52879571604a81030185570e293841aab8304840f48152929325244a38088ab7f116c2b555bd8036008c04455b183c256c29c8c7ad272156ee24380b4ab73116c089850aab6f01441f98890ab6b09ac32255b38132026c33655b18a625672ad7c5f1082556b616880d2ab5712ec06a55a9835e0b3406955a7835e219a095c03d0255569601e815f088e04aaad1c1d1287956861f986010839078e0f192f4ab3f023424180b6a9ef1a0ca7b559d82d24e12acdc10311555666021810b0111218622080fb0906023443084faab2f133c26c866cab2b10e41f9841b08021ea442455938d5a1e0aac8c6f50ea5563e1d991aeab1b16cc2ba42dd85ba0ba4336558b83c24e12ac4c52502791ece05c87b32781561e08e812cab0b0a4405b558382d214c40a9557f84161fe440e87f52afd5606105804f0f3e1e843f787f9103a55fe10d8231060e0d82abec04f087e18043d0957b8ff208d2abcc03f02b601342259396aaef057c096886f0aad137626e92b6aaeb1d743c65573886610d40409571805e03baab7c4e1085955b60b9933d22ad55ae2df84750af5087e122820b043d55a627092dcaacf157c28d556582ae046c0d9819527f1001642691d3000a106aab1c50b2ac31a04259555f813e0b74077555d889a138497e46ef822a1bbaaadc2e1048200b407755598082110c8e955578122034a52bca6d14b20f1c52b5555857e0b1408680c2a27f44fc4538354aaa702748b654c5aa4253129e6caa515da2bcc56f8ab715a60ef420c93ccaaa30ff428d554f82ae553608d813aaa5f1bc40eb81d106b154aea958e21088238d2937d52f24de3762aa5c1032a9302540755547808e010c16255458cd20b0ca638336aa87474c390881b06cd4fee04293faaa83040407c8d72aa7f1644209553d8de20d4aa9dc1112a7305ac103553782ca4f8aa9ac16b2a67042c1035531893e030aa97c25104963712a96c041007e3732a95c449088a3862917c20b245d549ea93879eaa531e8c3cf87af27231f149c855278f8a04c2a92cacb0c3e2b22a91c68d0766435aa90c02300da030a6b4c04f009635a2a8fc09501dd5476a8e8dfb048e37a2a8ec25504963772a7ac45129e9546e6dd8dbf0b8a36e2a8cc7d50279545e4468825070154560b2951383a607f2a88c6670ae9543e0e681c906a954361be81a50fca209aa85c13d24a6155aa84c0f723a5541e92180d2aa0b178c6da55038eba370aa80c051009a365aa7fc16729fb1bc42ed85dd0a8e1514268842ea9f7392c702ce3f0e423812a7cc0e509d553de19286d6a9eb176c2ee852d086153ce3d680b2a9e31264a77c455082553b633385930af953ae24d851ca9d3048c28e52378de248daa73c66729cb15eca63c045298d538e37885db0bbe0d541ab83d70481538603a8077040d537e02480450a39537603588450809536e46990dd06f9536624d8514a9af081c6e054d58cce42eaa69c1750112099c13182c0a9a3043c28554cf84820d5aa66c5a116c9532e0c394caa517169c6724a058de2198433385db00aa014c02c8a190a9213bc502928b13d95176381945ca997060c8b64e3b82f215f26cfce291c7614946cf54c9863a1b4aa63c123298b025c8b654c3840e05ac28c54c180fe081a945c5a1251552fe04a80c2a97b1e1c8e354bb8eba15d2a5cc6ad0b7a42daa58d26307d9473622991cc9d730134a588eb88f4b1e942ab54b78f42207446254b58cb2197c17e54b1809e3b546be94b0a39b097c8e64a2f8e42178c5174841908221caa59c47509d514fe29f86f2a9630d3c37954af821a22aaa56c71906a940fe142838aa03f3a3480f8291207d52ae0868115095d52a639886f2a92b1a04a3cc50928d7042c258518f9d9e3cf40dd8fd6916b041497a46db8d8e1af433641fb80aa014c0fd40af951202bc54786db231e2a6c382947914ae16941e1876d11b21e6445a8a990cfe2a44100900f0f162a5ca4a93090afe1d8a45ad0e3231e2a6ca3c8a57078602bc54787050b4a1db44698797261a29bc46b8897116a191c338867715262a2c2ec846f22ce1a7c3518a95151a51ac85951bba3760e42a3cc6db2321519e0c491bb07254df608892aaa31f1b6c401c6a1232502be5488803152e1c348c78a9b28ce02bc54c94810de62a542ec91ed152619c445a4803a31e2a6ca3380af1532438c37e94a90f2e51e4a55861d26fa235443e87252902200c54a537da31e)))) (q (q (ReplayFast.packedGroup 6 0x203aba1c179265d186e02b80590c355d0633582c08fff08c43ff87d4ae7f05e49c744a78312129ab9ed20d09c95cee1d383eaae7308341ab5737841a0902b9ac3e51fa95b4e1e896d2898b032c262573388ea46cab98c47b08f200dc1118334a7130f5c9c4572f877209d41bf572d828e05dab95c5d70d2a2232b89c27507725c4ab94c6b108ea19b2b93c719047e0d5ab92c12903495c8e0e681fc8533201c14c572189e212aab8fc61d269d185e35387110c2d0b7e16f8212ad5709e4b55571d8d5e0f6485b571382f65c4c418971ba1ba0dfab8cc399072e2a0a019c02f0066063ab8bc46b0961449e3409126ae2b0eb4b755713877e0fb2b88c0b10cf60a62b87c08300fa0c9ab86c3bf1eae3c1c0c88e66ae1719ec446570984ce0c9ab83cf39037a3b2ab82cec31e5e06f47e45703833a067c7e357019d9a3cec0de9006adff3bec78881bd1d5d5bf67398e4d037a3952b7dc27b075a0e42b7cc3ad26355bde1d18b1a871f0a041c756f58d5a464a253c3d1072619948c94495892a129c33653fda7fa4fbab79d5b301855bc6aaa809705895bbe08680c8addb196433184aaadd70f3486c56e987a64362b73c4630cd95b9612e8240adc71abc8c956e1821e589284ec41921394e2638c9388adbf3ed41f28fa2814b029404b84b0adbb0b0cae29362adb7015402981f8adb3566c96e810927ed47ae17c91eb06015b5e01780ecadab05d41a856d38716199485b56d1878616948de51b38d6246cab67c28107a60e4ab66c46b0d024a9cacd84b0ad973a3c7b496c9812e031ab63c6830dad4c5e13c9316ad8b08fcb15835906a600ccb61c16702a55b0611f8719101e0d4c30e835b0e495afe07284e6ad7b06248dd56bba5da03cc04f8390ad7304840a956b788de1a048fa56b584fe08ec10952f9a52e230488790c50df219c497c837f0dce19448b256b38ce21be42f456b188de15e2b57c47b006d5ab623c8574a2cf11bc8b356ab8446084ab49c68304f60afaa8bc2750d2e1d34a8b5381a7021994b4956a984ee1a0c336562b8406203c229842ca3431a0c23a91a0a8ef1a6c2d380d12c561dc204cc0c7013251dab53d30122c91e4e3c987df02f951163209444800b10f4002557f849e55faa07d4f5281d21be0af886eab6f10e4adb47b3848a1ecaabec24b2af9551632d9544ad4b160c85f4841887a2102b3bc44b2ced58fe0d7963eabf3092cafc560181f65802b10c6fd2c41580e07d9602ab530244ad4544183b60802a1cc0f72881509e0909438a8071a64a0153df84d6509a327c64f27bd4f2634593c8ac1f056cb07483f889620fab51c15d026148d602a9234ad430574ac344a1893e1282b02c0fb2c09561607e9584ab5703ecad555a1888a5682ac4c15b2b11567e07d959eac5311e4b14569f839e07faa62c0432989556e083955aa7ff03dc9ff569d82d64aea276c43d09d95a6e0ad9436a85f092ca175699849e086a978c6ff25e143ce2ce90f2abdb0994af6568989ae5a22b1dc3af2c755a5e0b995beab8304d428d55af82c65702ac6c4592b5d55a623a958ca78309149e0550783ca55a29e1c36d278542ce34a90b2a8eb19f4a3a53a58e324e929f7c0f727dd4efe13093be90eb03ec43a482b820220aa457c157115d22a638188a8914f096c45351798d4245e2406c0f9062a541c4064a87815e2a1aacdc0952b35557e083955e9d73012c75c551f8206547aa5cc3db29714bf622692fca223113c888460b889a182a8a1c04722855a5635880e906015a4e1e8838aad230c749b251c78e12471ab47c3b30ec15a361e89292a9271a84a49521f84ce487a420c15b07e6149420188410ab1210e08780c8880b11142f180c3115611f4145840510860872b45c44f09a210caaf6c4592bd9583e292811f027d005635892f4800b01442928015000a000cb07568983d64b22b43c04d02b61e8ab42d0fb0455087612585e304160872962c10701de557c96256838b72150ab40c01101ad183e12f860f0e5a1912b3fc10909ae079496e567d8d461b5432e84eaacf71ac42745679823a057c0ca812cacef095cb3ac1610f4559ce34186d4907f0584390855a8017010441f87a300161002b38c10d2c4959be08392f4acdb434427c566b8cca19ac27756698226081ab33c10f093e502ab32c7c9025d598e32c8665057d59863868548acbf044c955565d821203bab0ac10f2c291bbe13486eeacb70294051866cabf7043cafd5659806a08aab2bc1150a15595626b81090a15594e351846b2ca31a04336564f8afa59360c58036a46b059491a51c78f12471ab25c68108d64a9cb24c2dd2c8f041c8a6564588ca122ab21c44f085d59060b581fcac7f569c08f93eca837490c3e780d5001a04ea17fc08128350bde17f866505ed18ce319880eac7b1a143b1563b8716197c3b1563991b61dba250c4a1012e47a4ad9561fac3e12aab1bc71b0a8d58d61cf8aa4ac67232444785eaac5758ac0e25631a1e2173ab17c10525b958b62d68574ac571fac46c5629805e00cc0c7857aac4f042cb12c0971155588e34082690d9a476425556218dea526ab0fc68f115612b2b0ec57b039e15d2b0dc5af0ae91f6e0be87db0f854e8e08d93a2ab8711041f984b92b85505e0ab9416ac3314ec0a956178cfa17dab0ac49b0189584e0469612abf30b44afc54c18106) (q (ReplayFast.packedGroup 6 0x5442dc83d703f25a0c211871b0a0a02240b98544a21344241ee8c810d32317418f966b0472612ab35c3dd19021a6462e80e90b72268c4d3827f2cd6109c889510987ba320434c8c5d01d216e488456838b725a0c273845b02e6141404458ab8daa1b6433f878cb1531c243c158a787862aba917c245245d50563e987fd2829629604680d2b1470abcb3858a1820e591c35180f0b13f115c0248053020e487a1d8c3b1235d62760af811d2669626e34098998f1a1b4abcbd797252d625e731819f1e05625627885ceb1274b542ec92fb0a5e4b92c48c0c72d920a1c1c8588f8d7656cac46c0b1176d472e27f86a323954cae140932aa4af5acc92b931ea6bf12c4b38935eb1171644a2f947cb1131a9413b831d303e0beac43c11b02555d961d19764ae330e6cb8c560181225802ad4c0f92b514f2633393c8af1f19f4bc758438e0a610abc5c6812f155da63349768ae6716ccb99542d809e50b2a50c6f92941518637b9460ab0300fcac044c390b2130aa2dd45b25e162168038f11033e39cac41c45b0a1551c613a9470aeff1c44bbf577d89fe1392342c6852ef947ce8f985c88bf318c42fc588181d24452c3fccf919b2167492c53f982364fe2c3ec27506f561161cc839b16091c5e38b9844b0f742d4c3cc65d0ec55b2e05896cab0ef495c3a8587587ee104ac39c31d0da961c63e39416a9931a0c35294c8b0df1a8c274586d8d325c2ac35c597261161a62cd9104af1f1a7cbc758678cee19c4564535f8daa12ac30e935eb0cb4b3c208861d260614529abc6a326ad542e0ad950ab0af145428c840d30ad618eae284eaafcf0afc1618223006e5f9c04b857aae9319dcba458618baa19ccc2d585f88261472c2ec17923ad616e3a6869b04ea22329bcd3790535616622b851cb0af04dc04456dd84ee5b72c2ac6f70ce617a2b47c68d2d1d612e358984ab0a7182c2a3585184ee1a9418e82f8b09f151438b860ab09b117490c80e30a154cd699a812eb09703a417d58498b1a15dac23c1790aed43562cd90d4b08b10ac2a458438d3216843b84c1b8d36306ac20c27705f560fe32e86630da560f614e82ad0cd960ee23d80c2b073065c73b4c1b8d32306a30cc69f0c31605634c9814b06f09ec193583587422adac19d34f17bd60c6351979cb05f1a0c369582d8cba15eac15c267228960a602a805303e1609e024804309656096bd38768b04700c40c75821a2be45a2c0fd5c5058160769f3967f0961606e22e850ab03309d4c03581788ea5aa2c0ac74d04e65c2ac09c46f0b1e586ab85c4652e1560468a18356b01f025caf1457982f2164c2bc53dd878e1a6c13a93dcb01b16ccb66580bacb6063aa6dc17b0792536c8b25809a3664dd633582fca29f032c18042d585aa453c9ba58078d3a11943ce58058cca0b0a87dc67d21f5600e34182c0b00311e42be56afad5a5abc2ba423b847647aabffc6990b4e1da2bfec68305855feeaf683faa6db04e49b652cba5961d52a5bc253296d5fe6237962caab7096caad57f7820a03b2bfac71b02a216bc2a257f38b5a5c72bf5d7c12fd62a92bf8c3bd21b55fbe0bd972eafdb119434e9172afd70e6c57857e9a0ee4204390905cafcf19ac23c847b2a8e00dabf2c0c72d92026c2bd57e390865bbc36b57db83125f6abf0c7130de55f7e389975d2c593a8e751875d1d495f7633f87870ebd5f6e2d78576afb319ec1de82732f995f5e33d97ccafab1a843c157d38b5a15f29c9d1ab27265d3e38a974eafa3011c022833aaf9f437c99757cd8d3211949f057cb8b6a5c72be4c6af2f8f1c4ca4456b982c65ae2be2c3c12f655f0e06396c9050e466abddd7bb17be0e9c53d510987ae44223c7c32b06521e3c3f6821aaf830e9c1cc8c74af7f042c91557bd84ee1a0c18e96dcaf770e941d18af0af730624b6757b78d4613fc36a57b581d24a9abd9c69b22c94f469e88d1caf631c64932576789fe5d9cb8b54cd84b20902945d28b0b4a5332945d28b16d55e9e34d97a6af5f0e9c3aa57ad95e24c7c5755129874e2a92329c6a52251193e329864eaf574cbc53d57a987822fe2bd3c699182d4eae34d83c1074e4eac8b251b78d4a46dabd2c679074a5a9abd1c08d01ee02dab54c6a52d515e861de83b9185d5e7e12d8326af3b592c94e579b831a062c8b657998d5e44a2909c5b124251fa60bd87e8af2f468c1f557958e2a0f6c9345793a0fe3b7c0de8f4a894f16d425351f98b6a47e2bc8c3870cd95b3627f96ccaf1f18c436a578d87760dfab8bc68109fe5c5abc5c4ff08d612babc4c677199d5e1e1ed85bb216d564e0f8877703e522ee45d879b07d516f62de9592af0b067472d578383aa0802bc0c17304095dfe353861487bb1c4c35785bb07b95df602480470bf95dee2c9971caef31abc1eec3dd0f055dde23d80c6aeeb01b401b4b2d87722cb2bb9d1eb047611c2bb8c23b05f15dbe23784b0a53f034494f42998cf24c34183827105322322bb6c631101d5dae30f8cdcaed31bc41e7919b030a49140c0916ca57f1c6c95f5767ab3613a2bb2c271060e5c42bb1d5b3018d5d865e2830718255d7e0bd81a6aebb199c379575b88ea15e2bacd14306715d5e387975586da1d1aba9c4490f455d460c88e70ae9f062ca43574d8312466aba5c70b0c295d26232888ca2eb19dc34e9174ae8f085414b57458c3a) (ReplayFast.packedGroup 6 0x633e37d86f2b19b09cc1bd83971955632e1dd8caab08b611455783a7190d632638c86a90c3608fc1eb80e92e664e2417b81470ddd631e023804506716316be88470a3fb47f4c3e577d88d65df288ec27b075a4472c61c04f245d630630f90b2b17f0e7c44f91fd252d62f638084190d2a18fa238c4712df562ee1d39796a3474c348d191dca4371c0490d58b988a610bac5bc6970c055a463419690b0331d34c0c58b584e205ec1ce9370b16705ec1c0548b8dfe522ac58c3a1158111c623896f8acaf1b44b2b86d2b15f1614c57920eaf3f041c170979eac5f072cb1752f3a5e65642c57c8c3263d62b630f88a8b13b0e6c1de96a68c7f187c31f4c71845a31c2b8dd71b11a5612e0c490f6aef302c47545663884e13928cac10d232957361ef8352a6df0f049b754b18b3e4dcaa09c70515c94ebe8af876ea74b0e6c5555371878a0dfa9afc3a115dd4ca61e4837ea62b10ac38b9315274a053c8c34f758ede1db43288f74a5b716d4bbc52b18c8a1b628bac8d726e5457634196630dad44163a5869908ca223441288d726e20dea863c3bd195536061de92f89903161c8ba4c7f87365cbc8fe959098fb1a948934c7983125bea238c38923ea5bc411184708d831b043364c7186064572633d8510d060c7411c86d30dae11743224c518d0246da620c59f13492ff69978397060e52c259dd1d310360d82554c3992e2517d635087090be926961e193288d23027496d45bb89ca108e22884308357167488241a798e2108c59d89a50b16314434881ab18fe26942c58c5118e22aa42c2842316761a8c5fe8c670b56439c0d38c810b3e16ec2e585cd0a9613c4a59809d031e0494a0941a797fa319c87381790b561a8c0d58c7f134a162c628867718e22aa42c297c70e26471c1db8c7d1882360437a93471192232c466888f0f321f943cd81a5034e5cec094835b289e0ce463c917b042a1c842f584830ba12ff64d2858b18a231c455481ab18fe16142118b3b0b322ff464085b1238e31f462ed3470a9e4c8a5fecc7108462cec0d58c7f134a162c6288677155216146208d81275e5b424d2cbfd19022694628846f18e22aa40d58c7f0b0a108c59d8c4104020f0c4688dbd1faa0ed4b5483de97fb269462892d518e22aa40d58c7f0b0a108c100900b1b7a2e8e3b986f2934b31c42118b3b134a320495c869198ba167463884f3035631fc33b8aa9241e1a4444049a598e22aa40d58c7f0b0a108c59d859f0b76172c2e698690a9613c462e85190a2a11d487586a30af648342748123134302740c745bb98e206ac63f86771552161444087970b7506ae2118b3b18e22aa44d289a10b1a4ac433f97dd240e435c640878b072a310463e83c30dfa431c3b6835d11a6236446d958f0fc61e643cd8ba307da0c2c5fe8c510b065a9405885cb0356154cc4e4bfd8cfe481c620858d2fba32043c58c7d0dfa4ac42118b3b07861db446d879b155231c4ac78ba321862ff435288d90fd61e6446b888f2c524b548eb846f311605e463c81c30dee19d409c935f09e213fc28385cf0b7e10bc2a59636a56331c42118b3b0b26167485a847518b9480e1fe85148beb19f431c95cd256217d436892030e85431e1e190c7271960261e196838b4e4692aebc6770b0e1d5a4d3c45d2bad108e2118c70934711d4c404423884631744d1848b88ea16cc85a4423934e108c2c18aa88847108c63389a72d0616d4640916911b21e644d1980911ae215423284f30b2a17242a5854f0a2a31f41fe848b0cde604e3c59206b01316344d15683934616344d3842318ce16544d190b50cba481c55485832fba1e2c6408c7d22d259ae2a79326a66f16d496a49a79882269c8628c511346108c63385912fba320438291692f8a31745fe84ff2e65269e62089a318a24b1c2118c67134e153c3c58c7ca2131c3c3a349a7934631442c889a72fba32024d3c9a318a251f49638591116221fc345842318ce165c382878b18fa563cc458c790dee173c39384f108de4b548eb980d06b6587425888bf03ce07940c38c5d018222ac95082ff2dbd268e63f89a318a219dc5548c7f221231c4b228c810846319c2cb8d810eae2304465966b0f324cda4d1cc7f2212310463896451902268c4d38aa908de475c96a858b2c3a532c0f388d11faa0ed41e0865317f959ae63896451902108c63387050b2e43148b4876918ba1a6cb998bfcac8b16d4985c3db110d46fe3c49794a2134c2c63845bb9b021d5a261c6fd0ed1108e63884c318fe16ec2118c808b7716ec8df4423a212166c211964518fa1bf43b488d90f32130c63f981318a2441c5545645a212130c63f84b70abe1c342d7858d0a82182c28a530b8b0a2aa2261c4c318a216bc96a44c389863204350978689874424211859b098631f437e930b268d130e38691090b5e166c27984650cee108c2af8aa90a821a4420a84c2a21331742dc89a3134e52e438d8151190244245fe8c4118e2591462885450abe31f437e97c511a61e5c9a392d718fd591662e85b925a944260a8871b0b7203a41eb81f92212591411c854502e60224228845b09cd59161eb918aa21303a4358811302226022429c7970ead1a462c088530f2e59148f1931f07fa2e8c9998c7888471a442118bfd0d365e1c640442387ba320434c8c5d2e660f74640869918ba269c4d180e92212))) (q (ReplayFast.packedGroup 6 0x31ce116914e985701ac3d1883d0f765a0420e4bdd873e09cc1e38b798d36207a577c22d06a1209e1a981df06ad1abe07592f526990df635684ee85ab32ac1be8d1f05aa31cc3578d21104e163ca3e839525aa475c2c9817931c2234c86e837f04e6563c5ee4827904e0df4b86482799a61abc690837d1a3e2bbc16a8c7317ba09cc1ce867b2f9a33cc615882716f20df42458d1e98570df4a4c8d1e9437113c218485d8f0e45da357c37d042e347a262c71529790df657782d518e60e84262837d17ba19e43578c2b14362de40bd98b5078a20a4c5f88cd1a261d5c2bf85872fbe217250dd64509891abe26286af23f213148bb82d518e62bbc1be8bdd04e619e45bc90f5112e05ec67f8a1aa1eb0e8441288c931663466371875299ff0df45ee867905aa31cc13984c515de0e841db877719fe0dfa50dc4c50d5e286c85b4cff9052233496a98ed0ead286e26297c919fe0b546398aef16f205ec1be8bdd04e61d343b985b119e6286c68c85d70d2a42ccb85861d19a64b3c68998bf195745cc6554a1b898a5f24b6246078e0e637a1bec4c515de0b5463983a114364b6c66985870eae23244608897221e43d461597cb16f205ecc65837f06fa5fccb8e83d90ca21b9cc288cff0b6208b411f8cf30c0e346287ac4c521ea59145bc52db898a1a8426292db275a30aa96dccab22e61314bcc86f125b608041ec8db2a75b5d3c87aca1b15de0b5463983a102f6124441488cd21e94dc6bae857ca6bf1c4cbae97d2a603235c8b4517385aa31cc1dd83bd07722de4a2b8d208dd347a42bb857b08ea43a42df46e5847a0dba36fc5d50ce245cc94b46498dd21b7c37286eb0c91124613a9370891b1244325848ca18f176c2ec8644904f431c41488db104e4eb416a8c73079263842d385a519e643ac67f482785aa31cc41387e50afe163c5778cd3073a02c4baf50c785aa31cc65583bb2db24cba262c4c5143719dc338867919a6344c8728bdc898b0b54639935f1a420b5463990c70989217697d8cd2898b3484262869919e61a4c68c869b1856286cbb6880f234e344c67f86f926021694a2e44c59a421d3c16a8c73103e09bc32a827504e630ac5ee8683063a5ddc4608d21218a45943828cff23023464352882710ba1e3436b84f1040608fc8d3841505f61314679577785aa31cc139977717b94f6e1de881f903e632437193dab193459436e881eaeef2bbc16a8c73074243d2ba7d1f916f1515ebe58c2a904f32ac41394572e1b548c68f545795de0b546398cab0736209c46592971a2643d4872867719a543d694b87571a26161c8728cd2904f2f74a2b8bdd104e0b54639839711b243d461583b930fa5cbc37397c51a425e545bc96d982f62bba87ac82705aa31cc46c8a1b22ee34841de9181319a3464373880f22ca1a646798aef21ea5176c648b78a8af0b54639839711b2232ca2b8c2b28ba348438a87871a3e4a5ca278d12a8bb0b5463983bd31a263848c091651a321a64101880f19e61b242158cff0b4a5ccc5bc545785aa31cc1cb88d9104e232c1dc987d0dc61b9c98697c51a3e4eb63c38d20a7330ef47ba51dd84ca08aa50ec28507250b5616a8a1d271d11c6ad980c085ab477416a83af1a3d0b5661582d51a4211c45ee8cab31ba202216ac4a705a9477616a8a1d2331202634d91dd234620bc36e945685ab32ac5bc8aef08e22f741d18201143a4e3c615830731ba0b542ed8db31a320f4434b945d1a410b569cc8cab16f22bbc2388bdd0746080450e938f18560c1c13898dd2db20e4c1e88d210d360b548938cd32e222014b868809275a032c900570d995619f433f8d130f1a63529d6d12715de11c4336977727590b5634f86a31a3233cc38185a705a94eb62388bdd0cda449c23a8cd319e602c49d656d999562de4577820108e22f746158307143a637432f8665050e0e0c7cd8f57295e591cb868ec5284e06bcc75539999562de4577847117ba0e8c1008a1d271e30ac18383911b623d547cc865f0cca0a1ca57964724fa3b0cc6981af284e3cba50ec47117ba287450d8189031a062c5bc916d15de4e641c48385195608041d183cd31d230aa9ccd74f1a422bbc50d8a1d031606348b6818916f263742388bdd195608041d18fbf31ae0e1c68f867f31de11bc2c791272ca646dcb6c8cf3273230aac77c18915de0804c6e847117ba334cb6480b11ccd63b62c38cd2b1d70804798574f831a287450d974eb1d30c1c7cc96712cde399476180b101a2334cb298cf2b1cb102c28e5301a60263868d2876f0eda47b4679869b0e0a346461591a719fd6376c6e8c2b1956638469083c32f722de2c70d8dd18565ee438a86f3143628741db98dd18565c7438a98e116f24e3c8fb847117ba17648a198e5024a639e0c6916cb1cb36346d481bb1aca0b84acd8dad31c70a4469e58e1a71e0d4c1ac926d06d6049404e916d2291637e34a8606b1bb32ac1df8b790782129c69058db8dbe1d62c6cc47907f5635e3a787650f1a3f6ac6acd1f072a34841e192971fb623041c290c52da2602467f90e719e5634e0d682011e095ade04b803688e3634c50e8683075a286cb5b8470b1a71a84690869f1a321c0c3518cf30d4a30acb7c83b72df605e40c4947716f15adeb7c96fb143a286cb5b53b98ce24ee2c62c3ad31891dc634d83c10ee163463818d190bb6) (q (ReplayFast.packedGroup 6 0x5a43fa8be9074a226c466879b1c0a17642ed85df04b6488c19082408feb0c8c19292228f430c2c1f785d9063e1bc430e8d1707d232c451a87470a9613c43d0976918f60e6c3fa85d111021e5c3ab86770abe336468384ff0b2a33e23fac3e90a961fd42e443e98bb20fa23fac54b0bb2220c440886b21ba1e5c2af8d070fea176c2ec8d270e0e28d4bb48c7b0de21b84371852b02720d541db83d730fa30c23d0c4f10bb20c7c378861d07de345c65885db1a4e28d43a3854b246e0c2c5c087a10dc21b742af85631a0e0e542cc85cf1106220443587970a52106467c84ff19b228de33b8a338b021d5a3d0c6f10c3a1d1c3a185d91962345c3678b810ad213c42a587a1040a63c41ca8a330b32157c6834a338bb2152c2e788810f2e1fd61f487548f431424282987e863f187418f94fe87d3161457d431f87de17645208d290c3a0c7c3c694fa863f17645208d290bb618741f78cb1321e349c313862506161bc40b4831f0f42488c190832517d20e94450923907d11e86330865b08b61e3436843e98bb617646938c310d2e32c418186f5146e28cc5f483270cf24c3413880f507d223241af880710161e8414b82d30fea087a18fc5d90dea1bc4191831f04b62fa46188353076e468a520c3ef06161bc42ed867132220c0c67d8d2d1bd649ec19a83952b2223343cd8a4104b638161a983b707d929062ed8cfb1a5a18741f78a4132220c2c91b990f1bd6198432d878d0da20ce4702811502c658226f5c5db0bb263bc93d8deb0f1a3832716d2370de20c7419182af114264341a94cfb8c3e0fbcc88990f0616176c3c6927b19f62e24bb581651b8533ee30e865b0cc21b4430f85db148217642ee976902a23214687839b1c1a63bc6ed85e31c461154209920d09fe38b420c8cfaaed706b49028dc29483290430f8a48a8ab5dac67050eda2da196c2ee9455017a43b2c89c2911a9d644630e94ff8cb61984c4c53f197de187c5f54a518afe14521f7c36d0c3a196c330989906da0c2cc8883ef0bb649ec528861d0cb6198436893f129fe38329f8c1150bb21774c77832f1bb6178c711804908aa104c90f93f0a9ff17642ed8deb874e609a1f7c61d0cb61984c8886d106da099c181830b0bb2176c2ef8d27196234a437a94ff1c5a18046f5824129922fa498688cd0f360e941f754ff8bb228e451a811504ce1bc42ed844f2446487ca7f92c2b2230db43c658f98bb20e9c57d43e98bb228d41818321064a30c45f4930d074a23343cd83e907720efc63d9769170149ee659861f196d2946521861f1495293693d9296861718742ec8d2b0bb634bc30f8d311972188c3108a4f14a6198432d836d2eae158cc8886d531f2597c19c8a51149a36b46d78d7f02ba0d9440d91d3061603f45f882b51a7963e6330865b0c3a1b54199965f31f1644630e8a53149e176469585db1a5e187c6988cb90ac65d5c1b698ef06724df4c7c590f8de2176c2ef8355114e4f8ac7cc5d91a565416288913faa0a36a22b1d75706da1bc42ec85db0bbe0cdc19a816f321e09849df822b063a44fc1928241024202241a985632b5e63e4b5c590f8cc2196c36a965f31e1643637886690cb60b04c85831d06460d5c1ef98f5029607a495e590b8cd2196c160831d06462282c84cdd90522356a302c7070c09641e0f59582b20b039c2755877b0ee179ac81c57f2405640608180889bf31d746fc4dfd9bb637f41488d5cb1ff097c45058fd8de2074c0e692c0b173176c2ee98b8b1f7044c6e058f983be4af2c7bc6f106a60e1404e8827316a0f7ac7ac6f10bb6177c1208353104e0f7a89fc6f10cd2196c2ed85df227d63ce37882e505c20d4ac78cdb11b5e0f9c6d658ef8bb2177c15498ed84c208aac75d8dd31d3228410098e18cc219a41eb94e303a20bf2c6ec6f106a60d5c0b281d30cc219a41ef954d05f5635ead8857ab1ab0d2417e513fa27e4f8ac69d61d040163460fe835303a60d5a70ecdd50bc63872c66c4570a31632e0888dc0b193373c71585e31c2d554e0929552a49f1984334924f114162fe6bd8e1305a237a2c5ac6610cd208e417d58b388ba431ac40c58b23ae11bc34084ab09661424b12582796062bec30f8afeafeb197c33286d2a56b1a9495a57d39ebe066473b5777aeee3c52be4c1112e11488622d9220af331bd49d54f7f9efe3e941488e70aeef067c73b575f8cf25642ba7c7e503495afe01a823d085d039607296bf022607e2ba5c9130752293ab86cfd50eba3efab85c39b0ead5abe3208643011142ae0c7802d2d5d429e85981a69deb429c77a84bb213d426e77884c12135428685590a109763bdab6cc78b26215b163c592c686fb11d41be568180de01cc8e3856b23bf1c4c96d4f6d8d460164029846b23bd3c767508f6d03223c72b03c5ad0ad5482e37f920a89871a6426146a78d4e1c4430d54779fda12ec7fb546f88a2116c272545da366286cc405457a01a18047f753ad8d4611d427286d509d216ccb23534dad5a444c2bb52018c6a5d2a8cfc271240120261e08808a31b467c8c6532d9a8651ba96dc05500b215228b9c70d26e122362e28fd08913157cbfa447f891211fc446514f879651da87ac0c301921a0cad94d21890a12f49ff4d1f80b2581a689c66b0cbe609a67fc46b09360fdc2744cf38b625c72669c4f30b0242a2655c39d2659) (ReplayFast.packedGroup 6 0xcb44508b81108e466c37883850c412e0669e8dad052236a23f3c66922b6211c69e8db1052636b2146c5df0bba01d4bba41c7851a0e540e3428d851a0374334865b17022a143f382c297030c2c6e086690cb62a145c082c2851b0374334865b038e0e541d38bf1058a0b0c19887e71afe067469e41c781ba19a42ec865b0bbe071c3f3828d04c61fd6115832d05851f9e0b886f10cd2099c90288a1079e466c310c1c906b10a36334865b058225acbb48200838f36c41d680dd06b60c2c2ec85db17d22fac5f8836d0ce21be45f786ff25e61c9206ec30b0de219a42ec865b01ba18843fa8335072a0a346e0928d05820ed4c6397691b5e36b41f290ed1b662fa45f88b1d070a0f3494b923931fe2e6446081391b560b343f381c727ab164c9b8528d81ba4f54946554588b2037a9ead237298e0ce299cc2cd1b554a3631087f5051a370c06e91e90f1a0c2c19c85130e3a370c6e08da91b5e36b46da86c90e720fa41f28db91b7636cc080844102c256041b28dab10360d242668d8ca33b0eb419a50edb1c636a2146c62106160a349f1919d16a643b4a71519d851a1bc41aa8ac101ba0ce44e58621066a48dc1859239076a311cc86817b298e368a146cac101ba0ce465c86210fea0cd491b86690cb646745a996b91b5236b41468da3298e0b0469e8291176d0a363a485d919621be433883950ba605e40bd8c47075a4e3c8f4858b21ce2edc605857f192a326c14697ed0eb146764e5923701ba0ce4090916d158232e42ec8cb10df219c42ed8cb30fea0cd41ca830b0cd2196c8ce8151076a329416080bf298e32542c387591192225c85993d31935493e12f8240a4731bc42ed85df06aa4f8c1e6824121db097c6e047f581ba1fd419a4b818d96370a3fac7f5075a2e0285ed28d1afd38b622f90c697031fd406e98c71c591fd61da990f0c42037491b830b0de21fd4935976906722e041c2835318f7096c4504b81824249acb87866907262e0463d92bd277609a46e04c7b8cce0434b7796231b812e06b5c81210de2198432d850f17020434b778327093e09a436887470f192e0693592bd21ce4842441c43b02551fd69c7990f024a48dcc6398e68c43176c2ef8621321e04440b287f504b6090418e8883076a4e3c512c1c903f9220e06e8334904f1b2c70647f58c42643c0b286f111060d4a310c6210de21fd41aa8165040253841039769010201fc41347f586920804a6094e28c431bc41a9835703a608022b1c08100fe431a1f7cdfd0cc2196cbf1849f29b10fa612782531b8d037602392370de217642ef83e9066e0374c878261024208ac8b6831d11420d4c3fa815123560f7a06ec3e901ba085491b830b0cd217642ef94ff23ba0994aa2839107de63acc7843ef8bb232c465c8c472d6621ec46398b1252d0fa606e86610bb2196c2ef98ef07d24774c4c43e9b1de03741858227075a63ac6e082270666176c18fd0c7028b57b406fc45f0a35037602386f10bb2176c2ef83e90e8e1d1432191dd0d96037406f8333075a0ad40a298dd040263841204145861648dc2ec8177028e05148b6831f013a158a18fc6610cce19a405398f531aa0bea06fc137066d037637883e90e8a1d1c36585d90bbe47743218641063e011c91b85db2d5e03741aa93e329c6090417880df066e04d487640df856a080408b40dd8de20fa43a38047246e5abc3a286cb0bb2177c8ee86430c820c7c1f78333075a0ad4310916d104e045c06e80df11425732413d23731ba0d24927462186161764092814b0402158e2b1917b15f631ec5c085d182f6368a2b1c201251e2c121f7c047066e048487643e9863e48dc330865b07d21b54c8781690ace34b21f4c047246e1bc433085d90cb6177c320864323ba1ce4a7b86d701124aa4c87431f86c6188418f43638de21d1c3648744863f0c2c6e086c91b850c2e37886670bb6187418583ef063e1c743a387430a960fa441384f10d9e48e41b185631a3a18846d78dad07ce4a5c46587990ba2173c2bf90bc8c43011c22d92370de2044c0b9808904b263422b1c71d0c3a1bc43a387430d9e0d8c10a804708b613c437c86710a9648dc311862126720a2c2b1839506660ad494b88c91196223c3cc85eb0082597c6d78dad1afe34f40ae80fd06ca205c40d939123a6067c2e88a24a6731bc42ec85df26710d8e22d86f10bb2176c2ef8cb30c460d8c99cc22b228601fc9ea4363808e48dc2ed85df0516089c99c93e329c609041649459061f36bc6d6836324960c3a99cc45b02d248d40448daf1b5a03d499c8362a7ab020c1a983571482544c9ea55af8de20d5c91b85df0bba63dc0928036aa0b011c334865b0586089c0878088a4731bc430e83ef063e1d1c41383e90672597ca8252259b8e178c6f84cfb8936104a413c3e9063e1bc430e83ef0e8e48dc330865b0daa643c0b488271a5a33ec702c511067137ae1d282989a5b17642ef804704c248941154cfb8cc2196c30e86d5246e176c2ef8cfb04b6090419098c7011133eec8786f106a6220c89f4a418bb6177429a843091070444a8948278de218741f7831f0ace1d1a3fac5db0bbe229cc8792370de21764c7793bf066e0484b5c95af104e4af23d0cdc50bc637821f4c31f0de218741f787470ace0c2c1f785d9063e1bc430e8d1707d232c43a386610cb61e8436a8303321e))))) (q (q (q (ReplayFast.packedGroup 6 0x17461f783210ac2052406e952317e115862ec80dd0c3a196c33086d3146a0c841f795230de2177c11591430106098c1a983572a2663c43ae95af23d105262ec80dd0c3a196c33086d31a2e1b5433385d10292164425941498bb2198432d861d0daa03743698d170ba213fc67c85db0a0e17742178d291a4e28d42e985611be6180420c8ddd1a0e05248988ded0e4238146fb41498de205222b0c0dd2a4617645f485db1a4e28e451a86f1060e0a446188d510c0210642b08d408ba70374a9185d917d2176c6938a39146a1bc46e38dcf060e180420c8c311b8a15866838239011205260a485610a8d17462ec85dd19b253bca9185d917d217446e38d3f1b9a0a4c2438dcb0eba37522e8d5230bb22fa42ed85d11a8a0a3c6a5875d1aae160cc1345d185220a546f88def090e37e2190c3ef01ba548c33085d90cb6176c2ef808100fe08ac32285d106421b5408785090226174c5c08be88ba717642ee80810826177ca91807f0456176c9f89455244a174c69f80b1304d174e2f19912864302042ed85d900fe19142ef80dd2a4608ac33086670cb6043408a86d106424fc423f94ab28aa174c70e875d104e178c6a782951c0d209e6e88d3f090637322e9c5d30bc612046e845d39a9e121470c447f8cce176432d85dd2a7e12c420943218102176c2ec807f0c8a196c33081150da20c844508107021a044418185df01ba548c11585d31a4e2fa461882710d2e34cc6d48d3d1aca36ac14a82d11b620fb43ae93c9106a36f423f8cd88ba302042ed85d900fe1914c6580810bb6176403f86450cc2196cc7d86d487df17642ed8cb1196e49ec4138a510ac60fbc5d380dd0cc2196c41386d72a4617642ef8cb70bb632c493d8a5123ba1bdc5db867519661744322808508b2081c643875d066a0d6c97888b90bd3223c2f48dd99b5a0a3c6d84c878cce196c25580c91701174656080dd195e548c2ec85df23ba272c378808304d6097c10383352a3656bc1d7923f188e17445a94ba781ba209c2ec8cb70bb632c493d8a510de2199c22f95b5218e020c12f856b06ae14c485a43ef81ba548c2ec85df196e176c658927b104e29448ee86c9316609ac06e865b0ebe548c5db83390a1e0fba528c5db19661bfc2ec8cb10dee0374a918bb70cea198432d86d51bf61b4c5288ba70a961c8c45c888f0bd20a3c1488e0b1ab61d745f8d62523d12e9e06e9523176e29442ec85df174e3764115808329ad2e9ea918bb714a20a3c1488e0b1ab61d74a6c80c894a317642ef807f021e08acc8448278bb61764658927b01be632c06f85db0bb232c493d8dc1040e48ac0b2990e828b115428d40df8bb2176c13486450d9602148a58dc281bb03741b680df1972176465886f90ce2176c65980dd028a09ac1ad8cb70c8a2e6422f92f111661e5c5288750861707ac078414581be051465c41c78f2e4a5a0a2c14501be03741ad830b0bb2176c6588cb306da32dc97888b91166223c3cb96b3252e08541ca833a828b0374197830b1c16037c06e86690cb60cc465c8dd9028a356c1628295176d05164e68669298e0e44c588c4681bf4a343c680df0616392a06fd28d01be051406e85d90bb609ac3228b9908be071c365851b14a6531c19786690722611470641c784d662cc5f840df828a037418580df06da17642ed8ba704d61914c59832f00e6071c4138bf18cc2196c3c686d6974f0cbc70583a7122e071e33494c70722611206fc14501ba19842ec85dd01be4a345cc81c717e2104c5d3826731352fc6330865b08aa1b54157840d2ddd2e9e06e80df251a2e640e38395028a010c1ad86f10cc217642ee8413293a626c0ba8303021a487c9118a4d076e49125ccc5d90bb609ac91c47eda93a104a18fc6610cb61b5439d86d681bf03741b680df038e051406e94ff021a0abcc519709271e0ed20e3c14501ba19842ec865b0bbe0db419d93bf3131037e06e80df0e7e146a06fc0dd04d6037a0a2c0dd0bb64a341b487ed06620c7c0a280dd038e4a343f6832d042a0d6c18585db1c160e6cc7c81a71732321206fc5d90bb6037c32241458cb619a42ef85d901ba071c94683690fda08ac19682c32d220cc41b5830b0bb6294c6438c351a5a0ee40a2839917e257b45d34bf19b16384c19f83df1b4206b49d14ba78bbe176406e83690fda08ac196865b0cd20b0c1b58a531a5a0cc406f41458bb6051470547ed81ba071c94683690616199c2ec865b0bb61fb493b832f256a1914c598459095e2e9c5f88c8719c60e5c704cd4b1c0e120c7044ba78cce196c2578ba71b96352c7038e0909062f1414888271bdd2e9e1cd83a5174d4ad66ad8dd91c160a545f8839b174d49de3f681c724ed48e622c86448fdb037494683690cd2176432d85db058a0cbc91c86690cb60b0418e81c7058a0374197990b05160c2c6ec8de924de362c9e0820b0fda1f3c3d38231256a0cfcc5f8e13077e0ee45a0952f1b814ad637883591b420f7c0d6954ea51b0db406e4b99a8b65aca1b8c8a312d5071e06e830b0de2071c1e696eb248a0cbc5cc922b01ba0c2c2ec85db1b8209ac1b89239aa8a19121b8c37128892e6633085d90cb6176c0408321256a04140848dc10dae1cecada41c781ba0c2c2ec85db038e0a2c3f38081173243b61b695b49733198432d8dc12f92044c36a47e7851619a4b8487e706d2) (q (ReplayFast.packedGroup 6 0x194310c11324550be617281e280cb01946da40a98eba0ed2032d22b0eea37c40548de105f201943f783130f5a1bc408581051a9e35bc400808d016606446d2862104010be609482f900ea01b4085810531fa080217cc171015237843ba8df1048e01943f78313009e0be401e972303fa36940e981d71b2a35bc0ab93492b5120062ec85df05160a449e28dcc8eeb30c46da43139c3217642ef810101f603fc6f88d6f1a9e4efc70e8dcd05164f02054c2f91c32097445080a9020203ec6f882e11add0be621b82f8815302a41a18d9502ae0974450833d1c1e4bcc01e86610cd2474c3ea93d10ee902a612e88a105920cf470783431b2a17642ef80a90fae1f5440087bd062637c41708d6f0376629406c8d4f096e12ec9df8e171b9a62e41288e208627097445082c9067a383c2ec85df049a3734115832d0516381c1f1831281530cf470783431b2a097445086610cd24f44aa78df105fa06fc0d8824d04aa387c6da8da51b9a38840829507008e385c89b80a91c35019633086690fa2019412e8343067a4f444508d951c1e1dd6aa794d705fa06fc0d88e1f1b6a3694082969e882f09ac39f98b285f317642ed8e19088e54ac70d873f2b6901966f087fb0de219842ec85df082e0cfc03287831c460be4710824b0eea08c41058dcd06da098c11595230f191dd670786f10cc21e0c06e866905920b4416583cb07820f1c6b78df1020e1dd41c98a5183ba4bd23bacb2f03a236d217cce1f1c1e1bc43308e231bc2199c33485d90bb61cec36495b50d963864229845f1be20be470b84e50a82386c165852109723052032c33f1c1e1fec2ec85db0bba1dd4032815f1b6a386ca0781d52b06385c0158a511c421cfc22f95b494a357e43008d6f046e0414a154775867e383c3fd803d0bb2177c3ba90ed251a388452893c9254a082c6e6804704c608ac19696f91c0e50fc6b780f901ee48e2a1fc0550bb61774aa98da506f2069c3008e1709c24fc629d8434a54b50fc11a82311ade180416481eb01e2138470b528d8eea0cfc707816700aa013c3fd826b251a3734105943f046235bc16482cb03d603ac6f8801b012a56f46a78437254a1e7a946c26b0bb2177c023836d011262cc21b8e190f3e03fc08092399a9e4efc6f850ed848e092c6f892391c411dd60b3805501021dd412282471b9a34b46f8477581ea020402785d90bb61e7c52890ed1c41105e6f0804f0ff61f4401e86f10bb636540ab811b2a9e04fc28f93f11be2091ca6b945b010203d494692c30f3e35bc70b82cd082e1dd2a6bc157023604fc28f86f10bb602140ba92c31c3602a470b528d8de2176c04080f502124b0c946879ea8b706b41028db4a8ab147c2ed85dd0a46149c70d84231c2d4fc60d693bd1b694f46133833d11420d0c1708e0f1b2a35bc0dd954ea793013c125879ea5e7013c0268de10686365295ac22d256a04441ad86f131a14ad61ad9536a54b03fc07b8e191ade014c377528d9c3210ec70b4a51886e294421f927b9482385a93bd8ef066d48e63658e22a44b10dc41a952a9c3b0254a574e13906e4602704c6610cd26354c7f4e0584be62ca6fcc6670cb652ac25795bd0181374608296409a6736340d78d649a4f01142ef85dd013a048c01b4cf99b2236843008d96990f321c7124cb18bb21774a784c879c6a18046f24c3182e2452a5f8c6710df258cc98f4a51888a112c70d48b98bb6177421885ab085d209e70b85e31b9d17a632d86692a8e198404483252ce6541415f45d19c96388c2f18dda8aab44fc6e04185830206148b643efb08a311cc588cb88643079c1c8431f83ae211a0a4c73b04d61bc491e831e81bb177c2ec80dd2a4605243c592a50456196c3af86f106421d14287833886430db40a4c321104e0fbc2e8855502920c842e985e90d9237022f4c5d915f60374a918a850cea2c0c37b85db15fe198432d85df0daa4774528835b17324bc464388b90eba17a2528c6610cb6294436a4ba788be20d22aac1490642174c6e083ef0642174c2e8855514a3370c06e98f10eba36f491b86c92a4617642ef91dd0cce196c6dc8dad14a22f845c083070192566c6178339095662d409b91d894a31bc42e385c31b7636fc22f90c70106097c2b5853106ad15561f783210ba617446e186c901ba548c2ec85df23ba176c5cc95b52a5a4f7c21b845314a236e46d48dad1b6e36ec08080510b8e36f43ae8dd91b622fbc1f185551b6648bc19e8daa94a3548c5f085150b220e8c3ae80c91c12335a51cc26b316520d613490c68ba30c840a485d31b861b2c6e04149829217443678321104f174c6e145d18bb61764c1383ef01ba548c41a83a30292187419086610cb61b442e988270ba21d746d848358bb2176c9f88be88ba336e42ed85d9304e199c32d8dbd0b8e36ec41a85830962174241acdbd0cce196cb7796710956368c0ca85111afd209e2ec85db27a117462ec85db28aa33622b0c5d90bbe63b20a4c5db01ba187432d86610da605242b0952327e20c841f785d9304e174c1d18d3d1b622e043ae83331b7a067c6bf45618cb6037419086610c3a1b540a485610ec6548c2ec85db304e0324b12849b0ba2174e915820702ca080404194e28ba336f46d1913f032a0ccc6bf4561aa46174a0a4c0dd0c3a196c33086d506420fbca918561029217442e9c49f0191) (ReplayFast.packedGroup 6 0x386270dce471c6a171471e4d9f8bb633a42ec8ce700ca15fc02485dd1b3e33ac37b861f1c3233b49fd953e9c3319c4c3b4d9f8bb633a434987030bb2339c4f4878b0402325c67681850ce21be4c4e8c589b3738dc72485c51c7d365e6cf8d9b0a42148c6cb4d9b9c4e149c6cd4e1782ca5742703c863014a032c03286f10cc2199c2ed8dbf1afe353c2758db90c1612f46db95110a1a36eca8d85410a4233926ffc5d90bba025c25293412bc936d602a81250625353e2ec85dd08aa32c42098dbd093636d2431c0a500ca17642ee886308aa32c420985190936353c6f0cd7f1b7a36d60cf8d3c9a9f073ca2c4863a3ee218a65fc1cf0bb217746a78413197e199c32d850d02e637826cac6f104d220d4365923d00de48126a7c081010a5a7a431c0a500ca17642ee8d7f1b7203ec6a7845729ea56c42098fe71b6e363423e84bb02ae046c6c1886309f5360e3e3812e9a9f029465fc56f0a3105fe2ec85dd08b21fb2052c0cb00ca012437886610cce176432d85dd0a22048c2898d831b2a353c6da8dbb1b7a36e40bf916d298e029469e84130346121422c844d1b6237042748db7065e12ec6d787470e4232fa0bfcdb91b76032c330866700aa01640bf8d8d09d249446db4db58a26199c2ec865b0bba05ac0e78db50826378645684b09b6b05ac0e7933c9b2b144c28885d90bb6177422a8413093636543058db51be236fa6dac47d009636946f08dbb1a7a36f46db851f0076023407b81a3087a36c4199832f1b5236bc12781610f4601ac3d788691b6937860258da51b7634f46de8db7011a03dc0d18db1026e36941978daf02c210f401d958b066636346d48525049e13343d188730f5e36d62ac95850e4236b43668dc09b4b05ac0e792ba9b2b17642ee845509fe104a6c1c0651adf164c6a7c6670a2615d23eec4bd0982389227ed49702f905fe378805500b2151a059c05326a1019605980651b06176c2ee817f254a15bc6d28db51bc2353c0d685b303b2075421a8d6f1b2a385c048811f02fa1f743e9958909f9353e6f080651b0636d40b580b3254a15bc6d2817f0cc2199c0ff91a92d72044c08288b91b2a38642748d6f1a9e385a6f0c0651b0636d40b580b3254a15bc6d2817f0b5e16ac0ff91a90216044c08288b91bc238646b78e171b2a353e25d81af14bd2006b0e81fe82ff20040328d831b6a05aca9980b3254a15bc6d280651b0636d40b58e1902fe353c6f0803b01fe065c6ca8e072296013438e80651b061bc42878e1b065e0ccc0ad84471bfe1d1c1f4806b1c4621a42ac52a59b6a02cc33391f70af5388e2ed85dd0a3e1494af48e169c1f0b3c406417f82fe36d23efc16f2b7d05fe95280651b0619842ec865b0bb605ac95a80b30bb617740d685b303b2073c0ed81d50b5e10d46b78da51c1e365470b8091023e388c703837902fe1f743ef87d30f7a5624b028e1b2d2e3862711c6672c3a55d471152b583fe46a49a181110226191436a52a59b6a02cc946c5b5040149ee090916ca47317642ed9524a26f076410050ed8242641a70fc49f108502ce3338575100202ca6f8c16b2cd1349e0298d2697e308545f84a1b8bb6177450d45d3979e02c466140b39b6a37c470c8e1f00ca360c37886610cce176c2ee816b0402081c0d68081020a02cc6b784eb1b4a12f421785d31c2e15246ca852719c937c670c8e1f00ca360c2e284fc8ba7386470f80651b060114330866700aa554c0e48d6f09d612f45b240b380ca360c70c8e1f008a05e42878e1b0ba602cc43692430f9e37c46ca8055024237848b68095011635bc07d94209be3047ca2a813c9bc305ac022805502424af46e6c1d12a99174e0328d830cd2196c0b08dff06620cbc6e68e070ba6353c1628197052a29ea2e9c0652a6a360a27ec50f1c3502ce70c8e1f00ca360c223855728aa02cc0908d948167387c0328d83008a198433385db0bba147ca2a85211b2a385c02a96b9086a64148b640659b6a01946a7810b0ba5019627e80b3032236946da8065039a0802032c06509fa02cc6f081911b4a36d4a9e86f131d2543c9a14de19b6a305608885d289fb01946ff812904a6093c6f892771b9902ce4008e1900ca37fc0ae80b31b2a046c09684fd0202643c6f844fd8236013470c80651bfe057401e85db0bba1f0c3e487cf23a610dc21d8e172bea10c2059c065025202cc19c43138bbe177402196b68167200470c84fd007a30540328dff02ba37846b7804b0f3e1eb418987c900aa04a433085d90cb6177c2ee804724ee04b408c800d023a00dc6d280971a9e02cc14591dd0da9378618987c900aa01946ff815d1bc2373402395532b0e36926f0c3130f9237846f888011c3213f460a805500ca37fc0ae803d2d4204b46d280090026554c3cf80430fde353c148821a9bc301946ff96a11b4a0774c79966e89fb01946ff80f5020203ec07f8df11ade353c6da92b5012a07446f082e101d50c4e4008e190fe613f408080fb062637c46b78de11c43096c70ec2e1114113f64008e19182a01946ff815d007a198432d91d300a2013c0258e171bc235bc27e808708a6228417086d489fb00f44008e19182a01946ff815d23a6012c6b780511c2e21942ed85dd085e290425b84e11c36387c2e284fc982b10dc223843b24f6386a400cdb50226174a032c0651b691dd604680b280cb))) (q (ReplayFast.packedGroup 6 0x361c3df8e111aaa356c6438de506020b4460c4d5b868636640dd93a29aab38446c3803d1c6a10fc065804b1c02095c0ae8a251bea550416783e525d1289693b83388f7f199c33080cb09d2176c2ef8549114e321c56b45498cc2196c36a40d78bb2177422a8cb10226104c23e80d727fe06b42a497810a3115260b580d70bb2177422a841308fa4ffc0d692ba81af218c089804b0196356c21f85491a8a03e412a80d70f7e059451247bf90c634e43df8d371a9b055cc4347bf90c634e422a84150cc2199c2888d5529fa14945688da509dd035e07c845510c6012469d80d71a7206bcad387bb0f8e1f4c6ca40d79a76024412a80f9087e044c02580cb00aa48d40b292bd0232048469b812b02ba352489882631a8234fc166820b01ae50bc3fc87be8a93218c6ad8455019601242a48d3b0122374c6a6805f01aa1eec3e387d31b2a34e402a92bd114a04846a4815d1a6d35364318113009237741648c7b1a8218041688d4d2a2a34ec6e9809101961bc42ed8d391c0e35640ed893d240a05ac9604e078a4e4fa22a4c863082a1bc433086671c0e07240e78d390a9213bc6ac852715a1377643180cb009234ec6e9809101b61eec3e387d31b2a34e402a92bd023204840968d369ba7044c0da81af1a9a545469c47b9882a1ee407b80f91ba6218c3668d448f7317642ee8459082611f420a87b90f5e1eecb098dd31962044c43186cd1a8a377406c8df7835a379a6eec2c9059a63fc6a04dd38bb2177422c8413019619843338ddc8f7317642ee8459082611f420a80cb0cc2199c3dc81ad27fe374c6eec4e91aa612946ff88ff2b3209a412f8ddd1bea0b346f24dd390c61b246ae4d95a82e047c69b95891bed1ee620a80cb1ba636543dc808d1bba381e65881131bcd1ee606584151b2a374c2ec85dd08b2104c23e86f10bb6035c3dc87ad016a377408986c9108e081404192330c8937de2888d549bcf37fc0ff4ddd8bb2177422c84130cc2199c33484e91aa6129447f8dff151a381cacc4d9588b201246ca4dd388b2012416498ff1ba637941668d951be9374e16498ff10c61b346e9803b1a820b346a24dd39ba6044c16498ff009637746eb8ddf04a635bcbc08de69baf044c4234dd38226012c16686cd1ba6211c6f64dd3849235bcbc08df69adf10f4b3a47ab8bb217746dc84551962218c2098d3d08fa00ec04680f7016a1ebc3d5924301ae0b246b798ff1b560b346c4c6cd1b5935be3e3804b1b8210fc27d8dbb0a2235fca0b8d8d1ade36bc0ae82570f4535be1a18dab05a20cfc6d944fb887e1ff4025854b2cee14646d783311b520944b438d8d067e0d0c6d995f91b55086620a80a50196198433384f109d213ec10c80651b7a143420a85d90bba2b546c48d6f0c3a1164a9f8d9d9c322b6a6c4cdbb082a1bc46c685470a4a2b426b7c5db15ae176456a86f11b824f5c30f8ad906861d1a10cc065043232fe5f886672c3a37fc4564bf18bb21774428c4a50bd74fec209421980ca029427d8667082a198406584f109d208642f5850d23ee1bc42a08e171b2e2b422f5c5d90cce196c2ee84b11bfe104c43280811ade5a7c72042198cce105433080cb09e213a403288ff0092196c95e8851043212c4432421980ca10543338661019613c427488ff00924af442886f1258217ac53b811901f6012c28682191aaa4dc40b285d90bbe0754aff9343022208ac6fb82911ba50866032850d2f0629dc2ec8ad5082a1bc42ef854115a214846c495a5048608641158dd690a3105437885110242151c56885131c7214946ce45eb8cce198427488ff00ca012495e81350bb22b54a918adb0df219c447f806500921bc4334865b2582059442883950eb2232444785eb042a452c1604851aa462b6c2ec8ad50cd2196c5f882c489f7105421d80a500ca388c42884fa90cb17642ee98cd082521462bf8667082a198406584f109d201942ec865b0bba214425884131586115c2428d550b8e2b4a428c57f0cce13c42bd8667082a198406584e911fe531c032857f0cce32fc2ba44fb8cce198406584f109d203ec2ec85dd1b4621446da8d8d11fe531c6bf8e2908ae104c23e94170f92219427d4e298afe1462428c57f01f613c433385d90cb617742588d3d0826023424280b508ae1ed46dd88510b8e13e2711c57f29a9381e12f82fa9b3f042cb20428d82165e02052c0650cce02941468da31b3e381c2bd485f8ce21be48c147b781f6032c33086670bb6182c90684b709d613e429d885f1a661eda703c8630cc217642ee850d0a2612940bf8d7f0826064c0408db101920abcb394d9f9b4634f485e81990a2636f2146c0a500ca367c8f4851300ca032c3338669014e01243788e07024e4b041468e1b80de081a703c0cb0092015495e814b040137fe02485d90bba0214041806f00fa05ccc2b84129b3f0294032810b0bb217748f484a52282104a6cdc6f126e133ee915874690c717642ee845519f5029605288631c0e366c03286671bfe15d26cdc0650cce176432d85dd1b36633420985192cbe12c26cdc0cb00ca198433385db196213ac3058ce719db1f74674ce33097638a2673c0650a1a176c30586f10a82385c6cb8cb10bb2339c6748ce51b3633b430f8ceb0f12367c06e4ced80ca143437885db0c1615042ec8ce7196215fc2ee8e1b08b254fc6768e198df2) (q (ReplayFast.packedGroup 6 0x41c0a685111b76349c6e08db90892094401f80530092177c2ee84a51a7a025401b8119024236340ad942c894b36ac02785111b7637046dc84491b52094401f84a523a621cc3d38daf0a2620fc2e38dbc8f4f37046d48dab007e12941058267228a1134abe8db6894b14446dd81611b5e099c8a2844d27ae10346d185db0a2636f42428199159505366e08db9089235fc0a68d3d01fe1524252815d02be36bcc4f8dba894b04c46d48e211b56082c0278dc104a200fc024879f0f8a1294a088da2894b38846d5810700a6177c2ee809d2aa600dc6c68119285905366bf86610cb605340ae815f1b5e36ecc4f86d4829b014c2ee85df0092025401b8119020635fc6dc8dc1026236a412884a5020236b47108dab0416053416482e50bd6554c6d187ed025a1f0c3e487a70fe650bc10d8db705161134520949d273d1fb60ca95e51b7917ae71086f106b1053671080530bba177c0248095006e040c378951f01d6053409381e306b1053633086670bb607ac0a6973c894b37040988da904a200fc6dc8449094a1e7c3e280530bba177c0248095006e04640978d7e894b17642ee8051009a36dc6c6844d14821fb2098cdc10cc2196c09884a50bd649dc36a45eb8bd636f42528daf1b8204c46dc86f10cce176432d85df0a2236ec3a387210a924efcc778d3d096236c40d18485159917ae6e084a5026215242899276894b37040988db90bb2177c131833104560cb46bf85eb1b76057c28c8865094a5712432c03d1b620a2c22486690cb634f416180ff033a4e449e48e1d1b5517ae02980490cce176432d85dd08ae14340ba8413320212c2098c053009217642ee845519620424209813104c602240ba98568263176c4328db7087e218c69e803b0bb236bc2f5828b0ac2450c6d68dab01fa0a4c6d883331afe353c0ae81310f8a4f222f5cdaf04ae176c4328db7087e01442ec85dd08aa104c23e88631a7a17ac2888d7f24ee353c0ae8dad01fa479a2f5c5d90bba11542098cb10a32349c8eb40bb814a17ac6e140b98a2217642ee841308fa34f40248c190f921ec43f980bb017203f40078dad2d32627c6d74c199afe014c334865b0bb6505cb518d8d1b5e29040b494d322624f5c53f480d84d6451220bc86308aa1b343db8d3d1b5a03f42ec85dd082611f428884171afe36bc6a7815d283a02ea3dbc5d90bbe0a2c8ee8b808bd7019402486f1101a1edc06b84590bd52fc656b84128f6f01943db880d196214644318d7d1a4e39146ae81991b4d2b5e333865b28f11efe2ef85dd00a61efa3dbc0650f6e20360b996691019219626a860a901b143428888650092199c32d84b1021605cc2ef85dd1afa014c04a803703fe20060e881cb024d1ede03287b7100220342ec85dd08b2104c02486f104321d140a48f6d11fd200606b880d00c91ede3db8801101b044c65894c290031edc658817302261f7633388008f6f12dc02486670cb6177c2ee87b70a22143443284b11afa014c9f387bf812a07440e593ca8f6f012437893fb01ae17ae10c874502e2052403682068433198432d88350dad035e330865b0da1029603280a501ae086403286670bb2196c2ee85eb0f6e05ac28993fb082654cc25847b78f6e08023dcc6f100da042c96047b78bb612dc30587dd19d2073c0ed86f103aa032c02487b7248a4b023dbc7b717e214623dbc50d0cce196c2ec85dd08ae104c7e684b08bd701946f88cb1022613ea29dc15727f113ee955851888ff023440642319aa213046ac42198bb612dc30586f10bb217746db84bb098236e46df84551962218c2098d3d08fa00ec07b96130f5e1f1c43882190a2236ec21e82311b1a151c292968702b62b8c12185590c4e1c748638dc084631ff469e80f70076012c06584fb1b821b347048dad1b560b3412382311ade082c6d783311b5108663338d7f0a32505cc6b8d8c81af029403280d7043236dc23f85d90bba1134209847d0bb648343058059019619843338db909d653d429d8dbb1b1a111c2f584a5293a36f4a6385c70f6e368a2f5c47d0cce196c69e84b12c26144c3d798711afd11fe2ec85dd08fe36da10cc0650bb2177410c84551962044c431841308fa17ac6a88df727fd17ae2ec85dd08ff115420985db09fe182a10cc0cb00ca012437886610cce176c2f5847f00b2182c906821909d653d429d817f0f7111fe06586610cce17642748ad50cce198406584e90bb2177403285eb08b2104c3df847f0b1637fa23fc06508b2176447f85dd0826187433391d92b32525423f857f1b391efe06586610cd209a412f8df31bc60bec1668a8c8bd7198432d85eb02d61eae8a586d48bd732fc06587bf1b0a38ac2ec85dd0bd6354401e87ab0892199c33080cb09d203ec02585d90cb6176c23e84b12c26143456b8ad50f5e389c311815f0f451efe02486f10cc2199c2ec85db0bba0164305844d241a13ac20994f50a7652743dcd1f725811eae06586610cce17642ed85dd1c4a182c226920d09d6104ca7a853b08fa366410c8d87293a505c6a987c90f62584a10cc6610cce176c30584eb241a16e42ec85dd089a104c32d851328d6379a06bc0a50196019402486f10cc2199c2ec865b0bb6105410c87ab0f72035c2748e350f7e144456b8ad511fe187c56c87470daa4fec45247bf8f72035c33384150cc2032c27486690bb6) (ReplayFast.packedGroup 6 0x17649df806507fa1b342aa8da3016634cc02186610bb6177402b8c7b114e00dc9c781f1167229941d08db1055e1284421401980ca36dc1f98dc100b601840208dab27ae082c00c8791107a1fecad080cd04650be6009806507fa17642ed85df05f236e442883130166015c02c8d6501f236b49df86cd0aaa4f5c515485180ca004c17c8db92cce048c2f5484f80ca599c2f5c3fd0a390be607a82f881cf03d4073884f1b720be607d81011aca36b417c85ea909f004c07a80e72c4a548c03283fd2cce53a42ed83130166015c02c8a3f1aca4f5c07c8d8881cf004c03283fd0bb2196c2ef884f10a202cc6b280f91b5a4efc366855501ce548c421849f0d9e1d7a073c6cd1b4634cc2ec8b7f01ce07cc41fc4d1107d21463338013109e00ac428484f802603d403286f10bb2177c05bcdb901f604046b28dad012a388405993bf1b56049c6d48405016e3702073cda31a6617642ed85df16fe34940f888a727ad02ce02185df0bba02ca009c0e71732004c07e80f71ad636b407a86f114822fc2009d90f01ce03dc07a80131c4248ac6b24013b21e30643668b991002286c07380f700be018c03080f500ca2f0c6438dbb1b564f5c6db83f30a4a107caf9884f002655ea643c8470d9e54bc6be4bc3b21e039c07b80f50de236345e18d6090031bc440085469833039c07e80f701fe03d46dc8d731bea643c71086f117870c7c1ac4b9981ce2e6407f8db901fa4df46fa4b9981ea4aac07380fd1b5a22863678dc28fe7480c03242318a46047c0d9950a81cf08c46a88d3d0fe6039ca7a81d91a6a03ec6a98a1b1003113ca7e40e78fe608c46a88d3d0de2176c2ee8bc30a8a2e64228842f01ce34d407c937d1a89039e02c8d3d0bbe177440080e701d200dc03c88a097871bc433086670bb6177450d8435258613ac8d9808711432284a9747f3846235442ed85dd0fe6356460c8a1b178610d260cc2311aa21fcc6ac94f51a7a176c2ee91a9085e53f45e1c4e11aa603ec69a47f38462354469e80f50de2164c3f997810a891fce37885db23524b0a118cd3900ca0fcc5cc8d3702362f0c293823129da306469a81bd09821fca60cc52700ca0fcc02f806301ea4b7425b841b107a1f6409f42318a4e164c03283f3082a34f437881ad0fe608c469a81cb26e12fc6aa880649787356469e8bc3226e34d25e1cb991a7a03d407c8d45040e05c45124b999a7a2b5e0b580f5040d2906693937102d607640ff487380ca17642ed80471452178c69f40b786b209a404a80430de2176c2ee82e501d602dc0f795e9224605bc2a248658fde205c1b047f380be018c3f94827a43e643a3d0c06507fa209c30087a090c7199c428d5310af520fe2ed85dd2c851fce3f9813c8fff0fcc20d47f58ffe04ea3f9c7d5109a106a3f6c06507fa199ca72851c8f57090c12a825704a21eac6f647dda1d615aa3dcc43f23a51ede2ec85df2a3a4efc93747ab8cd2176432d85df0fea371a3d3c10705f113ee3908257245912961b190c684bb198433485db0bbe09741209131067a045497f44178a4a155a187c05524f505fe22384f92452155a05dc051009e378a05cc243114249ba05bc6610cce547c07581ef09c9029637885db0bbe0904178835480cb019405b80a5017202ea0a6c48505262f0a05dcdff020a1f7205cc0b7014a02e405d80650de21434082922b0e8e19842ec85dd27f654fc3c6820103ae07643c140a580ca029405b80b9061e05342ec85dd040221440528065016e05346588d7302fe357c33086670bb634d40c88d63039e35e42758ce70c1612e46b8430f829a32c40bf8d5f040206b4187816527463582187c6610cb61eaa0a6c17f029a13ea0bfc6670a260534b0e8de6829b17642ee808117e102e605b80650bb2177422c84130172144c56b95388263047ca8540b980ca029405d80b7017204c4365830f00921bc4330866902fe053417e98ff06a5053610081d3039a63f43dc8e1a8263116418785dd0bb2104c2ed85110a1a1ce48ab8d5f15ae35dc322851f04be379ca9e81d3039a076c6b08d632aca35e205cc06508b217642ee8413016e0124333865b020a02e4098814d0a1a05cc25887bf0409053603280b9026211642ec85dd0826162c28c413180a611642ec85dd08260124333865b0bbe144c0a640b98d9202ea05bc0bb014a01946b280b902621b2c18780b71962105c28c430f8e762e6205bc065017602946b281311afe36bc0ae8db9007a17642ee80b908b2104c23e8dad0202094c25290c70e3a1ce46dd817f088e34f43db830f1b56013c3cf87ad0f8a02dc006812e861f36bc6d6825331fe0b24178830f07ca36ca252cdaf1b5a36e46bf815d0bba176422c841300a60124333865b0bbe097c1328dab1b5212946dd850d0962025401b8119025e55fc3e544a5809e36b40808d7f007a152c223817f0f6e48ba098c5d90bba02e422c841300a60124333865b0bbe144c098814d8962025409a803682631b2405cc14d0d9e11540848863196204c46d48b81094a35fc28c8d4f0171129665886671a4e15ea0a6c549029a36e402980490bbe177425280ff1a7a025401b8121321e053402985dd0bbe01246dc84a501fe34f404a8037024236342888dbb0a2636f42e38e21020e1bc42ed8267228a11346db93d70a8e149467e44a5826236a47108dab0416)))) (q (q (ReplayFast.packedGroup 6 0x1c2c31a87408bf71be4969437186e20114024807900f626642fd85e111461bf43ee89d51002187432289e713be27bc5cc89cf0a3601dc03d8964904f22c490d480193321f742fd88a30dee0dc437e807700ea0114024807900f607ec40789db0c3e47b441388d48fbb279c2fd88a31002187c30e87dd0dee0dc437e8045009224fc4de8a3d268e146c463854b10fa1c9c1ad98c6937b01dc022804900f64ddc4de493f8bf6228c40087dd0c3e187456b861f0c3a0dc49a388c1218a2e644f948519732457c9a348018fba0dc445186fd0bf624fc4008b9913ce21444fd48018fba0dc445186fd0bf601dc03a807900f607ec49f91ed13ce20044288a3c900301dc022804900f6469c4de47dd8bf6228c37b83710dfa011402489e7143e27ac3ee857f25a2231c43e88010bf6228c30e861f101e285a4f5c9eb140e285cba2837113ce287c37e807700ea01e403d89f6940f0dc44f38a1f0dfa01dc03a807900f6187c4fbc9ef03f6130a4f7c6f7008a012446a88d310fa1e5c391931f0a9615fc28b49dda1aa43c42614965a34e15aa49fc8d510fa1bdc02280491001242e140938f234e08fc38c96952279228e4cc89dd06e20b544f784f313ee13c42fd89e7114625945228581263e232c3f29733127e242c45e83a913525cfcb5249ef933217ec16a89e7148a277403b807500f201ec0fd8581263e232c3cc92608bf717ec4298a2c8bf717ec4298a128bf7214c2fd48518dfa011402486f510a24d1a2fdca2913320dc403c807b13b2228c2fd895d0c8a281c4f78a30940f26fc03b807500862f0ca6f49ef8dea4d1c46388c110fa431490d8b99140e469c4f74a298c3a17ee02480470bf6284c516899913b201dc03a8043114625745148a3129be26fc5e1c905040e02c41d18e770eba3992514d3471182431403b807500f201ec0fd837123da203c5144b998b36130a56bc80f147929262cd8699293527ce40789f29333162ca6f448f808a01242c8851c86e3266435280dd06e2123c4f143719332214c1b88a3490a7011c02485eb8cfa17f2247c58b1a26449a1b8c99913ce293c4cc8a2306e2123c524807700ea010c3a7934711961f945e185eb09e627fcb99891303fe02c43c68e768fbb01dc022804900f61f7428b45eb9492288c9a388cb0fca232442a85810e9e01dc03a807900f617ac4a4885313fe478c48945eb94461d3c56b85930bd611d45cc4bc394461d3c23e807500f613c4285847515ae164c5ccc57d02f2244cba596a495af62bc4894853a7a605e4489974b217d123e4cc804500420124ab388530a3a288c2bf858d0b16293c48989e30cee0dc48f780b12e9628d437c87591192215424789ff08ea16cc943945c941f0a4c80b4853933201240229567141e251c51185991396279c52780450092146c28e854b0afe162c2e5891313c622041d3867710a5279e2c694de933324ec4cc97d113ce228c1da4a41836e06bc79e4a039d9e06cc75849e7afa2279c3ae917693cf5c7402280490a2e24ec03b807b2c0d266602280490a3a01dc022804900f626649ae8713137b15ac28d49998ade46d249dc78922ed24ce7ab939b1e6124be78797511eb524ae9249008924f165484e47fb876a5f423c8c6710cf2257231fc6f70c7d07ee0fd80890f22249c49580e907ae00842c99733134610c4407823f0ff524ae3c8892701d20f5c2c98151040e07e2493c1fb011200843c8892722b252042174927924e07ec044892b13ce165c4f5492b8b361684501492783f602242c9971d13fe249c50785951445249e2c9971d01ba43e2431c78b0ebd1fee36682f68f2307ec04485932e3a1e444a487fb08ea0114024859325aa42d449389331286165c49791a72ace529449d893f126e1c0c9a386f50c3e2146463882790fa2006981851a8ff724ac2cd89328f2307ec04485932e3a1e4406e8a230b3243e450747918b265c740fd80890bd6011402380490b4a167c50191a72ace07fca5286451426155487c45eb8bd6169c2cf89ea8bd727fc2ce8a2283f7164cb8e805300b207ec2f58791140117ae02c85932e3a07ec2f589491f1228442ca8a268f7f015c029866b0cc60c020fdc0590406015c02985930f7e1fec40083d705ee07ec181885113ea26dc0c488ff104e265a428c8010b4228244de818912022664413c399077a384a400c8011262168449648018b4a169c4f447fb80b201542c991968f7f016402985930f2311d488a45eb80b201542c985a3232e2842250c10909aa142a202c44d30e90c4e084844f09aa55c421742f98076012ca844233ad325014b5040e78e1e0d62066c08318160eec601408387920f0c5f9401985424c62009c0cd00323634009804301ea1bc4915820704024aac042808302d6431c25287bf0e8a1b2c02d40cd8032004c07a80650bb2177c6d080cd1b3203ec0808d611b26025471093bf1b2210146c740cd8032363400980f500ca0ff41199667093e039c06642338032363407a92ab0fe5039e0b995b927a607fa066cdf10a3502de2f58064803302dc00c80f500ca0ff4955851a816f2b5c00c405baa8235ac07d8df48033004c07a80650de217642ef82f9016e004c07382f91b46047c00c802b10c500666d18013008603d42ec85df0166359407c80911b5a4efc3668da900b6006402c8a1b089e209c400405b8bbe) (q (ReplayFast.packedGroup 6 0x4ccc91186f9003a0c0c34189130582161c33592cd0eb205ec46589490f3223ca067c29906e2263c00d89af0772008403b807500f201ec4f1893f2446244c022d8c706b662ea00ec29906e2263c00d89af077200841cd8965318d006e0108045008e0cec1d68299003a25ac33c891313960dc44c783950036278c2c39765003f201c46487568037006c02180492f15006e14c801d13fe006c0c4801f23ae278a00fc29906e200744c7869d008a011c19d83ad12d609c44e58307004219e4489926b0e92010cbb280b108ca4cb200dc299003a27fc00d807506e203bc4e5898f008a011c19d83ad12d60c1c9358077128e07f40688ebe803b007438a84a7019d0076022804706760eb425f801f094e007200fc37112fa0c1c4ab401d87a21c54022804706760eb425f822f0d421e0c2c9927100420dc403b801d003e01e42ea815306b209042fc87912522631c1ad8045008e0cec1ca802106e21d5c46588cd0f321e6c1f583bf13124c244bc45d587a21c543509488897f1c54022804706760eb4c63837100ea010c4a887e70de508be1b8891b060e2462067c07500ee0114023833b03fa0dc41d6926b1b5a1bca01ccebf05a23e12010c9e705320dc40228043008e293c4c5802113be00e4067833b138e0eb44b3890f0cf609c418380b12eca350c6a38805300e27eca5c89e70042277c0678045008e0cec1d68967121e02c41b8898b138e0c1c01c807700ea010c0fe8e60819f279c4d589e706e2262cbe889c7318e0e541dc835b07d6279c9388a4500420dc44c589c70772214c51886f713be19cc3428a1f318e0d6cbe8839504ea20cc418882f10fa4374c0c92f106f627ec51e86e70e4a1c9c30e854f26ee282a01cc03906e249aa01cc30313ce00844ef837113160a645278049266628c42ea8673138e5f441ca83ad121e26acb8983b912860fb44179819297227ea010c9e70532293c1b88077009201e403d86a100425f4401c86cf24d60a7c6fc91268073279c49f92710c2a28c40238049007253847bb8f9d0bc63ea201cc0210d02010c02486c908de12ba010c9e70532293c938861500860124bc589fb003601d41b880ef1316008476c80d12f2a250a010c9e70532293c938807b00f20084be890c70d420dc4935829f224d00864f3893f14620a64527868124e2291430b8a3d0c3e010c024978b00f60084217801f00f20dc412086a10da627ec00d807501de175423e88dd1316011401c80472fa249ac84b90271df2428c7568f25206e0e541d6828b0bca033c1f984bf045e1ecc4d5878f0322545a30ac0430092279c49f978b008e0c0c1b8898b138e0c1c4b3911d0d020b0433584af29c2243c4b989ab077219a400d807501de28c414c8a4f003e01e452289710c2a090451e861f13273b441668f9292e7279c48789fb003601d41b880ef13160114021801d1286063c94f49718d420114021801d003601e403d86c90c8a3f6c73b8f15261e06448968f5e92c719ac257494b90a626fa30ac7110d42008403d86152f0e52e421648f382f20a644cc93d30afa278c51189ff0b26441a458d0411d0e0a5480c4617a412185c19e98c6906f19fc35086d28d0b17542eb8a310bf228f2247c1911ec90a6614c8837138e265424797d10eba537a247c9630d0a20dc4df86750cfe123c181894b04e20a2c34d83710086006c00f80471bfa5f441d7828913260f1c3b593e11162118c938866d1386631c34f835b25e22702247c995106e252c4b182710d3625c4be883af11e6264c1e3876b100a5c4424789b292e320dc14c89c6906f26544a583c112c625c437e97c5060e20da4b8c94b12c60f044b897c511b61e6cbe8839523b525c614c89710e0649c433f868512960f044b1827105161a6c1b8801b003e28b451d86750bb61a7cbe883af072a26a414496e727c1258e4b197d092bb19fc4ae49638532279c4b1896692e349c452249638532258c1d689aa92c70e544a5869b05320f1c13a93e5318e271c1ad83ea92bb1e2c3b0494b86e20a644f3898a91d30f1c4f7487384f6466a316c70513a90a664b88853318e0d6c022804706760e540248299137e1be494b88c710fa49c428d89c30a961bf43934299b18e0d6c022804706760e54316837100860a644a5898111d225cc37c92970162231c43e927113124bc4392898510e6255638c86f28533631c1ad8045008e0cec1ca862d12aa257448290c901621b7414c495587821a6cc63835b008a011c19d83950c5a19dc37c885f149a5a9c183870512c652044aa4971808a011c4b883ad067525c602493330c5a19dc1b8899512e225bc4ce89930d360f0437c96a70dfa49c44d4497180924ccc316867706e2273c4df91f112e1273e02493330c5a19dc1b8927f13de260447489730df24be442f858702f226149aa871927a926561ca97d092e70dc402280490dfa1c144c4956712f1254e34f92008c5b276c1b880470092273c2fe8999136625cc4ec895307821be433897d1072a0eb4316899493df09d45bc49db90a60a2c1b88045008e0cec1ca98c706b6276c4d9897313b20c1c1e08a4c93d70e7c40f49db809262024eac5970ed117e633e8047009217e24e7c6810d06254a4ded10f218a167c1e48f7492cb0d6c526493f808e012434385fc90c719fc43148a3a4fa3c121b8d27106e120060268d4c8fbb) (ReplayFast.packedGroup 6 0x3b4c0dd8f3e933b056409d44f9897a170c0de84f921a2573a3c7c03f0f1d011622380448dbf1d2436f4999807e630a4cac6f73179263e1dc8bfc93171a0cc44496b8d4625aa482c0a31209033e02880ce81070f2c04144a588ba129218fc105063d26260b295fe930b177c87c498387325fba377c1090ddd1ffe21c87fe93030e94baf490b879a242a122c2452c1925f62d989a2906f1e1c41b437d8b620df24bcc0f7314922d60e588b492ef16b48ef4973849a56024b8d65b225925be0f2981c92d711acbb349678d46592a4b2c7492e91255e3a5986c92a35cd47d2400582b600124a6c0412b6d002e0e49426800f120c00587af016a001c008801c928f0aacb384943837a055c08d85270ff65462022c5c5008924fe7ed900f03823b4a49cc93916a6167464d49398b3e166c5a2493787424b2a494c3af2dd5243e00d818d0cc611d4bb9468780365e6c8f4449182f6124230cc5851211081648888fb268e2432014c0290d46014c02c802908ea13a2014c029144e28041028a5300de01b40ff89170b0a24fa102c029040a25344f242058052280451384f31286160c48b40298d0e24dc0148073128e166c10286191252104c49c890f0b7e14544a5854b13ba250249cc9290b06238a30cc687040a24e44a689450ce21be42378937128e166c02c80570d0212ac1fe92d50b7e252c4a084c311ae223c2f3861d0c3e186449e4205926e251c2cd8059040a246c48c85bf12a212ec6db90f892a3014c6b290f8927f014c49f8ecc840b01bc036805503fe3cdc0398687005225442098205126e251c2cd81bb234a23643cc85cf0a9614524a8c46f0af61a1c4a68947040a034449b859b00da0094011961f031e0ff40328c5111da260cc57898c840b251c49b859b0d0e00a402980731dde3bc42df82051dce104c4a6894b0f190816036802307fa0814237961e840b014c49b89470b363bbc2df820512a223643cc805900aa1c6c8aa4951b01226d2102c937128e1a1c014807308fa104c279894308fa01bc036952112a2121c1028fde92a301bc03682051cd9250e0298942928f1a1c49b802900e624b44f8894713fa253420989d100de01b40ff88ff2a42160c7388ff709063f8a4a6c06d004a008c237868b0af65dbca3e98a3223e063c8b788aa928f251c4698797263e161447f49478b3e0164a5891ed13ea080c4bb49439dda24fe037806d00b20814a3b4687926e250c037806d00b2014c343893f13a207fc47d8585128e3fb425d8ecc927f24dc4a185d900b201542c0893f125a167c87c85bf13d2427c7a787050a4a26944db494780de01b40ff8ff6927f250c49b85810e9e17642cd8cd3121e16fc297893f0f191a1e03680230d0e5dbc87288aa928724dc4a189fd0b3617644fe806f00da081448c90f90b7d250e2ec8025004625340c790f90b7e612249fc05900aa251a49bc93513da169c34c89370b7e24fc4eb8943142a252c16a86fd12a228844a6958f1206266c88c895892a31bf4bff88d30f2e1bd49688587120525361d7963c9297016402a855f128f1c342a34943805201cc2f084130a2a152c2af82d50dee250c475c6fd11d65ffa4a1c05900ae187430f8619143124fe4f6805900aa58dc23789370d0212ac1fe80650a5d24de49a85a71236246248fc05900aa598248dc06f00da081248cc05900a63fe476784bb1fdd244e2e38ff8921f01640298ef4882311642088644920b006c142964c91e7472c94e84ff0d0211ac35185dd0bb60194af483fd09d25e2ca55954911df0c74acd48dd85ba62822b2c01b23964a7413484ff0d4611ac95384e52f3a041c22991230de2431c2b292a90a8923368e5929d04d213fc34086a308d65c5c255810d07fa01948be91b7064d08ce105823289c74844271964690a718dc8a840eda4ea03c4076850b013e1a94b2848338036269a067c43f019d1fee3de884d01aa004420d47e787e610e420146e58d3e1b923d9c1d522911e4601d80f70f29145eafd95310a2d1bbe26a80ec8dcf444436d46859086030c15995b28ce71c6438d920d0866114428a4617a10a3b8425d90868c2b00f401d8e508c270db4a2693c32df25ae4bac460580365e6c37945f98c3e1a5c30245e58bca348c2c18b048bcb16042c38af28bab1c34a5345338b32172a269cfdb07ca3ef225fc45b0a66184c269843286e30424a00429988861002117c15b02b24182067c03f272d01ee0ad813c80f33b047c382cd1f2d01de00d8089243e09a43a1407580360454377921f0e8501267d98ec109763ec2023c67d0c7217da022c15f0a4606f42ab9253115d010e1aa88a706ad008607d84bb01b1007602084830882224200dd8c72fa20e54010801d0df219c49488759118e21f4938835b0036270c14c89cb003a4bc489089c0803b252c00dc3710086011c024801b0bd6260200dc02100860dc400d896f24e22624c63835b003a0e6c94b88c710fa4bc489089848087007400d86a1008601141df91f9123d0116021801b009201d44a69333133a008402288ee80870084021801d00924ccc1dc839b318e0d6c03b89052c8a24dcb9d92632fdd01dec63835b00420e6cbcb40758516010e00d89e70ff5007614c8371131e010c4b58307003a214c51a40438042033c33b829906e2263c00d89af07720e6c03b80750086011c024807900f6))) (q (ReplayFast.packedGroup 6 0x1bca6a8d491142a0ed26a1c3d11741349613a83c706fd192e8d29181271a2f245f191ff17c9191e4b0864b0b1a191c5e889558b5e26144f8464b97ce59145f4864b0afe162c53e8bbf17b20e9c33b81390eae2f4446088cb218a1e64c348bc921ce16f40c48be317420ef48c0464bac8a2fa45f395690c962f24333846f0d322efc6a1895517420624bed91d517b22f441ca813892ab633c50f464b97ce15ec2ba81790312164c5d097192fe1191e2c686470cba1a2c2bd90b52c3a2efc5ec81890b6a079c5d08a7d17d20ef42c18fd48c8f163432397dd17d1191e5ec848b179245a446c879911a6437446b85a10d32435c1ca858d0c962e841de8a7d1aa225546928b950c8e43fc2c181791ab1354632a846321760dfa325d84b0c9629f42c18bbe9a4b122c5e4916911ae1a6486b8395077a193cc2d89551729192ec259869177d191e0698b150c8e192c2458bc90b1a19bc46b885b12aa2e541e087710b2e147c5f188b7280610645df84f10996475c96a80cb03ce22fc30b495589162f242c6889710b6165c38283d70ee22f8cc6f88b7280610641168bbf09e2132c8eb976f019659c417b47718bb6255209cc0d3162a1dc4469879702721d5a3b8c0d3162a165c382896123da45a43b88be3179210a45ca41398e0a191c33b8a1f177e51245d040d382722f9c689813917ce1c142cb83c30eda234c3cb80d317425c2c3238a1e82731c142cb83c30eda23643cc813926122f944ae87050b2e0f0c3b688d90f3204e42e585510a9a4c242e688db0f36256c4af839507da0fac080825323a6206c1b241398e0a165c1e1876d11b61e6c46c87eb11a643740d6851f0eca15fc692839507d60d6c0698ba114fa05ec2c1898306fe070c0e28bbf172a09bc09c80cb08de4b5434591d72e4e22fc2df967b2e525b84a3180649a4b15fc8f040d38e0a165c1e1876d11b21e640698be5261234942bf8be71a9f0ebc8f040d381a60e546a78d548c2751f45df40d38b2e0f0c382876d11b2236c3cd870f0f320fac1ad80d310c61e2c2bf91170e89034e2cb83c30e0a1db446c87eb11b61e6c38783eb06b6234c3cb8be70c2604e406983570c9b450c9b3461392c2070c0bc927923ae1a1c5df857f270d034e2cb870507861db446d879b07d60d6c46c87eb0e1e35445ca869b11a61e5c46b880b035a147c09c861306ae0e1411680d3035e0b5c32687570b0235668eb8bbe81a749e410080d29aab25745f34d51add60f349c7839502f20fac9b681c29a9f0e9c53e4d4d8b9a230c3ab4d47873229f26a1c58714f934e63f986f29a6b0ff40324ce999d22c548c683cf17a245a45e485b328cd349667488d30f2e1bd46898a7d2f5e2ec268fc7551a27161453e4ce98b3e06b49b991ed172a242c5f14ce78de64e3c2b78686830306041c6487b8dee21ec97b490b8d560a041e6823f271e242c8f5809d0601334e1d2827327b508d600b8234997f09941358338885308fc2144cb1b0b2146264fc71b0e324832643c67f0d421e1c3684c1f821e0a9460cd5b32c15302e01d80fd23a52db6026960f087a4b7a526c1052a0d105e0ad843d082d27762cd89dc8b7b16ac0a745b78b6e16f40a944978cba198c24b95b32bc505f608f81af02f9243e140938f079a1efc48746058e061814526918d1699293630287050e06327a302c6fd0e0a1c0c5268605164f275493c46058e06307c5c28605271e2c9c34d870516da302c37e8a4d0dba299c60c97af118243143b7859322e5307e38186050e0a2db437d935321f247a41009502983316145bb46058e0624f437d860498171c143818c0b231a327c1e097b9183d302e37d83b7248a1c0c5a683c1164e18149c747f582521462069cdb3070a368a007c247282a1eec069800d001e1fd25fec1db24092f0ec4992cf0e664b92354c47521d616acb33986288531aa41b7842901d20f5c180828304fe00dc0a5938897070f1c9ce4b7984c20cd2250c44f09412b5e31a928128fe186c3a1874108b605d403a4a4f8a9614a2526cb83231a34224f7c161167505de09b81768e2f0964b9b442b8d3e19fc336429b8a0a53e20a7d37722fe097c11e842b0e321aa430d89ef0a821c5c0a78169135e281c277401f8cee0ea42c3801f053512360588855100e4de42464a4582f24f4a51ec6390da128ee2d891c6946b18e49a74a3186e64512516c097031d28a601d803f1cf639f42928e56944717c419c4a1f87360ef48b288d321ba1e5c3aa8a178dc643ba44ad0b3112a45a2248c3a10921285633f98128d131a2413d83ad2df608a487296f090af4d1c42b90f2942716c496a4a0ba692035240ec1b102b2267440e88c484bb048c0f2818e8037006c12e430f80360c3a503c01b2441061600d818493ff006cc7e4149803605224fdc01b290d27de00d8d1e93e7006c85549f180364d324f7c01b262917d600d85f493cf006cc2b49e380365f9a4efc01b26ad276e00d911293b3006c9c949d580365da24e7c01b2e61272e00d9234938f006cb2749c38036487a4e0c01b299526fe00d94d2936f006c8fa49b580364b024d9c01b2579229600d88a4935f006c8c3446d803611b24d5c01b22d900de00d80368113006c04449a9991630341838bba934f3a3c1489020934b1be491d47518c0e2254c2146518c9a19449d787509073006c22d88389347) (q (ReplayFast.packedGroup 6 0x51943364891849a094c7bc47a3820237da008c0410f461ebc24395bb00222242723c43b1fe139062f1828f01a538fe01f85e3088a53723c8c79124864fba71cc051009e3d02719c04d1c6538de292853a9347268c7ed4e358cbe09fc13b96849c67012c7584e29807a549a712c2571ba50b1e22082c69b0f05740ab8f2c9b0b361c6c24e238f921ec4aed48f380a623ca70ec0570111386673080ff1f41384675f80f71cc1381e70380ff01f63932703ce6d01ee3b22700cf5f1da606bc79f48759e6e06f47fc410380a6040c044482b90ea20ac76b4dff84c2099c19c40cf9d663adc0678eb49bfb3afc79581bd1f4d37e694b86f9227525860ac8960903320647e5461b8d56186a40cc3e71f790c3640c830c9bef03e4764444d80b211340444df580963ad2325c2910c9537ce07c80fd1c99379e08d813e9bcb4bf428e477585261dd26f1c15f02ae3ce26eec5df0cb65a1419c47b980a21ee26e9c44b2a8536ce04594f2903b047c40e453588a214d46d3c1690ad536863e7954e9b3b1ddc3c64d998cb6199c2574d9589765814a1d87fe9b2703fc3ca87a324861ebcae784f3016936466c89039049a406a6c8c24f04a640526c7cd8f1b220954123902e9b23363c814824b2075363e124825704a640aa6c4d031048e40f26c3c24b04ae3e1a6c2cf9304923eea6becfb904923e426bcc7f10189204e9db87e68f97095cba943ab8a4a5624a12842086f3064cac383790f96204c1d54d7794d202c458c4d738326065c7284a41926606d40d88eb0801f0b3400749438982250a501cd731482280a6b9cebb1e4e06f47ae4d6f83ae4e9a6b5c43b0972250a6b1c15b2c7d35866b08d631d52120474d4d638906121484a4d61a1223a8424390a89abf3b6425d904c9ab7428425e84b91dd5269e12782532031001e2208006916322c474089a6891f123c7434d59881200da6aad8d9006d35461fd80369a8f402c0d18e769a87402c0ca8f149a330e7c13986791a320dea2fac7890be92b5e3858ad69a3f05c4089883293d709cc4f54d138b1a4ae25eec67917b933be3c3968e940f014c5034ce9888e04c2673c6670cc213a25f4c4bb2c0250ec20e4be7807a54a25f2c5f12cb256325f1c04d28360354000879497b304140ec956f09c25b5a5e8c10f08aa577a5e4c10900a605d441947b588720fcc25d959f083a20f43da42e3841a0b8c02b84590be2450cc1e846d28c92efe09296c297631bf49904ba1a42a0faa5cac03100560a2258ac25f042529f62b781f0941f3b247c582cd1f4125860ae8efa92bf408c74982912085256e2c6982d240d23ce083808891d7015402b835090b3015c12f80888fd7067478847e3a03e1f8c14782951d091f8e5078e7e8ef7013408d92e08eaf0a54325c5e301a5191e020803f007639e2317c59b220918962ce859919dd184e2e68b6916fa16545b945cda516167c2cd859716c515962b48088838b178c222862e83870bbc93a866c82731594479983081a72f640698ba102722f9c312861311a61e5c0e191d707222efc334934724f22f920e1c13917ce29f40e186470c26234c46c87990fc605e42e5854b038a15bc28c8129034a0e9c5d841c58ef60edc323861311b21fac53e80d31742062458a8179038a032c09c8be70f32483c27881c30b9a2fa496a8bbf30d22f2435194b28c8f18940698ba10b9a2fa42c9859f1a3e46ea312c1c302722f9c0698ba10ef60e541c291d7177e19dc3ab88c1218a184e0698ba10b9a33a45f441c390b204e60698ba10ef629f409c85830c262efc1c291d68273034c5d089610b1a1a1c3bd83b70b9a2fa4a5183850de6475cc24857b0df62efc2c984750eda2f2446c879930d1034e3238bd91762034c5f28a1517ce344c09c40d39762351c2e68be917b22ec40698bd10e361bcc2e68be90bb62f8c3498bb10ef60edc5ec859f01a62f4432588db0f360fac1af835d07da1bf446c87eb035a256c4af8a7d040205eca6d8dbf03860714371832b0b5603e49708bc90c4a154c4754a1784023efa323c64716291dee3bd8bd88c8f191c5d8477b8ef62e845d885cd17d20ef450b8bd1172a20bc8628ce6972b1dec5d08a7d073217345f483bd07d60d6c87c9161040236ca50bc5cd17d2034c3238b148ef72ec450b8be70ef617345f483c307822c54bdc8b949a3f062458a4a17875e0e2c32f90d6827317345f4839b077a04e45e88ce711a643743cb8a171a3d339e2e68be92302192c5f1859b0b7a2f224c1c47908f600da309c5830c251dee53e8bd90b9a2fa43a783a70b0a04e45e8915304023f6c6d993130f1917365ec8bb10ef62e542e68ba1094e2c541df8983040236cc87449838b9a350a42ccd1317cd1dee2e68ba112c21c54673971c8b9b21643238b150b9a2f442cc89828b9b1decbf98b9504ea351c2e68be70dea1d54460910f26be05e4bc645cd8f0e17324c1c77b0b9a2f4498488810f2e1e1c5f386f507361d5242cc5cd1a261e1c5f3477b8b9a1e245f245cd8b9a52445d045cd97b217345f39177172a1c545d8926907b62c549098bc90ef643744c18a7c8ef7216487992c7177d17368bb8b9517620ee41cd8bd91aa22f9437a8715176249a4a39877b0b26347c418888107da0c0c68985cd09e21b5c32d86f29a3f1e5c68f4d51976252445d087151aa228545f3839b1c1a) (ReplayFast.packedGroup 6 0x11bc91e86830f1a039c2df86a309fe594cb8b857b2b8e0a8491784e881cf48f43c691d703c2079c928868304f2449c35d82bf041a039a928d33b13b549262e39243adbe3f4a91ed2150f1a15dc2ba85190246273a489c9132001273e4e787312eb9485690a900ea47717042e18ff4a46b1e3483e5233af7632b45d783a9156d48be45f86351a8148b610a8046a4531be4a4d5223adf6079cb7c52218b823f1290fcfc50b8e3f0a90ac5c12009484e3c68fcaa41f18d4bab5209987a60d4656520387360e645785201874e0e6c55251ff94b629645348a55077a5f3c9c651f994ca29a430f8a66a3eb0424c4151738d7245ca8c4c683231147c632e86630dad373e0328e3f129a373a8f3d59b018e210c04d84ea9ee7166c9938b989e473dcc75581911e45477e3f886d6a3b3335c0588be0a367625c4a851878d3e45fa4a8c9511f6d45fe8aa92b0a2fb12c435c866c9aa7019424384811aa50866330865b04321b42076c10901d945ce361866c9af3043c6bc42038d261a64bd3820319e145be22f845b0da9391e723939f22db1a8c277516b88b659528aac45f08b61b62715c065088a10e471551538c3e495a25ac681096945464149638a2930f0c7eb5141831e20aa89ec3b522770c8c19280889a9b19dc2c084f31a992c7e1de83c1163d3e4e7c98f9aa2632ddc9438b24913f227c6928baf0ca6301a896c6a501c64d8a6a4c66308f639e4a9886d69a831a04bdb429b8536197494d44b5896a1b5a1b9c3730111233e27988ce88ff0b3c23f4d3b805a608a69bc67115f508ce6a48d3b1a6e34fc1198d40a2474adc16e511d83120ed288cc0a10af90b9e25e84b91d8d0b6e16d82e70cd93b960db8ec49dab3b9416582cf1da9445e3e988aea22b05441004be988762fa2247c48f1e2d444e8b590e708f603ba883c3f30872107a3fdc8af0ff61f52882d427205143c652f8add0b3e2b4a6f3d4170f861f3c6f3400781fe001a4ffc1d713fd18fe37f863e9bf319c46fc46258b3e189214dc6a305351aa635490e695af19fc56b425d813a09726c0c39b1b0143be0ab94369deb3bd47e34de782ae379a73dc7151cf52f961328be48857176c2154e478d465df203ac45b00e9319e3528c66988f1bfca50401d81fe00721e2c4491c8d03367bc82911cc5020e0668083078a0efc62350ed8776629a136c211041e09b2269c4d31f55428e0f3944c9f8f199c33084ea9d5f39540cf8efa830b06143794e4d9c9a067c7574f939cce0a447be4f0f9f563b4c07c800e82fb02440be4e2381fe388a785d3750af522464488f77049e3e5a77ec3c1077a2fd272dcfb907ce3f222ddc5dd0bb6199c33085ba86373e9c0808ff886330c6c18c80889ca3394472d8f0f03363bf272dce5121463e4a728cf0521463f1a4c1c9830af524be4978e511cb6067c77e4e51833206547284e6d9cda3c2a850cf5f1e7e06cc807509b82124bd275bd7d3201527ce75b89f29ab7356c84d90a0a1a30ed415a8338a15342a478a4f1381f6040476c4e7fa01239fc78950bf887e302a85ecf3f201e06f4769501383864532708c24f0492404a6f9cdf31c2142eeb8096fd033e5bfa855cf711e4206447544e69890a12047344bb5873a0e84b8c8bb4a15306847e5400f9f563b4c79f800f1f29428e0d081951ea9427eb8c8a71074a2ab2256c7df0a2212b2699cd331b45427699c8d649a87350c7af509780a650f404a89aa8e571a3c395850d095d42560c881931d1d424607c901ca10f0b94908481990323eaa83dcd471f953c0e7818fc680ef043403b50439ebe3cfc0d88fdaa07701cc037856aa06f0cbc3a15031855e5bba817c6630af540ae7a88ebf035e3caa814d7772015408e1c983b4a03f3cec0dd8ecca03b05640074f258f0a3c941da49638cbe258a80dc19b0346396a80bd19307693fae1cc83a707462e927f3c65b0cce12aa6acc3e51f3112ce32d8667096511b62368d591aa13f8e1c283b49f77143c2bb4fb1aeba15ea7c9c1931eb53e2e83d85e320393e1e7328e6107ce398a6fac04d1be93e16b8e94ce9ae701440268f3485630ac494248a3914635ccbc28efc9e9f3d3c1cc83a7167d3d3e59783a116a13d06043941e9e4b1bcc3309371070a62a2781ce71032e3d6a736ce6d033e3fda77ccdbd1b62066c6d14ef5a9ea339a75ec2cb059e3af2778c13513653a067d28e811e013bbea62857a9ddb0ccc1604eebab6243b44d942c58cb619a41624ee7ad5a4b54c2f4ee1a3ae60ec2bd4ed785420acc3364ed18cb619a41614eb78046063a75ad61f01853ace32e93449d371964c024e939d263a6c72881a31e1d3ab655e93a516013a6e0d097031ce13a4e73297031e090ade15182b69d0b115c20947b580ca4f5c6b28db91b6e1ed469e4df7854e12546fb472b8d1e12c2394c7290dba1caa740c19f1cc139fe0cf8e749b4336843e14e7db1ca00da73dc3d106a90ae615c96109cf31974ba04e578e72579a729c10d136538667fc8ec909823faa6fac0511be9361e6c38efb02b23c0a6fdce19020203f47364def807a00fc01d8e529b8f15545c080d29a8b019415e8d451bde37ec3ab8dc69c73114492e487590ea3b224d5c127135529067d08fb307ce3f0a239c4e708e610c2499c04d1c7120ae4998a411d7606ec79347a38f4620aa6fbc3fd00ca0ad415d82a70bee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9479852a981ee58fa952cde31e194a7e124825320594a462a9854d1941366603283fd1b314a2e14380a6a50b3b44379528184c60d424e2c561067526ee4e2854f13750e3e1c786aea4ff01941fe84b29f5b3eb4802463d8de21d1a31dc63d0c76022293ec20f31d9393e04780911c9d3afe75f83e51d8149c693a86c70d7a592291ac091036a383a239c473246a59f2275c65d0cc61b52239c6a309d659f431a847287f34bf41fc9560a4d718d4927401589ca0054273485988b2216216dc2db07bd2f8e21e8be28e6b1cd437952639d3659ca930c65f0cca1b527d6d00f0b8a3ff26acc1b303723cc2649cc931f7e35647d6523d8ada16ccaaf866c82fb05f4a4b95a6a47749846528595193548be9178af2a46b114c273522f95be16845695229824627ca910c5cd1a062df42d18cf6a43f48247815129a252485690a83a907422e7a90acbdf073a31d280fd01f1fa9484e3389788a41339940cc8f549a2b31d466a8c2d30c234528a2c77115d944a6578963514f542a61d088e8a13f1c0468150678bca335a80ecb3716fa2dec5898bdd16491a1608a86849fe3056c80e4be388963fc2411d41b17c61e543dd80031045210e087909f108540760b08f2c9f1b419c7d18ecb1f6a3ce480e8f8c8d0b1a1476b909fa6321fc283ccf5d03623cf2507cfa1141e171c76582cd1f193fde2818505228939d6202978f2419397e72f8ff71ce941d6c3c857aa0df475cbf2506ba152402a7d0cfa51f42171c7d15009821e502a801cfd31faa171c7e84ffb9ff640242e39002a0cf3e8c07c8eca9fef18047354e2582c238927f5c1591e713e2ec4794ae94af295c7c3c3c907962a1a7a4c6f70e493a4ea3494ef0da9039e3f980e69cb70db49b38d19a28648fa489c4ff01dd0886489822099ff06248ea40e7a3c2039a669c36d26ce1c3cc084bb5a3ae079c96a4ba5a40644a240fc5831995101e917900a868b485480540e781ce0d149198406868b207c8ea818b031a06248d085bf2d5a0d1401b4a4195be2b4c57587050d3219c4a4d434593f6088cb558345066928c633c8cd293cf09fc63e49e3977a161c53d481f903e101a4d2ca3515d5227e46990dd0f2e346240fc0e72fd6039c64e8caf195a227c9049235103e269483c85a12ad232624d2d075195e30f464e85b3193226941e38c0713c64a1c654841920de4bf421a843320d647bc01a80870c82329c1158f8a93c732bc61e90750b6626941e38c070d4a0edc3418653063a5b724d2cc99193a419cc2181ed11a63d243cb8525134a41bc65392fd23dd207e91a8cad195e30f464e8b4907921694833907907be49ac9438baf195219e41398693103d227e0738cad113e2adc2c392d51919227e073889f187a2ebc65686790b2648246578c9d0e0a278c2d98c990d322adc2c38c8d25ca48a465349e38b2632b46578b4907924d2c60f489f81ce30f46578cad193a1c149048593156e161c646865323ae301c0bc83c71706437c44f49b78cee58821bac22f1e75039e07392790f1a402a1b9c37506e51b1636287319fd6427a362c6c5176a2e6c1d48c448d8b2a74539839f157d08867ff90070b8a3fda073c22123aa06240739215122649c48dc878d0d9e45cc23a923d0de61cc40a6ce5b1f4d039e11091d50312039c2b985bf0d46278c0a69213243e3f2cb3f84ff0a06141436786c32d924cac4db8fbf1f323b0c16783e5015e3eb45188e92829b039c11091d5031216fc35189e30ae6279c917878d029a1a04628912709565dbcaa58cff1209053691786a303125b2437987310e160534362964909d2483428a414d94823e1c2e381a3090a05341d28a7493cf039c11091d5031216fc35189e30ae6140c28289e7174a14641b49144974b20647de86c707c226dc7ed49e78f1a1b3c36189b72952324a4f1c9e33102102448291268443039c11089e7174a49c2489d23b1225279e9108fc88a0f142428380888443039c9318fcb174a48bc4f18519310213fc28491d7026a4bf42df89e7030e11b41108369066949ee04293f4974b5c6484f83a30b0a2e920a6cff51cde05347d140e781ce47548d081890b7e49ec91e9006a4f7039c8d091d5031216fc9319214a4e34b544f1526b8b7e605c1ef41c584a20712073d26301ce402a934cbf318120e845445263a4f21e32930c59b0b2e325a396c72d0de524e623a8939200d497613c8036a47b18942e68b730b2a2da260fd56b0aed039e0738407a4f2484a073c0e7247a1a0c1f789e3080e307c2df956b0d46602c0918518983f48bc34185b324ba15ec335866308f6555460f82c3064a142c22a8514a4bb15cc0f396a91fb63bf41de83c10b023002203d23d0d06146420385bf2ad61a8c4e7c1233015101e07389e30f1a145428c923d0d0616cc203857b0cd6198c23d84792aaa563492e89cf0daa0c7496281f1279e44224e7c121139d497636795fb1d65101e28a85190d0615cc0f39261080e19b4b7886bb24b9101e332827924c6276c20381372275498eb39873b192549860f385730d9e45cc9ec82bd0a3249761988c9399260f8c1f08f9699273ebc1f38f9a93c7278c2c285831925278e5588581157d039e91e80e724ba16fc4f191d6a4bb13fcb2997170cca0a84b6349e38306039c9288279224e278c917d0050b8e3ff24f1c279006a1a0c35e89e281cf) (q (ReplayFast.packedGroup 6 0x163477083b3064e0ccc09a96b51305395e3c692830a1e3ada1e9c42b01de475c17f93d3310640ec7a092bd1cae3b8484f878d07a64554941850d0432032415a8fb121e9427e95e80ef05fe10ac8eb93d33106395c7708f41213d3b864ad858d1dc24d4a84fc78d076a4a0c6a196c7056a14347d8c5eb230d19263248c809caf05bc2878e570af53b9e37a948d2729301e37e909e897f0a04c1b442b831210aca5184be8857062421548739d02301c951442b885621cc33f80ef05fe40ec7a0858d0306061c90386cb22fe3ec40f38ee6a2ff14440b783332b1e27dc19396b51aa93ec621580ef10e619fc90386cb0d7640ec4e0858d264e0bfc95e92a31962333c2b589c302d23b9c2b9866d05b20d42773ccb113e23b9c1129616885721cc07782ff0856079c33f848b0b1a2ed485a98830cc6395c275916f02ea05bc7738a230a3939a6352951e980f0f948d9442b90e619fc07782ff20763d04245858d240e487cb12842b1f624c4cbb792fd0a0e05d48bf442ba43e03bc17f9625030e060c439858d091619fc1ca817920763d0495e988324fe14440b7832f066615acaf389f71cae45bc9308d55216a10ac35282130b260794667822d256a301c5f091d9195e30bc1838e82980f301ca428e69198632f43a88cd0980f301c61e52b592a2185c64c527f99621474951856b199e05d435298ab17ca0ce290fc3b310e5333e90f92c290e7062425fc0ef257a12fc3c6935126961e34341887320d61f7c288816f199e579c918d2e1095521ce341878d1e82333c43990e531463ec428e849b242b461c36b4ccf8f1a05e417f940b20521f7c2888d612666335c6468c4d19aa3604667517fa4fe1a040c1818708de45f4236820f06713ec63ef851102de395c2554e3982de45bc2b544bfa57a38e425f9215269512fe2c58e39257a12fc9a88fca897f03bc81d89c10ae25aa40bc82d5097e348c63b8cd7185e19dc63f8cae897f03bc81d89c10ae25aa42b78e390a1e14347a092bd243e4ccc7ed93cf0ee21bcc39b833925960aa415b84bf22fd38e6077878c9bef05bc71c4a418dea1bf4b10874b2d4d25feb7d923290e712b4814474b8b264d021e9c687205e3ada077c0ef0b6a0f4c9a68df687a73ec49a6897f10e629045788a7b0cf247443a5839304e20f4c5484fb192fe21cc5208af114f619e455282730e97159c4bf8af30e962b7c9a680ef0b6615ec569846309b6254c576972b26012906077859312fe2bcc4398af10a1a47bc57586f90b6648cc520487390e6159c2b4897f120644ec341934d01de475c2bd8fb10cc611e428e8a351d2521ce9a6887312fe2bc428680ef23de2bac37c8671154a48c42d98ad2a46325fc5798adf0e0a1a64c4e8ab69f63159c2d991d70af63ec432e8663260525fe4bf89d581ba49e24bfd2b5246225fc9a692bd13aa4bc68378eb693ab1cbc4ea86f2a56b48c44bf934d23ae143c95e97c326ad472e81a86a32642472ca22982ea46325fc9a68872a43f4bc4bd097a8a1531a9418e96c69ca31c143818cfc92ff4d344bf8df78f16256a4bfc0ef0b664d3495e897f1bee485483783b5243d37de2bd91e923ae159c6fb8eb721524ad26fbc57b0cc647a42b387390e5e3ec44978e511bee14724bfd2bd0a1e25fc90a83b51f961cf419b497f8a1e03bc9a691d70ace15a42d992bd12fe4d5ca9094d122761b64a2290a9864a5344b63932d0db125fe07785b3269a475c28691ef0a1e159c2b492bd0e724d7c9aa8323063a44ec9188a2112fe266c33890a8a6bf0c949aad35526af4a3c93c5355a9a259cc3309278a6a724bc3ae88a2a6934374bd54c07993a301c382934892cb348c8338cd70c9225929a8d7c1195a0e8461e534d81de56c485150dfa1be610a8d7c395073a0e648d78baea6970ed47e55349a1be2e0a077d1c701dd4c9ec51810d28fa502a8e5c10d2642511489d91cb2ddd4c867b695208e6f0ed4111833881df1cdc95e932725aa159c9e9857d0cba198c07793038e5e1cccb2b40ef8afa11ec33393d326064c8408382e501dd4d162c796b0a6871bc497c5341876e519a99ecc9d195e168464c5339b10a1d743f5c7eb1f9147d6bd990dfa1be349239bd2bd0e6e15a49e9857d25aa199c72b91f5264307dcae581f2940b2bc45798adf0e0a05e40c48aa5174a5fc450f922f0afe55a239bd321140a510c50294510e6e1bca996c66128854c9e5029278a6431cbc3798a0581ba28144e05315a7a648ba989c46f2ac11fae3f58e72a5a331949688c76a61f0a141095303adb64be493c52bda57a502297fd2d52816030c04d857ca57b4af439f873d26fa597c36c52f993824dc295ed2bd2811395e8f88e5709d54af6955807f257a074ca719278a5e7012c3c852bdacbe4af250dc661143613ba95ed37d25560bfc95e92f923e24bcc2be52f9a6fa4aac17f92bd00da05cc39792f913821bca97cce5709d615f297bc3e504a648d2979ce17293d4bc661e8caf078e301a970c65d0cc61b4296fc58d30f54b462d08c5aa597061c0c189f10a1a35528e4d4b523913ec62878fb0a58730bc65783b918ed4b064d78d50a0eb163483a502fa56a15ea785d02f1e153bb67769022a57b0754955949f05fd4ad632e866308de5bca7aacf5503663cba83cd0791fad4ac629185211e6935666ac8f57037e3c9a796cf2d1e56) (ReplayFast.packedGroup 6 0x38c0a38caf1a462f841d48cd70cee1d24833818927a633dc23297b9185e09c4bb2869d100a201c3ce88c931b5179e1d7947c8ba7038c0c491d701c603bc2f381892f725bec2e983af20e9174e0c4923327a6174c32645e78dfa394490782d48ba706249e992330ba6235c46988070f2e193c2f393b11012161c607464f97be2ef44f193868c9b32b464e8c8d1932161cc1093868c0702c42fcceab1d4e1d7474644178312105a2f3ccad19aa5d9461645d3af4e60943a59164892b03ecb36886688e75b941ac44178b1a0e068e8919a86ff11ec23c87bf006d080e83b8f4b0a4641fa0a3cc7901c7051c63b8c651336038c077848b0b1a145462d92fd0406475c972933b18de276c8b488d7112e218c16a98c10dca069a101c14701c631dc24592d101de163461e851918b631944cd8c4d0cfe218c86b82d50986235c40388972a4604d41978333173e5d945fc877107ae5ad40d389f11306181c0f08aee828f080c06e8d03144e038c33f814705aa301c077848b0b1a145486b8519195e33dc8d792fd06fe475c96a8bb5092a1bcc0bc832f03c20d446178719045a5cbc68e92410c0d0dfe2458cf70cfe163428c90d70e9a335c232952317c24764bf282730cf61dc41978d1d0bae1a5420c90cd1d3a3a2444987210c05080e071867f01de122c2c6851521ae14648d783fd065e019410191d725aa05e42c990ff25aa475c0f08bb50ee223ac1a88495045a333c60e8c170ea230a2101c0e301de163428a83fd00ca19fc28c90d70de604d4199832f09164bf48d79523028e0b546038203082e1a941eb96b511d627c44c1859302f215cc3b4866d11ae234c13790dd07020dfc37583bd175e32344ab8c98882f080c667864f22ca235c46990dd082e2e4c6079815182d105ebf282751a4a05e42bd866b0ba6260c109834b069e11cc0cc8e591d2a3a44b079253082d174e4f689d712ae2562239c57b0cd623ac84490851d2e260c2e982130a4a0d3c7a64147942a038e9a885f9028e31dc632870518ea0f5c07182d50f1a1bd432681a70d26179c2c992d12f6a03a49e98c4d243205e45cf83b52d95038e1eb899b18ca03bc387928726d25d5c94c81a70d96187431c94450d922254071912d08e6316a2fcc14726a22fe463b8c650e0a31d461e97c51012234c5cf8797252e31bc51a90e505aa432c62643fb88160fec87d84150c3a22a22f3cc6505aa103c6378705293619dc97d8c4c881f1c1494b86711192231ca4d889710fa179a0a3d351028e340420783d71a4617e43b88cad0f1a0ef470a9069076a4864633831d21ca5aa411495c51cf117e61eb8a211a0203bc38793692eae4a1c94c86c90c3a18e4a2286cb1a362254071912d19ea11ce23983b51cb5103e6919351185a0f1c38297b311a6437446b82750c9e34940bc877127a6475c68d8cf519aa225423289570c3a60cc68a4147881e0edc0a383d7185e09d44ea82d50dea1dc45da8d1d20ce335c2eb8937190217e224ac58b23ae279c928440f828e1dc468e8d03074219bc16a84950d4a1c1c68b867d0eb2232444b878d081e03a490c83b525f64764bf18e8e881f19f467b90b30c3a4b3c87d840f2cad1c1e3838671252e187c46488c710f6225cc608cf701d248641da4495828e19bc16a86f50ee234741d08c2f04ea1a5c3c68ccf20d20ed424a8d170eb24394464906712ca24dc2fcca4519ed1256681870701de19c430f85f9092a0d6c4598f488bf31a5c6818707252e187c36f88c908c6225cc5b85f9318210541168cf706a24f4c2d981dd22d91d6616a90cb25f6335a337c14713a912361da93668353276c9e941478ee2051c07783b707420f5c0d482d50dea222c61488ab230506a6bab836d0c861c3c93c923725f207b4a7141478eb2051c1d082d5180e19340d4866f0cf219dc338878d091a4bec5de9219063a09dc114981e891b319c06941a987420b54603864d0dea03bc3a988c9118243140d4869323da62744be867d0bb2164c1d092d5267a323407497332e52161c90c84f104de12345d7497d85aa301c50241a991961f9446090c519fa45a467880e924322f6cb99897d27a655a427f920d02f215fc668851b016204a40d4464d8dea5db411f96c130a222cc3cb864c940b230486288c710fa232444b8ca9193a329c2f391ec8c9b4a5c3a9867901a5051e3ac80ef289a4f0c9b4975700aa051c31c94450d9644b41da864c8eb30e843b88e510eb20b5437a888b18521a4c4558ccf2d4d179e30f85e7315922ae33c86770ce2309c5c9488b9ca20e84474869b17ba0f1c13a97b30cee1dac46988c121ba4e54869857f02f255a487b8cbd24262ef46618cd12e3e22523acc0ef0e1e4f0cbab98ff0de5179e2908722892b1be444587970bce640c3ac43d393b6433a04dc0c91156210c25484950d02026c25540efac8a0f4c5798a0501de19fc9e991d721ae2b4c5638ab7072a548c1d78a7b2fb22a92077c3d315e603bc16a8a05156e05e433f818921ae122c552922f15a60ef426188d307664d22502c3d315e603bc16a8af1140a4c5455b8d3512fe2e9269ad3d323ae2b4c5638699136d28161e98af3156e28143499144885719fc81880c1055e1644963809b0d9e3e2c69a84aa87a710ac07792bd07a641d43c68fcb12fe4d421e9c42b01de475c1e9903105fe40ec7a092bd1cae))) (q (ReplayFast.packedGroup 6 0x8048a581db02d61422258c56f23ee05e418b829f063a1a0c1d983ad072a164c814825d096a44ac33186bd0962138c2d780e289c740a420385111ac2402c2c28c5519c643fc60844b5a3ee40a4091859307be396488285733016268c29789b6862f3a3418b84e303aa07640ed92190a7a183432784b50d3e5b1a327d4c107660eb4089922b06a21cdc70a460d8d064f4c51e85af2d8e334436c94090d3e0b04af6851a8a7b1a0c199926715ad1426855864f199e16142c1924721ee3152271c3171d1a1a0c75b9283065e0ccc1608e791a4609e413b8cd104fa117428784e3253a142424c965d0c1a07c4c148163024202246a8853d10a65a2a306c1ed035a1bcc2a9c34b1cc5138e22e93d30a2604d4c0d86f3266601fc03686450c1a354218bce8d0d060eb414582011d6e3eac941832f066615b47de82c1284e5aa44d3827d07be138c287904309a63ae46f990051692248c5a783171fe2154c9774e8d8ade1a0c8fb8e8d03ca079c90c81e120520cbc19982c11a4609e41a88771249d3a361d6856f20520ccc09182c10cca602a744cc87232a1b5a741c75d20dd362694f8d889cdf4a849138fd090871a048ef86d704f6210a735c6d72d8e1a04b644e69adc2402413d87f09ccf101c97582d49cc730a47874e5d8dfa5e62271c0f309c64a6c0754e5b82b2058479c4e59a38616fa6d3cb730a9e2df2594d16f1b4d22565948b89163222545c344739a7a36c40ce8d7e88db11cc1aa43f987f211b272bc78d20f526de36d840727ee26da607ce1506a12d7e72b85830b0a2d7a4cdcc2d2b62266c7ff49b785aa303c5ac8b7b136e2df272bcb590b0e2dea4dbc69b136d30b672692a303763abc80f4c0f981e30b45928587203d39367268ecc93bf00b4011802b04fa277a728c6830d425bcc08794f69c7f41f483b85c720e534067e58d011e29145e5f885169c4f127ca684e1b85fe475cc4144398872110c7134e15a95a09026f5ce0f246a023472e4de38d025dba6d0c6d70db21a7c322419f9fda3c240cf8e6a9b2b3fc47f58fb49b034984306986e945b048c5164d778222590268dcd1b1f952d766bb8b5c9a6b3d640cc8e6e9a4b5e2c28997169a475fd4c014d1d849e095c8134d1bb0723d7a190c321071533deb5f8c988337346c67b819b03423bfa68dcf691e32065483e4d17ab8a4a7473491de9a2b41748208f691dbe4bdc8344d03acce33f2680c1931ebd33f67e58e77033a3c5267bcf211ee2064c83e4cd799ae414267ad09d1b5933c676a9047205a0b4476c44b599a212d266bd04d1db241246ca8f6499a3197c9394cbd9d2a41141489024896b1b6434184b52bda0b02659c4470892418a654c5c71f6923be477951e994f39540cb8f26993318449274c8184f65ff263bcfa91eee38fc7ce492b9efe24ac069447f88fe3b7260cc10f183131ce31d92ce98df1ae4421417f890605fa619c2871aa114f629e86f2985f0bdcc28959a98533fc47c64c2780960b3c9744c1d854e0aec3364c17a09e0f9482f4c078b8a2bba346cf0320364822345c68d0d165b225efcecd1f1e3cec7db90911f490b9e1738e18973f378c952815b1df52e4e5cf8b93214a11148464bdb974a3fd42218fde974b111c2208fe0973f111c5cf47219f461c847d44b9f888211248494b938886112c8474aef888e1e92254cda121dd0066086801909512b5e6f8816b22961b5a522c95124925212520cf69212a3c6228bd5b30a2d28f693d9668940b1a94bde481f8b0a207a4f5c06d1c35278eb87914a93bb32141dc8c32919f33242c18cc918d233ac1de8699119d27560c88f6e933739bc0cf8f0c92ff1e2c34f8ad692b3160c4ac438183120e024bed46d25f525962c189dc92b313cc8f991e292af0f1c8a8987c91d721f4407861d243522ae64d8419196518fe34b863e91533a843ae8e9e912b1a6c8b848938b664b5242cc67d1479208e029805922d901266fa83031bf6216475f8f2d0092208a445c30312a21e741f28f570332399a42cd2a3065e3eba402cf511f4a0664730479d9f6e1e747a947bfb12e3eda3cec1991cc51d66351959b254e479a0e3c3a72f8a202446981c701a51d4601a84308e970e9c9ca42978cf20c1c138829689971a5420c885b112e132c63986068e930e9caeb47238782476a383c0b11bd51bae9d89395270e2f02372c429034d1a7674181991ec119be30e90a681df0f5c077837e8c9f3a64845819f1e35193642c83508c371bd439144298e32186c21446498986457c9ca44178dfa5eca205c3c721bd0f4e1d085870c9103be11296b481c759141e9841707a619fc07180ef08160b5486b848b0b1a1dc49e6851915da1874199861f22c62baa205c78b26d10f4e1e980e315e22bcc56f870503125ee4b7d897f156e2a4453d869b2f8a0f0418382710cf2290446b96a705aa201c37c8297245a2baa1e9c0e315e20f4c53d8679154a240c5798ab7077a27ac5ee86930d322a44576842915a50f4e0718aa515e22b7c57983d3156e480c1de840b0b26433c917440ba37a234c3cb929715d628d469a82d487a7038c55283d324062ada1e9c0e3120627040bc8aa515e22bcc55b8d812fe22bac2c9922f266611d48c4840b04f20f4a2e9c3c723e9051e4e0865281c7051ca2480e2828f038c0a3818912b641d4071814703121d741c041478ba6) (q (ReplayFast.packedGroup 6 0x79c5d185930d721b3c36484552cb644ac6f985f70b664bf46fa80a305120b2417b805707f203644a892431e5a160c4488be304fe0a9c7cb8f79019a09b2153c3e51f3e1c8429288cf19c109fe7be8f9b1f2609b601f942281b3365402440a388aa00d4013826d0a0e104a024cdf3009222440518fb51f2e3b047bc9291007e309a051c31506c23e8c7958f770c9e3ea2024cf9b054e3eba010c5091cb100361ba83af01921d6c5d1875d003a3d0417f903b014606b40f380e3001a048c09b8df70a22214caf3856b086e0124b2d80211aa9012628884ad1bee0ccc19795b1072a1aec35280d912a23cb42c1804902b23ebc7cb819f9dfa5d82024c8911c0e37d43238e6f18ee52dc02440d9895a05e42c9892b0b0630dc64a90ff18090086c55912b04fe0c9a006c1e7035a40ec17f8f412b623934658856b02aa05d43df800d0d961b3c35d83271cfe381c736965b0592012c0d681830b6644ac6f2827f033e39f4010822b0f7637bc3e540a3974639642848cb10a3a15ac0ba87bf02aa39342b980331a7656c42a585bf1cb212dc35197170146104c14486f30bc20ce41648be51cfe095c175899b001a1b3c2748e071cda108c06c84490bfe1eec444862a801b00343df45fd96fa2cdc1de8b4885d739fc12b8d3b01460a241648e4d00960bac16d8df3193e067c21f86150f22397c615438392a252141f28ca8801b21cc00643758192071e5d1878c819300741ba80c9070607bcacd81c725060cbc8b044ed8e2a0d520e3c0c907060dd44ad801d2b364a0c19781eb03de3adc28790051fe20ccc28986471f7a04d40718053076a408c49196cf0cd60a1c26981c713764a441b889ce870703241c1815106ea256c1c1837523ae13b22a9c1690a6a56fc27444ed803a0ed402a80c903da0dd4811866b2f864a0c75b81350a261dc40e385b3086602040438453097e5fd21c1c38301920dd40f8801d079e0ed2208d69b276e13b2064d0e901910e1e5a78b470a9e2d22064c0c907070dd44ad40c9a1f203220e3c3b52046287461940c986ea475c00e83b5070e03242879427065e1bcc1ba81c72b36031c8188e01050e154c1c941c7870e0324289801d076a143ca138333065e1bcc37d857f06ea0e542c98fbd0706408c82190050cbe0a0444a8da70e3e17f40e3854f16222d1c5b88b230e0e2d5a0e3cb7b1692071c592438381920ccc1c385130c8e0dd41978fbd003a0ed428794270de616fc1ca83830822135c2708f5f1cb60d2c7088e771e7e40147fe8ff301fe2db2208c6f30ada380437d857f0b264e3c1a5889516521adc97540c986ea475c1c3801d06ea4a0c1da80c7206203240178287134d0e1e00e92f106eb43e41ba856f16750dd61ba801d22390dd6345801d06ea628c51696c92c4a5b842b7841086eb0dd41c3856f2fb90e1e1ba868b026e562c197801d1cf60ed21bac56f16761a2c2b78b9306660cbc00e83b5070e06342b785bf024615cc09b958b1cb20dd426986db0d6e00a473385111bee61bc960979f04250dd669281230ae62ebc36384070a2237dc1ba986f2f3e00a410992c08d8f59fc42986c70d7e3ae44d18df316be1cda5d7ccad191a2ebc2c39778972700747f18b3b8cfe1d7a421d3a121dd1a2e2b788430ebe1a2c8144843803a0ed481498a32d925894b70841180fe210c36c869f08225bb2594ce011cc5273e6fd889116751e76402879d1faa3cec40e8f5a8d83260c36086f2918b198c32e8e388d830d3c10946b78d6e1b021bac16f22aa033e297856a800709546fa82a71cb6231416788151036033c3e7813b0006374c3dc8ee880033fec12a8ecd06ea0b3c70783150002417c6598c26925714440b785eb2bce24aa39bcea920ca42b439b90b0934f396417f8659134d26de38c97370671269e2b6866d0a36266633e868127d653bc36c49238cca197c91e81f090a714bc3ef473780763892327d579103511fe6c8847f1d150a9e72d8314801b39349518e81059e0a9c129800d1c1d1426332865f139d0c56129831524960d82271c351068f096c16c8211062f1dc412042bb8a622ca2153ce8104a64a8c6f98c2d1c9a0c547078811011a1f4c4ce8e54828f5efc1aa401d87660074874878c803b43a400e83ad0766138c0a3801d054e0aec1578509062e0d1c197860d8de618342698d1703e20d3c6c48f5f1f563f6c91a8ed28c1b07b40f781ad0696143c7314347862e142400e82a705760abc30686f30682345c1a381f08c1b0ecc00e83ad21a114262b78147876600741d6814709c7042cbdf820702d643420a3d0f9003a051c25880e30b6612d42038bd10a2912d617f902e896343e4ab54147896a0cbc1d9801d055e0eb41ca859302f228b40f385af09a6038c258900b0b0a311465c90ff1392051c60444b5803a0c5c2d780e30766350c25882af075a43441b594eb0db2579c20344b1a816402417f8406862f007415382bb0a790076874801c85630f7c1a59840803b0c5c15484b109c654ec1d98317053e0eb418e84b1096a142430682a909c60cbc2d785b30ada1bcc158869f0d6e3ef468e831d051604dc28785131726193cc14913b08c255cc21a8eb907e239dc8028ffd1fd2058400e464f83da07bc1a58e071f06396c4cc8f948c1b0c5c14f86830a7b1bcc38d8e588a1315b436d44e3a50630c419c44b59d6e) (ReplayFast.packedGroup 6 0x15cc2d780e3061659c49938ed70f1a1af417582fc86170b7c2d780e3026e025c01091e10f1a0bf48aa856a85fb1454afd840685d7144417f8eb485bf00848f0878d20d50aee14180210ade28b419b80cf8a3232c40ba80ce850743a40e3c021038e346ca51878c838f15bc0e3426986aa0cd41a887192999071e01090e9028f478472b40d98752457c9d840438a5e37dcc3785be8043010cbc180432882008437881470042010c8fb80d90de25104197835481b31bc4053c20113d607644da40438086008406c81c708560ebca9186f10cce19a413f856f251e0cbc18780a71c4207ac08398f306a60c9cb4483df04d2321a13fc0551bc21fcc0908eea838f036401095230086198432d81c704fe1d7470f86d684ff08e43f941c78042010c11c80d92a46198433386690bb2196c2ef87f30eba032436986d723ba117419c830f258e595406680a681b3071c06c98a323ae40c206cc021038e010c333866901b209fc18782a7076a15bc053902305065d3484342a7861e199c3348325063a15bc141830b014d09fe13680d8838f010c01086610cd2196c11c87f3038e36d413f80bf2046387c6ce86d6817f0c3c05e80bf05060a9c3c685b50b5a5ae2153c6610cb61b4cc0d86d6850716cc2d596b884ff010c010823917e1071e02180210cc2199c334865b04fe071c94783b520460c3c9458d9d0dae4e3cb44427f8042010c06682398cc2196c15d40d98de247a4ad88d388087008437886610cb60364021832f0472548c3c397dd22f215bc9478e1f07b23a2211cc043065e036401086690472099c05b826d055e628c08683b5064e0f54811426d8ade4a3a12ec2af1c3d08e6021832f065a008403283fd0cc2196c2ed82390daa4f7c5f842398042010c0648d9d0de2198433485db0bbe08e41c9967f05fa11b211cc02100860cbc19680d90cc219a432d83b5058202dcb3385170b5a16c470d40c98cc2196c06486d28087036401086f100861e1c6ce8354845f01cc03890c6838f19a432d82c106664a3a021c0210de2176c2ef80430042198432d86d30dae045e70293e281b3008403283fd0cce196c06c8117065e370c3c686cf0eba12ac8188de0822f0084c8780d9804203643c6875d022e0cbc05b4117804203643c683af0cc2045cc5581c704271bc4a7181ef84be0d5a0e3c6f10bb20d541ab83df05e2473412f8ce7218e16fc22f8546822f008406c878d2a460ebc3ae86c9022e0084364819f0de21764a7183571b82450c3f9824300fe004ca7a8f412a0216e4c41847d1b9d067e6d781591b19045e37883550de217641ef923706ae08e48a187f300ca0ff46ee85d908b605bc044810f1b8d0366330865b0da61b5c7028a3927c5033603283fd0ade1452064ca390dad028e0f696b8804343e4000401d9d4a275478f400586aa26dc1a84001a1d20004002832f003a55d4006401d80020014915811318620322002c001281208040ed81d903aa53049fd89eb23ee0074276835506a21c6405183331be205ac8a582072b3203d406695750f1a0ebc78580e3035a090401a84311bc600142c18021022e1a7406c89a90b8e153c4af8bc0822f3bf460983b918ad03667b581991d2900866458c37180a32445d48c950a9e0f1c65e40059b220084002861701b2305c08b84f3033e40e2002cd910042001406c81171d163b747b38f47045e4aa208bc16107ca3d8c80a8f43209600fc5b640d99b2237d494880d913de11fc81c40d9945226e2002d085000a3d32010c0212112414c1f29060819b00040b5914b1be2032610081db23ee0074668895b2045028e000820103b607541aa871906a213b4a6091f7003a049c19c973722860894352867d01460d1c1bf866c814719f41128001040250240ed81d913d6485c1418037014655d428c40a3a42e19ac35291c90da65a2cbfd40219b22008484440498092153c5dd8bd51a9a2f1a024cbed179635345e040219de637ac829400da64a1462000d0f901922e8c00e800d2b360004064878d0eba1d6c9a9832f0666566c3c69353004207ac0f780e3026a566c02991d70af6260c8e882132f3e20143ce88c5111634d42c18c910a9e322a010d1d11cb1003687c80c9001a0ebc0e3400d819200741da875d000241bc064800d003a0ed43ae800126a60ccc09a802103e260a48e886c080430004064801d076a1d749a9832f026a0ccc006875b0042012436585f723ae15ec28a91d128ca01cc040808713060b7c193404983da4d4c09b80e3035a475c2bd85150de6198c23c8e932c2e1b241eb834b022e2f7c31d8583141e25d2010cf4105fe497c462857a801b032400e83b50eba0004ab58777001a0cbca1384ed2ad50036837892e800343e4064800103ca571cb3f81c7075e1d6c12e8033174615cc72c875d0a3232c428e976f0ad6104c46e926102ea288a001d86f1b0257a4930400186ea0ebc064875d003a0034c5196c92c4a5b843d1945f010201f417f958b0a3214541978333145a1bcc0d681e701c660348018fa125fa0d443078a451ff600040018ca91f6500361ba83af01921d6c5d1875d003a003428a8519065e0ccc09181372b1600840d681e701c6028c066912b0d664fdc35d90031f4239d41c18fa11ff6381c8018d950092000400182cf19523b6a066c1e72b16138c33281170c9a1b52051d58b1b2a)))) (q (q (ReplayFast.packedGroup 6 0xdcab184772b62334a070c05b0056010c04c850f20f50266021802b00b6143c77c94c7129600ac021805b005a143c77c810f281611f46da8013298e015c03285db0bba108c6e1873d0e72067c3db80988087019402d802b005a010c19983fd0cb619a42ec8dc30e721b3c03bc2c11b8d010e02d802b005a157c2ed85dd084601940878077298e36d419798a32816447c02b8013033e11f40218099929a36da03bc02b0426016a015c02d005611cc4278098805702dc015875d0cb6481a015c07700b6157c016866700564d0c029806d1436162cc41402b80b6038439e802b00ee36fc94785db0abe00b437885df2b3a0ce40e382bb1e49071e2ed85dd00b6157c21186610cce03742e684ef00a604240c9805b08b60ed4113856481c300ac03b8dbf251e00b433092d901ba016c2af866701c2038c9a185970b36014c50d89e881c3198496c80dd0bb6177402d855f0846116c37886672b3a1734277805302120dcc3a18cbf038d01de136802b8bb6177402d855f084600b422d806500821984b339531093e387c713810f2062008c015808b012a15a425b8477288a02246d68d65239638ac12185b3009603e439e9583033e34cc505402d80b6157c02d80770cce14040f580e100b601dc287802d04fe428a109c50f23d107ae02d807701c25ae40f5873d0a1e00b46938ef505fa16fa070c21300ef038403b805b03d61cf491b934281c3038403b828300ca0ff42b781831fce5312141c07700b61bc42ec809903d61cf419c82b51a3101de02d855f00ee016c37886610bb6177c2dd828308e637849478dbf2b3a173406e92d90f061cf43ae8fe306720aee1138f848507016c03b85bb05061cf415d8db506160374187807f25fd0c3e37885db0bbe3e12185c5cd1b7d0aee03b8d9a850701dc02d866125b20c2c06e407780b603842af80b70ade07ac04c80772a463a0a03bc09900b607ac39e8077050616fc77a954b0576566a0f5c0d700ef016c33380770a02016c39c873f0cc2196c0f5430b8b7607b62e68e4880ef016c39c806507fa199c32d807706160c3c07181ed0a1e12bc016875f138239146a9858513c10c3e02d87390e7e4ab20f6c05b03da01da185c05b0e721cfc956805b00ee084c32d816f0e72117c37886610a1e04d4016875f1a4e3bd42df877f0dae41ec1c2818f004644f2109c05b03db01941fe86670a1e04d47f38eee83d70ce493b86d680ef01dc070c26d1bc101de02d80b70ad2162c02d873908be1bc4330865b2a4201dc36b405b81c2016c10089eb268503861b6863d00b608040ea821280b72fc402d80e11a4e0db431e83630de2546c7e398b90a82038cb5c8d9719ca33b46b241619b5236c469e87571b8104ce3788133061e5ae404a85411f8e62e2099d51b0de2198433385db0bba1514af484e51b2e4f9c5018b6a81c3016c6cd40cd84ca0cd202dc0cd17e21bc41b687450c7a016c6dd80e100aa058c09089b303d65ae4b0c836303e2147c0178333005a1d7403284430e3a0104334865b0d9637ec776834901764e2c021c043032d03861b6863d04260db41b1836d0de21d1431e8bf10bbe17743c486410c8622e42a38135026e16fc67380530112038401b405b8fe60db431e86f10e8a17642ef805b2a461d7405ed1dd0669016e378836d0c7a15fc5f885d90bbe016c05e8335277e04d405982131c1248fa05ec669072218742ec85df1b460cd410a93bf31e202f40bd8c4524ae30fa05ecf4f1b61016e378836d0e8a18f4364805b06da18f45f881370cd2084c02a830f03da511405e902280b70db437887450f122fc409a80b306da18f419986f10e8a01941fe86cb00b604cc7048dbb17b636a46d58dad1b5e05844b942fd8eee13b2099c63d0de2190432188b90a8e16fc67380b30266040a175c9ff0f05029e378820103aa029a16fc5970b3627a215dc6610cb661ca141c6690eee0e4c86841f182c236ba0e3c0a527c5065e1f48dec8327199c2ef85dd031a271a067c6610cb61b5a04ccdb11b46064c6bf4043849a091c6e2402f9b6234f40cb8da2805b34f46de81991b450066874800f004200b40f681e1071a071c017800f00420154a0c8019066a0aacb77402f801e071c01681eb03c207b401094190de6324c1a78c2f29461e3468a8cf124d100b6010800f284e506419b400fa1d2003a00cc10d066a0cdc1558137295e31cc01693be801f0084021800f0506026400c86a311de00bc0f886a5021a4f3c19a80c7855651ea007c00f0086475a007c043005e0a0cae281f1279e02641418043005e57140f880c70a1e06b401086f30696033c00790750f19003e3d18c29001d033e70f93d905761a0c30640c780420cda03cc0791f5238947cb40799b1e4ba44c98e2500f10266021828321f2008404c84b501cd02668eb95208033043400c90f4805f010c1418021005e5bec8eb9890805f00bc021828301321a0c150853c8133475cb77402f8132010c141943d005e20ac01090750f1a3d3c7e5402fa87a0f7c87c86a50b7e033c2b691d70ee262acb54967b018e00bcaf442bb8d72033e087849f21e9026625880438506008415d804303ce0c8491180990cca5b84b388e6b004251f43c6404385060aec87c80cf0ae615bcae380210b7e1a8c9908e690086039a067c021066e15bc06742bb85060aec2b7809705be) (q (ReplayFast.packedGroup 6 0x1c5f886610cb645bc11c86d30432032408b401180222fc4330865b22de02d4b2f86d4816b001c15a401180220cdc5f8801105fa198432d817522de02d40f582630bd102d632d86610daa19a415f808b9c3e0582008c56f17e20bf418694f51c56001c010806500821bc4330865b06721b5411c81c70026067ca8089ab136a022c8b5801108fa1e7c3d680b51a790c36003830b0cc2196c0ba8d9d0f1a45bcbe3856a8617198432d86d285fb001c5f8845f218e097c2ed85d9047256d49f1428faa460a3a053d1f7014d0bee946878c85774fec15ad4c1218d0a3e2ec85df23ba0cea141c2670de20cfc9dd89b4838b07ac19b4185819e01940208dbb1b5e35946e0804b09f5052613386c52dd60c9a04ccf4f0131017608685d90bbe4efc2ed86cb0de2151403283fd0cd21774c158461086a43847e3835900ba5712052c0070bb2176c55d8abf1572454c55e409994d629641cd8a5a80b7176c3658d271f8e058c03283fd0de21774b5c8435030a118489e404f819e016c0328041009e02643d28dba8133001c03285d9009635d46b68a2f1acd013e03280411c7a35ec02587a480574844843831d2045004612180a52a39001e00889eb000d0046003802b009e0d8c008404f800e1884008c099000e4df40088099000e013c33485d90cb6177c7e694c1058608ac19a40998de202643a2863d0d9602643788007298263a4100923f2685026604c80070e76198432d8c310da902663788741000e4fec0a440118022001c015c02b000e01de33398d280573f3428782011382029c9a14011800e1bc4008811319f6001c0088d1f29821292008c0070de200440158c310e8d00ae00886f100561b2c3a2402b800e30c4008c6610cb61b543f980070de200443a286690cb61d741008bf102d654d41999445058204141da81851de1004639d9368800f01dc91b802b00ee004419a85610516001c0e2816f04c220e42ec85df277e0a0c04c87390bb617748f48d271dea159c217831918f61ed2141c0070a1e0712125c28304ae092c6ef42839c0609246f441c5805601dc512409980ee48dc01586f100ee1d0c003845f00220cdc19a816f1a5901d616280650bb238347258d5d0eae376a015c011000e00ac03283fd0cc219a42ed85dd00ea02647f384b308b6043c03b8337066a05bc0e2855f026a108c05992370112096417d8cf527ae2a520e2d8f100ca0ff47f384b3021e116c13288f5011101de003873d1b8501d600880070a9600ac32d8dc30e7a63c404c87630abe01d4278878901ba2ac455f8ab70b0201da04cc01112ba001c6e1806507fa143cab3873d002201d4278857f31e2152c015878901ba01de55a8ab70b2e0a0a00dc28f052634fa008c06507fa1bc400d801100ee02647f386cd0d9e40da04cc077000e0044c77801b005640c404c87390d9e07146a9855f00561e2417e41c580ca17647188dd51c86355c2f184831591026600880770de202643669036813301dc3789037000e006c32d875f002201dc818816f0056117c7228d5311f61a1c89e40118036176c2ee80070abe108c015806507fa370c39c8077002212cc1998dc129ce17642ed805712121e8448340119b86001c39c8dc100360aec03b8dc3056a1eac0f880070abe176c2ee84230e7238ac39e802b0e3a0194020866723d215d469395b101320ccc0cf8011038a34fa17ec06507fa3f9c33391e90aea349c77a88fb138216fa15dc01b1b790ad6a9094e680ef02dc00dc0070a1e370c003807700361e242bf84f10abe1d7415a859308b61bc433380dd26e215a496a82bb0a0a208c0c98089044e0ed215dc5930de24dc4c4185cd00da270215ac54b00560a0c3c480dc8507176414185db23da2bd45768ae315fa172438286f9260d0a0e46988d90f2e1e642e497ac838f0ad470f401b80360ce203bc01b144a01d632d86610daa001c39c8dc28037001c39f85db0bba071c2af84231c56116c1968175003649bc39e802b0de2176403b807500aa2424483801319f21e844008d8a80ef001c39e873f038e0a0c196806507fa19a42ec865b00ed0a0e330849f1c3e40c4c1741c7800e013e39f873d01ad001e003804f06da18f406684a4809f0db431e86f10e8a1b2c02740bd8132388405d404f800e0db431e85d90bbe02f41b6800731e2013c6d782531b59013e14581c700b60db4067863d0e3a01940208daf1b5a0d9c186881b0592474cc7f804f1b55001e1b683630de20db43a2863d0d960db45f88333019e00ac03280e1050634f40038db885070db45f882bb066603840e3805b019e1c7403280412b360a0a15dcbf106da0ccc07081c700b6033c38e8065008219a432d82c1026a02cc141cd650096474c40d83651b5d09fe6d485551bb2034a0b0c2c500ca17640b0426d80ca17646a58dcb0c96382a109c07300da142a0f8cdad01fa34f20f5c06507fa196c2ef82632d09071e6dc81011b59065e21c806481c3065c1f4824d1b91033e0f88dba813301440258d7080b7019422084431c5d010e37880571c420d0c4da402d87820f2c52d402b805a00acb2f805a805b00ac02d937d0cc2196c01687390da900b6015805b26fa033a015c05b00ca0ff437886610cce176432d85db0bbe1774016845b0056010c04c802f0246349c287855f01c21cf439c86cf066a4a14b42807100fe) (ReplayFast.packedGroup 6 0x462c680090022001c117805900ae015437885db25b640ec6cb93d7141100466e1800700121bc46ce92448013004c004953b0b1a370c00986cf1b8600440098043005e546c004804f000e01941fe92250082199c2ec85df00a24efc2be8d271c0e0612028c0430669013ea8d80070de219843c68783067e013c9198db0809f0cc402e82c48087004c004953b002622840038009065e010401780110cc2546c16a94fb0eba1e3480b80070026002419780410bbe176c3788661002200bca8d82d529f61d743c68783114e092cc778667055e15f4693990f1c0e016c28f804e808300bc00980090022001c33086670d961b3441a845309ca0104a8d93431aed010637885410cc21df406e80e303d900be287800880271634009801126860802009c0130cd2196c02182c30082370c00480110afe001c03285d90f1a143c02882150662450cc7880a5005e36ec69384431ad201e2028c6690cb60b0c2ec8d4504da5b4c3624043800e00246e1878d0666198400880130cb619a416090168083004c00480110cce19a432d80410586370c364850f0afa546c0c991291b61010600980090022199c334865b06660b0405e857c80270024a9a80090a1e004c330865b0daa0044a8d8009298e1bc409980e30a8204d4c5c80b31f8d00260048c15008619a432d8041058601440e2833a8087002400880070de219840218051061655d4175820080a3014400440438cc2196c00980510da9002600480b50086548c4e24043816a0cdc0088009011602d403a8043000e1bc433385db0bbe1b3c3c697d517e215f445387a702ea271414580a7227501d602180d717e200ac93b8074816b0024c778339001202ec008808b0086198432d80b50eba02e436840b5808602d405ec193076902ee00498ef0672002402198ef01720a2c04580090022199c334865b063a0c94c8593430afa2fc4b3789bf014f11443da408b801217642ef93bf0676002408685d90bbe4efc00880070de2198432d82af1c3e010c368875d0f1a0ed419c935d2e11010e0038ba717e10026334865b0086002402082c3038a029a020c0430cc2196c00986d48013370c3ae8011000e1bc43c697d500123f8c9b84009800e00446e1875d0f1a010c045832d0cb6198436a80130516089c05d930b03e2196c33086d500ca01046e084450f5636b46bf8daf02ba02f4a1183110012360c40840bd8bb60b24b9b909b19e902ee0088d9a8117370c3ae865b0cc2010c00886d5002619a416080070de21e341da97d5070a4dc2009c10f0025010e00385d90bb62fc422f90c72b6a099419c401b800e158a009d2ff002300440098111131230c4c8740138176004c02180112a46158400d808b02c1010e02180130036004403283fd0bb2176c2ef85dd0ade02f42878335277e09842b095c1026e26cc08388f308c2138421a9691222603c205ec01b017e035c021856f00260044003833102da099c6ce878d0192048405e982b11e6394a064c6690722001c37885d90bb6177c1ac90e11c421b14ac98d3323f2382a05fc01300220324a91808b017d032600380430026006c00886f10cd217642ed85df0ade00bc9df810d066a05b4c158dc31b3a1e3405e835921c205246d840bd80ca0ff437885db0bba143c09085b727e21182021c04301772284008402b822a00aa021c0110026006c02195230ac20584a91808ba8fa5bba021c0110026006c00385d90bbe035c19d9277277e15846cc828b1b3a1e342b78a05064a2fc402185b50b6253d407887b48027004460a8011000e008400d8013065e022c28798ef0d9e001c03283fd0bb253ec2e88af68117006c330865b0116001c008801300361bc433485db0bbe15bc06b8d9d20460abc18e82a708d9004e2b78012817304545f8802b88b6270a009c013002200ac12e8115000e1bc4330866717e216448b59883136a14c42a94013802200ac12e801b002615bc05ac06507fa19a48118dff05063772009c56f00360044c77800700420c7405c802b04ba642c191828b107e38ac05e806500822fc441c815502d205d400989ab046636cc3cf402b8036198432d802b01171d74368402b800e006c33086690cb600ac2b786d11b3a408a015c01b002263bc00386610cd2196c14582af0ade2fc4a7a86d132161e342da85b100561ed200dc011000e037a008c0110de2006c0b58117033d006e045801101920384a918593000e17642ed819f0a1e20fc70f819703e220dc06e80b531e2033c00d9143017601e45398abd15762ae437e91ed0cea187ca304079819e63c40f88065008200bc6dd8d2700f1067e064854881c3198432d875d0da5032604580c90cb6435a064c0070de2198432d875d0dae03247028dc328820d4a045c0110de2022c0b580e1022f044c95d89892456045a070c0e10a91045e0ed835481c3022c028c0070575006e334865b0586019402083fd0bb23514070826d0036034c92a8051319102fe2b7802e816b0cc4053c6690cb60afc03283fd0bb209fa045c0071b86029c00886691b3a0e2c05f80b5014e370c0038d9d00221bc40458ed0817f19a41c5865b06620afc05ac6c51b61029e6e180110ade001c3348d9d2046001c19783330de219a432d82c1011702fc1aa401197e200447e680a68023004405a865b2a46198414786d5038a022a05ac0110eba))) (q (ReplayFast.packedGroup 6 0x322c35082c90f0e19fc28b949318960ee467789a913c62b14217820115ae411c0e6848e8a2f0b2429e968d0a2e312a29ec715297a0064562451786ee14c44ae8517076626a228bcc8b181a0ee44ae897f072a331c28b8e131999145e4ae8395237e145c5ab45319896332c2988cc5181a322c338839b11d21512298cccb181a312c298853d1996332437a8c8b18960ee429f91a3177514fe9a7853f0c62331a29fccc90dfe1a5c5628ccb1896322c5548b5701c6150440f82bd0a7d14f66658c4b0a623324645839b181a26a49a7861d0c62331c37f86970a7a0d6c9738ac50a822d5c0bd85d30a8b06d466645419996312c64580e3103e008429fca1f2616333229ec6f507360ee445d87248a63303431c8531199a2f749a78bba8a63274c2fa452f991614bc56283a307322eecb7c8c4a8a5f06b46458a1707760efc62596eb1819028698e80a101e5145e60691c70b2616c465d87e9158914265628cc32972333402e8771091633246638ccb103e1bf43498a1f1915140634f926518e21b4a15dca8915222a1c87182bb15320e6c28088c125a64a5c5458a930a0b2f0ca274501950e0aec54c839b036a2a6c1de8a91218a443c8c09399152a165c2cd8a8f0b7a2a3215dca87036a2a6c1de8a9100ca2a3c38285970eda234c86e82bb1516163cac78a6f30ba4cba15dd523036a2a6c5488065151e1c1454383bd0b2e1db446c879911a6437446a887d10d6438c5379471265e0e5c33d817906f65f34376867f151a11d402e8a970a9e486c294861d082a0aec27891030b9113e6914851889d30fb4418882f21ba43147ba42bd89d2076c0ea84f900920beca6093fb140a1a0c280931704d205c4915959902260af493182290ee256d2280cc310a090bee4f584e8809314bc2748509186214049d484f9039e164c2d985af01c641d428b82fb066241dc45880488a5f13a40ed81cf071a528c362450989d24ea427c81db039e0e340ea85090d8a145c0b5914b05f63da48348f4b20ba2074820451789f213a40e782fb1481142627481cf20e91416a9d83368a0313a427c84fb80ca502227cc4e909db076c0ea944c89d3017400c44e58cf21d4a053c0a70b4a169c5e344e3816a2ba43808b02896b500c55d44b38aea19742bb8123266227ca258c27d24b900e675e803881671bd4a4740a581660292257c45f25c251ba128c251204112b64d79663006d12ae854828324ea4862252c39b11d10286050815c885f1a8421797e2892f0e543b044879a06340223fc033300111e625f81ec85eb4b2417a81c288ef1c340aa447380ea24fa238d88d1929118608492dc800f001c4ef4449800e1ada21cc007183110be0038e508857001c72c4001800e0002209c0070a11003e003800e8033001c00c43ff800e5e421fec00707fd0fe60038c1c87d3001c637409b800e026a16dc00705b50f9600392708757001c4f34383800e31f21bfc0070d090dd6003872c86cf001c76b4365800e45ca1b1c00723890d86003918886b3001ca544353800e602a1a8c0071af10d1e003917c8647001c8094319800e5d8a15cc00705710ade00382b6862b001cafb41c3800e070a171c00705c50c460039426861f001c24b430d800e1b9a185c0072bd5002e003800a85fb001c99542eb800e3142076c00701d90b9e003941885bb001cbf042c5800e1eca161c00721e90afe00384708577001c9d642b5800e46da153c0070ca50a760039728851f001c8934283800e5aa213fc007234109b6003916684bb001c962424b800e594a11cc00712cd08ce00395b2845f001cacb422b800e0b7210cc0072b4507c600393ce83db001c36d41eb800e14fa0e3c0072879071600394308373001c9b041b5800e43a20cfc0070d69065e00387f08327001c8a64185800e44920b6c0070a5d05a6003913882c3001c4b8415d800e19b20aac0070de502be48580ae829308942f541379762457c3a54133a3da1c1457141178cbe199436840e188323fba06fc007267d0376349861f2915035e33e86d4819f1bfc1ae86270e49032606483a72ded032658583a916a102ce3b69373271a02ca052c0a50ed902fe0038734817b395479b84831e6502ee0038107224502e6b839000816f356483c40b58dfa504a059c7051841029e58885a1161d029637e870516dd022e04580a50372070475d40a581163d740da8ece81173f5c7728f5680f301dc87683c9153901de52d83bd14b101d600395ca80cb001c87c405d800e49e202dc5a70b4a2b42028c3c1078e2a72027c59305cd012e2cb90ae80871a6c4ab40418b3e4522008c485002100be1cd97f080370a7493e40138096364a008c0ff09f1002621e83aa800f001c0048076800f0024003806507fa17642ed85df002201c402b8059045e36f49eb8dc1143228ac89f822b2a46186451f4011801201941fe8011003612ca008c0090086004405b800700ca199c0098d3d090e00bc0d18db1004215d200dc0090fd900460088dc080270024a734011800e004400480b700261f7c00d90eb3035004e6e08011008209942ec80070bb6117cada8065008636e42408ba70cd2196c0098b81058229d45de85c3066a00846df4043801236f2020c0071c5900be91c80071599004e00491e900ca0ff47f386612fca502c086801b2ce500463f9800980220024036922b246d) (q (ReplayFast.packedGroup 6 0x414482483f317d1050e06a851f058a3d14292904d0bb24fec0a1831682fb3b6425b84d110ce3c4c8284143806a08f4218414188a63264308875081ab011482c81cf1eca076476c8091058a3d1408f81db208e06b40a0905500f61f543de814320a23c4cb0295ad2aae0354826902d059212dc0be819519ee050c36c419588a6109482d87172af240620bec04520b2073c7b281ad058a3d1408f814120aa01ec3e8814320a233a40ec8ed90faa1ef40488f1301aa13cc25b9605209a1ea42b493fb2092415421683f10531050e0229059035a073c7b28141032a41520a0c04520b2073c0ed904703b23b642ec81ad02e613040a081130112387481682f705a2462c4bd4141835a011482c81cf03b213047b281db058a3d142ec90510282016429695ef09b63a1c0a19049090604dc3958963258e0e4c81186c52081050e29685690a221eec88b8f168283011482c81d920a23c4c1628f45039e3b640d6904d19ae12e421d87fb0ac101161628f450bb206b4022905502e605047b2811f02fa3b640298105140e27dc0449051209a115c29390492b8620f43ec814282fb05047b2804520aa05cc1628f450bb2121428f8527209a016422889f72bde03d408980e320a2170c2ca905702fa143c2474485819605040229055035a1214260c45b08ae114466b4485858a3d140a08f65008a41540b985d9035a121404495ef2cbe03d47439051097a219cb0187bb20ae1f4c45785d0890b05041628f451eca047c0d6805900da413426084850faa176c915903c890b1ef442695cf2c0a1ffc74390510a9241220a0c04520aa05cc1628f450bb2072c76c814120a212f42908f170a1e415c28884850b86412407184410a3e157400895951d0e413402c95988a43072c76c814120a212f4789804520aa0b147a285d9035a055c08d8d6b209a016422895ef1d0e4fb4ae74141839a411c0e58ed9008a41540b98593058a3d142ec811308b627dc70e8089209a40b417b852705a23e244bd4045858a3d140d685230aae3d940e581cd1db205040b581711e2e22bc02287d520a21ef429085471d0d14862ec81ad12f20b240024141a7f627ac2ab8f65058a3d14291815b009a17642908141040e56646f880f51d0e414401d8c068aaf0b147a28523035a155c8288195858a3d1408f807b0fa21f140bc93fb1be206542b245578a461714674414180d20b147a2852302b606b429081410fb221a46f893f30aad14860e6904703963b641628f450a46152c2c985d91e2e046c0229051022614840448e1d0a5e40b417b82d112f5176e1628f45035a267225cd04d1abe12e40ec90588bb353047d5454997a21a8c2a445d18a1e3c5a0cacf651e2e0654247800720ad148678b843708b611542279055209241340af83f30982148420d85bb90921f1409742c58ace3b640b28201040e0b1478b81c91eca075482c81ad01ea042c0898e87091e414425e8d212ba6219c82b90490f7614343e3905502be50422b3c1651b9912560e88310858b002c7b2812102ca159c82b850f0a26415418882c5209206b40e8905908863b641038df10216414474384bd0906171424a45678242059403282c50622038c6f890590b86414227ec4fd01a9121623e84850acd16de12b87b88b431ebc43885568ad3557497e8ed91e2612dcad34567b01e3a1a0dcd5c50372566a2b2d4171e2d158e26892fc8ac3144478b455f80ca038a2aac11d2aed154e26b80ec8a93043c24d82c28a8f0214003854720ad001ea988e1f1c4e1a0c0034547825215fc2a58518899b046c26696648a8b162cc0743678cfe0ad2119cacd04660194664423399220ef438285970eda234c86e877119b61a4c1198cdf2a4616345e091e119560084c2342338b0a287a086c68108d61a8c94e823306ce52ba063c10d018d15061d0839b11e914fe1e383b9158111a635886ab0c15119e2689642865309cc1de86fd22ca4f84469846908ce4374997837b06520cac3c9453d83be0c42298c0210af914be02a92ae8a135d1c19a442f898e216c8ba41a5a1ca2b1a0bdc3bf234504de09b805d199104de6458cc3158a0694666817b085e2d5c2cf8bb111a61e5c09b8d4f1996207c3a541379916330c6668b570b3e15fc09b858d199510be0d28ccd02f61bf46458ac50a1210bc1d796e9181a0f04be288db0f36430c63c8bba885f15fc56286fd085d14266618d4f103e333437e8c8b085f332c37a93ab2f7230320d2c1a52c8a08045ab842f19861c745628019200e167495c8cba885f2b14b228b570402322c284852f199610bc8bb8c0c8a5f1c749ad802128e5142638e85090d4200648c9971d0a611426217875d181a0f6429741a599862b142bf97dd103d05ee6618c8b0e3a312c5628399077a05ec2bf881f23c2563c3b880211776331c2bb8273230205e4b8d417b9916330c5628c4b0dfa0e64284853d0a7e2d5c4de8c4102f61f842a581a50b1a1fd229fc399077a150429f83d718191506b868fda8a7f0ef41cc869b04ea4f948619523177514f66258c8b077a1c743b28cc3199614c43c688bd1fb60f5c5ab45099916312c37e82010a7a332c50f86990a1114f61008cc30a7a3dcc284c509197514f6645871d0a96163428a851923c237c40b58201075e2b14103848b189600840828cbb25fa0ef42bb81cd0c2d145e0e696fa885f) (ReplayFast.packedGroup 6 0x1bc036856f040e11ae029805508d5123606d8863122111ae415982911c5103e037806d040e0dbc012802300a60154b6d914111c50dbe037806d040e0dbc471818930510dbe06d891100a601540d6891b105658ec16bc0db122201b402c805300e615c42b7858f1046240c47d88ff040b142c2798e1881b723d423589171206036c3a7805900ae014c02a89eb040a238c2cf90bd0f1a3cf47c88fef12a6247c484890128ae149439c80b8840b27ac235891701b6014c02a848503e65b6c4848179076e1c0c349916511a6062486e879726fe23c206dc0db00de01b410289010b5e07fa102c0db00de01b428f81ff0b66081447f40db81b6238c2d988ff0b5e081648089030b2611ac48b8485121247b446b885b116e23ec8eb944902f223c401788f481b7016402b80db06de242206dc46b122e240c2c9874f00a601548f688d30f2e036c41582d71eda23ec1028581270e0e542a093b511e10b5e1db890308d6245c3498703035a0b5c2bf856d081e23c450f88f4881f11ac48b857f2772241c33e88ff0b2647b446b885b056a0aec87991d711f50b5e87b821281b7240c2c9846b122e47b4469879711ae216c4058693035a00940118053031e15cc2b7802909e2123447f821305d60aec06883cb081e036c26486550d920d9416b83890c023b8a246c27f1eda239447d8581113623d2242c05900ae0dbe34f836e88d71214985846a890b16d4235c977120201bc036820712061a9c484805900a60154471859906fa23fc20c8f351d8e3fcc7f781bb0eee3f3a228c699146110ce33c88e905750636873818d031611d42d586a30cfa057417e8905050a109c256909b22d910c6756843107420e9c6214431996a0e6464140c5821e0312217c46b0d1e0572212c4ef00a6354220fc6a1051d103e2d3869901a210ba1d8c59f201d0ea641288d71ee90e762cf82d48727150cc278514846b10fc3008235083d084e109802886cf163459d836701c60e4c2d792de87270d9c3ae80e3120625521b3c78b05ed0c5e0f882e7016d0bdea91858d2fba00342c682f70aea11d41b38ad315e6169c16a84c311a6437496f83af062d0d9e17b82010b1a15d423a92d52fca0d9c2598155310a1c6c9104367801a0bdc2c685750cc64b54bf29193040216342ba84750aee0904bef959d05fe12cc95b90ba85ef0bdc2c9800d0b1a0b54bee8ab715e60f0c9c688d321ba353c18bcaf3001a2adc1e18a7b0b1a2a94997806502f21ba217bc02129450b468fe87528483163427c9848801b00340da8b7c833b1c240aa400d801a090450a86830eca01945b582d104f609fc2158b6516922dec53183a722d2234c3cb819d25aa4e1c5ac42d1942a2dec3b28a63166e0e845a485fd146a2dd4338885f094a44c2120c00d2a46090459b876514c62dec1d082d1118243142fe91810ee22dda168c2d516f6432c94b8b5921ca2dd2120c68904810b1621c967284832dd416a86fd14c62d24b8a8b252f8a234c3cb824116f616341d842418ce20e9cac8400d9626003459b805d05aa09045bd82c516ea0b445928a6307521bd44858b770d26103c0328b6a85a32c4c4048b48858b2c4c531824116f60ea416a86f50eca139446488970cf2003459b89350cfa0b14592869b2c42164ca5292210d46433c23a815d02aa241438c83fb16ed0b160068b370cfa243c15a424185aa003459b8b13169209041628b25121e0d9a162c6fd14c65f1446b988b100e5d945ac4241801a2cdc5a48b1314c60e8c37e8b750cea09045928271060e5f1486488d706b60ebc149c8070a1109060068929166d067696a8b5e801b00340ce8377052609042464293801a06745bd837716261d945a48a31203a1a4c3198b7684830034589819d16f619e4531839d16ea450c37c93c3252a0edc8c18b76801b2c4c0ce8b7b0cf2298c1bb82d5001a2d7c37a87650ee22ddc2fe9184847b080400c400d8eca06741bb901d14c6475c96a858b070600642098065001906765318a15033a08dea3e802125a9067650a867f14c62c4c1ce827306ee1d945ac867b0b1a435c2fe80210aea5f3423a8b64832b17d497d417d81c6298a0a1c8130259036e4f58ed281ab0a4c0ce8be6806b3eac01a8200808b182426f940c806b3eac0d682c51e8a011482c81cf03b2076c7b28ed9208e047c01a902d05a203543dd87d30ffa2674aa78245207a3c5c198901881ab06b41628f45008a41640ec81cf1eca076c82380d5006a40b40a1905502e63b6416882f70a3e02442ec955712f2036c07a8f131d0e27dc828904d08b656fc20c95ef252a261a0a1ced905a2147c0ad8525113241343eb87d50ff21ef4aab80611e2608dc82885ff2d1500d60a18035047a415201ac143006a035428f82c51e8a011482c81cf1eca047c0ec81ad02b61494826823f027610cc3ea87bd02f9050e01a82c901aa0b147a2804520b2073c7b2811f03b23b640d6814320aa056c292904d089e414478995f0828702049554035808a41640ed904703b23b640e78f650bb2050c82a8035048217fc11e845b08ae11440ca423d82e6035428f804520b2076c1628392806b050c82a817301aa147c1628f45008a41640e78f65023e076476c81db009a06b401a8209041a406401f823d0846413418b8393a89a15aa18bc09108b6115c82890492c0a0fcc9714195a09a))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c1e88a5d0cf6296c0da8a6d065229641d7892912ba019415d84e32f8a0c1c13890c911ae0d6c1494329836a29b4194869306f90ca614583d114ba19ec0da8a6d14b6237c470832907450f460da8a6d0bce00342c8886300ca29842cb985d23fd00be52d802f14aa26041d1c05d14d100be52d802f14ba19dc1d18a592e16160400643a3805e29743448a650bf600321bec77114cd0dce534847714c100be52d81b514da4b542c991d702f200bc52c83730a0a29921b9c1b514b61be49868a5504fe063603285be817f175405f92ac801f003c0c64195801e065217dc00f09610bae00784ac8057003c01542df801e347a0d4c00f03510a260078ff68427003c1b940e7801e039a103c00f0a0d0816007913a83f7003c6a84147801e241206dc00f106502e6007880c8113003c4fd4073801e27c2038c00f318901be00785f480db003c4ed4059801e276202bc00f2b31015600788a4806f003c01b4053801e0222014d49110061dcc0aa40278b8e3b22012c5510b95008e243906a801f27ac0378023001e15fc2ba8029004e01bc011800f0b0e161423789d68047016402986a308ea13ba007c02300de003c02c805500ae465c012405780e601b4037802325aa142c00780570172009c3a7805900a601c406d878d1ab5036e0bc8029125a27e40c496db0dea265c1db8651126d01c6036807300de008c96a850b123e0b5c48c800f00b2254c011805702f224b44fa818923da01c4469402585be0b5a011c06f001e015c036805300aa5c042b88823004a4bfc0368073004639cc289858b0a16246403680730a1600a4029805513a202c47678fe510c221d2012c59f0b4e27b2011c029004a008c0d6818f00a601543f58385231d01c601380290f2e4ecc98f8071133e28d44a740718f2e43741d0945326d61d52037c4b90051003e02b80b9004e00a403680250046289c2c280db01862794007818f00de15bc1098e7104fe02c44b6406f8172289c014806f00e201b4039800f1292015c06d89e5004e161402c805300aa07ecb80400f8172036c4f28a2700ae01b402c805300e6003c0a381fb8ae2208c1028a00828f003cb6d83b70172015c0c489b10052009c06d89e50cee008c03680c3144e16140bc874f081e292c37a92cd132212347f18146801f02e406d89e50052009c513858500ae01b402c805500e615bc00785af0b66254c5088a010a160f6452140db81b602e47b68a010052009c513858500b211bc2c5961b142216544e688d1200e3fb4010841912a6290a06dc0b91eda28040148027144e161402b806f00da0094011805300e201cc0c7894908de1674175899101a23b3c2b78ecc80af00a4029805500ae0a240f940578052014c02a80db00ba07ec029805724da02e4013802900de01b40388073129224744a089251cba161400640db8052014c02a840f01b607ee0078a0281b7121405c802700de01b40388073129224f44908941001a00a41d086930e0601bc036807100e616149ca88c1218a47b48b281fb078e247205cc2fb00de01b410396810a5e471c353805900a6015405c81f31406036c006893d1282153c493837d125902e6b40852f238e0164029837d01720b5c9858941126224b42a7859520010b5e071800c8173009401181ad07a2063a013c05300aa009c4f582fb0982251416b91c72d0225dc23580b885af00a4260805513d6014c17d8027128a280c0128023031e2724510805914a601042cf90bd070a3fbc7e4878d0746254c48f8969141a09fc16b44c185f600a44f580271392014c02a96db03e605e42608a53079e12141eb840f135a28fc4c68a4707321bfc2e944c1a6160bee17d802889730154144c40f001d009e012944b0046009c0c7806d00de07f42c6806510c600a4037805500e6003c17b856b09720882013c58d00ca00a44f588630cfe1d8c01096db0046563c3af944b00de009c039856b01c60884260836507ae0a22264c6a102b91306036807308ea11bc28540db80a6015406d44b980da01cc9a2975b0a1512ce032956a891f44343b4448d84ee0c7435292b285af0b5c4fe446b944228342a78a4687a31c541e89244848b501c12243d9883213cc84c436f8dfa3102193c1f106690b5e20c8a3e81b707cc5018930805301bc036820700520b5c06d895d12210b5e47a836f01b62444036805300aa01c41ec88f1079e0f3447182bb05ae23942358327060e37f42b78d4e85af0f64478802901b6244413d839105ae563a1ecc8f507b20e5c47280db2a4624421ecc37700520dbc06d8911004a008c0298055091a245c1ed83d911c6063cb82846b0eee4dea246c90d06ee00a41b780db12220094011848d11da0f5c0c79074891b1bf401480db1222174c0bc9074805323d41b783b701b624441ca8029091a23c41ed83d7122e0aec34d827527ca0ecc39188e4891b0f3c1b7402986de0094011911b005111ae47288f500da014c02a807105760c9c183902a805300a4486840f80ae0154387836d06ad00a602a88e300a6280c1b78029122e1ddc700402981b62444471805500a6280c2c9836f076e1d949c68e0111b21d743cc80651202240c014854f31290dbe207836f11e201bc02c8025004601cc47a848f091a243448189eb08d6063c2da85af0b66245c480856b11fe0ef42a7877121061064484448f881e) (q (ReplayFast.packedGroup 6 0x46b48ea818b0e1e0222252c1a500522a920d2cab7073e06d4579869b094a28c4338867714f60694575417d80ca05f2256c6f500ba0b5224bd3fd2f45088680181e7044110ce2d385a315d10fd6c29851487cf165c071439f86ce2bc21cbc54f0dea1c0438e851f072e0e541cf88c710fa486c1f38771304d0f9e2a787010a3e0e5c1ca839f118e21f437a921b0c3a1d3c9a783b507ce4b3c56743e78a9e147c3808397072a0e7c46587990b0211ac56e88e70a6600b21cfc71d268e4a5c56792fb15f50e5e3a7871d0f1a2b0437a8397308a0e94542827b073e1c9c4598797268e2b3c34792d5289210aa1cfc27b2df65be4560835b07ce0cdc8ce80350a7a0ab48d896eb2cde00b4100842b21790e5e3a7871d0f1a41dca048fca84db06b42cc83bb04023efc7e487771f9508fe06781b515d1033e02e80b5047e29e4067867f15460fd455a83bd072e0e7c56f847521ae1d7413682bb0af605e4997882911b646043b68ae30b3e10a4016426d87ea11d405a85d30af209b21cfd499019d08fea9180cf873e08fc1538aa315ce2ad411f839f0576129433880ce873f08fc3408ae7154629e433c839f08661a9455a83b5146211443498ad115c613fc24b8635252a1b5416c828e892f2b9405a95912eda203c46384c115c108fe5738137092e2b8437c8aa3047e29e41cf84e51182443c86288c7095a0aec33b8ab5076a0ef4518918327322b8c3b39287101e2b94260c61d10f508fe09b84ad0576125c57086f90cee2a8c55a83bd0736460c94b8ae311924a1c407823f111e2b9430e898b042a6152256c677095a2a8a24bc6771546125c15d84ad894a2ad224bcaa3092e2ad433b83bd14620e6c53c976d15c6460c37a8a3515c9125e349976d15c50fd65688ab5092e02d4256813707ea12e61de8273072e5f5a256cab5077a1a648b288d321ba548c2c7846f14f25d0c2bd4497956a0ef433f84ad0f1625fc53c849715c6175c25c92c7026d12e61398ad10cf618bc56f426d84da0fd6a918a7884db1a6c05a8769156a236c3cd944b15460e5c391407184da01c2168d1ab0111033e8728ae081274a5c460910f2e5e231c43e88c9111e1be41dc867105a209d434b861f019e1b7c6fc96b301260fd43c744ad87662572243c127006d0f7618e82773005009e0138eca87a30c1c54240d78c72035a0d5c5830b9502a6b8e85ad0b6202a48bb81ab0f0e31820d5d17701520f442c981ab09e62174635854f0b9e221442d88b707b10f463c48787190506ae8bb80a918ea06ac071878505ed06ae3c283dd05ed02a6b8e81ab015216b463241abafe602a40d597cb166906ae8bb8789015231a49a388cb0f3216040d58cf318b102a6bbd91770f1212b42c0848709720e9c9c388cb0f3235349848c5f29720f4423a92b904023f2414180a8897312b42c0917709722a84a5c802d0b321e2462e8aaa897312b423584b1833a2aaa1e8c5b107a2317a256caa51276147c071848d84020064b8e4487a2ee121c3c48c42890f30f49a3858108d6232c61c879929722cbc2cc9308890b13cc45b910b0b910f462d885b507a2316a235c6f50a9e11aa1e8d34711961e6437a85810a9e0f44235c59524b10f462998b3280032fe40328bf7036a300c2cb83d117e6000460086f50ee2069c8f680af11a6187430f879717f64c34235400197f201945fb81b51806165c1e8871d2a4616345c691e1072a0aec00092d517ea5f942c1860280e71634039446ba69e2e32207d1ed07b31dc40d343d180ba2ffa1d1c37701062cb4194437d87be020c7ed437381062c7c194c08324b62d4a12cc25925010c8eb5c95e102a90b4e1ef8268858b059495d42b382120c8a149ccd105be5fd2057c59724364f1c8f640779f4e03f4739402f8cca197c0848192805b09c4535802f118243140da8a6d015e0aec34d807714ce1c0c016916480ef02bc15d827114d600bc46090c5036a29b403b863514d200b420b4077836a29b405782bb0d3601dc52a827114d600bc464880b2f6208b452d802d05a502be1498a67101e02bc1498a6704e229ac01788c1218a231c43e81b514da18d453486f50dfa4e341db96c0815f06d40578a6c852709c4535802f118243140da8a6d23da02be0328a610133165c006407784e229ac01788c1218a06d4536809914ce1c0c349807722c9026605782bb04e229ac01788c9111e08fc407976d0c3a2994b5982a7042a262a03bc1b514da026403b40af813229641388a6b005e230486281b514da0f1cbd9870505250266057809904f60eb4bfe42afae2a0aea057ca5b04e229ac01788c1218a06d453680af14ce1c0cbe2831d057502be0578a5b04e229ac01788c1218a06d4536802d2f8a105c38283728133296c13d809904e229ac01788c1218a06d4536832905765f1430282c505660abc15583912de244d452f859b00190b160da8a6d04e229ac19482bb005e2304862802d082e29a452d97c50c0a09ec341869f0c6a0b12194c1c7079a486204cc27114d600bc460910f218a06d4536832914b2296c04c9398865309c453581b514da00bc46090c506520aec9b78a5a865309c453581b514da00bc46090c523da242c533427184e2548c52a429380ca2982138c67f14b600340da8a6d04e20e541cb876312ba29642bf806514d224a453084e30576165cb3597c484e3) (ReplayFast.packedGroup 6 0x3f2c1008fcb0242023c08e85150a8a3a3c0058f4b20ee056c836851f039e072c83f8edf029603dc2e284bd02fd0486047906d023a41dc221800b1e963da4090907f0462047483b812120fe054c7e541218242061483841219ed2023c83683f300163d2c08f811d20ee110c0ad851f1f96054403d950b02fa1f443ea87d90f522134434829908061ffc2ac847d0c3e12dc279908120e6044cc0d411d82da3f2c08e8f6902423b7c08281cb2f010486287907d011e41b40909073090241fc28f84bd2b2a0ff483841219be23f2a08ec50f308d023e28885130016023c8758392811f047474790770a3e3f2c090819b02be023c6d28f68811f3f2c0058f4b02d6047c047807b0faa1ef495d8fcb02d607640ed8edf20d203dc4bc95ad059e40cc820811104b63874226845520e256ac839419b9f96003428981cf20fa3da40cc8046824341dc0058f4b035a066c0db8f69035e048476f41b78076002c7a5815b1f9601346d290731aee03fc577803503ae0934198902083373f2c0a88f691b4a057e2898e3e82a33f2c0058f4b035a06bcb2081051dbd04866e88fca823b41dc08e81510242147c7e5816b00163d2c0988f69039e22b20a8cfcb0a2605ac71f92bb0b722f42090cfcb021606b4b20411d9f96042c0b58437088e112c21e82af00a641cc84090710c6e119a048c56320d9002e7e5823520fe0544839811d001612f424a8ede80170474188811d00163da40a89073046a41fc048851f035a074476f80fb10ce1eec3e0884b105a16a483e851320da57640f59070823b048483b815120e608d483f8f1902be066c76f80fb097a06dc0d681c91ed2047443381fd9b061eea0dbc15120e608d483f819b1dbe12f40fe419b83363c6410c81b7048f42547b441fd824241dc78c815f02a241cc223816503fa4814082810b006a3b7c747824f20d20b3c9798253048e0b8c82e424f806a0cfc1a490331b120b34979419b8242024428f907702a241cc223823520fe171478c819b0aaa3da20cdc121046a054483b8f1902be41cc223907f0b8a024428f8165039200b44568e8f036e16840cd41b7839222d4b7586908337054483980ff024241dc0af803d088e08d483f85c50122147c75c8edf011a0704aee906920da0cfc0eb87a482a30b140a880908303135483840918122385c7b4812120ee08d483f818120e6171400681b70ace3b7a0c0c2c50123385c7b4812120ee08d40d681d11dbe02440c08f190336093c84a830f0af9093e78c811d20ee057c04881ad0fb604b20cdcf691e32047483e819b0fb659e20c0c23520fe048483b80e302a717140a5cdf120e5048688a8165046a385c090815303a2052c7dd8f1882973f347b4811d1dbe02448cc81ad20fe3a3c84a824e82430c8c70b8f6902963a3c04781211e32425408c823520fe06b40e881d303023b7c127c0f7008e08fc2ca84fc8297052c1464235af063f2a0ebd05d049e0b84810413d82b614948369081087e00ec026813d208208d43f388411076211441091070ffe17fc3008627096e40cc0eb806a846b0134840906d0a4a056c09e90410a9610fc11a882110da1564bf48c311f9508d609e9041087e00ec88387ff0bfe180430f8623096e40cc9c581d7aab603dc76f413d887e00ec07e82550f3e1e549c587a910421f9c30f910681d35714747803b09aa41c426b907f0a4e1364026811f036604f43ea82df20ba03a41f28035068603f483485b705661afc84040e9896e135483884d720fe149c08f81b3027a1f5442687ff20da1f5c3fc81d701d241a41a186cd2102095c21f82350836108481983f10bfe1c5c17e4343903a00d216fc2df00aa420401a8255217d0c06ae2959b0d1e124c150822f0456547a170d05d0492094c12b903320820b8484042fdac2e53ba171c34320650b861718135066d0ab615685ef23b90abe21e844320e20fdc83642979c465042109c175042615aa0d2c53702a905f6ac494250a4a441a06bc51f05ad032e170966e817732742d28cae81131c4cbae8574808f2adc0be839f01122a941dd81b515e6011c53d845114622b4c3498aed0b7a2b7c44f96d0808f05f40da8af3156e022455283bb073e480402382bb04ee0a9c1b18ac715a619dcb4186990b4e234cb10879705aa4a5c4d24089811202ec2d896f48177011c15d808908ea0bf433e8aeb156e0d9c13f97bb02fa0e7c57983c310be4a5c57688c10b7a4314b688ade81130e7c02382bb05020e0c56386770d4a2adc0be81ad06ce2b4c23281a5019606d457983c32d061a642d3808911ae234cbdd885b0f2e588494b84c705aa2bac278867d0176035a0d2c04705760a043528ab702fa06b41cf81a507aa5f1c949921906022b7c16a8a7b045a260446488970c0e242c57641a582fa2adc1cf8af307865a0c4698797011229ec256930c81130abc023c065034a2a94164817d035a2adc2528367008e1e345798adf0b4a0efc34d839f05aa1bd437e97a514f61a0c13d842b082e234c3cb827f25aa2b4c56380d121963bdc1ca96ba808f05f42528af3034a2a9455b81ad06ce0e7c23b8adf2da2234c3cb804715d64a5c044923304fe16fa023c39f02fa12945798ab708ee2b7cb6888d7100e0d9c51a804714f65eec10a829681130e7c0be84a515e62adc0d28aa508ee2b7cb6888d30f2e4a5c98f83950afe))) (q (ReplayFast.packedGroup 6 0x3e4a013c3e92ce208847d082cf004e3b32001d6712b3616fc001842a825f05540b6872f05fd04b68eb858b035a04b46f196712b366204204812f21d6092c001c00302a904be0d681b5031a4b52096d881081206d48eb846f25aa162c27f83650b7e051c209816d0a3104ae01483b48243165c98385ca823b456421381a882371c6c1fa4111a3ae51f40bc8395081503de38581548103020403f811302223682078c1cb040103b60f8833681d303c4351819281b715ec0f3857481af043c06d409f9c0200b203cc76500f1026e37b920a81231d941b9408f83ba1a42009c03b0025000e335800280f719746a44069a07e5bac6074045a632026a01ec4d9038600bc1174011845e547a005c2490416219444e40079f96001c07a800b1dbe03ec07b80f920e63a3c82086bd0586124c1bf400b800e018c047907700163d2c0088f19023600f418581c72b8a3da40d681d920fe080c03d87d10f8a59e483e849f20e61714098403d811e002c7a580111e3244dc1018201035a072c7b490950a75001e0058f4b00223c6408d8157025e023c83b800b1e96024429290710a3e01a400390730b8a41fc22380111e32055c01e804d0f92474c04f905d099a09241298257204240cc8209081041a184464c8045055a42e416c815c813f002c7a5804d00223c6401e8157011e41dc0039073088e1f248e987c30f9e024429290710a3e01a42e2907f1f9630c401a825521020544aa740079f9601a4003809f20e2113c047907700163d2c0088f190236055c089850b08fa024428f854d25fa10b483683f1080221143e6812e813f001c04f8edf011e41dc0058f4b00223c6408d8157009a10f44a1907f02a63f2c089812120da035c074847d082103a6089850b057a46a206bc08f20ee002c7a58525087a004478c811b02ae21bca19814308fa18a4c0d9080800f002c04790771e96001c8388525096e004478c80d71f96044c08d8157009a054c090906d0b761ffa003c4b7013e3b7c034808f20ee002c7a580111e32046c22784d120fe080cbc985c100f641f43ea87bd2b9e001c74740d780d2023c06b9076813f01a40479077013e41fc2e29073025603a421b843d030203b2074c08f20ee01a404f907f0b8a41cc09581090b8241f47e5800b04063d2c0088f190236055c01e804d025a12dc26a9071027a106c3ff83f120da115424c812129de03a43ca867d1ed21f3c08e807a827b002c7a580111e32046c0ab85ba825b004478c800b1e9658bc9f38f69212a06cc29d412b811e41dc04f800b04063d2c0088f19023606b403d87d10f8a5a6a090c4550259027e034808f20ee027c06bc54d0121027e04f9071024241cc7e581d923ee0414047907700163d2c29280111e32055c01e8f69212e3a3c06b812b08b242043bd815b03ad04ae06b80111e32002c7a5812d0236055c0268191025504b612181d702e2014a090c08f20ee002c7a584d71f9607649f385531d1e115422e813c813f3f2c09684e1020a57f40ec8a4d2fee137474793a71ed2027c090844f0aa50486034808f00163d2c0088f190236055c02690731c7e035c234815d094610142f685f3024204aa06bc00b1e96004478c815720da120c14b4069811e41dc0058f4b00d20244101852520e2035c096cfcb00223c64afe8a4d048d035e048808f0016080c7e58edf1e96052c06b809180163d2c0088f190236055c421813e80d301a40058f4b0022379c78c4069811e41dc0058f4b00223c6408d8157009a147c101852520e204b43e480692b4a5564048907280d3002c7a580111e32046c0ab812d0f9a21a404790770a4a41c4101851f00d2156c7e593a302be4174bf482530492114c820903309b6050416c844882bf06b40a8908102b709549de904082a3002c7a5845317b23b7c0a5c1bb288241a2047c0111e32002c7a5808f035a12a2047cfcb2baa023c83f814b20e6002c7a580111e32046c0ab8edf2f2612f47e58173115a3a3c0fe95ce811f056c7e58f6902a2052c83980111e3205cc0af808f1f9a42520afc00b1e96004478c811b02ae01340d681af03623b7c834954b1ade2ff418f8e8f212a138401a905d01fe41c4129888282b747dc7e5415185923f2c0a8800b1e96004478c811b02ae056c76f8201035a073c7b481fd2aad056e0ec95d482a305447e54153807a4cd20a8c14b20e603d407d978103b23b7a0a5d65f1f9504760d6800b1e9659fcb1788b509b241fc0e181bf20d1023e0088f1900164e8c7a540119f96052c0478fcb00163d2c0088f69023a03d40888105021600d476f8e8f035e054c83b815b088e057c25b84bb20e24bf483681510fa21f543d687bd05f2567c182955682a300447b4811d1f96041476f815320ee002c7a5815b02a1057e0058d631e95054e0088f691f960474082810b1c9e3a3c76f84f1011e002c7a585110a1e41b46b0907d2872066425b84bb058e41c41f895c882a3047c0d7813a82430944840411daa723f2a008cfcb23ee047483e8fcb011e05ac005907f0b860484008820316d607fc082979280233f2c09081511d1e41fc08e907d00163d2c288906d08820044aea8ede82a3042c97f4121823a41f483f85c3011e038a08ecfcb011e143c83b811d039e038c2e2907e823b143c005811d0ade080a08ecfcb0a2641b46cf8e8f0906023c2c58136811f) (q (ReplayFast.packedGroup 6 0x1b6404380c7014633441c894472922025c03280d51f5a033204bc0a719a20e4436c91f10d121a0cb63915d1d364c5c34f95ed012e1914ae0845303f503369198006810f021c03f80cd197d031e053801b018e143c05191f10aea029c0b786d902da579a066c05301720332063c0a700363344076838a8147029c00d86d926d21ccc0aa401b80ba043c00d850f021e006c0b79447014e028c0b680071fb2157410292328147028c087801b02de056c05382ff2bce15ac25f89f725c2046c0aa838b28161e9cc3780c71fb204ba063c3210ef216fa051c01b021e029c1c894350cd60a1c08b816f2bce0ff40af401b8036524404fc06501cd006e05394470036027c0f8838c813f027c0968006813f07c4b7c401b814e043c00d90a92df25bec19281e30a7a15bc0c48fad01d1006e0539447000e006c09683908037029c00383350286045408782810712045c00d80c71a3651d42f891bb02aa0e2409a81610a72503405193d3013d050e0539447071a04b6919812b8ade3eb208ac15b020e4eec25f838a821f524419d8337021e0e34b7d839102960a0406388a3067e3804096410f8676029c07696f907164364b878665022e006c0638859257e579c0738cfd0ade04aa074d0bd0019035619081a8814f05cc03281b50336029c08a815b032611e40bf8390814f066c0a1819d036a01940b98819014e5fd41c5839101aa0cc4b49961701d2001c01a90111f0639047f440e98a26039a06ac819067e2e7c0738007006a599c80890051e2a3cfc73b82550896013407e80d4814f06740cd81431032473c22e86bf01d2029c1988819000e00d401183e31e2a3b4c7ed833f1e7e505c3e487b1033239dc0878140833303e43ba40a7a39e1afc074819d0336050c40c826b08ba06d4032833b2d265ae405c8289021e16fc85e900f1162029c0cc4143a39e0674032801f028606bcb7581b1127e42f419f96b9066d06c608492f5005e0e420d7c113108e5a7419b4143803e01940da819d02e616fc35181a9071a0e4403a865f01da2b5c0a141a98ade080407340e9a4ea042415a80e8833b1b0c0da805d21ae1e320cdc1131be248ac19b419991622c720c9c11502b612fa0c8c38b067e058c19b4185acfe0274377854283034da4364910882ff15c4073417382e64e0c22d8173066e05f60ba80650ad505ce02e817180ca1f7a0b0c66b050e0a140fd415f826a14440fd415b84ce2de20a8c16f01cd052e13093ba82870e447008281005d05061b4836b00a504fe032823e827b0ed4003413180062b3a097c0472a7641ea090c4770e12039a044c0031506160453a401f8166067405980890b5a2d1c006821716a2007c95c8b45169e0e1c2358b43032a2d2c4ca812e811302cc10b8b51003e4ae45a291c725aa2d3c5a18089168e11ac00640898166022400fc0b3024228ec2d8801e824302cc350858d16a2162c5a1800d040200b45a28121169e006437a934708d623245a388550e265f1c8f183b71616200c597813107a62c82098d75d050504860ce80b2821b16342598576816701740868b510b1a19fc3b1812108ea02cc85a412180ca04845a1800d16a62d1402e8b4f070e25940164121821a2d4433f858d0ec6017405992d4821b01743a78121168604345a78b5325aa164c5a284c311a61e5c37a86fd0b16235443e986516964c7c0068585005904362c597170f1a0432090c05d169e1bd43a78b5308fa04c43518475001a1e342c08121168e16f43548b4d249a00b41008e7701622c2c13f8283065104c602e8b4f16a62d14428800c81670084016401f898a2d3c5a892d525722d0c006857f268e231c00f8065168d007e0988b4f0e02164c28f800d070e16542cb8b4516a64ae423a86ad1a264b54100857f16a22d0c37a93470cee231c059887d0c3a1c9c1ad801f1696026c097d1211699007e5a18b51005a19f487d84c90bee1434289826f042a04bc00f8fc5056e2c2a098cb4f0dea003443e921b0c3a04845a9851f070e04c45a192d50b164b3c23786810b622d2c98f809b11962d343cc977f0b924bf4b904131969e003428f838726464d1a090c51f070e00345a786f50e020482097c395066d020e04183a3168104b61e7802c82573eb4023411b8d02115c22f923082232e541a9406da5aa006400140399fa622347eb4027820e5bac97a4003807200b4023802723ae162cc40840900062a14bfc841f042e29e40a3812b14e61b141368a708007620420486810072009c8eb92d50b161d940368a7709fe5c5c875800280db00e496a8765096e063201cc02723ae05e496a859308de162c99b95692c3606245428a7714f229c4c40840900da0eac15d90ff02221b12013d1d708de162c0da8027258e00e408d961b2c3a06241da80e68237162c8eb9881008e009c01c811b0936589c203411b8b16378c0da92d5004e04b42df802d00721a0423791d712de04bc09183111b4a268c0b0869f023504be2c5851900734b542c58027025a06d401c816d0b7d04b60869716807362048eb851125aa56c420684090b1611bcb0d8bb500da0eac02e856b1e8205d40024027808e620420491d708de4b542c5812d005a586c5da961d03ca078403683ab0576009c01c8de3025e589201cc40d08de0d9410881550e5e5b542b540278d0211bc0138de3068e1b3c108820f0072) (ReplayFast.packedGroup 6 0x163400484650cfe435c99883b3155e2a143a682730cf6030c3b88ae915fe22dc2eb86950cad01e60da807881c300241d796bc80f3019c2c6952310c6478406a80650ee201e45f78bcd17ae2f145f5854f0b2a160c242407980121dc4032858d10c647840108577030605e4a9180d52fca15d433f933100f2019c05c81371982315c6708cdd131e153c609899501de336205cc3950042160c05885f91ce24fec51e915711521714751407981be085c0338c9b192a13cc2c1858d2a4611c4bf28e9f147a39c2004ca1501be0024033820105ee03a42c6821723c201e401081550172160c03287190ce6322409b80e1191d01e610b810d02f216340748009003e019403c40e985ee002400f80670b3216740328c9681bf163cb62958f28fa035696a80210005031e2df85748123314c036c23319c1002610b806d00ca0022027c59d21e1002602e94990f0e0bdc1008091009e019c3128fd7001204342c692d525be548c0aa83852fca0d041a5834d13e609043398fb91afa24cc09182ff12c2147419c93391e22620c5f28e29078a3fe2059c6252441024610b809100ce063496f4091875e2854033809116d200b40068b890766019458e8b730b2a153c11b895916c102461ca802d04020034027806701661a642cd876f11b61e6c1f5835b0122008423f900f1fae1d741ef900700ca58ac2c18575086a11bc7f7813708322d6a059c00d005a013c0338a1516ce019437e85cd16c61db42a788d9046e1e640d58b5481231e2c80792ad0b7d013e0da804f00db019c0c64063805a0efc15d404fa5be013c1db8063075e020a031d0b70f02198ca5d404fadb20edc033971d00c601b41d9877104e20194100847f086a42d432e866b0cc611bc23d823b063200dc0869311048204d417f933925ba620c2e6804f16d1018e2c6806280db5b64033877100ca080423f82f7086a18940368fef01220eec63181a7083231b2048c8ab194901b610083c30792069c61c80e11875019e2c68d1325ae16cc87580670166164c086817900da01e66a7958f047e2b0454e8a7300f21c143b6827311a64374994839523c101b602e802123c1019e2458d13021a563c4318d130916080423a8d4f0cfe1a8c2ba801923c20e5417b90eb09c600b4876859302ba09bcb14817906a604442098119024a01b465885190a3a0c642a582ff04263a1419c8d870be202442e784f131560b6c11582d91e0e019c7038e331b0a054a048d0ed110221fc86e90c52f1a1db455740838122020a062c0df2df102ee05d85990b3e3292061c5af130a01ca060c711034d02e62c68939216902a64858aba812b56d40f7864480ef2c1cb758b0880c7243c2ba4061a5da3b141c28ec280bf1b1409e4045a01e06fc79f403f83e643f412e401781520002008d641066d002e18883388013002406680770636002c155959a801701dc00480cd012a0c6c0608335008a00260048f9100ee03d405c8fa701f23b3c04a800b018a0184489400b81723e9c07c8ecf00123e4403b95c5092613fc0e2951e8013002476780f901723e9a004c009002e515c03b809506e21a9403b8095002e0024a2b83710bfe44440dc400980ee017c06180091f7200fca8f84cf00223e9c031828b05720fe40058f8080c7547c267809506e2391a01fc0c300ee025407a8063018601dc33581b880130024008c30100ed002603b8095045a005c07a8fa700223f5c063951f2a960dc40f184b7035a07a47f78f5d1e7a047c004900102ea281c131803f1f01031e0618077012a03d4177806280233e9c03b8095045a005c1db803f1f02098c00898512382585471a4011812a44cca8f83710022133c1528e46818701dc32c86650d4a004203bc0771ce603fc7fc80b98d9e403a030c09505e60bb41a84017802e01847d3807701f2566c767401781aa005c76780f90d9a3e9a00bc28b01aa117402f80f500c201dc04a80c32a3e136426782b907f23e047e480e9002e031c05c8f112a62068480340e99f4e097c1358f911f72002e0a6800a818f018403b80d50186547c26c84cf07f202541b88fef2a9606b4145845d01ea040c0638f3d002e2f2405c90011c6e3c4200bc06100ee0354061951f09b2133c15c83f9051612dc7c0809506e23fbc7e480171f4e017c8978fb881870354030807704ee030c249819e8187018403b80f5297d018e0cb80c280c31b3406a401780c6018440a881710421fbc10d93c10412005c7c8841d0bfe493a06ac31b0d96403a063cfc900be03d40f48a5102ce058c7eb8f5d1f723c441f08378807f03e4767830300ee025418d803f2bf63f9201fcf9101f23b3c1818077007e031c145959a818f4034122821c807f40342f184451f22093418182c9059a3b3c063821d0fee21dc31585ff28ae0c4c18d8f91059600fc7eb40c78522031c739403f9f22085401f8326818f0a2c18182c9059a3b3ca8f8d41273d00fe80685e3088a00fc197821f1e221fbc9e4815705ce3cf2022c0451ff203fc7394045808a0334a8f86a3018d03367fc80fb1d9d031e022831b01ea3fe407d8ecf2a3e0254b8482a1085e030a022c31b01ea3fe407d80ff1d9e39cc174831d0089028e089819f08ea606a04bd8010afa11ec01b408789da0802042c5852612230c3a5401b814e031c043807d010a006c6688191028205da043c0a70036)))) (q (q (ReplayFast.packedGroup 6 0xccc1148afb035245ea035c15b006a2b0403583ad150a0c1c15d8281271e059c078921680d7056c560810d000e0e94542806b04010046560810d074a2a140af839502b6006c19293bd002106a630e98270d3e60ba0d0cb03021a1bd48728689269e2b3c0af861d2196231c43e921b008d03b6a64805e81ab1a94341831d215212ac06a815480df06c40768c3700de315c0d08b3100ca04dcb6888d30f2e06a46279297072a311c1ec41a9836630dc076806f18ae06845988065026e5b444698797261a2e740d7934e834301940d0806f0356315a0d0cc3701da06840d9806f18ae06a438286fd026e122462941b381da1bd40d8c05d18a506a6076806f18ae30dc0d4876911a61e5c94b8c4f261a2e740d88a3518a506c6032934f026e06be30e8631034e01bc62b80ed0dea02bc62641ab87ce04da0d4c06f18ae1a6434d869318921b9400041a1874e2a7a037cc3701da01bc62982dd026e06a45988c4d0b320682037cc4d00de313c51d8c490f1206a459882dd026e166438480ed0356161454f41aba63e232446588970f32172c2a587dd0cde1d020d4c065297231240768137237e314c6268595186e06860428a9e833b1614805419b8a2e5be20ccc05d02b500762e2801c832f056c0034193821a0e5c58141218e5e04820c8c1bd1d890636140931c809f013c023406780ce0e9c1cc812c81133d547e44009801202220c1c009243905fe004843081930024064417780122d7a0b9c0092f7505be004923282db0024868416980121cc20b3c0091fc5058e0048f4e82c300242f2415f80120fba0aec0091835056e004878c82a70024695415180120ed20a6c00916e1052e0048c2282870024595413d80122c0209dc0091a1904be0048b86825b0024635411f80122a0a08dc00915cd04660048aac822f002455f411580122bf2088c00915b5043e0048b8a821b0024582410380122cfa080c009170903fe0048d3081f7002466a40f9801230d207ac0091a2103be0048d2e81db002462a40e980122e5a070c0091635037e0048b7e819f002457c408d94fa07e2009c08d0025030e451802c817302dc0d68311062e0cda02dc05b08662b72027c1ad009d0256004822900ba1a0c0da80c3012a033c19b878d0172020442340b980121e3435280d70171033e11180950d4a06d433280c300ba0cc4b5c8269019e0f7c06bc0090f1a006a067c16b1b3e4814bfe40958012030c0da805d0d06025498d80a702d21e348f8801b1aee03b204ac009018606d4111822900ba1a0c3c68771019e0cdcb5c82d318ce0c74a6490a901aa117404a40d5807a0ac2067c009036a01743c680c306d6033c1ef808301aa5b1c9de8fda81ab375c7ed40cfad22532406b90a8818700240da8229044e017434183ad055208043c680c3305e1b5c22e87710c89030e35280b987be020c7ed407982d60542039c0090d8901aeb7c96fb075a073400d405f8012017a033c00918760e84651404987820f4201ec03d05e9002607480790012019c33f804901aa0ef450a90d7072a01ac010952325aa42d4c2480730cd6198cbae81790df6174c05c859709d21db418188d311b243743cc932f018603e45c883d72ee1030e5dc8bcb0a9e06aa05cc58d00d619fc86b8a1500424b54a9197e501d2019c0618065026e02e45e340c38cfe435c50a806b00424b5400480e901aa012403c83bd0b36469446c879901f2030c09b406b80d62854024807901aa03a41bb806700ca033c06f854f15b212e4a918a8081bf01ac33f90d7142a012403c80d501d2002403395230e0a0ef42cb876d11b61e6c46c879911aa21f44358395035a037c3768ba101c22b6425c8a8081c31bb4294852b06561b8c90d87270276173c12b87d509ee13cc47e87b881bf1dc4382876d11a643741d4804306f60aec137865504e61a941eb8a77099629fa035c04900f203a41bb8065019e037c2a7806a81bf01e40248a1501d203bc119406b8cfe435c1ca8a15009201e406a83bd01d20ddc3b2874f019e138c2cb876d11b2236c3cc879b0b96173c1f583ed0b12094c080887900ce01ac0778ac280d7285406a804901d201e43b284f501de01b447c88f706be01aa06aca150012030c33f90d70092035407080df01de2ac2070c0671565037e024867f21ae0354074807909e6119455a87710969035603380790eca03a491d83950b1a0084a9192d5216a6124bf284630cd6198cbae81790df6174c06a86990ed2235c46988d910aa43743cc80df026e2ea46028cab076e1dc42658c8e81bf160c8f190d51766153c5d640d59756322405885831d4d012607480670092512c61c8079142a310c5cc88d710aa19fc54e952321ae03545cd91e3186d0126a25804901d201e403380df15422a7c23284f301c2019406740e1a8060f6206fc58f0092563c001404981be03a403c80670092038446c879901f6312407a858330d6017462f40fb8092038446d879b11b21e6446b800901d219fc03c859b01f2019409b80fb0afe563c4318763173a00841ca8771216a1c8c0d384630cd6198c00083d7099503ee3b2986b00ba024207cc58330d10386033807901c203a431680f50b36103a07ac06518b1038634983d8809300240c483af01c25bec024407980f203a62af800880f301e410b80e9159e03bea91800281d301e410b806715ba) (q (ReplayFast.packedGroup 6 0x1160228fda80b305540da801100d6054402c8071078606d4100805b02f24d64057c70f02b5016e10086fb00b201c41e1801100b6475c2cf876d11a61e5c02e80af00121baa038c1550e1e004402c81b502aa08040358be1150a056c010900f0b3201945eb406b8e1e065a02dc065036a2f840088059179e5b444698797252e034c4be8bbd0e92011a02cc059036a2c7202cc765001a019402c8b0d163a004458885970ee22c5c8f688d30f2e4a5c4be80d280b32c74008867714662304862805900ca2c4438285972f8a47b45839287162d016658e8b1900b201945884059802219dc51988cb0f321604c354011874e036c02c868900b6004463c802d072a5bec0c582d10df605e4b7582bb04fe453c56a405b872a0e9c06d80590022016c63c802d2da2234c3cb931f00ca15fcb7d818b05a21c5463c868304fe01c433180c680230e54b7d818b05a21c5463c805d02b60044035801a80b7036c02c83a7072a5bec0c582d10e2a1bec63c802d26360edc344806515c21a0c13f807100b61a7c3b6870f15c6311c5724059874e036c1d2839500b203b467f802d040204640328a78823305cc1d283a7150a0e5428f870501ce152c0048c4081db05cc1d283a701b60164542857f02aa1bec032805d074e0e9453c859715021bd4983930880b30e5402c40db874e014200bc017047d03060da815a815f1d940ad80210761026e37b861f015d010e0b08130802f06d40288017022e2b0404d82bb00862f745394043836a014456080430b2e011a021c09b0576005c0288117036a2b043828b8311a61e5c46a887d01824c7c55c934f0c3a011c021921b146a2af2021c22900a2045c00b86e30dea010c55e839526cd03062bf805101360aec00b8117036a2b043828b8311aa21f429f851f008e160455890f721ca4b540bc91f71572436c1ca80e700ba1dc42a58abd1576187c30d409b80a206d402380c10136017455e40c180e602960a880788137045c153827715620d8c2358ab280db045c028c1b5008e019402e8051027a043437e806d2f8a235443e88d710161a6c0ad805f002e0ef411f8683013618749a780cf0c3e045438c85008137153c37e921b0e521b8c37b835b27ba033c1ca92e680db0aec028805d02b6017c00b810d077a04f485484f1027e165c2a7963127190146023805d0136014403682ba80a301740da815b00a203541eb868304ee0e0c07690a9053a613204dc1b501360aec0ad8051014a1dc407880bf8452319a052c1b501360aec0ad805107ae035204dc01707361bd4028828b00ca08fc3b8809b014a06849a781b30c3a209a052c39b30ce23a448a8afb01262bfa04dc39b25aa624c8eb859302f243fc69b8c7e80db005c1cd81b5160623a433b867100da624c57b407980ba065a028c16900ba05440da8196802f011c00b8051155e01e451d8aaa80f3005c0288aaf00f2284c037407980f2026c01685990a9e04649a385812645026e00b805129722aba03cc23f00a20b74557401780a22abc2588aa100a22abc08c8079153e11ac00b823f10ae1a84bc3802c80f32a8403c823f0a9e01445578195154e05544ca80c080f311bc0288aaf0b1658b2028c11900ba2aac37e8079154201444288a9e80f30174555811900f22a7c9a388c1218a026c2cf8597005a08fc4c2811c80f3017403c8aaa8137017455586fd0ed247b434d81a70576469c11f809b00f201ba04dc05d1556046437a934711d6231a03cc0790005014655086990b361da44698797023214145539297000601e4555846f25aa162c3b2828301360aec05f85bf01b658740288fda80f31bf408c86f5014a2354469887d0f2e01e494b9395154e15fcc324079814a0e5403c811921ca2a9c6239481034d02965cc8aa10e3a1d94153858b25aa224c875859314ae029204dd2d523ae1d941ca815b23ee04840aa407982321bd411f846f0a9e1bf43b283950e3a000c97d858b054e2a9c15d869b0c5a235443e872701360d6c0d3869f051e0cd419b82b9044e01e4103942881b32b9406c80e3027603640d481ab11ce33aa0d4c13b094e036209dc0d9027631a407183a1035e30840d488c10366343ca5c81b119d506ce13a83c70d361daa0d8c0d901c659140d5cd0f0b3606aa0d7c0d901c606bc0da81aa835f0364634813b01c616142c9971d1a1e166c67584291a121a4c3818a1f1941036616a8b6f027606dc61080d918d222f42468d0e81b32dbc0db8c2101b233ac2ce81af07aa070a0d7c1af11a606cc0d841b796de04ec0db88c1221e124463490c5296200a468741b7836e06a463441b7827616140db40d996de06e406c85932dc60e7468740d9837a06e406c8d0f03871c549ae802121b1036609d82d50b0a06e4140876506c606bc06c8bd2837b0f340dccb6f18d206e46798d0e837304ec45e82d4836704ec65083a715c906c63cb813b252e341497d8a37026d06be5b78d0f23da4dcc0d78d088357343c0d98c690356230486281b0836704ec2c281b311a61e5c0dbd31f276634143448bd28367343c0d8d1ed0ee234220d7c90b184106ae57281a9827616141d093b3263e4e1c5e98d0521ca04da085c085005903c6352868304ee42a421c83dc80d7056c035815f00be001c07881a90226042c6689802835348ac035815f02b6017c00380f12a720ce2078c10d065a) (ReplayFast.packedGroup 6 0x5c01c8087075a001a01cc0590013019400b8043008e013c03e80510b2e00e400480491502239c3248a768073013c33c80610dea2af400886f915ee011c02180510b2e019405a801711ce141456c8acd0b0200e2030c047008601442cb8065002e013c3b2815b016a5ee415d869b293606241ca80310036076cb5e40518086011c0278065002e01f405a8ab501b229e400886f50cf229244738ad0809f01945938016808706d45608051036a0184027804303324792030c0650afe01440da8001008e004457480a90b32016444d88cb0f324c2402e8b0280a306d4028918d008e2ba402e8192809f0144b8a8063057609ec0008011008e08041b18add009e03446a6806121ee2b3a054c0512e2a018c15d827b00020d8c56e80d1040216fc030805a814f00049b9876d23da0aec1e180a880b3016453940a582aa0d0419c40a1945a01f4b12409b80be059c00d409984ca2c52045c167070a42a41ef400d801a463a044c69f0da9016602c811e80eb019400b40719fca35f44a68fee80b715f403a8201011601c423a86630cba6004000805b1406071c84380a105e2022404c91b502b60dd4275409988f619ac32e815105825aac1998486811302248dd936500e5022e0008075214101c623a927500e101d623a847b0cc619ac000815500ea0d3c8f580f30402022a038c46f24f6000495d808b00ea280a006c00d00e23cc204ac0652b39021e03e831500fa0dd4bab4085a63e2ae203ec07d018a056a03ec07d0336080203fc6831b4101f61d6801a805b00b47dc405b816e07d4000402d82b201d479e401f8d7e00f2006c07103823ac2000c00d00b601fc0168001167a06d45a0801f00ca2cd42cb810a800301fc01681b51682000423b8b34800301f446090c5001a01fc00f85970e0a5f148f68001250e069a03ec05b001a01fc00f8011252e28dc59c946d00dd00b603e801f00b600b4042802908de003410088d10b0a06740ad836d0d0243dc1c283ff0d762542042c02900b6007c008807d005a05dc100800d11a20eb407093b111961f948f2815b08ee056c0aa8c1f0e5e05e4b92851880fb01940da807f00fa2cd400f800d005a016c5a08597010a017459e407d803e016c008802900fa0eb403c407d80b6007c008857f01c24ec4465879904020034016805d0032056c80780b308ea1d6409c8e7700fa02c45ae986b026d01f602d80110afe4ec446587e5005a01f45b0407f803e01fc070837700b60044016800d0402021c0038065036a0174010900f016611d48679035012a0d8406d814108260ce2043c15501071c54057407f836a007c02d828b06ee0044052407d9c76430202dc065005a016c46c8799029a043c02e812f0ee2040403e800d0136153c06f897d02ee172a02dc10f00ba04bc37e805b020601f48f6876902021a6c485814280b701f4087805d025e1bf402d407d829a0264087405b80b61db2001c00315610026004804680ef021c0104071837e0642034c36d030100ee37b80dc80731a648b84005800a096419c4031872a0e32017c2932ff9009e18881c7072a3744013802f016e020c05b8395020e0e3c0b1402f804e00bc08382e5223203aa017c1c7072a009c8dd8070804f0e5404e8123031e029c04e8123031e01a42878dd100620e540e38077007600e40138c81019206fc86c802e804f02740918395004e063a01dc09d0246063c1ca803b21b259ba01dc09d02460e5401d818e80ef01a404e8dd10a1e048c0c78395038e1e9c64081550e2a05bc02e815b1f5901a66e88395038e1a3404e8123031e15d423a96eb25d900c66e88311038e00c472a403b990205ba018c1c70622329c04e8123031e3cf41ca81a31e76143c2b88f3900620cc479492d50a260a5401d8f37017a17145de931b0f4e320201dc09d031e426c23086ef09b24364212833d261d00c618881c7194e068c79d850f1e72027409185710076063c79e8d9500d2426c23086ef0a260614140829d096e35cc79a92b11e66127421e81370ffe067c056882100621e52034c1a31e76143c79c8f3d1e6e171496a8513017a01da018c1c7194e451c0658d84805f552c01886af00fe042408380c301724bb4017838b00d2199403e402fa906320401780e906621fac7eb8f87158103a601787e3171e2edc1e58fd681871abc083954b010700bc00f4031806202e47eb954b003e020c0179483242100c6061954b25da268409180310fd6005a018c0310e36053c23640c3aa96023c05c8311018501f604e812503ba40fc175938500fa5bac52840db8d46140c2578fac81a702cc23a8014816702cc30940c780ca0db4a044077991a004407d407180e63acc2be4049823e0044539402f81b603b406d805101a6036c0638c9306ee5bac1c5931b0cca04647328f991e5e01240388077037606fc7618fc9031a00bc2708fc31f8210ec07e805901d103f607e829106123dec40083311e0901de03b82911ef60cc49d18f0480e30f0418383bf00e2043a024d6eb05760124167919303ca3b0a08cd31b2dd6034c06d80c7192600441f18e611e5604640d6811f052a4e8c7bb83311e01046600882bb07820efc087c1b5021d038602c80e081db0e3402840db81b6324c003836d02b6006444340db818e324c1f1806b0069034e1738c92818f3f6c649806b86b2030202dc3bd003d))) (q (q (ReplayFast.packedGroup 6 0x452c618801680271a0c009401baf7e015c00bc16b0009005634194c127f6272c0b2805d2296015c985819900273344880807e80130024007d19100220174010400980ba004400481b5001a056c010800f02e20d140a883330a26055437d8771026a019499980f10252162c00a807b0a6240240098e76802b1a0c14f86bd061a0d8c0f698d904ba11ec2b8803703e607dc1a496aa8027162c2bf800d02b600840a8828b072a01ecc018d230a6209f413c82fb0c3a1174322817903f60fc4121841509423ae400a8013201d005600a80f501fe054c07c80ef0a9e18fa00ac015002e32dc04889dd1a523214055950d0f1e495a00bc54f1dcd005665280d91a0e31b468580931849004e2cb80d9026e004c865974f1195004e0a585d3025900260da815b0022054400a800922aa005c0b6833920520a8c113822900fe004c029858b06c649ea00bc15b22aa05f2004c015036a056c00881510552060c19c9029005600247fe4015801a06d40ad8011004205441a28fad002a060c14f92830ae207b200ac011004200340da815b1f5a0d140a8801502da0ce4941900f044e3c54b968145035a014c032829b2476134c25481df1e7d00560da815b0022008419680f100ca01ec28d87710a62115490681f105ce061c0a080e52cba0232008c0112706005400f81b502b6006c00b800c803f004419b938327f6015400f915b0052056c149401f80220cdc1b5833b04c64fec02b805527060304017805e802f008c203812b1a0100560088337018e0cec1319383036a056c0cb8d0119fa006c0118073128e1a0c1149214802300440da801500ba035a00ac1b50022017400c815b001a065c007817102fe057c006815b0096019403340118022197c8ad86830d0201cc15e91fb00f100466f8816b002a00440ea81d303924feca60914b00ae005c0419370802b05ac8a593fb2982015c6f8806b19a2456c00a401799a20e2c00a4011866a4feca608053020a452c02b80112e72089438780830101004619a801107b60f5c1e7801502b6020c1ab871724d6022200ac6d71d36017a008c35504d2020c8e4400d801a019416b400d835a08040d6800d062203040088021002a3402008c0c1035a003402d808f08e500360da815b002206b400b80250402016c01990bd1342571404e87a7024639dc01a8f151e7e02940ab804d21de07c43e48fbd04a6302c006803d003e1bbc4cc8fdc801b40a436c8ffd2b1a00345d24025835a08f200bc1ad040206d400c815b008900562b780068023157c11e92d4801f3eb42878fd8801306d427880090022003c063850f0afa4df419b865d0cc655d436b400f8022031c00781cd22c25022008c00f035a0034004858b036a13c40ad8011002a143c0c4850d1fd2017c8078f151cee0a2c241806f09523cfc0ef81dd0a6a06947ed8d5b1da6139c91d83b9092d005600881b502b63d7c001850f2511004600780090b1600442c5940b0027019417f40118afa571497f81f32eba14dc17f400f801e00240da84f100b60804000815b012a022c022400f80ca0024ab682ff0a1e4bfc00180c119f9003600481b509e2143c00184fb001a157c02d806505fe3d0497f87eb01a627dc0ba8336801b13c400484fb0a1e1434006805b0afa433c071865d0cd6198cbae855d290214dc093803f012e13ac04c81490c8900360da800909f6157c000800d070a056c04a8044801b00042b884f1036a002427d850d08fe01943b881552b3a0bfc21192ff01a600547f292dd001a033473981f1069600b424180708013143c00180210032031c19b4007a0f628b48354003800606d4086800900020044032800f001206d42df805b00ba06d4004800702b6080404d9304801f000c02e813d00ea002400081b5021a011c2cf938d11ae235444b887d0026046c00785ab0b7a033c08a871b0075004e001805d027a011c2a781b508ea0024000810d000e045c0ad820106de4c142bf809b0af500461e181168013000c03681ad000606d40868007023e045c02388e703125ee4088815d0576166c1e0830726de235c46c880b0f32467c8c683cf164e5d341c09199023600c405a813d02b6197c332857f0a9e432401a82bf091e00941ae8e9909ea004a003c00300da01f423b8c79008e000c0da810d04fe04442cd827b0d0608042158087201d000e023800900ca005c02180010b3e000c0088ab50e0a029c469879704020e543b2801b02b60db418a833701ce144c2bf91ef0109000e004800100ca005c02180470b3e013c00188c1218a0122001c00900861d9403280390b7e016c1008001008e167c003828b002e28dc0288041000501461c28fc8809f019400b800900861d9401c85bf0002011c2cf80070cf21a7c02780a711aa234c43587970ea628dc9d886e10dea15fc02891b900b20a3c56640398086002400080470b3e001c33c8065002e1d9401c804f014e2354469886b0f2e1d4c51b93b10dc21bd42bf805100b2056c4668acc80b3254c31a870b082a293cbaa405181ee0362027c0430012000403286dd0e0a02d455a928702f60aea01cc04300120004023859f00ca005c01c80498266029a01cc475008e001c145806511ae234c44b8797146e4ec494b857f00721a04b6688bf12d500e60048065002e010c3b28acb159215ec2ba83fb0cfa051c215400780ca) (ReplayFast.packedGroup 3 0x27c060800504024e04003400f80ba0014100800f0a1e055403281b501060bfc0cb80a11a8d003e0028201001b006402d400980ba030402e807d000a00040da80d506fa0804002c011001201dc0078151000a0f6c0cc80150012004403b800f02a200140e6805d02a253049fd800d02d6452c02b8012801b00340a894c127f6005cbdf816c802f004c78e8f2326fa007200ac009002201dc0078151000a07341ed94c127f6044c6f8965f245601a419c815b05520a8c11480150d3e60bc14780a2802b1914c1f857c800b0054a6093fb289a4c2c0ad8017022637c49158355000a0ce438c80be802f5134854801b0026)) (q (ReplayFast.packedGroup 2 0x24000815100ba008402d80c102ce5244022893f012a566c032900f1fb62efc05980bb1cee134c1e183e504723eb48ec400780ba0024003832f02a20014199800b1cf60804000802102b6016c0b38044800f0014100805d001a06d402e800f000e15bc0608005062208040008197004e42f2003c0050402) (ReplayFast.packedGroup 1 0x300ba0014100800d0182000400380050402002467e906b0b165b22000c0050402)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42207 : (runProg 6 (evenMask 217) (s42207,get4 s42207 0) p42207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h64 h78 h90 h91 h96 h106 h109 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s42207 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R Z7480 u16 16),(R u1 Z4 1)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z4552,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R Z1734 u42 42),Z5233,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2623,Z6510,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z170 68),Z3759,(R Z7768 u64 64),(R u68 Z170 68)⟩,⟨(R u117 Z1064 117),(R Z4765 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1935,Z5580,Z1935,Z1935⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6805 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4016 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1181,(R Z4901 u78 78),Z1181,Z1181⟩,⟨Z2060,(R Z5800 u112 112),Z2060,Z2060⟩,⟨(R u57 Z3002 57),(R Z7070 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z637,Z4230,Z637,Z637⟩,⟨Z1472,Z5046,Z1472,Z1472⟩,⟨Z2362,Z6118,Z2362,Z2362⟩,⟨(R Z3260 u125 125),(R Z7408 u16 16),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7530 u64 64),(R u65 Z23 65)⟩,⟨(R u90 Z892 90),(R Z4668 u112 112),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1790,Z5282,Z1790,Z1790⟩,⟨Z2669,Z6622,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z214 65),Z3801,(R Z7831 u64 64),(R u65 Z214 65)⟩,⟨Z1105,(R Z4815 u78 78),Z1105,Z1105⟩,⟨Z1966,(R Z5622 u96 96),Z1966,Z1966⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6873 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4068,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1218 120),(R Z4924 u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2194,(R Z5851 u112 112),Z2194,Z2194⟩,⟨Z3072,(R Z7169 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z671,Z4401,Z671,Z671⟩,⟨Z1510,Z5109,Z1510,Z1510⟩,⟨Z2418,Z6226,Z2418,Z2418⟩,⟨Z3352,(R Z7428 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3637,(R Z7651 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,Z4706,Z966,Z966⟩,⟨(R u4 Z1831 4),(R Z5516 u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2709 120),Z6690,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R Z275 u78 78),Z3873,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1125,(R (R Z4837 u78 78) u96 96),Z1125,Z1125⟩,⟨Z1995,Z5662,Z1995,Z1995⟩,⟨(R u120 Z2898 120),(R Z6935 u16 16),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R Z518 u27 27),Z4112,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1374 91),Z4978,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2236 u105 105),Z5978,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3099 u122 122),Z7220,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z725,(R Z4450 u96 96),Z725,Z725⟩,⟨Z1562,Z5135,Z1562,Z1562⟩,⟨Z2455,(R Z6342 u16 16),Z2455,Z2455⟩,⟨Z3390,(R Z7446 u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3690,Z7723,(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),(R Z4742 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1865,Z5540,Z1865,Z1865⟩,⟨(R u117 Z2742 117),(R Z6781 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z311,(R Z3975 u78 78),Z311,Z311⟩,⟨Z1161,(R Z4870 u78 78),Z1161,Z1161⟩,⟨Z2021,Z5706,Z2021,Z2021⟩,⟨(R u57 Z2917 57),Z7005,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4168,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1415 u26 26) u27 27),Z5001,(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨(R u106 Z2272 106),Z6034,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3206 u122 122) u125 125),Z7334,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨Z744,Z4508,Z744,Z744⟩,⟨Z1607,(R Z5177 u112 112),Z1607,Z1607⟩,⟨Z2560,Z6418,Z2560,Z2560⟩,⟨Z3451,(R Z7463 u16 16),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,(R Z7484 u16 16),(R u1 Z9 1)⟩,⟨Z811,Z4604,Z811,Z811⟩,⟨(R u106 Z1743 106),(R Z5245 u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2645,Z6546,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z174 68),Z3763,Z7787,(R u68 Z174 68)⟩,⟨Z1070,(R (R Z4771 u78 78) u96 96),Z1070,Z1070⟩,⟨Z1944,(R Z5587 u96 96),Z1944,Z1944⟩,⟨(R u117 Z2786 117),Z6832,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4032 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1193,Z4907,Z1193,Z1193⟩,⟨(R u120 Z2072 120),Z5808,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3026 121),(R Z7075 u16 16),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u109 Z641 109),Z4242,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1487,Z5055,Z1487,Z1487⟩,⟨(R (R Z2373 u42 42) u45 45),Z6158,(R (R Z2373 u42 42) u45 45),(R (R Z2373 u42 42) u45 45)⟩,⟨(R u120 Z3295 120),(R Z7414 u16 16),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,Z7567,(R u65 Z27 65)⟩,⟨(R u90 Z908 90),Z4674,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1803,(R Z5293 u112 112),Z1803,Z1803⟩,⟨Z2681,Z6642,Z2681,Z2681⟩⟩,⟨⟨Z228,Z3830,(R Z7839 u64 64),Z228⟩,⟨Z1113,(R Z4821 u78 78),Z1113,Z1113⟩,⟨Z1970,(R (R Z5633 u96 96) u112 112),Z1970,Z1970⟩,⟨(R u117 Z2844 117),(R Z6880 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z440,Z4076,Z440,Z440⟩,⟨(R u57 Z1253 57),Z4934,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2210,Z5861,Z2210,Z2210⟩,⟨(R Z3077 u64 64),(R Z7188 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z677,Z4410,Z677,Z677⟩,⟨Z1520,(R Z5115 u96 96),Z1520,Z1520⟩,⟨(R Z2423 u45 45),(R Z6294 u16 16),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3359,(R Z7432 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3644,(R Z7666 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),Z4726,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),Z5521,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),(R Z6706 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3877,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1129,(R Z4843 u78 78),Z1129,Z1129⟩,⟨Z2002,Z5677,Z2002,Z2002⟩,⟨(R u120 Z2902 120),(R Z6940 u16 16),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u91 Z529 91),Z4120,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1384 91),(R (R Z4984 u96 96) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2241 u105 105),Z5986,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7253,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z732,(R Z4464 u96 96),Z732,Z732⟩,⟨Z1569,Z5142,Z1569,Z1569⟩,⟨(R Z2475 u64 64),Z6358,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3417,(R Z7450 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3696,(R Z7740 u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),(R Z4748 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1881 53),Z5556,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2748 117),(R Z6785 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z327,(R Z3982 u78 78),Z327,Z327⟩,⟨Z1165,(R Z4875 u78 78),Z1165,Z1165⟩,⟨Z2026,Z5720,Z2026,Z2026⟩,⟨(R u57 Z2926 57),Z7017,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4184,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 (R u90 Z1422 90) 91),Z5011,(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R u106 Z2284 106),Z6050,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3232 u64 64),(R Z7361 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z748,Z4520,Z748,Z748⟩,⟨(R Z1628 u64 64),Z5182,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2582,Z6442,Z2582,Z2582⟩,⟨Z3462,(R (R Z7467 u16 16) u64 64),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R (R Z7488 u16 16) u64 64),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z4620,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1755 106),Z5256,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2649,Z6578,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z186 1),Z3784,(R Z7807 u64 64),(R u1 Z186 1)⟩,⟨Z1088,(R (R Z4777 u78 78) u112 112),Z1088,Z1088⟩,⟨Z1950,(R Z5595 u96 96),Z1950,Z1950⟩,⟨Z2806,Z6849,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z377 68),(R Z4044 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1205 u56 56),Z4912,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2177 106),Z5816,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3036 121),(R Z7079 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z657,Z4252,Z657,Z657⟩,⟨(R (R Z1498 u89 89) u125 125),Z5061,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u106 Z2391 106),Z6182,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3319,(R Z7420 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R Z7587 u64 64),(R u65 Z31 65)⟩,⟨(R Z938 u27 27),Z4686,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1815,Z5302,Z1815,Z1815⟩,⟨(R u120 Z2693 120),Z6658,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z248,Z3858,(R Z7851 u64 64),Z248⟩,⟨Z1117,(R (R Z4826 u78 78) u96 96),Z1117,Z1117⟩,⟨Z1974,(R Z5642 u96 96),Z1974,Z1974⟩,⟨(R u117 Z2848 117),(R Z6902 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z4088,(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u90 Z1328 90),Z4967,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2222,Z5872,Z2222,Z2222⟩,⟨Z3085,(R Z7193 u16 16),Z3085,Z3085⟩⟩,⟨⟨Z717,Z4420,Z717,Z717⟩,⟨Z1535,(R Z5121 u96 96),Z1535,Z1535⟩,⟨(R u109 Z2441 109),(R Z6310 u16 16),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3376,(R Z7437 u16 16),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3651,(R Z7677 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),Z4731,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),Z5527,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2729 53),(R Z6733 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z301,Z3881,Z301,Z301⟩,⟨Z1146,(R Z4850 u78 78),Z1146,Z1146⟩,⟨Z2008,(R Z5688 u112 112),Z2008,Z2008⟩,⟨(R u120 Z2906 120),(R Z6944 u16 16),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4138 u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z4989 u96 96),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2249,Z6002,Z2249,Z2249⟩,⟨(R Z3179 u64 64),(R Z7295 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z736,Z4472,Z736,Z736⟩,⟨(R u91 Z1592 91),Z5159,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6378,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3424,(R Z7455 u16 16),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3727,(R Z7753 u64 64),(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),(R Z4754 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),(R Z5567 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2758 53),(R Z6789 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z332,(R Z3996 u78 78),Z332,Z332⟩,⟨Z1172,(R (R Z4887 u78 78) u112 112),Z1172,Z1172⟩,⟨Z2030,(R Z5733 u112 112),Z2030,Z2030⟩,⟨(R u121 Z2936 121),(R Z7026 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4202 u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1430 91),Z5027,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u109 Z2330 109),Z6074,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3237,(R Z7394 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z752,Z4532,Z752,Z752⟩,⟨Z1659,Z5192,Z1659,Z1659⟩,⟨Z2602,Z6462,Z2602,Z2602⟩,⟨Z3491,(R Z7472 u16 16),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3583,(R Z7511 u64 64),(R u1 Z18 1)⟩,⟨Z877,(R Z4656 u112 112),Z877,Z877⟩,⟨Z1782,Z5263,Z1782,Z1782⟩,⟨Z2662,Z6606,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z207 65),Z3793,Z7819,(R u65 Z207 65)⟩,⟨Z1100,(R Z4782 u78 78),Z1100,Z1100⟩,⟨Z1961,(R (R Z5601 u96 96) u112 112),Z1961,Z1961⟩,⟨(R u53 Z2820 53),(R Z6855 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z387,Z4050,Z387,Z387⟩,⟨Z1209,Z4918,Z1209,Z1209⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),(R Z5844 u112 112),(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7136 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z661,Z4388,Z661,Z661⟩,⟨Z1503,Z5072,Z1503,Z1503⟩,⟨Z2408,Z6210,Z2408,Z2408⟩,⟨Z3337,(R Z7424 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7639,Z35⟩,⟨(R u91 Z948 91),Z4692,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1822 4),(R Z5510 u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2703 120),Z6674,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z253,Z3862,Z253,Z253⟩,⟨Z1121,(R (R Z4832 u78 78) u96 96),Z1121,Z1121⟩,⟨Z1982,(R Z5652 u96 96),Z1982,Z1982⟩,⟨(R u120 Z2893 120),(R Z6916 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z493,Z4100,Z493,Z493⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z4973,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2232,Z5962,Z2232,Z2232⟩,⟨Z3095,(R Z7197 u16 16),Z3095,Z3095⟩⟩,⟨⟨Z721,(R Z4433 u96 96),Z721,Z721⟩,⟨Z1555,Z5127,Z1555,Z1555⟩,⟨Z2445,(R Z6326 u16 16),Z2445,Z2445⟩,⟨Z3384,(R Z7441 u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3682,(R Z7686 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),(R Z4737 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),Z5533,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),Z6755,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z306,Z3885,Z306,Z306⟩,⟨Z1156,(R Z4856 u78 78),Z1156,Z1156⟩,⟨Z2013,Z5697,Z2013,Z2013⟩,⟨(R u120 Z2910 120),(R Z6981 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4164 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z4995 u112 112),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R Z2266 u42 42),Z6018,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3183,(R Z7302 u16 16),Z3183,Z3183⟩⟩,⟨⟨Z740,Z4490,Z740,Z740⟩,⟨(R u91 Z1597 91),(R Z5172 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6394,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3430,(R Z7459 u16 16),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3749,Z7763,(R u68 Z166 68)⟩,⟨(R u117 Z1056 117),(R Z4759 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5572,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2762 53),Z6798,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4003 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1177,(R Z4892 u78 78),Z1177,Z1177⟩,⟨Z2052,Z5742,Z2052,Z2052⟩,⟨(R u57 Z2951 57),(R Z7036 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z599,Z4218,Z599,Z599⟩,⟨Z1450,(R Z5039 u112 112),Z1450,Z1450⟩,⟨(R (R u109 Z2345 109) u125 125),Z6090,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3256,(R Z7400 u16 16),Z3256,Z3256⟩⟩,⟨⟨Z756,Z4544,Z756,Z756⟩,⟨(R u65 Z1698 65),(R Z5228 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2609,Z6478,Z2609,Z2609⟩,⟨Z3498,(R Z7476 u16 16),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R Z7481 u16 16),(R u1 Z5 1)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4594 u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R Z1736 u42 42),Z5234,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2634,Z6526,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z171 68),Z3760,Z7777,(R u68 Z171 68)⟩,⟨(R u117 Z1065 117),(R Z4766 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,Z5584,Z1937,Z1937⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6820,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4024 u78 78) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1182,(R Z4902 u78 78),Z1182,Z1182⟩,⟨(R u120 Z2062 120),(R Z5801 u112 112),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3010 57),(R Z7071 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u109 Z638 109),Z4232,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1475,Z5048,Z1475,Z1475⟩,⟨Z2363,Z6138,Z2363,Z2363⟩,⟨(R Z3263 u125 125),(R (R Z7410 u16 16) u64 64),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3593,Z7533,(R u65 Z24 65)⟩,⟨(R u90 Z895 90),(R Z4670 u112 112),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1796,Z5283,Z1796,Z1796⟩,⟨Z2670,(R Z6626 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z218 65),Z3803,(R Z7832 u64 64),(R u65 Z218 65)⟩,⟨Z1107,(R Z4817 u78 78),Z1107,Z1107⟩,⟨Z1967,(R Z5623 u96 96),Z1967,Z1967⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6874,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4069 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1221 120),Z4928,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2196,(R Z5852 u112 112),Z2196,Z2196⟩,⟨(R Z3073 u64 64),(R Z7171 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z672,Z4402,Z672,Z672⟩,⟨Z1514,Z5110,Z1514,Z1514⟩,⟨Z2419,(R Z6234 u16 16),Z2419,Z2419⟩,⟨Z3353,(R Z7429 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3639,Z7654,(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,Z4708,Z970,Z970⟩,⟨(R u4 Z1833 4),(R Z5518 u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2710 120),Z6694,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R Z276 u78 78),Z3874,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1126,(R Z4838 u78 78),Z1126,Z1126⟩,⟨Z1998,(R Z5673 u112 112),Z1998,Z1998⟩,⟨(R u120 Z2899 120),(R Z6936 u16 16),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z519 u27 27),Z4114,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1375 91),(R Z4979 u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2237 u105 105),Z5981,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R Z3100 u122 122),Z7234,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R Z728 u16 16),(R Z4458 u96 96),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1563,Z5136,Z1563,Z1563⟩,⟨Z2456,(R (R Z6346 u16 16) u64 64),Z2456,Z2456⟩,⟨Z3412,(R Z7447 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3691,Z7725,(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R (R Z4744 u78 78) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,Z5541,Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R Z6782 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z315,(R Z3976 u78 78),Z315,Z315⟩,⟨Z1162,(R Z4871 u78 78),Z1162,Z1162⟩,⟨Z2023,Z5707,Z2023,Z2023⟩,⟨(R u57 Z2918 57),Z7007,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4170,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1416 u26 26) u27 27),Z5003,(R (R Z1416 u26 26) u27 27),(R (R Z1416 u26 26) u27 27)⟩,⟨Z2276,Z6038,Z2276,Z2276⟩,⟨(R (R Z3209 u122 122) u125 125),Z7339,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨Z745,Z4510,Z745,Z745⟩,⟨Z1608,Z5178,Z1608,Z1608⟩,⟨Z2576,Z6422,Z2576,Z2576⟩,⟨Z3452,(R Z7464 u16 16),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3540,(R (R Z7485 u16 16) u64 64),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),Z4614,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1746 106),(R Z5246 u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2646,Z6562,Z2646,Z2646⟩⟩,⟨⟨Z175,Z3776,(R Z7793 u64 64),Z175⟩,⟨Z1076,(R Z4772 u78 78),Z1076,Z1076⟩,⟨Z1945,(R Z5589 u96 96),Z1945,Z1945⟩,⟨(R u117 Z2787 117),Z6835,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4038 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1196,(R Z4908 u96 96),Z1196,Z1196⟩,⟨(R Z2078 u112 112),Z5810,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z3027 121),(R Z7076 u16 16),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u109 Z644 109),Z4246,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1495 u89 89) u125 125),Z5056,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u109 (R u106 Z2379 106) 109),Z6162,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨(R u120 Z3301 120),(R Z7417 u16 16),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3603,Z7576,(R u65 Z28 65)⟩,⟨Z913,Z4676,Z913,Z913⟩,⟨Z1808,(R Z5295 u112 112),Z1808,Z1808⟩,⟨(R Z2689 u56 56),Z6646,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z237,Z3833,(R Z7841 u64 64),Z237⟩,⟨Z1114,(R Z4823 u78 78),Z1114,Z1114⟩,⟨Z1971,(R (R Z5635 u96 96) u112 112),Z1971,Z1971⟩,⟨(R u117 Z2845 117),(R Z6882 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z461 u26 26),Z4078,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u57 Z1254 57),Z4935,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2212,Z5862,Z2212,Z2212⟩,⟨(R Z3078 u64 64),(R Z7190 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z678 u16 16),Z4414,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R Z1521 u26 26),(R Z5116 u96 96),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u109 Z2438 109),(R Z6298 u16 16),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3372,(R (R Z7433 u16 16) u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3645,Z7669,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),Z4728,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),Z5523,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),(R Z6710 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨Z1134,(R Z4844 u78 78),Z1134,Z1134⟩,⟨Z2003,Z5678,Z2003,Z2003⟩,⟨(R u120 Z2903 120),(R Z6941 u16 16),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u91 Z531 91),Z4122,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1385 91),(R Z4985 u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2242,Z5990,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7256 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z733,(R Z4466 u96 96),Z733,Z733⟩,⟨Z1573,Z5145,Z1573,Z1573⟩,⟨(R (R Z2477 u16 16) u64 64),Z6362,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3418,(R (R Z7452 u16 16) u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3719,Z7744,(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),(R Z4749 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1900 117),Z5557,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),(R Z6786 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z328,(R Z3983 u78 78),Z328,Z328⟩,⟨Z1166,(R (R Z4883 u78 78) u112 112),Z1166,Z1166⟩,⟨Z2027,Z5722,Z2027,Z2027⟩,⟨(R u57 Z2927 57),(R Z7021 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4186,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 (R u90 Z1423 90) 91),(R Z5022 u112 112),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R Z2293 u112 112),Z6054,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3233 u64 64),Z7365,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z749,(R Z4526 u112 112),Z749,Z749⟩,⟨(R (R Z1629 u16 16) u64 64),Z5186,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2585,(R Z6446 u64 64),Z2585,Z2585⟩,⟨Z3465,(R Z7468 u16 16),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R Z7500 u64 64),(R u1 Z15 1)⟩,⟨(R Z859 u89 89),(R Z4650 u112 112),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1761,Z5257,Z1761,Z1761⟩,⟨Z2656,Z6594,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z193 1),Z3786,Z7810,(R u1 Z193 1)⟩,⟨Z1090,(R Z4778 u78 78),Z1090,Z1090⟩,⟨Z1954,(R Z5596 u96 96),Z1954,Z1954⟩,⟨(R u53 Z2817 53),Z6850,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4046 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1206 u56 56),(R Z4914 u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u106 Z2180 106),(R Z5840 u112 112),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z3037 121),(R Z7080 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z658,(R Z4370 u96 96),Z658,Z658⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5066 u112 112),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2401,Z6186,Z2401,Z2401⟩,⟨Z3323,(R Z7421 u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R Z7596 u64 64),(R u65 Z32 65)⟩,⟨Z940,Z4689,Z940,Z940⟩,⟨Z1816,Z5311,Z1816,Z1816⟩,⟨Z2694,Z6662,Z2694,Z2694⟩⟩,⟨⟨Z249,Z3859,Z249,Z249⟩,⟨Z1118,(R (R Z4827 u78 78) u96 96),Z1118,Z1118⟩,⟨Z1975,(R Z5646 u96 96),Z1975,Z1975⟩,⟨(R u120 Z2890 120),Z6903,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4094 u112 112),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u90 Z1331 90),Z4968,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2223,(R Z5895 u16 16),Z2223,Z2223⟩,⟨Z3086,(R Z7194 u16 16),Z3086,Z3086⟩⟩,⟨⟨Z718,(R Z4422 u96 96),Z718,Z718⟩,⟨(R u90 Z1544 90),(R Z5124 u96 96),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u109 Z2442 109),(R Z6314 u16 16),(R u109 Z2442 109),(R u109 Z2442 109)⟩,⟨Z3378,(R Z7438 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3672,Z7678,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),Z4732,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),Z5529,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z6734,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z302,Z3882,Z302,Z302⟩,⟨Z1151,(R (R Z4852 u78 78) u112 112),Z1151,Z1151⟩,⟨Z2009,(R Z5690 u112 112),Z2009,Z2009⟩,⟨(R u120 Z2907 120),(R (R Z6945 u16 16) u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z541,Z4142,Z541,Z541⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z4990 u96 96),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2259,Z6006,Z2259,Z2259⟩,⟨(R Z3180 u64 64),(R Z7296 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z737,Z4480,Z737,Z737⟩,⟨Z1593,Z5162,Z1593,Z1593⟩,⟨Z2507,Z6382,Z2507,Z2507⟩,⟨Z3425,(R Z7456 u16 16),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3729,(R Z7758 u64 64),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R (R Z4755 u78 78) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),(R Z5569 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2759 53),(R Z6790 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z333,(R (R Z3998 u78 78) u96 96),Z333,Z333⟩,⟨Z1174,(R (R Z4888 u78 78) u112 112),Z1174,Z1174⟩,⟨Z2032,(R Z5735 u112 112),Z2032,Z2032⟩,⟨(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),Z7027,(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z590 68),Z4206,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u90 Z1435 90),Z5028,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u109 Z2336 109),Z6078,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3243,(R Z7396 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z753,Z4534,Z753,Z753⟩,⟨(R u1 Z1663 1),(R Z5222 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,Z6466,Z2605,Z2605⟩,⟨Z3493,(R (R Z7473 u16 16) u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,Z7518,(R u65 Z20 65)⟩,⟨(R Z885 u26 26),(R Z4662 u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1787,Z5266,Z1787,Z1787⟩,⟨Z2665,Z6610,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z208 65),Z3795,(R Z7822 u64 64),(R u65 Z208 65)⟩,⟨Z1101,(R Z4783 u78 78),Z1101,Z1101⟩,⟨Z1963,(R Z5607 u96 96),Z1963,Z1963⟩,⟨(R u53 Z2821 53),(R Z6862 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4054,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1211,Z4919,Z1211,Z1211⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),(R Z5845 u112 112),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7144 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z662,(R Z4396 u112 112),Z662,Z662⟩,⟨Z1504,(R Z5102 u96 96),Z1504,Z1504⟩,⟨Z2409,Z6214,Z2409,Z2409⟩,⟨Z3339,(R Z7425 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3632,Z7641,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z954 91),Z4698,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1825 4),(R Z5512 u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2704 120),Z6678,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z254,Z3864,Z254,Z254⟩,⟨Z1122,(R (R Z4833 u78 78) u96 96),Z1122,Z1122⟩,⟨Z1984,Z5654,Z1984,Z1984⟩,⟨(R u120 Z2894 120),(R Z6917 u16 16),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z514 u27 27),Z4102,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z4974,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨Z2233,Z5966,Z2233,Z2233⟩,⟨Z3096,(R Z7198 u16 16),Z3096,Z3096⟩⟩,⟨⟨Z722,(R Z4435 u96 96),Z722,Z722⟩,⟨Z1556,Z5129,Z1556,Z1556⟩,⟨Z2446,(R Z6330 u16 16),Z2446,Z2446⟩,⟨Z3385,(R Z7442 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3684,(R Z7687 u64 64),(R u4 Z144 4)⟩,⟨(R u68 Z1002 68),(R (R Z4738 u78 78) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),(R Z5535 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),(R Z6764 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z307,Z3886,Z307,Z307⟩,⟨Z1157,(R Z4857 u78 78),Z1157,Z1157⟩,⟨Z2014,Z5699,Z2014,Z2014⟩,⟨(R u120 Z2911 120),Z6986,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u4 Z555 4),Z4165,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,Z4997,Z1394,Z1394⟩,⟨(R Z2268 u42 42),Z6022,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3199,(R Z7303 u16 16),Z3199,Z3199⟩⟩,⟨⟨Z741,Z4494,Z741,Z741⟩,⟨(R u91 Z1598 91),(R Z5173 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6398 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3441,(R (R Z7460 u16 16) u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3756,Z7764,(R u68 Z167 68)⟩,⟨(R u117 Z1058 117),(R (R Z4761 u78 78) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5576,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2763 53),Z6799,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4004 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1178,(R Z4893 u78 78),Z1178,Z1178⟩,⟨(R Z2053 u56 56),Z5751,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2999,(R Z7038 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z602,Z4220,Z602,Z602⟩,⟨Z1469,(R Z5040 u112 112),Z1469,Z1469⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z6094,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3257,(R Z7401 u16 16),Z3257,Z3257⟩⟩,⟨⟨Z757,Z4546,Z757,Z757⟩,⟨(R Z1706 u105 105),Z5229,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R Z2610 u122 122),Z6486,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3500,(R Z7477 u16 16),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3527,(R (R Z7482 u16 16) u64 64),(R u1 Z7 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4596 u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1738 u42 42),(R Z5235 u96 96),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2635,(R Z6530 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z172 68),Z3761,Z7778,(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),(R Z4767 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1939,Z5585,Z1939,Z1939⟩,⟨(R u117 Z2784 117),Z6826,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4026 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1183,(R Z4903 u78 78),Z1183,Z1183⟩,⟨(R u120 Z2066 120),Z5804,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z3011 57),(R Z7072 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z639,Z4234,Z639,Z639⟩,⟨Z1476,Z5049,Z1476,Z1476⟩,⟨Z2364,Z6142,Z2364,Z2364⟩,⟨Z3291,(R Z7411 u16 16),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3594,Z7534,(R u65 Z25 65)⟩,⟨(R u90 Z899 90),(R Z4671 u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1799,Z5284,Z1799,Z1799⟩,⟨Z2674,Z6630,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z219 65),Z3806,Z7835,(R u65 Z219 65)⟩,⟨Z1108,(R (R Z4819 u78 78) u112 112),Z1108,Z1108⟩,⟨Z1968,(R Z5624 u96 96),Z1968,Z1968⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6877 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4072 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1224 120),(R Z4930 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2198,Z5855,Z2198,Z2198⟩,⟨(R Z3074 u64 64),(R Z7172 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z675 u16 16),Z4403,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1515,Z5113,Z1515,Z1515⟩,⟨Z2420,Z6262,Z2420,Z2420⟩,⟨Z3355,(R Z7430 u16 16),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3641,Z7655,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),Z4722,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),(R Z5519 u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2716,(R Z6698 u64 64),Z2716,Z2716⟩⟩,⟨⟨Z277,Z3875,Z277,Z277⟩,⟨Z1127,(R Z4840 u78 78),Z1127,Z1127⟩,⟨Z2000,Z5674,Z2000,Z2000⟩,⟨(R u120 Z2900 120),(R Z6937 u16 16),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u91 Z522 91),Z4116,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1376 91),(R Z4980 u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2238 u105 105),Z5982,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R Z3101 u122 122),(R Z7237 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z729 u16 16),(R Z4459 u96 96),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1567,Z5137,Z1567,Z1567⟩,⟨Z2459,Z6350,Z2459,Z2459⟩,⟨Z3413,(R Z7448 u16 16),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3692,(R Z7729 u64 64),(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),(R Z4745 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),(R Z5552 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),(R Z6783 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z316,(R Z3980 u78 78),Z316,Z316⟩,⟨Z1163,(R Z4873 u78 78),Z1163,Z1163⟩,⟨Z2024,(R Z5718 u112 112),Z2024,Z2024⟩,⟨(R u57 Z2920 57),(R Z7008 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4178,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z5005 u112 112),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z2278,(R Z6042 u16 16),Z2278,Z2278⟩,⟨Z3211,(R Z7342 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z746,Z4512,Z746,Z746⟩,⟨Z1611,Z5180,Z1611,Z1611⟩,⟨Z2579,Z6426,Z2579,Z2579⟩,⟨Z3456,(R Z7465 u16 16),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R Z7486 u16 16),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z4616,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1749 106),Z5249,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2647,(R Z6566 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z176 1),Z3778,Z7803,(R u1 Z176 1)⟩,⟨Z1077,(R Z4773 u78 78),Z1077,Z1077⟩,⟨Z1946,(R (R Z5591 u96 96) u112 112),Z1946,Z1946⟩,⟨(R u117 Z2788 117),Z6845,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4040 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1203,Z4909,Z1203,Z1203⟩,⟨(R u106 Z2173 106),Z5814,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3028 121),(R Z7077 u16 16),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u109 Z645 109),Z4248,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R Z1496 u89 89) u125 125),Z5059,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z6174 u16 16),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7418 u16 16),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R Z7577 u64 64),(R u65 Z29 65)⟩,⟨Z917,Z4682,Z917,Z917⟩,⟨Z1813,(R Z5296 u112 112),Z1813,Z1813⟩,⟨(R Z2691 u56 56),(R Z6650 u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z243,Z3837,(R Z7845 u64 64),Z243⟩,⟨Z1115,(R Z4824 u78 78),Z1115,Z1115⟩,⟨Z1972,(R (R Z5636 u96 96) u112 112),Z1972,Z1972⟩,⟨(R u117 Z2846 117),(R Z6883 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z462 u42 42),Z4080,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u90 Z1325 90),Z4936,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2220,Z5867,Z2220,Z2220⟩,⟨Z3083,(R Z7191 u16 16),Z3083,Z3083⟩⟩,⟨⟨Z705,Z4416,Z705,Z705⟩,⟨(R u90 Z1531 90),(R Z5118 u96 96),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u109 Z2439 109),(R Z6302 u16 16),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3373,(R Z7434 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3647,(R Z7672 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),Z4729,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),(R Z5525 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),(R Z6716 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z291,Z3879,Z291,Z291⟩,⟨Z1135,(R Z4846 u78 78),Z1135,Z1135⟩,⟨Z2004,Z5679,Z2004,Z2004⟩,⟨(R u120 Z2904 120),(R Z6942 u16 16),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z532,Z4134,Z532,Z532⟩,⟨(R u91 Z1386 91),(R Z4986 u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2247,Z5994,Z2247,Z2247⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7261,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z734,(R Z4468 u96 96),Z734,Z734⟩,⟨(R u91 Z1590 91),Z5147,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6370,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3420,(R Z7453 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3725,(R Z7747 u64 64),(R u68 Z160 68)⟩,⟨Z1018,(R Z4750 u78 78),Z1018,Z1018⟩,⟨(R u117 Z1903 117),Z5558,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6787 u16 16),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z329,(R Z3984 u78 78),Z329,Z329⟩,⟨Z1167,(R (R Z4884 u78 78) u112 112),Z1167,Z1167⟩,⟨Z2028,Z5723,Z2028,Z2028⟩,⟨(R u57 Z2928 57),Z7023,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4188,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5024,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R u109 Z2323 109),Z6058,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3234 u64 64),(R Z7387 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z750,(R Z4528 u112 112),Z750,Z750⟩,⟨(R (R Z1630 u16 16) u64 64),Z5190,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2598,Z6450,Z2598,Z2598⟩,⟨Z3488,(R Z7470 u16 16),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3581,Z7508,(R u1 Z16 1)⟩,⟨Z864,(R Z4652 u112 112),Z864,Z864⟩,⟨Z1765,Z5259,Z1765,Z1765⟩,⟨Z2660,(R Z6598 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z202 65),Z3787,(R Z7814 u64 64),(R u65 Z202 65)⟩,⟨Z1093,(R Z4779 u78 78),Z1093,Z1093⟩,⟨Z1957,(R Z5597 u96 96),Z1957,Z1957⟩,⟨(R u53 Z2818 53),Z6851,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4047 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1207 u56 56),Z4915,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),(R Z5841 u112 112),(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7081 u16 16) u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z659,Z4374,Z659,Z659⟩,⟨Z1500,Z5067,Z1500,Z1500⟩,⟨Z2406,Z6202,Z2406,Z2406⟩,⟨Z3327,(R (R Z7422 u16 16) u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3617,(R Z7604 u64 64),(R u65 Z33 65)⟩,⟨(R Z941 u27 27),Z4690,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1817,Z5312,Z1817,Z1817⟩,⟨(R u120 Z2697 120),Z6666,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z250,Z3860,Z250,Z250⟩,⟨Z1119,(R (R Z4829 u78 78) u96 96),Z1119,Z1119⟩,⟨Z1976,(R Z5650 u96 96),Z1976,Z1976⟩,⟨(R u120 Z2891 120),Z6910,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4096 u112 112),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),Z4970,(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨Z2224,Z5954,Z2224,Z2224⟩,⟨Z3087,(R Z7195 u16 16),Z3087,Z3087⟩⟩,⟨⟨Z719,(R Z4424 u96 96),Z719,Z719⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5125 u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u109 Z2443 109),(R Z6318 u16 16),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3380,(R Z7439 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3675,(R Z7681 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),(R Z4733 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),Z5530,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),(R Z6749 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z303,Z3883,Z303,Z303⟩,⟨Z1153,(R Z4853 u78 78),Z1153,Z1153⟩,⟨Z2010,(R Z5691 u112 112),Z2010,Z2010⟩,⟨(R u120 Z2908 120),(R Z6970 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z546,Z4154,Z546,Z546⟩,⟨(R u91 (R Z1390 u89 89) 91),Z4991,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2261,Z6010,Z2261,Z2261⟩,⟨(R Z3181 u64 64),(R Z7297 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z738,(R Z4486 u112 112),Z738,Z738⟩,⟨Z1594,Z5163,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6386,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3427,(R Z7457 u16 16),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3730,Z7759,(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),(R Z4756 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5570 u112 112),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2760 53),(R Z6791 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z334,(R (R Z4000 u78 78) u96 96),Z334,Z334⟩,⟨Z1175,(R Z4889 u78 78),Z1175,Z1175⟩,⟨Z2035,(R Z5736 u112 112),Z2035,Z2035⟩,⟨(R u57 Z2947 57),Z7031,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4208,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u90 Z1436 90),(R Z5036 u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),Z6082,(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨Z3244,(R Z7398 u16 16),Z3244,Z3244⟩⟩,⟨⟨Z754,Z4536,Z754,Z754⟩,⟨(R u1 Z1666 1),Z5223,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u122 122),Z6470,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3495,(R Z7474 u16 16),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,Z7527,(R u65 Z21 65)⟩,⟨Z887,(R Z4664 u112 112),Z887,Z887⟩,⟨Z1788,(R Z5278 u112 112),Z1788,Z1788⟩,⟨Z2666,Z6614,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z212 65),Z3799,Z7824,(R u65 Z212 65)⟩,⟨Z1103,(R (R Z4813 u78 78) u96 96),Z1103,Z1103⟩,⟨Z1964,(R (R Z5618 u96 96) u112 112),Z1964,Z1964⟩,⟨(R u53 Z2822 53),Z6864,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4056,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1212 120),Z4920,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),(R Z5846 u112 112),(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨Z3052,(R Z7162 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z669,Z4398,Z669,Z669⟩,⟨Z1508,Z5103,Z1508,Z1508⟩,⟨Z2410,Z6218,Z2410,Z2410⟩,⟨Z3341,(R Z7426 u16 16),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3633,(R Z7642 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z958 91),Z4702,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1827 4),(R (R Z5514 u96 96) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2705 120),Z6682,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z257,Z3866,Z257,Z257⟩,⟨Z1123,(R (R Z4835 u78 78) u96 96),Z1123,Z1123⟩,⟨Z1986,(R Z5656 u112 112),Z1986,Z1986⟩,⟨(R u120 Z2895 120),(R Z6933 u16 16),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z515,Z4104,Z515,Z515⟩,⟨(R u91 Z1372 91),Z4976,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2234,(R Z5970 u16 16),Z2234,Z2234⟩,⟨Z3097,(R Z7199 u16 16),Z3097,Z3097⟩⟩,⟨⟨Z723,(R Z4436 u96 96),Z723,Z723⟩,⟨Z1557,(R Z5131 u112 112),Z1557,Z1557⟩,⟨Z2447,(R Z6334 u16 16),Z2447,Z2447⟩,⟨Z3386,(R (R Z7443 u16 16) u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3686,(R Z7696 u64 64),(R u4 Z148 4)⟩,⟨(R u68 Z1004 68),(R Z4739 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),Z5537,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),Z6774,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z309,Z3967,Z309,Z309⟩,⟨Z1158,(R Z4858 u78 78),Z1158,Z1158⟩,⟨Z2018,Z5701,Z2018,Z2018⟩,⟨(R u57 Z2914 57),Z6988,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4166,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1412,Z4999,Z1412,Z1412⟩,⟨(R u106 Z2270 106),(R Z6026 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3200,(R Z7304 u16 16),Z3200,Z3200⟩⟩,⟨⟨Z742,Z4502,Z742,Z742⟩,⟨Z1599,(R Z5175 u112 112),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6402,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3445,(R Z7461 u16 16),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3757,(R Z7765 u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1059 117),(R Z4762 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,Z5578,Z1924,Z1924⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6801,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4005 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1179,(R Z4896 u78 78),Z1179,Z1179⟩,⟨(R Z2055 u56 56),(R Z5797 u112 112),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3000 57),(R Z7053 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4226 u112 112),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1470,(R Z5041 u112 112),Z1470,Z1470⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z6098 u64 64),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨(R Z3258 u125 125),(R Z7402 u16 16),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4548,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1712,Z5230,Z1712,Z1712⟩,⟨(R Z2611 u122 122),(R Z6490 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3501,(R (R Z7478 u16 16) u64 64),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3531,(R Z7483 u16 16),(R u1 Z8 1)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4598,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u106 Z1740 106),(R (R Z5240 u96 96) u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2639,Z6538,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z173 68),Z3762,Z7783,(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),(R Z4770 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1942,Z5586,Z1942,Z1942⟩,⟨(R u117 Z2785 117),(R Z6828 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4028 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1184,Z4904,Z1184,Z1184⟩,⟨(R u120 Z2068 120),Z5806,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3013 57),(R Z7073 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u109 Z640 109),Z4236,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1481,Z5054,Z1481,Z1481⟩,⟨Z2368,Z6146,Z2368,Z2368⟩,⟨(R u120 Z3292 120),(R Z7412 u16 16),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3595,(R Z7566 u64 64),(R u65 Z26 65)⟩,⟨(R u90 Z901 90),(R Z4672 u112 112),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1802,(R Z5292 u112 112),Z1802,Z1802⟩,⟨Z2675,Z6634,Z2675,Z2675⟩⟩,⟨⟨Z225,Z3823,Z7837,Z225⟩,⟨Z1110,(R Z4820 u78 78),Z1110,Z1110⟩,⟨Z1969,(R (R Z5632 u96 96) u112 112),Z1969,Z1969⟩,⟨(R u117 Z2843 117),Z6878,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4074,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R Z1229 u96 96),Z4932,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2207,Z5856,Z2207,Z2207⟩,⟨(R Z3075 u64 64),(R Z7173 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z676 u16 16),Z4404,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1516,Z5114,Z1516,Z1516⟩,⟨Z2421,(R Z6290 u64 64),Z2421,Z2421⟩,⟨Z3357,(R Z7431 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3642,(R Z7659 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),Z4724,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R Z5520 u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),Z6702,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3876,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1128,(R (R Z4842 u78 78) u112 112),Z1128,Z1128⟩,⟨Z2001,Z5675,Z2001,Z2001⟩,⟨(R u120 Z2901 120),(R Z6939 u16 16),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u91 Z525 91),Z4118,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1377 91),(R Z4982 u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2239 u105 105),Z5983,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R Z3102 u122 122),Z7244,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R Z730 u16 16),(R Z4462 u96 96),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨Z1568,Z5139,Z1568,Z1568⟩,⟨Z2465,Z6354,Z2465,Z2465⟩,⟨Z3415,(R Z7449 u16 16),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3694,Z7737,(R u4 Z156 4)⟩,⟨(R u68 Z1013 68),(R Z4746 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1877 53),Z5554,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2747 117),(R Z6784 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z322,(R Z3981 u78 78),Z322,Z322⟩,⟨Z1164,(R Z4874 u78 78),Z1164,Z1164⟩,⟨Z2025,Z5719,Z2025,Z2025⟩,⟨(R u57 Z2922 57),Z7010,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4182,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1420 u26 26),Z5009,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u106 Z2282 106),Z6046,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3228,Z7349,Z3228,Z3228⟩⟩,⟨⟨Z747,Z4518,Z747,Z747⟩,⟨Z1617,Z5181,Z1617,Z1617⟩,⟨Z2581,Z6430,Z2581,Z2581⟩,⟨Z3460,(R Z7466 u16 16),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3546,(R (R Z7487 u16 16) u64 64),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z4618,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1752 106),(R Z5251 u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2648,Z6570,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z180 1),Z3780,Z7806,(R u1 Z180 1)⟩,⟨Z1087,(R Z4775 u78 78),Z1087,Z1087⟩,⟨Z1948,(R Z5593 u96 96),Z1948,Z1948⟩,⟨(R u117 Z2789 117),(R Z6847 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4042 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1204 u56 56),Z4910,(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R u106 Z2175 106),Z5815,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7078 u16 16),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4250,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1497 u125 125),(R Z5060 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 Z2382 109),Z6178,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3317,(R Z7419 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,Z7586,(R u65 Z30 65)⟩,⟨Z924,Z4683,Z924,Z924⟩,⟨Z1814,(R Z5297 u112 112),Z1814,Z1814⟩,⟨(R Z2692 u56 56),Z6654,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z244,Z3854,(R Z7847 u64 64),Z244⟩,⟨Z1116,(R Z4825 u78 78),Z1116,Z1116⟩,⟨Z1973,(R (R Z5637 u96 96) u112 112),Z1973,Z1973⟩,⟨(R u117 Z2847 117),(R Z6886 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4086,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u90 Z1326 90),(R Z4966 u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2221,Z5868,Z2221,Z2221⟩,⟨Z3084,(R Z7192 u16 16),Z3084,Z3084⟩⟩,⟨⟨Z716,Z4418,Z716,Z716⟩,⟨(R u90 Z1533 90),(R (R Z5120 u96 96) u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u109 Z2440 109),(R Z6306 u16 16),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3375,(R Z7435 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3649,Z7674,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),Z4730,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),Z5526,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),(R Z6730 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z297,Z3880,Z297,Z297⟩,⟨Z1137,(R Z4848 u78 78),Z1137,Z1137⟩,⟨Z2007,(R Z5687 u112 112),Z2007,Z2007⟩,⟨(R u120 Z2905 120),(R Z6943 u16 16),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u91 Z535 91),Z4136,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1387 91),(R Z4988 u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2248,Z5998,Z2248,Z2248⟩,⟨Z3158,Z7287,Z3158,Z3158⟩⟩,⟨⟨Z735,Z4470,Z735,Z735⟩,⟨(R u91 Z1591 91),(R Z5158 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6374,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3422,(R Z7454 u16 16),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3726,Z7750,(R u68 Z161 68)⟩,⟨Z1023,(R Z4751 u78 78),Z1023,Z1023⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5566 u112 112),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2753,(R Z6788 u16 16),Z2753,Z2753⟩⟩,⟨⟨Z330,(R Z3994 u78 78),Z330,Z330⟩,⟨Z1169,(R (R Z4886 u78 78) u112 112),Z1169,Z1169⟩,⟨Z2029,Z5724,Z2029,Z2029⟩,⟨(R u57 Z2929 57),Z7024,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4198,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1429 91),Z5026,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u109 Z2325 109),Z6070,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3235 u64 64),(R Z7391 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z751,Z4530,Z751,Z751⟩,⟨(R (R Z1632 u16 16) u64 64),Z5191,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2599,Z6454,Z2599,Z2599⟩,⟨Z3489,(R Z7471 u16 16),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3582,Z7509,(R u1 Z17 1)⟩,⟨Z871,(R Z4654 u112 112),Z871,Z871⟩,⟨Z1773,(R Z5261 u112 112),Z1773,Z1773⟩,⟨Z2661,Z6602,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z206 65),Z3789,(R Z7817 u64 64),(R u65 Z206 65)⟩,⟨Z1098,(R Z4781 u78 78),Z1098,Z1098⟩,⟨Z1959,(R Z5599 u96 96),Z1959,Z1959⟩,⟨(R u53 Z2819 53),Z6852,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z384,(R Z4048 u78 78),Z384,Z384⟩,⟨(R Z1208 u56 56),Z4916,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z5842 u112 112),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u121 Z3039 121),(R Z7117 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z660,Z4380,Z660,Z660⟩,⟨Z1502,Z5071,Z1502,Z1502⟩,⟨Z2407,Z6206,Z2407,Z2407⟩,⟨Z3331,(R Z7423 u16 16),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R Z7632 u64 64),(R u65 Z34 65)⟩,⟨(R Z942 u27 27),Z4691,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1818,(R Z5509 u96 96),Z1818,Z1818⟩,⟨(R u120 Z2699 120),(R Z6670 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z251,Z3861,Z251,Z251⟩,⟨Z1120,(R (R (R Z4831 u78 78) u96 96) u112 112),Z1120,Z1120⟩,⟨Z1977,(R Z5651 u96 96),Z1977,Z1977⟩,⟨(R u120 Z2892 120),Z6915,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z4098,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),(R Z4972 u112 112),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,⟨Z2225,Z5958,Z2225,Z2225⟩,⟨Z3088,(R Z7196 u16 16),Z3088,Z3088⟩⟩,⟨⟨Z720,(R Z4428 u96 96),Z720,Z720⟩,⟨Z1553,(R Z5126 u96 96),Z1553,Z1553⟩,⟨Z2444,(R Z6322 u16 16),Z2444,Z2444⟩,⟨Z3382,(R Z7440 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3680,(R Z7684 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),(R Z4734 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),Z5531,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),Z6750,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z304,Z3884,Z304,Z304⟩,⟨Z1155,(R Z4854 u78 78),Z1155,Z1155⟩,⟨Z2012,(R Z5692 u112 112),Z2012,Z2012⟩,⟨(R u120 Z2909 120),Z6976,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4162 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z4993,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R Z2264 u42 42),Z6014,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3182 u64 64),(R Z7298 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z739,(R Z4488 u112 112),Z739,Z739⟩,⟨(R u91 Z1596 91),Z5164,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6390,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3428,(R Z7458 u16 16),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3732,(R Z7762 u64 64),(R u68 Z165 68)⟩,⟨(R u117 Z1053 117),(R Z4757 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1913 117),(R Z5571 u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2761 53),(R (R Z6792 u16 16) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4001 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,(R Z4891 u78 78),Z1176,Z1176⟩,⟨Z2045,(R Z5737 u112 112),Z2045,Z2045⟩,⟨(R u57 Z2948 57),(R Z7035 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z595,Z4212,Z595,Z595⟩,⟨Z1447,(R Z5037 u112 112),Z1447,Z1447⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z6086,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨Z3247,(R Z7399 u16 16),Z3247,Z3247⟩⟩,⟨⟨Z755,Z4542,Z755,Z755⟩,⟨(R u65 Z1689 65),Z5226,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u122 122),Z6474,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3496,(R Z7475 u16 16),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7528,(R u65 Z22 65)⟩,⟨(R Z888 u26 26),(R Z4666 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1789,Z5280,Z1789,Z1789⟩,⟨Z2668,Z6618,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z213 65),Z3800,Z7827,(R u65 Z213 65)⟩,⟨Z1104,(R Z4814 u78 78),Z1104,Z1104⟩,⟨Z1965,(R Z5620 u96 96),Z1965,Z1965⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6870,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4066,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1215 120),Z4923,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2189,(R Z5850 u112 112),Z2189,Z2189⟩,⟨Z3068,(R Z7166 u64 64),Z3068,Z3068⟩⟩,⟨⟨Z670,Z4400,Z670,Z670⟩,⟨Z1509,(R Z5108 u112 112),Z1509,Z1509⟩,⟨Z2411,Z6222,Z2411,Z2411⟩,⟨Z3351,(R Z7427 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3635,Z7649,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z961 91),Z4704,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1828 4),(R Z5515 u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2706,(R Z6686 u64 64),Z2706,Z2706⟩⟩,⟨⟨Z264,Z3868,Z264,Z264⟩,⟨Z1124,(R (R Z4836 u78 78) u96 96),Z1124,Z1124⟩,⟨Z1990,Z5660,Z1990,Z1990⟩,⟨(R u120 Z2897 120),(R Z6934 u16 16),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z517 u27 27),Z4110,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1373 91),Z4977,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2235,Z5974,Z2235,Z2235⟩,⟨Z3098,(R (R Z7201 u16 16) u64 64),Z3098,Z3098⟩⟩,⟨⟨Z724,(R Z4446 u96 96),Z724,Z724⟩,⟨Z1561,Z5132,Z1561,Z1561⟩,⟨(R Z2452 u112 112),(R Z6338 u16 16),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3388,(R Z7444 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3689,Z7719,(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R Z4740 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),Z5539,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),(R Z6780 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z310,(R Z3973 u78 78),Z310,Z310⟩,⟨Z1160,(R (R Z4869 u78 78) u112 112),Z1160,Z1160⟩,⟨Z2020,Z5705,Z2020,Z2020⟩,⟨(R u57 Z2916 57),(R Z7000 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4167,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1413,Z5000,Z1413,Z1413⟩,⟨(R u106 Z2271 106),Z6030,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3205 u122 122) u125 125),(R (R Z7306 u16 16) u64 64),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨Z743,Z4506,Z743,Z743⟩,⟨(R Z1603 u96 96),(R Z5176 u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6406,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3446,(R Z7462 u16 16),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3758,(R Z7767 u64 64),(R u68 Z169 68)⟩,⟨(R u117 Z1062 117),(R Z4763 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1933,Z5579,Z1933,Z1933⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6803,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4008 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1180,(R Z4897 u78 78),Z1180,Z1180⟩,⟨(R u120 Z2059 120),(R Z5799 u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3001 57),(R Z7067 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4228 u112 112),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1471,Z5045,Z1471,Z1471⟩,⟨Z2348,(R Z6110 u16 16),Z2348,Z2348⟩,⟨(R Z3259 u125 125),(R Z7407 u16 16),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4550,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1724,Z5232,Z1724,Z1724⟩,⟨Z2613,Z6502,Z2613,Z2613⟩,⟨Z3503,(R Z7479 u16 16),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42207 ok42207)
