import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s33796 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490135) (lf 7231979448788838760480) (lf 90117)) (node (lf 56627600613411) (lf 125356405981236) (lf 56627600613411) (lf 56627600613411)) (node (lf 56630687948871) (lf 138003608764448) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941733) (lf 8560009904213916385294) (lf 1941733) (lf 1941733))) (node (node (lf 1187973) (lf 3383707) (lf 8560136018197622521894) (lf 1187973)) (node (lf 130304812916909) (lf 1116994970223018042) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750412361) (lf 972880880249536572) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566549) (lf 999887088138846228) (lf 8389566549) (lf 8389566549))) (node (node (lf 11879456909) (lf 14362402902) (lf 1153040264614051902) (lf 11879456909)) (node (lf 12550824099) (lf 1035953265466703956) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043081) (lf 6493920523659648335884) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711436586065690684) (lf 999889287296352278) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10805797005) (lf 1080989263820882020) (lf 10805797005) (lf 10805797005)) (node (lf 94905178115550791936065562) (lf 140752723230734) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 62129454243941) (lf 828739302619283468) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309861) (lf 1153018271965249562) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335429) (lf 3473761) (lf 122056528756768) (lf 1335429)) (node (lf 3825541159) (lf 1035926877187604532) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 140754334023716) (lf 4899528773) (lf 4899528773)) (node (lf 62129722695729) (lf 8560081961807954444302) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1812062219) (lf 11677319175) (lf 7010609521500759752752) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 737364) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972369429) (lf 138003609010238) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800631) (lf 7010591491709087449108) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 16107217008) (lf 1153040265150922822) (lf 14161240211)) (node (lf 99517816152213) (lf 1080989262411497568) (lf 99517816152213) (lf 99517816152213)) (node (lf 17047478486) (lf 675616915288408076) (lf 17047478486) (lf 17047478486)) (node (lf 1148555360443547838) (lf 1153022669743390742) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1220749) (lf 810742496966901804) (lf 1220749) (lf 1220749)) (node (lf 1548349) (lf 138003608666132) (lf 1548349) (lf 1548349)) (node (lf 132506789404901) (lf 891789697402585100) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260721) (lf 891797393983979546) (lf 3260721) (lf 3260721)))) (node (node (node (lf 565253) (lf 3342697) (lf 999895885305741348) (lf 565253)) (node (lf 15637815465) (lf 15301640246) (lf 15637815465) (lf 15637815465)) (node (lf 1044953874296258756) (lf 846773493613166640) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 974965) (lf 7969876223440722624526) (lf 974965) (lf 974965))) (node (node (lf 9731940491) (lf 1116991671687872519) (lf 1153049059767681072) (lf 9731940491)) (node (lf 855780697969082510) (lf 786522) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 119311441748119) (lf 124809065988176) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496542763149099064) (lf 1153040261795479572) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 963853893275631750) (lf 113258019799047) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930775) (lf 1022401787203895308) (lf 34638441930775) (lf 34638441930775)) (node (lf 1859747) (lf 7231844329804901122060) (lf 1859747) (lf 1859747)) (node (lf 3260681) (lf 1153030366324899862) (lf 3260681) (lf 3260681))) (node (node (lf 1288063580033433614) (lf 98967723868206) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 69823216705583) (lf 124809469149206) (lf 69823216705583) (lf 69823216705583)) (node (lf 9150666052578913616040) (lf 5682272792713718054926) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522875) (lf 1153011675298037792) (lf 3522875) (lf 3522875)))) (node (node (node (lf 204807) (lf 3375481) (lf 140748494864420) (lf 204807)) (node (lf 1417261) (lf 126452159529014) (lf 1417261) (lf 1417261)) (node (lf 1941645) (lf 124806918438968) (lf 1941645) (lf 1941645)) (node (lf 2023651) (lf 7969669061156398088212) (lf 2023651) (lf 2023651))) (node (node (lf 927837190347636870) (lf 12482723845) (lf 7969849227131725791292) (lf 927837190347636870)) (node (lf 132503030833321) (lf 15301836900) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571222) (lf 5460875833932270125068) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812360920) (lf 6789122477532624715798) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12416393367) (lf 1035945571099918422) (lf 12416393367) (lf 12416393367)) (node (lf 94300641405253634983526424) (lf 138003608600588) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1892455) (lf 747674509326467084) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 7969714100451206758426) (lf 3326229) (lf 3326229))) (node (node (lf 88253503491431971867082756) (lf 8412643134799017001006) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 1044959918455324698) (lf 13624729795) (lf 13624729795)) (node (lf 1859787) (lf 7305604285601620901902) (lf 1859787) (lf 1859787)) (node (lf 3359055) (lf 8560081971703559094304) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 90119) (lf 3293529) (lf 999903581618815008) (lf 90119)) (node (lf 88859811120682653817520134) (lf 12080611380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 1022408385884373028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523751535) (lf 7010501416418004992014) (lf 8523751535) (lf 8523751535))) (node (node (lf 1253521) (lf 3506559) (lf 999903582021468198) (lf 1253521)) (node (lf 130304812884109) (lf 9372062984415078187066) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396644407632502259728) (lf 1044938474623098940) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7852433461) (lf 7010501419716539875348) (lf 7852433461) (lf 7852433461))) (node (node (lf 1543675923) (lf 1106010) (lf 891820483728162884) (lf 1543675923)) (node (lf 31339638579221) (lf 1117019159478976596) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354006220952) (lf 7305577262904345001996) (lf 136354006220952) (lf 136354006220952)) (node (lf 14093884496544902529086) (lf 747680006884605974) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12684845205) (lf 1080990363466727526) (lf 12684845205) (lf 12684845205)) (node (lf 105016045559963) (lf 1022407285298987028) (lf 105016045559963) (lf 105016045559963)) (node (lf 62129454243913) (lf 7010609501709550452748) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227943) (lf 1153022670011826202) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335431) (lf 3391845) (lf 1153040262600785952) (lf 1335431)) (node (lf 7046766629) (lf 1035926878664048692) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 1022420480646676518) (lf 5436416069) (lf 5436416069)) (node (lf 13577312605488510992432) (lf 1153022669206519822) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624254603) (lf 98959670804487) (lf 999903582692556848) (lf 13624254603)) (node (lf 97318524510375) (lf 16107044948) (lf 97318524510375) (lf 97318524510375)) (node (lf 12544308436063486623764) (lf 1022425980218163268) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114800375) (lf 1153022669609173012) (lf 17114800375) (lf 17114800375))) (node (node (lf 10182981044251920580612) (lf 16644087928) (lf 122060286918736) (lf 10182981044251920580612)) (node (lf 134702591025317) (lf 1035953266943115364) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287299617) (lf 1153003977374351372) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249059056) (lf 7231979443291280621590) (lf 17249059056) (lf 17249059056))) (node (node (lf 2214813719) (lf 11543412780) (lf 2214813719) (lf 2214813719)) (node (lf 68723570810925) (lf 1022401787874983958) (lf 68723570810925) (lf 68723570810925)) (node (lf 132506789404841) (lf 122055186579468) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424567) (lf 140747823775770) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1613957) (lf 3285391) (lf 7010591500505180471332) (lf 1613957)) (node (lf 3959791659) (lf 1015862) (lf 3959791659) (lf 3959791659)) (node (lf 6107521035) (lf 1022435874480783408) (lf 6107521035) (lf 6107521035)) (node (lf 974931) (lf 972855590743834638) (lf 974931) (lf 974931))) (node (node (lf 1187981) (lf 102258474139653) (lf 8560136028093227171896) (lf 1187981)) (node (lf 62125695688749) (lf 16643981402) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415303) (lf 17181728848) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456473) (lf 6493947550754970746902) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1677910037) (lf 125351037140999) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 1022413881831981068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 107598678076773038304280612) (lf 999887087601975308) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195149) (lf 140747555340310) (lf 3195149) (lf 3195149))) (node (node (lf 1297089471455625232) (lf 102266258800686) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8523341879) (lf 1022405086678351898) (lf 8523341879) (lf 8523341879)) (node (lf 892971) (lf 6789077437138304417806) (lf 892971) (lf 892971)) (node (lf 3350935) (lf 7305658338692754096160) (lf 3350935) (lf 3350935)))) (node (node (node (lf 204817) (lf 3473785) (lf 6936768496512700645414) (lf 204817)) (node (lf 33538124849165) (lf 113262180548666) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322920481182758551622) (lf 138003608961080) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056403) (lf 6493947549655459119124) (lf 2056403) (lf 2056403))) (node (node (lf 3288473615) (lf 1026922978548154426) (lf 1153030368875036732) (lf 3288473615)) (node (lf 8855234388183685070992) (lf 15436054630) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1777753) (lf 6124958620587021942796) (lf 1777753) (lf 1777753)) (node (lf 9445854497302006923448) (lf 7305631311597431685142) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14563877013) (lf 1144031962157006934) (lf 14563877013) (lf 14563877013)) (node (lf 136901614280857) (lf 1022398488803180558) (lf 136901614280857) (lf 136901614280857)) (node (lf 108203214782563847118798886) (lf 6789194529629104635916) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277079) (lf 6789140494130157486106) (lf 3277079) (lf 3277079))) (node (node (lf 88255274414894044227608580) (lf 12080037940) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 1022408385615937568) (lf 1613893) (lf 1613893)) (node (lf 1663147) (lf 8559982882616152113166) (lf 1663147) (lf 1663147)) (node (lf 3211601) (lf 7231952427191074488352) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 7969876233336327274528) (lf 155659)) (node (lf 783718705347707014) (lf 927840487606960180) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127007486173379) (lf 1022420480512458788) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449927759) (lf 6936723447322287325198) (lf 7449927759) (lf 7449927759))) (node (node (lf 1646745) (lf 11543085063) (lf 122056931409958) (lf 1646745)) (node (lf 8707709976289488486540) (lf 13825212494) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 140750105829436) (lf 1728595) (lf 1728595)) (node (lf 136355885383860) (lf 6789149498030877360148) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 10134659219) (lf 1106016) (lf 1044942872669454404) (lf 10134659219)) (node (lf 33538661720085) (lf 9150621006130030886998) (lf 33538661720085) (lf 33538661720085)) (node (lf 1558312547387064394) (lf 1153002877862707212) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 141304358953183) (lf 7010555464011580047382) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1548443) (lf 131950456045680) (lf 1548443) (lf 1548443)) (node (lf 105015911276699) (lf 846758100450377748) (lf 105015911276699) (lf 105015911276699)) (node (lf 62129454227529) (lf 7969840193544191967244) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522861) (lf 1153024869035114522) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3408231) (lf 6789149506826970382372) (lf 1597579)) (node (lf 11342766245) (lf 927843783054671926) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 1022425978204897318) (lf 7047094345) (lf 7047094345)) (node (lf 132507057856689) (lf 8560136005003482988558) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11476885643) (lf 12080021511) (lf 1153029268558086192) (lf 11476885643)) (node (lf 97318524477583) (lf 14362034262) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106587159) (lf 1044959921273897028) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783959) (lf 8560136008302017871892) (lf 17114783959) (lf 17114783959))) (node (node (lf 12147957909) (lf 1106044) (lf 17181687888) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 9372026979807314968678) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1859683) (lf 6493947545257412608012) (lf 1859683) (lf 1859683)) (node (lf 3195139) (lf 8560145016600784257046) (lf 3195139) (lf 3195139))) (node (node (lf 4228128791) (lf 125355869110316) (lf 4228128791) (lf 4228128791)) (node (lf 12685107373) (lf 1022418280549646358) (lf 12685107373) (lf 12685107373)) (node (lf 136904835899561) (lf 140752387670028) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211577) (lf 1153049058291286042) (lf 3211577) (lf 3211577)))) (node (node (node (lf 319495) (lf 3457393) (lf 846766895268331556) (lf 319495)) (node (lf 12550774955) (lf 113258019799094) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 140752723509296) (lf 13893198019) (lf 13893198019)) (node (lf 679987) (lf 1153040261392826382) (lf 679987) (lf 679987))) (node (node (lf 5301985295) (lf 1105974) (lf 1153025970560024632) (lf 5301985295)) (node (lf 91882494582086001678942224) (lf 15435874400) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976631447) (lf 1044959922616074328) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303956283577) (lf 693636811356061718) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2214797333) (lf 136347495596039) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 1022420478901846028) (lf 1515577) (lf 1515577)) (node (lf 134705812644005) (lf 7010501415318493364236) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326221) (lf 140752387751958) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 11677679662) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044462) (lf 1022418280818081818) (lf 139650796044462) (lf 139650796044462)) (node (lf 811083) (lf 7969669057857863204878) (lf 811083) (lf 811083)) (node (lf 3260741) (lf 1153012774809681952) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598041) (lf 3375485) (lf 7010591501604692099110) (lf 598041)) (node (lf 97318390292645) (lf 12483035194) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813078204559) (lf 855787289937690684) (lf 113813078204559) (lf 113813078204559)) (node (lf 1728691) (lf 6051252713483388846100) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 13825064967) (lf 1153040264479834172) (lf 5435957261)) (node (lf 1466419) (lf 139654083887216) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 7010402336126691033100) (lf 53332287332425) (lf 53332287332425)) (node (lf 1040507) (lf 8560009908611962896406) (lf 1040507) (lf 1040507))) (node (node (lf 7969822190145161576596) (lf 131950455947354) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1116994424494424216) (lf 846754801915494414) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 128108608413863) (lf 7305703363693911605260) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522847) (lf 999890387076431898) (lf 3522847) (lf 3522847))) (node (node (lf 99517413531813) (lf 98964368441396) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940559313576148996) (lf 1022420480244023328) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8389533805) (lf 6493974567954688507918) (lf 8389533805) (lf 8389533805)) (node (lf 3375445) (lf 8560118000500578123808) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 999907979665391648) (lf 548883)) (node (lf 1035923583015338118) (lf 963869284625989684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486430125394151096454) (lf 1022435873675477028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 6789194530728616263694) (lf 7449731119) (lf 7449731119))) (node (node (lf 1006739467) (lf 1080958476085460999) (lf 6936804530807277813808) (lf 1006739467)) (node (lf 34637904994343) (lf 136353267253326) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 124807321092158) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 6936768486617095995412) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 15301927012) (lf 140752388128836) (lf 10403111059)) (node (lf 103916265447603) (lf 126452159529050) (lf 103916265447603) (lf 103916265447603)) (node (lf 12765696388194831515674) (lf 6493929530858903093260) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153061709118619870) (lf 828744800177422358) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 12684894349) (lf 95669054717996) (lf 12684894349) (lf 12684894349)) (node (lf 9224227824150620029082) (lf 1022425976996937748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108807456308923179341512744) (lf 7969849200743446724620) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457327) (lf 999903581216161818) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 6789194542823244169252) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 688182) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 138003608813606) (lf 15638012103) (lf 15638012103)) (node (lf 1153054011597586608) (lf 7969849201842958352398) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 9887652990688889487364) (lf 1026919680013271092) (lf 140749300170800) (lf 9887652990688889487364)) (node (lf 105015105904783) (lf 131955757547606) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511405016791359471638) (lf 1022435875957178438) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66527500640313) (lf 1153025968144105492) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84023517546404981246148614) (lf 17046757502) (lf 140753059430504) (lf 84023517546404981246148614)) (node (lf 9002857885867424645268) (lf 1022395190134030348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 811043) (lf 6125039685380314759180) (lf 811043) (lf 811043)) (node (lf 3383707) (lf 999906879482658838) (lf 3383707) (lf 3383707))) (node (node (lf 4228079631) (lf 11543740460) (lf 4228079631) (lf 4228079631)) (node (lf 34638576148527) (lf 1022425977131155478) (lf 34638576148527) (lf 34638576148527)) (node (lf 9150666052579048063144) (lf 7010429358823966933006) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391803) (lf 7231862355198526914592) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1368199) (lf 3424627) (lf 7969849213937586257956) (lf 1368199)) (node (lf 11745452171) (lf 8322236470) (lf 11745452171) (lf 11745452171)) (node (lf 1663117) (lf 1022420481854636088) (lf 1663117) (lf 1663117)) (node (lf 2007267) (lf 5903633724897170210836) (lf 2007267) (lf 2007267))) (node (node (lf 783705509597364358) (lf 125353251864630) (lf 140749837041720) (lf 783705509597364358)) (node (lf 97318524526737) (lf 17046683744) (lf 97318524526737) (lf 97318524526737)) (node (lf 135804653068439) (lf 138004280361064) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303956185305) (lf 1153006177068728342) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5972959257) (lf 139647037456468) (lf 5972959257) (lf 5972959257)) (node (lf 66524279136297) (lf 1022425976460066828) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003074085041039229092) (lf 6494001588452941152268) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195157) (lf 6789122479731647971354) (lf 3195157) (lf 3195157))) (node (node (lf 12013854883) (lf 131953073193006) (lf 12013854883) (lf 12013854883)) (node (lf 139650796044462) (lf 1022425977399590938) (lf 139650796044462) (lf 139650796044462)) (node (lf 1941731) (lf 5903651735997144842254) (lf 1941731) (lf 1941731)) (node (lf 3227975) (lf 7231916398394055458848) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187975) (lf 3473789) (lf 8560118003799113007142) (lf 1187975)) (node (lf 103915728511141) (lf 136351925076026) (lf 103915728511141) (lf 103915728511141)) (node (lf 113813011087502) (lf 891816086956720188) (lf 113813011087502) (lf 113813011087502)) (node (lf 8121131109) (lf 6936696429023057936404) (lf 8121131109) (lf 8121131109))) (node (node (lf 9731956877) (lf 688135) (lf 999907981678657598) (lf 9731956877)) (node (lf 3959840787) (lf 113258019848270) (lf 3959840787) (lf 3959840787)) (node (lf 103971162662587912732344344) (lf 5534689831825006821388) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056379) (lf 6936714444521079078934) (lf 2056379) (lf 2056379))) (node (node (lf 12550627475) (lf 126450683084807) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399003) (lf 124804099866638) (lf 34638710399003) (lf 34638710399003)) (node (lf 1044962122311188646) (lf 1153018271025725452) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3178789) (lf 7010555466210603302938) (lf 3178789) (lf 3178789))) (node (node (lf 8412526037914533249156) (lf 12080283700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 1022425977802244128) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389500973) (lf 7231844330904412749838) (lf 8389500973) (lf 8389500973)) (node (lf 3359063) (lf 846764696245076000) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155653) (lf 3211609) (lf 7305766425083811184672) (lf 155653)) (node (lf 56628540203047) (lf 126455917625396) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 1044959918857977888) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 1153009475066789902) (lf 15906676909) (lf 15906676909))) (node (node (lf 1253509) (lf 3408255) (lf 1153024869840420902) (lf 1253509)) (node (lf 130304007577741) (lf 102262903570490) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192783) (lf 1022435875286089788) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566517) (lf 8560009907512451268628) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879587985) (lf 737285) (lf 1044957172092174398) (lf 11879587985)) (node (lf 12550824083) (lf 1080989262411497556) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043033) (lf 6789068428839538032652) (lf 136903762043033) (lf 136903762043033)) (node (lf 14020088513050675347516) (lf 6789149499130388987926) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12684894363) (lf 1080989263955099748) (lf 12684894363) (lf 12684894363)) (node (lf 94905178124557991190806554) (lf 140754333843470) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66527500755045) (lf 7969822179145682452492) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326245) (lf 7010591495007622332442) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597573) (lf 3490145) (lf 1044923081460154400) (lf 1597573)) (node (lf 7046766631) (lf 1080962874132398132) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 1022413883576811558) (lf 5436416071) (lf 5436416071)) (node (lf 62129722499121) (lf 1153018271159943182) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9597722763) (lf 11678048302) (lf 7969840213335401267248) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 786516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 1044959920871243838) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 828743700665794580) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 16107044871) (lf 1044957172629045318) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 1144039658134208608) (lf 103916265447589) (lf 103916265447589)) (node (lf 17047478478) (lf 7969669056758351577100) (lf 17047478478) (lf 17047478478)) (node (lf 141304358969585) (lf 7010609507207108591638) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1548437) (lf 11543167020) (lf 1548437) (lf 1548437)) (node (lf 33539064504365) (lf 1044959918052671508) (lf 33539064504365) (lf 33539064504365)) (node (lf 136904835916005) (lf 7969885229540465754124) (lf 136904835916005) (lf 136904835916005)) (node (lf 3309873) (lf 999907979262738458) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155205) (lf 3359083) (lf 8560081973902582349860) (lf 1155205)) (node (lf 15637881001) (lf 15435874358) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 1022420481317765168) (lf 1663051) (lf 1663051)) (node (lf 958563) (lf 999906878945787918) (lf 958563) (lf 958563))) (node (node (lf 11610988683) (lf 1144013269854748677) (lf 7010609525898806263864) (lf 11610988683)) (node (lf 855780697969049742) (lf 15301640282) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122610110881991) (lf 15235530832) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303956300009) (lf 140752387735572) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 117657945956486) (lf 117656804573268) (lf 117657945956486) (lf 117657945956486)) (node (lf 31339772698647) (lf 1022405085738827788) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876069) (lf 7305631306099873546252) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 972859988790345750) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 810743596881182766) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 138003608682518) (lf 8523341883) (lf 8523341883)) (node (lf 909421) (lf 5903633721598635327502) (lf 909421) (lf 909421)) (node (lf 3244349) (lf 6494001599448057430048) (lf 3244349) (lf 3244349)))) (node (node (node (lf 335879) (lf 3408249) (lf 999917875538624548) (lf 335879)) (node (lf 33538393350181) (lf 131949717749814) (lf 33538393350181) (lf 33538393350181)) (node (lf 129755929673868) (lf 972878681226281016) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023635) (lf 999881590580625428) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 12483338298) (lf 999903583497863228) (lf 1187857)) (node (lf 132503030833297) (lf 139653278580836) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076770979996205891734) (lf 5534662810227242549260) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445854497302812360888) (lf 6936696430122569564182) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14563877015) (lf 1080981567373705302) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289750265880) (lf 1044959917515800588) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 65427989127239) (lf 7969741114352389636108) (lf 65427989127239) (lf 65427989127239)) (node (lf 3162391) (lf 999887088541499418) (lf 3162391) (lf 3162391))) (node (node (lf 88255274378863047984037892) (lf 8486430111093989425198) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 140752723329050) (lf 14161600707) (lf 14161600707)) (node (lf 1859755) (lf 693632413309550606) (lf 1859755) (lf 1859755)) (node (lf 3408207) (lf 1153018272367902752) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 155655) (lf 3342681) (lf 8560145022098342395936) (lf 155655)) (node (lf 88859811120685952419553286) (lf 139650057355316) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118211393167559) (lf 1022413883442593828) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211023) (lf 999889286759481358) (lf 7584211023) (lf 7584211023))) (node (node (lf 1384593) (lf 3539327) (lf 1153025969352065062) (lf 1384593)) (node (lf 6936768500368374268044) (lf 13825114190) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716465226540187664) (lf 1044959920737026108) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712114405) (lf 7231862348601457147924) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812111379) (lf 786437) (lf 8560181070686570725444) (lf 1812111379)) (node (lf 33538930286629) (lf 1117024657037197396) (lf 33538930286629) (lf 33538930286629)) (node (lf 1117012018962432152) (lf 666609716033650700) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1720444884832141374) (lf 999890386807996438) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1269909) (lf 126452159528967) (lf 1269909) (lf 1269909)) (node (lf 103916399648939) (lf 1022408384810631188) (lf 103916399648939) (lf 103916399648939)) (node (lf 62129454243881) (lf 7231970430594467725324) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260711) (lf 7010609509406131847194) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597575) (lf 3424613) (lf 1044957170078908448) (lf 1597575)) (node (lf 3825606697) (lf 9371981916323250487348) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 1022421580158320678) (lf 5973286981) (lf 5973286981)) (node (lf 111225344864161882050265136) (lf 7010609502809062080526) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10403045515) (lf 98965106638900) (lf 8560145030894435418160) (lf 10403045515)) (node (lf 105015240155307) (lf 16643981396) (lf 105015240155307) (lf 105015240155307)) (node (lf 12544308434414017740820) (lf 124807723745348) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130791) (lf 7010609506107596963860) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840614172431630340) (lf 1015813) (lf 1044953867785797712) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 9371981942711529554020) (lf 134702591025301) (lf 134702591025301)) (node (lf 193520556769360) (lf 5903651734897633214476) (lf 193520556769360) (lf 193520556769360)) (node (lf 141304291852528) (lf 855766397941694486) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 2214813711) (lf 117659287601196) (lf 2214813711) (lf 2214813711)) (node (lf 1423171021246464044) (lf 1022405086409916438) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 136904835915945) (lf 140746884251660) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473719) (lf 999917874867535898) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1105927) (lf 3375473) (lf 828752496758816804) (lf 1105927)) (node (lf 3959808043) (lf 17046683702) (lf 3959808043) (lf 3959808043)) (node (lf 1695947) (lf 138003608895536) (lf 1695947) (lf 1695947)) (node (lf 974899) (lf 122055320797198) (lf 974899) (lf 974899))) (node (node (lf 1417357) (lf 442373) (lf 1153024871048380472) (lf 1417357)) (node (lf 62125695688745) (lf 1015898) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441649815) (lf 17181925456) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456441) (lf 6789095455934860443670) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214797335) (lf 126452897726548) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730989123407855638) (lf 1022418279878557708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 107598678076771388835266596) (lf 8560009903114404757516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244301) (lf 999917874599100438) (lf 3244301) (lf 3244301))) (node (node (lf 10805772432) (lf 113261375242286) (lf 10805772432) (lf 10805772432)) (node (lf 8523341871) (lf 1022407285701640218) (lf 8523341871) (lf 8523341871)) (node (lf 909411) (lf 6936651389728249266190) (lf 909411) (lf 909411)) (node (lf 3547567) (lf 747685504442744864) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335889) (lf 3506553) (lf 999895885439959078) (lf 335889)) (node (lf 90671650296583557193433100) (lf 12482936890) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12322920481182758551566) (lf 1044959920468590648) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056371) (lf 7010456383720266088468) (lf 2056371) (lf 2056371))) (node (node (lf 5435957263) (lf 1144016568389681159) (lf 122058407804988) (lf 5435957263)) (node (lf 1080961229026328720) (lf 139653412798566) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287348821) (lf 6493893502061884063756) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854496202495295672) (lf 720658409120333846) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12416458905) (lf 9060483162) (lf 12416458905) (lf 12416458905)) (node (lf 101716906541208) (lf 1022399588314824718) (lf 101716906541208) (lf 101716906541208)) (node (lf 108202919607636519910162470) (lf 6936768482219049484300) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3162395) (lf 6936714446720102334490) (lf 3162395) (lf 3162395))) (node (node (lf 99517413499043) (lf 98961684086836) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021443) (lf 1022413883174158368) (lf 55531042021443) (lf 55531042021443)) (node (lf 1126029664382959786) (lf 1153006176531857422) (lf 1126029664382959786) (lf 1126029664382959786)) (node (lf 3244369) (lf 828750297735561248) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3473755) (lf 999906880153747488) (lf 286731)) (node (lf 8486285992611741450374) (lf 98962489638964) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044291) (lf 1022424878559035428) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449927727) (lf 7010510423617259749390) (lf 7449927727) (lf 7449927727))) (node (node (lf 1646761) (lf 94564442800135) (lf 999917875672842278) (lf 1646761)) (node (lf 8707709974640019669132) (lf 125358150811726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 140754334220348) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 7010510426915794632724) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 15301640197) (lf 140750642348100) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 126450683084890) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1558312547387064346) (lf 5682272791614206427148) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 141304358953151) (lf 999895884366217238) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10805747853) (lf 1144046255204073479) (lf 10805747853) (lf 10805747853)) (node (lf 105015911211163) (lf 1022420479438716948) (lf 105015911211163) (lf 105015911211163)) (node (lf 62129454227497) (lf 999902480764993548) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359023) (lf 7231979445490303877146) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3424615) (lf 7010510435711887654948) (lf 1335443)) (node (lf 11879653543) (lf 963872580610506806) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 124805710479398) (lf 7047159881) (lf 7047159881)) (node (lf 141303419347121) (lf 1153024868229808142) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 13624369291) (lf 12080701492) (lf 999907980739133488) (lf 13624369291)) (node (lf 105015240155279) (lf 14362083414) (lf 105015240155279) (lf 105015240155279)) (node (lf 48934106488855) (lf 140752723673156) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 1153024868632461332) (lf 16577781975) (lf 16577781975))) (node (node (lf 810731505810817156) (lf 17046683653) (lf 140753058463824) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 9372063008604333998182) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 827491) (lf 6789095450437302304780) (lf 827491) (lf 827491)) (node (lf 3227907) (lf 1153025968278323222) (lf 3227907) (lf 3227907))) (node (node (lf 4228128783) (lf 126455380754476) (lf 4228128783) (lf 4228128783)) (node (lf 12685058221) (lf 846759199962005526) (lf 12685058221) (lf 12685058221)) (node (lf 136905372803273) (lf 1153049057351761932) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277113) (lf 6789140497428692369440) (lf 3277113) (lf 3277113)))) (node (node (node (lf 581639) (lf 3482023) (lf 7969840206738331500580) (lf 581639)) (node (lf 11611234443) (lf 8322187318) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 140749300523056) (lf 13893197963) (lf 13893197963)) (node (lf 111830139851395718072385586) (lf 1044957168870948878) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81605370723237347941498886) (lf 113258757996598) (lf 999907981276004408) (lf 81605370723237347941498886)) (node (lf 11216124826914795094032) (lf 16107044960) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 118211661586583) (lf 140751984681048) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238745) (lf 7969687076654419230742) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3825410069) (lf 136348502523988) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813353) (lf 1022421578413490188) (lf 31339772813353) (lf 31339772813353)) (node (lf 128108474179749) (lf 7969732107153134878732) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162383) (lf 1153049058022850582) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 11677728814) (lf 11476967587) (lf 11476967587)) (node (lf 17047216314) (lf 846761398985261082) (lf 17047216314) (lf 17047216314)) (node (lf 811051) (lf 999881590177972238) (lf 811051) (lf 811051)) (node (lf 3342661) (lf 6789194540624220913696) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598057) (lf 3391869) (lf 7231952430489609371686) (lf 598057)) (node (lf 103915728511147) (lf 125356808634426) (lf 103915728511147) (lf 103915728511147)) (node (lf 122609439694991) (lf 1022421581634715708) (lf 122609439694991) (lf 122609439694991)) (node (lf 9224480056518695862450) (lf 6125039689778361270292) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 13825531982) (lf 140752388063292) (lf 3288604689)) (node (lf 3691421747) (lf 16644014200) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 639588118269378572) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007707) (lf 1153009475603660822) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 9060712538) (lf 1269787) (lf 1269787)) (node (lf 136351858360472) (lf 1022420479036063758) (lf 136351858360472) (lf 136351858360472)) (node (lf 135805189808295) (lf 792710505600253964) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211553) (lf 8560036932408750424090) (lf 3211553) (lf 3211553))) (node (node (lf 125906229502117) (lf 102266661453876) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 1022421579755667488) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584194605) (lf 6789122473134578204686) (lf 7584194605) (lf 7584194605)) (node (lf 3391829) (lf 1153022670414479392) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 8560181050895361425440) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 98962489688116) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 138003608797220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974385) (lf 6936768483318561112078) (lf 1974385) (lf 1974385))) (node (node (lf 1812045835) (lf 1116987273641295879) (lf 999900284157624368) (lf 1812045835)) (node (lf 26941189316623) (lf 13825441870) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 138001460625470) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 792714903646765076) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 15435874309) (lf 122059078893638) (lf 12013723795)) (node (lf 101716973740197) (lf 1144050653250650202) (lf 101716973740197) (lf 101716973740197)) (node (lf 140202699579599) (lf 6789077436038792790028) (lf 140202699579599) (lf 140202699579599)) (node (lf 1153061709118619838) (lf 7969822184643240591382) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1319053) (lf 810742494550982700) (lf 1319053) (lf 1319053)) (node (lf 9224227824150619963546) (lf 124804502519828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108807751456828358694338600) (lf 999903580276637708) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178801) (lf 8560145018799807512602) (lf 3178801) (lf 3178801)))) (node (node (node (lf 106501) (lf 3211625) (lf 6936768495413189017636) (lf 106501)) (node (lf 12416524453) (lf 14362001462) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 1044959919260631078) (lf 14564270277) (lf 14564270277)) (node (lf 132506990739632) (lf 999903580410855438) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1206973497100812292) (lf 1026919677798285319) (lf 999917876343930928) (lf 1206973497100812292)) (node (lf 105015105872015) (lf 136353804124246) (lf 105015105872015) (lf 105015105872015)) (node (lf 12618104419007622332438) (lf 138003609075782) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496543863466164312) (lf 122055723450388) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 118207768879251) (lf 113258758045774) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772796967) (lf 1022398488668962828) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876195) (lf 6493974566855176880140) (lf 1876195) (lf 1876195)) (node (lf 3178761) (lf 1153029266813255702) (lf 3178761) (lf 3178761))) (node (node (lf 4228046863) (lf 139649520484396) (lf 4228046863) (lf 4228046863)) (node (lf 4228341815) (lf 124804636737558) (lf 4228341815) (lf 4228341815)) (node (lf 8855486620552901755048) (lf 666610815545278478) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440955) (lf 738678305187987488) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1630343) (lf 3473779) (lf 999903581887250468) (lf 1630343)) (node (lf 12550758563) (lf 131948912312374) (lf 12550758563) (lf 12550758563)) (node (lf 1941701) (lf 882806688678707256) (lf 1941701) (lf 1941701)) (node (lf 2007251) (lf 6789077440436839301140) (lf 2007251) (lf 2007251))) (node (node (lf 927820697673220230) (lf 126452897726518) (lf 999917876880801848) (lf 927820697673220230)) (node (lf 132503030849709) (lf 126459138850916) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804116066455) (lf 17181925598) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185273) (lf 6051252714582900473878) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5973155865) (lf 117656804606038) (lf 5973155865) (lf 5973155865)) (node (lf 66524279136281) (lf 124803965648908) (lf 66524279136281) (lf 66524279136281)) (node (lf 8707908163813707907236) (lf 6789149493632830849036) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227925) (lf 6936696432321592819738) (lf 3227925) (lf 3227925))) (node (node (lf 8338730055520019054755) (lf 136351119769646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 124804905173018) (lf 4765294659) (lf 4765294659)) (node (lf 2056429) (lf 6493947546356924235790) (lf 2056429) (lf 2056429)) (node (lf 3260743) (lf 792721500716531744) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253511) (lf 3506557) (lf 1153022670817132582) (lf 1253511)) (node (lf 97318390243469) (lf 12483264570) (lf 97318390243469) (lf 97318390243469)) (node (lf 122059683872910) (lf 1022425979681292348) (lf 122059683872910) (lf 122059683872910)) (node (lf 8121131093) (lf 7010483405318030360596) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805715087) (lf 1106004) (lf 122058542022718) (lf 10805715087)) (node (lf 12550840499) (lf 1035941170838765646) (lf 12550840499) (lf 12550840499)) (node (lf 103972048106303450790821912) (lf 5903624713299868942348) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1711436586065756268) (lf 7010501420816051503126) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12550627467) (lf 131948912312327) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 1022435872199081998) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076843046387410583718) (lf 7010591487311040937996) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195173) (lf 7231916395095520575514) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113556504708) (lf 117659824472116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 124805307826208) (lf 1630279) (lf 1630279)) (node (lf 16175177957) (lf 720654011073822734) (lf 16175177957) (lf 16175177957)) (node (lf 3408215) (lf 999902482107170848) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286725) (lf 3227993) (lf 855771895499833376) (lf 286725)) (node (lf 88858040197222780681601030) (lf 131953475846196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 140752723378208) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941677) (lf 6789140487533087719438) (lf 1941677) (lf 1941677))) (node (node (lf 1384581) (lf 3441023) (lf 7231979452087373643814) (lf 1384581)) (node (lf 103915460010125) (lf 102262903619642) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192777) (lf 122058407960636) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852564565) (lf 1153009475469443092) (lf 7852564565) (lf 7852564565))) (node (node (lf 792721505079378060) (lf 1089626) (lf 140752388079678) (lf 792721505079378060)) (node (lf 837768498751226002) (lf 1117018059967332436) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136354006221000) (lf 7010429357724455305228) (lf 136354006221000) (lf 136354006221000)) (node (lf 2089087) (lf 7010510428015306260502) (lf 2089087) (lf 2089087))) (node (node (lf 1319067) (lf 1117018059967332359) (lf 1319067) (lf 1319067)) (node (lf 105016045559987) (lf 1022401787740766228) (lf 105016045559987) (lf 105016045559987)) (node (lf 57731273498697) (lf 999900281741705228) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162407) (lf 828746999200677914) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1138823) (lf 3514795) (lf 140748226428960) (lf 1138823)) (node (lf 3288670245) (lf 98964368785460) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 1022418281623388198) (lf 5973286983) (lf 5973286983)) (node (lf 62129454063665) (lf 7010591488410552565774) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403029131) (lf 95663551791111) (lf 999902483180912688) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 15301640276) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933972254741) (lf 1130531062570352702) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 7969822183543728963604) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 16107233392) (lf 140752388145222) (lf 1220629)) (node (lf 103916265447573) (lf 1080990361923141728) (lf 103916265447573) (lf 103916265447573)) (node (lf 139652943757518) (lf 999881590043754508) (lf 139652943757518) (lf 139652943757518)) (node (lf 141304291852528) (lf 999902481436082198) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 1548429) (lf 102266124582956) (lf 1548429) (lf 1548429)) (node (lf 68723570860085) (lf 140752723279892) (lf 68723570860085) (lf 68723570860085)) (node (lf 136905372803303) (lf 999907978323214348) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424565) (lf 1153030366593335322) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1220741) (lf 3391851) (lf 1153018272636338212) (lf 1220741)) (node (lf 1400875) (lf 16107044918) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 1022424879364341808) (lf 6107553867) (lf 6107553867)) (node (lf 958547) (lf 1153029266276384782) (lf 958547) (lf 958547))) (node (node (lf 1155211) (lf 1144013270325116980) (lf 846777890384609336) (lf 1155211)) (node (lf 855780147877691534) (lf 15435874394) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804653084887) (lf 16846143568) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303956299993) (lf 5903651740395191353366) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 117657878806662) (lf 9060434004) (lf 117657878806662) (lf 117657878806662)) (node (lf 30239992635415) (lf 1022407284762116108) (lf 30239992635415) (lf 30239992635415)) (node (lf 57731139018789) (lf 720652911562194956) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326217) (lf 122055857668118) (lf 3326217) (lf 3326217))) (node (node (lf 6509830169) (lf 11677384750) (lf 6509830169) (lf 6509830169)) (node (lf 4228309039) (lf 1044959918186889238) (lf 4228309039) (lf 4228309039)) (node (lf 893027) (lf 6124994650483552600078) (lf 893027) (lf 893027)) (node (lf 3277117) (lf 6789149504627947126816) (lf 3277117) (lf 3277117)))) (node (node (node (lf 598023) (lf 3424633) (lf 1153040262869221412) (lf 598023)) (node (lf 26941055082509) (lf 1144046255204073526) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1022435875017654328) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 1153003977911222292) (lf 2023603) (lf 2023603))) (node (node (lf 1140973581) (lf 12482723847) (lf 1153025970828460092) (lf 1140973581)) (node (lf 797232803100295312) (lf 131956831289446) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798002144061472918) (lf 5903597691702104670220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812229816) (lf 7010483406417541988374) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10805780629) (lf 1117010364392734806) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289616048152) (lf 140752723214348) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 57731273252903) (lf 999890386136907788) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211543) (lf 8560009910810986151962) (lf 3211543) (lf 3211543))) (node (node (lf 88255274414891845003001860) (lf 8855364992568851546158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161633475) (lf 140754333941786) (lf 14161633475) (lf 14161633475)) (node (lf 2056395) (lf 7969687072256372719630) (lf 2056395) (lf 2056395)) (node (lf 3440975) (lf 6936804522011184791584) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 286727) (lf 3359067) (lf 1153025968949411872) (lf 286727)) (node (lf 127004935774371) (lf 927840485727911988) (lf 127004935774371) (lf 127004935774371)) (node (lf 127008023060679) (lf 1022418281489170468) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584210991) (lf 8560027918612425900046) (lf 7584210991) (lf 7584210991))) (node (node (lf 1646737) (lf 11543085061) (lf 999907980068044838) (lf 1646737)) (node (lf 8707709976289488486564) (lf 117661569302606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901350691461298454544) (lf 140750105632828) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712114357) (lf 738671708118220820) (lf 16712114357) (lf 16712114357))) (node (node (lf 3422724115) (lf 1089632) (lf 1153030369411907652) (lf 3422724115)) (node (lf 33538930286613) (lf 1144046255204073556) (lf 33538930286613) (lf 33538930286613)) (node (lf 1117012018962432152) (lf 7969660049559096819724) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1720444884832075838) (lf 1153012774138593302) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12684845197) (lf 1144040758250029158) (lf 12684845197) (lf 12684845197)) (node (lf 103916399583387) (lf 1022413882368851988) (lf 103916399583387) (lf 103916399583387)) (node (lf 66527500755017) (lf 7305757406889440149516) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309863) (lf 999902481704517658) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3457381) (lf 140752387833888) (lf 1204363)) (node (lf 7046832169) (lf 9372026952319524274228) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 1130507971215212582) (lf 7047028805) (lf 7047028805)) (node (lf 13577312605488510795824) (lf 7969840194643703595022) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11476787339) (lf 12080021509) (lf 1153025970023153712) (lf 11476787339)) (node (lf 97318524510351) (lf 1015892) (lf 97318524510351) (lf 97318524510351)) (node (lf 12544308436063486509076) (lf 1022435875822960708) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712130775) (lf 846758099175309332) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981059645284720644) (lf 1089660) (lf 140751984590928) (lf 10182981059645284720644)) (node (lf 103915996881045) (lf 9372026978707803340900) (lf 103915996881045) (lf 103915996881045)) (node (lf 193520556769312) (lf 6051225687487578062860) (lf 193520556769312) (lf 193520556769312)) (node (lf 17249009904) (lf 7969849206241004863510) (lf 17249009904) (lf 17249009904))) (node (node (lf 4228128795) (lf 11543461932) (lf 4228128795) (lf 4228128795)) (node (lf 103916399665325) (lf 1022407285433204758) (lf 103916399665325) (lf 103916399665325)) (node (lf 136905372803301) (lf 999917873928011788) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522871) (lf 1044957169676255258) (lf 3522871) (lf 3522871)))) (node (node (node (lf 122887) (lf 3408241) (lf 1153022670682914852) (lf 122887)) (node (lf 11745468587) (lf 113256140750902) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 1044959919931719728) (lf 1663171) (lf 1663171)) (node (lf 811091) (lf 140747018469390) (lf 811091) (lf 811091))) (node (node (lf 1171471) (lf 1089590) (lf 855785089639366712) (lf 1171471)) (node (lf 62125695672361) (lf 17046683738) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415255) (lf 124809469689944) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956283625) (lf 6936669408524805292054) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3825410071) (lf 131950321729620) (lf 3825410071) (lf 3825410071)) (node (lf 93696104703966975552176150) (lf 1130504670935449612) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 130307766132901) (lf 1153009474932572172) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260685) (lf 1153040261929697302) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 11677630510) (lf 1335331) (lf 1335331)) (node (lf 140200551866543) (lf 1022408385213284378) (lf 140200551866543) (lf 140200551866543)) (node (lf 909387) (lf 7010438366023221690382) (lf 909387) (lf 909387)) (node (lf 3195205) (lf 999890387479085088) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598033) (lf 3187075) (lf 8560081975002093977638) (lf 598033)) (node (lf 90673421238059478307651620) (lf 117660227125306) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920480632667160590) (lf 140752723574840) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1859795) (lf 999883789603913748) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 13825064965) (lf 140750105477180) (lf 2214731789)) (node (lf 1080961229026295952) (lf 136355548954736) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526426882133) (lf 6789041407241773760524) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056315) (lf 7969714098252183502870) (lf 2056315) (lf 2056315))) (node (node (lf 14563942553) (lf 126452897726554) (lf 14563942553) (lf 14563942553)) (node (lf 136351858458792) (lf 1022401787338113038) (lf 136351858458792) (lf 136351858458792)) (node (lf 108203214782563297027211302) (lf 7010555458514021908492) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359007) (lf 738675006653104154) (lf 3359007) (lf 3359007))) (node (node (lf 125905692565667) (lf 98962489393204) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042054213) (lf 1022418281220735008) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941613) (lf 6051252710184853962766) (lf 1941613) (lf 1941613)) (node (lf 3260753) (lf 7969822190140798730272) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 8560172043696106668064) (lf 548875)) (node (lf 1035920284480454790) (lf 1026919677798547508) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023109831) (lf 1022425978070679588) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523735119) (lf 999890386271125518) (lf 8523735119) (lf 8523735119))) (node (node (lf 7379454317793767374980) (lf 1026915281966759980) (lf 1153040263003439142) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 126457662455886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107603027) (lf 1022424880303865918) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 999890386673778708) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 15301910628) (lf 8560262135479863541828) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 131948912312410) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1558312547386998810) (lf 5903633720499123699724) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 141304358756543) (lf 1153018271696814102) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12684894357) (lf 1144046255808168048) (lf 12684894357) (lf 12684894357)) (node (lf 102816351084699) (lf 1130507970007253012) (lf 102816351084699) (lf 102816351084699)) (node (lf 66527500738633) (lf 1153024868095590412) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408175) (lf 855768596964950042) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3457383) (lf 999890387747520548) (lf 1597587)) (node (lf 12416524455) (lf 102261024309302) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 1022435873809694758) (lf 13490512069) (lf 13490512069)) (node (lf 141303419314353) (lf 7231979438893234110478) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7453250302387237781643) (lf 98961684070407) (lf 1153030368069730352) (lf 7453250302387237781643)) (node (lf 105015105904807) (lf 125358687682646) (lf 105015105904807) (lf 105015105904807)) (node (lf 12618104419557713788998) (lf 140754334285892) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2039929) (lf 855765298430066708) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 17046741118) (lf 140752388292696) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1144046255204171888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 843875) (lf 999883789067042828) (lf 843875) (lf 843875)) (node (lf 3416479) (lf 882787995705966614) (lf 3416479) (lf 3416479))) (node (node (lf 1812127759) (lf 131952938975276) (lf 1812127759) (lf 1812127759)) (node (lf 103916332548268) (lf 1022420479572934678) (lf 103916332548268) (lf 103916332548268)) (node (lf 136905372803241) (lf 5534689832924518449166) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309881) (lf 6936714450018637217824) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1171591) (lf 3359091) (lf 999902482375606308) (lf 1171591)) (node (lf 11745452195) (lf 117656066375734) (lf 11745452195) (lf 11745452195)) (node (lf 1663173) (lf 140754334122032) (lf 1663173) (lf 1663173)) (node (lf 2023669) (lf 140752387686414) (lf 2023669) (lf 2023669))) (node (node (lf 113811198713999) (lf 8926216246) (lf 122058139369528) (lf 113811198713999)) (node (lf 11216124826914660876304) (lf 16643981408) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804653068487) (lf 140752723837016) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641238713) (lf 999883789738131478) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5972893717) (lf 9060712532) (lf 5972893717) (lf 5972893717)) (node (lf 31339772813337) (lf 1130507969470382092) (lf 31339772813337) (lf 31339772813337)) (node (lf 134705543946405) (lf 999889286625263628) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211535) (lf 6051252716781923729434) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 125356003328046) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044462) (lf 1022420479841370138) (lf 139650796044462) (lf 139650796044462)) (node (lf 614443) (lf 8559964868217642598414) (lf 614443) (lf 614443)) (node (lf 3162439) (lf 6936768493214165762080) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605869320014184452) (lf 3416479) (lf 828753596270444582) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 126456320278586) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609439662223) (lf 882808887701962812) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007157) (lf 6493974571253223391252) (lf 2007157) (lf 2007157))) (node (node (lf 5436088337) (lf 688133) (lf 1153049060572987452) (lf 5436088337)) (node (lf 3959857203) (lf 139654620758136) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332377) (lf 999877191997177868) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007675) (lf 6125057705276382412822) (lf 1007675) (lf 1007675))) (node (node (lf 6107389979) (lf 139647037456474) (lf 6107389979) (lf 6107389979)) (node (lf 1116994424494424216) (lf 1022424877082640398) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1108013067185963206) (lf 7969786150348663422988) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3244321) (lf 1153012774407028762) (lf 3244321) (lf 3244321))) (node (node (lf 6641602578041397330052) (lf 9371783757939645825076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369543875) (lf 1130507970812559392) (lf 15369543875) (lf 15369543875)) (node (lf 8389501029) (lf 6936696425724523053070) (lf 8389501029) (lf 8389501029)) (node (lf 3424597) (lf 7010609512704666730528) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1153030366995988512) (lf 1138821)) (node (lf 2751782949) (lf 98964368736308) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 1044959919126413348) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856913489) (lf 7010555459613533536270) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2885787659) (lf 1144008871808172039) (lf 8560118009296671146032) (lf 2885787659)) (node (lf 34637904994319) (lf 139651802185806) (lf 34637904994319) (lf 34637904994319)) (node (lf 117661905731730) (lf 1022435875420307518) (lf 117661905731730) (lf 117661905731730)) (node (lf 8523800679) (lf 999895884231999508) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 15436128358) (lf 140750776565830) (lf 14161207443)) (node (lf 101716973740181) (lf 139646433460314) (lf 101716973740181) (lf 101716973740181)) (node (lf 139652943757518) (lf 6936651388628737638412) (lf 139652943757518) (lf 139652943757518)) (node (lf 9445881521099733975230) (lf 999900282412793878) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1548449) (lf 98967589650476) (lf 1548449) (lf 1548449)) (node (lf 9224218816401005428890) (lf 1022435872601735188) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108807751488355205487591464) (lf 882782498147827724) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211569) (lf 1153025968546758682) (lf 3211569) (lf 3211569)))) (node (node (node (lf 172037) (lf 3260777) (lf 7010555471708161441828) (lf 172037)) (node (lf 15637749925) (lf 737334) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 140754334040102) (lf 15638012101) (lf 15638012101)) (node (lf 140753663525040) (lf 8560145012202737745934) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1206988890263601156) (lf 1026919680147488820) (lf 1153040263674527792) (lf 1206988890263601156)) (node (lf 855780697969082534) (lf 14362312790) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 122610110882003) (lf 1044959921408114758) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543863466164280) (lf 140747421122580) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 83573018345606) (lf 963883579015348302) (lf 83573018345606) (lf 83573018345606)) (node (lf 31339772796951) (lf 1022399588180606988) (lf 31339772796951) (lf 31339772796951)) (node (lf 1892579) (lf 6789122472035066576908) (lf 1892579) (lf 1892579)) (node (lf 3211529) (lf 891795194960723990) (lf 3211529) (lf 3211529))) (node (node (lf 1288063580436119566) (lf 8855464070661142249516) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 69823216705591) (lf 972859989528608790) (lf 69823216705591) (lf 69823216705591)) (node (lf 9150634525732254580904) (lf 999880490666328078) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473723) (lf 999889287967440928) (lf 3473723) (lf 3473723)))) (node (node (node (lf 57349) (lf 3539315) (lf 1153025969217847332) (lf 57349)) (node (lf 12550758539) (lf 8322285622) (lf 12550758539) (lf 12550758539)) (node (lf 1613965) (lf 1022424879901212728) (lf 1613965) (lf 1613965)) (node (lf 2007219) (lf 7010438369321756573716) (lf 2007219) (lf 2007219))) (node (node (lf 7600842263877932630150) (lf 9060712502) (lf 1153040264211398712) (lf 7600842263877932630150)) (node (lf 132503030849705) (lf 131956697071716) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798002144061571270) (lf 140753059471464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956054201) (lf 6125039690877872898070) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10268893333) (lf 117656804655190) (lf 10268893333) (lf 10268893333)) (node (lf 66524279119913) (lf 1022435872064864268) (lf 66524279119913) (lf 66524279119913)) (node (lf 9003056068993060733092) (lf 6936723446222775697420) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277077) (lf 7010483408616565243930) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 11677958190) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 1022435873004388378) (lf 13356277955) (lf 13356277955)) (node (lf 1941707) (lf 6789095451536813932558) (lf 1941707) (lf 1941707)) (node (lf 3293511) (lf 7969786161343779700768) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1384583) (lf 3539325) (lf 7010609516003201613862) (lf 1384583)) (node (lf 130304007577765) (lf 139650460008506) (lf 130304007577765) (lf 130304007577765)) (node (lf 122059683840142) (lf 103360737443900) (lf 122059683840142) (lf 122059683840142)) (node (lf 8121131061) (lf 720657309608706068) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879456911) (lf 14362001413) (lf 999917877283455038) (lf 11879456911)) (node (lf 12148170915) (lf 8322236500) (lf 12148170915) (lf 12148170915)) (node (lf 103972048137830297584074776) (lf 6051198665889813790732) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14020088513050675347516) (lf 7305649325995941199894) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 102264984453258) (lf 139646433230853) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550665754) (lf 138003608616974) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108012517094375590) (lf 7231952416195958210572) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3227941) (lf 7969786158045244817434) (lf 3227941) (lf 3227941))) (node (node (lf 8412526040113757855876) (lf 12080332852) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 47834058006599) (lf 1022435873407041568) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974509) (lf 7969714093854136991758) (lf 1974509) (lf 1974509)) (node (lf 3424599) (lf 8560136014899087638560) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548869) (lf 3277145) (lf 7969849211738563002400) (lf 548869)) (node (lf 88859811084653856798556166) (lf 136351522422836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 140754333990944) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211047) (lf 6936714440123032567822) (lf 7584211047) (lf 7584211047))) (node (node (lf 1646725) (lf 3473791) (lf 855775194034716710) (lf 1646725)) (node (lf 130304812884133) (lf 9372026955618059157562) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192721) (lf 138003608993852) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852564533) (lf 6493992585651732906004) (lf 7852564533) (lf 7852564533))) (node (node (lf 1204243) (lf 737287) (lf 1153049060707205182) (lf 1204243)) (node (lf 1482805) (lf 1080990361923141716) (lf 1482805) (lf 1482805)) (node (lf 119311374549144) (lf 7231790286609372577804) (lf 119311374549144) (lf 119311374549144)) (node (lf 1720444884832141422) (lf 7305658333195195957270) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10403094669) (lf 1144039658738401380) (lf 10403094669) (lf 10403094669)) (node (lf 105016045559979) (lf 1022405086275698708) (lf 105016045559979) (lf 105016045559979)) (node (lf 66528037642343) (lf 1153022669072302092) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211559) (lf 999900282681229338) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204359) (lf 3375461) (lf 999917875270189088) (lf 1204359)) (node (lf 3825541157) (lf 9371972909123995729972) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 846767996055027750) (lf 7047028807) (lf 7047028807)) (node (lf 13577312605488510992464) (lf 999900281875922958) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476770955) (lf 1144009971924451374) (lf 1153024870511509552) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 15435874388) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308436063486623812) (lf 140754334236734) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986667575) (lf 8560117993903508357140) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836929063844724740) (lf 16643981317) (lf 1153049061244076102) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 126452159529056) (lf 101716973625493) (lf 101716973625493)) (node (lf 139652943757518) (lf 8559964867118130970636) (lf 139652943757518) (lf 139652943757518)) (node (lf 17249059064) (lf 1153024868766679062) (lf 17249059064) (lf 17249059064))) (node (node (lf 846764701211852940) (lf 113261241024556) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 68723570860077) (lf 140754333892628) (lf 68723570860077) (lf 68723570860077)) (node (lf 132506789404873) (lf 972854491232206860) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408183) (lf 122056126103578) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1351813) (lf 3457387) (lf 6936804524210208047140) (lf 1351813)) (node (lf 3154485291) (lf 16643981366) (lf 3154485291) (lf 3154485291)) (node (lf 6107521091) (lf 124806381568048) (lf 6107521091) (lf 6107521091)) (node (lf 958515) (lf 1153030365788028942) (lf 958515) (lf 958515))) (node (node (lf 11611021453) (lf 1144013270459334708) (lf 999902483717783608) (lf 11611021453)) (node (lf 1450033) (lf 16107044954) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 127558583386192) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956299961) (lf 6051225692985136201750) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1253401) (lf 125353251864660) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 1022408384273760268) (lf 34638307581975) (lf 34638307581975)) (node (lf 107598678076773038304280644) (lf 7969714092754625363980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178765) (lf 1044917583902015510) (lf 3178765) (lf 3178765))) (node (node (lf 6509830161) (lf 95663954509870) (lf 6509830161) (lf 6509830161)) (node (lf 69823216672815) (lf 140754333909014) (lf 69823216672815) (lf 69823216672815)) (node (lf 893003) (lf 6493929531958414721038) (lf 893003) (lf 893003)) (node (lf 3309885) (lf 7010510433512864399392) (lf 3309885) (lf 3309885)))) (node (node (node (lf 204805) (lf 3449251) (lf 6789194543922755797030) (lf 204805)) (node (lf 33538393350157) (lf 136347764326454) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523106831) (lf 124809469427768) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056419) (lf 5903651739295679725588) (lf 2056419) (lf 2056419))) (node (node (lf 2214731791) (lf 12483354682) (lf 1153029269363392572) (lf 2214731791)) (node (lf 1080961229026328744) (lf 136354877866086) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9076798001593970114710) (lf 6051171644292049518604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9187586568371679461560) (lf 7231844335302459260950) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12416393365) (lf 117656066375687) (lf 12416393365) (lf 12416393365)) (node (lf 136901614280873) (lf 140754333827084) (lf 136901614280873) (lf 136901614280873)) (node (lf 108203214782563847118798918) (lf 1153012773467504652) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227927) (lf 1153009475872096282) (lf 3227927) (lf 3227927))) (node (node (lf 88255274414894044026257412) (lf 95665833852974) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8338874188302428700867) (lf 1022407286104293408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056363) (lf 999883789201260558) (lf 2056363) (lf 2056363)) (node (lf 3457359) (lf 7010591498306157215776) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548871) (lf 3391835) (lf 882793493264105504) (lf 548871)) (node (lf 127005338443943) (lf 8486430114392524308532) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211393151171) (lf 846766896543399972) (lf 118211393151171) (lf 118211393151171)) (node (lf 8523735143) (lf 1153011674090078222) (lf 8523735143) (lf 8523735143))) (node (node (lf 1384601) (lf 11543814188) (lf 1153030367398641702) (lf 1384601)) (node (lf 8707655931444491223180) (lf 13825163342) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716473473078722576) (lf 140752723607612) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16443547829) (lf 1153011674492731412) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812127763) (lf 786439) (lf 972885277557784644) (lf 1812127763)) (node (lf 31339638464533) (lf 117654187360342) (lf 31339638464533) (lf 31339638464533)) (node (lf 136354006106264) (lf 999880490532110348) (lf 136354006106264) (lf 136354006106264)) (node (lf 14093884496544902529086) (lf 6789194535126662774806) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269901) (lf 131950321827952) (lf 1269901) (lf 1269901)) (node (lf 105015911276715) (lf 1022418280415428628) (lf 105015911276715) (lf 105015911276715)) (node (lf 66528037642341) (lf 846753701128798220) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457325) (lf 8560136011600552755226) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3359079) (lf 1153049058693939232) (lf 1335435)) (node (lf 7046897705) (lf 12482723894) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 1022424878693253158) (lf 5973352521) (lf 5973352521)) (node (lf 141303419347177) (lf 999902480899211278) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624270987) (lf 12080685108) (lf 999906881227489328) (lf 13624270987)) (node (lf 105015240155303) (lf 17046683732) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761367) (lf 138003609059396) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 999902481301864468) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147925139) (lf 1015815) (lf 127558247841872) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 9372063007504822370404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 193520556703776) (lf 6125012663782550487052) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162371) (lf 999903580947726358) (lf 3162371) (lf 3162371))) (node (node (lf 2214780943) (lf 11543511084) (lf 2214780943) (lf 2214780943)) (node (lf 12685107381) (lf 1022408384944848918) (lf 12685107381) (lf 12685107381)) (node (lf 132506789388489) (lf 1153040261258608652) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178809) (lf 140752387784730) (lf 3178809) (lf 3178809)))) (node (node (node (lf 188423) (lf 3441009) (lf 7010609514903689986084) (lf 188423)) (node (lf 11611234467) (lf 1035941170838618166) (lf 11611234467) (lf 11611234467)) (node (lf 1663115) (lf 140749300326448) (lf 1663115) (lf 1663115)) (node (lf 811059) (lf 999917874062229518) (lf 811059) (lf 811059))) (node (node (lf 5301739535) (lf 442375) (lf 999903583229427768) (lf 5301739535)) (node (lf 11215841098488869093392) (lf 15301640288) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976631495) (lf 138003609223256) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303956283609) (lf 7010456384819777716246) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5972893719) (lf 131950455947348) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730988573316399126) (lf 846753702403866636) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705812644037) (lf 6936714439023520940044) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293453) (lf 1044957169407819798) (lf 3293453) (lf 3293453))) (node (node (lf 2617548835) (lf 117659421818926) (lf 2617548835) (lf 2617548835)) (node (lf 12819316910) (lf 1022413882771505178) (lf 12819316910) (lf 12819316910)) (node (lf 909355) (lf 675618014800035854) (lf 909355) (lf 909355)) (node (lf 3227973) (lf 8560036935707285307424) (lf 3227973) (lf 3227973)))) (node (node (node (lf 335897) (lf 3219847) (lf 1153018272770555942) (lf 335897)) (node (lf 90673421238059478307602444) (lf 12482986042) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609439695047) (lf 140754334187576) (lf 122609439695047) (lf 122609439695047)) (node (lf 1859763) (lf 1153006176934510612) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 13825515598) (lf 999917877149237308) (lf 3288473613)) (node (lf 1080961228892078224) (lf 16107143280) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526963769431) (lf 6936615359831718608908) (lf 66526963769431) (lf 66526963769431)) (node (lf 1024123) (lf 999887088273063958) (lf 1024123) (lf 1024123))) (node (node (lf 14564139161) (lf 131950321729626) (lf 14564139161) (lf 14564139161)) (node (lf 136351858458776) (lf 1022405085873045518) (lf 136351858458776) (lf 136351858458776)) (node (lf 135805324288167) (lf 7231916387398939181068) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408159) (lf 999889287564787738) (lf 3408159) (lf 3408159))) (node (node (lf 125906229436579) (lf 1116991671687888948) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953868501719538221060) (lf 846764697520144416) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7584194661) (lf 6125039686479826386958) (lf 7584194661) (lf 7584194661)) (node (lf 3342673) (lf 999900283083882528) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 1153029267484344352) (lf 286739)) (node (lf 1035923583082487942) (lf 1116991671688134708) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7896134315035445444742) (lf 124805576261668) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523735087) (lf 1153012773601722382) (lf 8523735087) (lf 8523735087))) (node (node (lf 1138699) (lf 1035922479140667399) (lf 140752387883046) (lf 1138699)) (node (lf 1433647) (lf 131955220676686) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1130512370872401982) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 6789194534027151147028) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 15301640199) (lf 1153040265016705092) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 139646433230938) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12765696388194831515674) (lf 6124994649384040972300) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140204310257855) (lf 7010591492808599076886) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1319061) (lf 139647037456508) (lf 1319061) (lf 1319061)) (node (lf 9224227824150620029098) (lf 1022424877485293588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66527500738601) (lf 855760900383555596) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440943) (lf 7969849208440028119066) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597603) (lf 3539303) (lf 1153012775078117412) (lf 1597603)) (node (lf 15637749927) (lf 13825065014) (lf 15637749927) (lf 15637749927)) (node (lf 14564270279) (lf 122056931565606) (lf 14564270279) (lf 14564270279)) (node (lf 140753663525096) (lf 855761999895183374) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1155085) (lf 98962489376775) (lf 122057602498608) (lf 1155085)) (node (lf 96218744414351) (lf 126458199326806) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104419557713788950) (lf 124807857963078) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528305946681) (lf 999903580813508628) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5838921751) (lf 17046683655) (lf 1153049062452035672) (lf 5838921751)) (node (lf 9002857884217955877012) (lf 138001326563388) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 811075) (lf 6051252709085342334988) (lf 811075) (lf 811075)) (node (lf 3514795) (lf 7969876227838769135638) (lf 3514795) (lf 3514795))) (node (node (lf 4228079639) (lf 136350985551916) (lf 4228079639) (lf 4228079639)) (node (lf 1564735) (lf 1022424877619511318) (lf 1564735) (lf 1564735)) (node (lf 9150666052579048063176) (lf 6124985643284297842702) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359035) (lf 7010501426313609642016) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1237127) (lf 3391859) (lf 1153024869706203172) (lf 1237127)) (node (lf 12550791339) (lf 6443188278) (lf 12550791339) (lf 12550791339)) (node (lf 13624713357) (lf 846777891659677752) (lf 13624713357) (lf 13624713357)) (node (lf 2056437) (lf 1153049057485979662) (lf 2056437) (lf 2056437))) (node (node (lf 113811198697611) (lf 9060433974) (lf 1044936275599687736) (lf 113811198697611)) (node (lf 97318524526761) (lf 1015904) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609976533143) (lf 140754334449752) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641107641) (lf 8559982887014198624278) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3825475609) (lf 139646903238740) (lf 3825475609) (lf 3825475609)) (node (lf 66524279136309) (lf 1022424876948422668) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003074085041039229124) (lf 1153011673955860492) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178773) (lf 6493974574551758274586) (lf 3178773) (lf 3178773))) (node (node (lf 11476983971) (lf 126455514972206) (lf 11476983971) (lf 11476983971)) (node (lf 17047216302) (lf 1022424877887946778) (lf 17047216302) (lf 17047216302)) (node (lf 109412288176133264657432618) (lf 1153003977508569102) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211591) (lf 7010555469509138186272) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1106053) (lf 3441021) (lf 999900283486535718) (lf 1106053)) (node (lf 103915460059301) (lf 131953878499386) (lf 103915460059301) (lf 103915460059301)) (node (lf 122059683872966) (lf 1022424880169648188) (lf 122059683872966) (lf 122059683872966)) (node (lf 8389599349) (lf 6789122476433113088020) (lf 8389599349) (lf 8389599349))) (node (node (lf 5436219409) (lf 1089620) (lf 7969876249829001691198) (lf 5436219409)) (node (lf 3959873587) (lf 17046683772) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769369) (lf 1152999579327774732) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089211) (lf 6789140491931134230550) (lf 2089211) (lf 2089211))) (node (node (lf 10404369013426299748362) (lf 125351037239303) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1531963) (lf 1022425976594284558) (lf 1531963) (lf 1531963)) (node (lf 1108013067185963174) (lf 999895883695128588) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3277089) (lf 6789194537325686030362) (lf 3277089) (lf 3277089))) (node (node (lf 8412490009117514285188) (lf 113261777895476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369576645) (lf 1022424878290599968) (lf 15369576645) (lf 15369576645)) (node (lf 7315693613) (lf 7010483402019495477262) (lf 7315693613) (lf 7315693613)) (node (lf 3490133) (lf 7231970441589584003104) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 972865486348484640) (lf 1204357)) (node (lf 3288670247) (lf 1026919677798645812) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 140752723410980) (lf 1646665) (lf 1646665)) (node (lf 62129722695761) (lf 999895883829346318) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5033271307) (lf 11678031918) (lf 1153022671488221232) (lf 5033271307)) (node (lf 34637770711055) (lf 14362001492) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369477) (lf 1130522266477199422) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523800663) (lf 1153018271562596372) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 16107044869) (lf 999917877820325958) (lf 12013756563)) (node (lf 103915996995749) (lf 1035953265466703968) (lf 103915996995749) (lf 103915996995749)) (node (lf 14967029966) (lf 7010438364923710062604) (lf 14967029966) (lf 14967029966)) (node (lf 1153061709118423230) (lf 8560117995003019984918) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 12684796045) (lf 7896017206044386557996) (lf 12684796045) (lf 12684796045)) (node (lf 9224227823600260169882) (lf 124809469132820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108807751488355205353373736) (lf 8560172032700990390284) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244337) (lf 1153029267081691162) (lf 3244337) (lf 3244337)))) (node (node (node (lf 303109) (lf 3309929) (lf 7969786163542802956324) (lf 303109)) (node (lf 12416589993) (lf 786486) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 1022418282294476848) (lf 15638143177) (lf 15638143177)) (node (lf 140753663492272) (lf 1153025967741452302) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 1206988890464952324) (lf 1035926879402246196) (lf 140752387964976) (lf 1206988890464952324)) (node (lf 792729753094504590) (lf 139652339056726) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 119311441748167) (lf 140754334302278) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466033208) (lf 999917874464882708) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 963853893275631750) (lf 113258758094926) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930791) (lf 1130485979237498892) (lf 34638441930791) (lf 34638441930791)) (node (lf 1859779) (lf 7010483400919983849484) (lf 1859779) (lf 1859779)) (node (lf 3227913) (lf 999907978994302998) (lf 3227913) (lf 3227913))) (node (node (lf 1288063580436086798) (lf 1035922480617537580) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 4228341807) (lf 1022435872735952918) (lf 4228341807) (lf 4228341807)) (node (lf 9150666052579047833768) (lf 1153002877996924942) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3506491) (lf 8560027928508030550048) (lf 3506491) (lf 3506491)))) (node (node (node (lf 139271) (lf 3252619) (lf 999907979933827108) (lf 139271)) (node (lf 6862972516324592599178) (lf 1035953265466703926) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906414733) (lf 1022425979412856888) (lf 15906414733) (lf 15906414733)) (node (lf 2056439) (lf 675621313334919188) (lf 2056439) (lf 2056439))) (node (node (lf 927837190414786694) (lf 139647037456438) (lf 140752388030520) (lf 927837190414786694)) (node (lf 132503030849681) (lf 136354743648356) (lf 132503030849681) (lf 132503030849681)) (node (lf 8191327264458147414166) (lf 140754334580840) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136904835801273) (lf 6493974572352735019030) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805780631) (lf 1026938369496236039) (lf 10805780631) (lf 10805780631)) (node (lf 11511025036863824265240) (lf 124809469067276) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9003074083391570215076) (lf 7010510422517748121612) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293461) (lf 720660608143589402) (lf 3293461) (lf 3293461))) (node (node (lf 55528894341157) (lf 139649654702126) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 138003608715290) (lf 14161584323) (lf 14161584323)) (node (lf 1941675) (lf 7010456380421731205134) (lf 1941675) (lf 1941675)) (node (lf 3342663) (lf 999895885037305888) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646727) (lf 3359103) (lf 999902482509824038) (lf 1646727)) (node (lf 103915728511117) (lf 9150512904345811009594) (lf 103915728511117) (lf 103915728511117)) (node (lf 999912930287337614) (lf 124807186874428) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389566565) (lf 7969714097152671875092) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715085) (lf 14362386518) (lf 8560262132181328658494) (lf 10805715085)) (node (lf 12148170899) (lf 139646433230932) (lf 12148170899) (lf 12148170899)) (node (lf 103972048137830297449857048) (lf 6124985642184786214924) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1711436586065756220) (lf 738672807629848598) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805797013) (lf 139647037456480) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124558541550600218) (lf 1044959917650018318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1908841) (lf 7305739392490930634764) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 999895884634652698) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 12080382004) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 124809469231136) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177901) (lf 999887087736193038) (lf 16175177901) (lf 16175177901)) (node (lf 3473751) (lf 1153024869437767712) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p33796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x495c1d28ae0a4c31be453952578cd6195c500833315c201142f383a7123226c404a82e3018f031c148517da49619ac32f86f90cae495c2d68c9322fa1b94637816906662e9c1868a00a2fb16b457085ad22f9495e32f86570dc205bc371517da2fa0e94539524ba4c2195c32f92570dc616cc372924b19b6141c0c884c717cb2f940d48bc6a497195c32f92570dc616cc372924b0c36020c2818169174e00f493352698dee49a2933c6f7199603d4933846524d3147466d5267999617940c881a517ca2d9c231809b07f202ec1ee8749197e21bc21187e90915499603a81e324c71dec39e5257a4ae18f2930c19d180d1d063a0812910921d7292bd24b0c6e495457083a124ad496692c873ea4bf10bc0ac852909fe4976247925b900a496642f87eaa4af16942d982430dda246456d9257110221c437f87010d0649348be82e30129495e37b8ae310fe488a92ac5e50092010c23152538dee1be41e9477d90be1df2925c6670df2195c2d6924b0c72156413c83b4a4a30694147524f82de0252926cae10bf226c2925c6670cbe1a342d686e306461562924c249074e0dfa923d1410d02171c37d451986fe1f0428c51438762450a922c3030602478a8f6c6f723d9490e37982f702ea454c28987c18f821f2c40b52418dee1abc38d523f8dea0ef48ff5161a2c2203290fc6a7243d48f608181caa427484c38d47fd90ce1ff291dc7cb0f8148e63d5923790a620d28e2c6f5077a471291ac6f505ee0eec1bd5233882a15d2384c87f0f6e1bc4384864b06f548c640e852ca45f458c438522d892e1442915c6f502ea1452914c09305dd489e33785eaa44b21d440e47e191021f82911c69d0c1e1c1a910c0fd01b5487e09b834ea3bb208c8ee521d847e0dd290dc43d01291dae436876aa36746cc03a47b590321ed290cc497096d485e2fe8636a42b182439c52138cca0e5a423c6090e0d175e42385d6a42304dc7a8520f8d621c6250bc681142d1cd639a8872a41b095c2f5520b8df2095c1e687210cca0e7a39cc6f310461ce48ee52098df2095c1e683970cca1c82902c6052409481e12883b1240b032c1484739901a1c1c39c864110e21bea901c8811019477637985150a2617348ee470d8de21c32900c6150e1947fe350870a90471bbc43f88830e721cd4438880f23fd1cde39b8822a3ff145428985c70c8a1bea8fec1190289142627584b68a0b1414048850885d7090417242e785d6022c17344e5826e0f141018f0489bf139433184dea3f7185c37886a1078e1c228fcc45308a200e28fbc6f10df647348f951f5882a11da8f9c6f10d3a183c384456d8a6a15b28f8c53d082a1acc2be51ef8896475a8f6c3cd0e3547ae29e85410425210e2eb88711102210a40ac737102947a637891e70df645564388739101a21fc8aa51e7888a185437886410c8a1c1c8af8510a3cb21d440751e3889e113401c515fa2be203a8f0c67323bf02cc1f28121007120ce4198884a3bb192438351db8a7e150401c51d98c52472e43988751099212e2f991cb0c521e4c440884aa3af18148cc51d58de21c228e9c6010bd5474612b82c0a39f14ec3019198a39b46ec43f47978ad21e5c419c8671065472e12382c905410dbe1b785d68fff20d442987fea393040417651c781960a4a8e2c2f706f5470e24182a70baa11aa8e0c24b05ee0e0a383c6f10e0d46fe7eb8f1103523de28dec80d23772204438479990a61e628dcc79910a6221a09fc0e101be00b4044813ea36f044409951b586c601d43d991b390921d028d8c3dd08310ce6023823103a207e2197c32f0cba0ce28d7c86f0ee5045608b81150ce546b617d8396a357199433884dca35312f426286729fc346a47e9822f1fc146a6115822d1fe1469e0228167012946962b884392321468e29e85eaa34307440fb519f80b60f842258416a33b46640be519b846608c41465015a3364054214902288df11bc1f08416a33710c4216900ea3331be412885eaa32b05bc21f9194a32f112c2f5519180b246428cac059046a02528c9c22b06bd464610a80370835463e26a84cf0ce5463602d84390129462e81786252049462613f82eea30f3a1438a8e80a30b14f437b86af0ce5460e1b9836b0d1a0cda8c0c19303320cda8bfc6db0c6a0dcc04885be8ef721bc3bd517580b245d28bcc23122f145f61b485ad140145ee0b581caa2f301640e88214a2ef0abc8b95175842a008404a517380b208cc10b4001802a0024000807508061cec3eac86d0fa945c6377916b0a2a0df4406864722df1ce48b6c8710e0545ae37787b70f7e1ce439b8871102a144c28a86450b8e1c0a0dec3bf01a206f2387c6f10d420f2438747bb90b2219c3dd51698112141a8b3c49309d612d28b2c6ad0a0213728b1c8810f6d4586440881aa2bf1cd444151478a661a1c2fb9146a2bb0bec19b515b89d614aa8acc53b0aad455e0ee82c704d945563788615088a1c1c3248510a2a705d41c151518d0617e41d486fca29f1bc4385870d0c82170c37e514d9106452e43a87b8a2930bd41bd514783be152a8a2c6f1101a203c39c873510e2220c37d85c30e0d450e128839a908b05d412585130ca20e0a1b7c87510890db61b7808f06d9450637984950a2144fe1ee84350d160fe289ec6f302ea0dfa89dc88110fd16e6044808f05dd16de2db80930b71) (ReplayFast.packedGroup 6 0x1bc458e516d8d5a14f42d29232a10b016c26f4b298a6614d459446eb85c618f2374c6e90caa1baa82ec16302c21b9281bc44b08f540ce7de8e81061e3fba77ec07d005207e23dbc6ef0f6d3bd629a86130d4a3bd2439d22510e53bd610185688e131bbc3844cbf82a646d265ac67f0bea1bbc8b6487f8cfe17d437ec6ef0df91ee629e928487a309441474023925a1bbc0248557039a0f446378023122a22bc44785f50cfe233494588e304920e9c3dc8835126a1edc8e248358d521c6a3dcc2f718de223c1d382490092155c48a867f0bea1bbc1db927480470f44637892d0092155c0238307122a223c1d481df196a0f44011893500ef1aa48f6402380460f440248557122a31bc44781df119a011c1e4905c8047020c1838085125a0f440248557122a31bc44781df06d623342fa86830102007c03b8047010e04f401187b90a7a30345d6917506863022011c01f010601dc09e88cd0a6602040118047010a021c35586ad123a45d420d88ff0c1e04dc77a8efd0e1e1594443882d0a911ee61e8892d0092155c48a8c6f111e23341d485f50d061bbc3dc891d0c1e1c3c8b7887e8f1f214c3c747b98b4a15dc15791ba8e07415c759830f21950f4649686ef0092155c022804707a2196429e866f106a1ee448a889f11c6247445785f50cfe0cdc19a88cd07420d441dc82f704061a9438183490f5221da48cc445228120d603b808507a247ac29e80810086011c44f891d0f7222bc83883ad119a0b94447820318462d1c1328c088f730f4429e891d113e01dc04291eb010601140238307119a0dac1018c2517160c3c60447ab808a011c5c98c11061e31621e8c0490aae011403b8021008e02140e68919206e1c1465f8915113e238c45785330c2e092c1e08211119a0f4494286a105ee24741019085206615142b48831106a21d442987b90f5647141a483a106a20cba945c3af20e30114023868d22b940de9468cbf808a011c457868d197d2466024855700ee00840428211250a4a2c48c870501060c1c042836b00ee00841088045008e0f4444f88e3119a24741e08203206d246648c8914a06f41c4749830f20652466466889f123a080c03b8085004208440238919111e077c81b528b839a4a2c946d28d12694a3e1019070a51b1aa41e7871a8dff1bbc37f514984964522945c08501022464172863ca50b16943558576a50309cc2f551bb8b4a18e2384c6fd23761c223f3c8530fcd49f60228043003e00740be81a6a4eb0dec3dbd16f0f6d49a62529284a4b312fc3395255860a19ca818c6f504960ee41bd49198086011c48c4ccb808a011c65fc2fb075e0cda65ac3b520ad31be021804705b609341474c3d8f321ef23ddc7bb0ca51e5e30986a504061e5c152479391021e4a610c21d1875301e93e8074978f0ab4159839e96cf01d493e80be9233094448c493d808e012481890790a8a41ca406c80d1102206c29545578a761a2c2d6855692330ec4149482d90a620b20e6d2550399234e2f28462900b1bdc37c82b307a91d261e48a2e8e7f217c39f8074891b1234376d25900e9073693486570cbe45f431b85b50c7a246493a88d3127a16942bf85430dda19ac30d86b51996301c3a486df100a0254281816302d22e9c65a8cbf08464a0401e8bc7009e31bc0ab8ccb01ea18f461e826105b62d9c01b81cd07f24a2c6108227061e498e03a926303c14a2e2f2827b08c54a0633f85f50a660cd419981dd0742152437e92579056219c43b4c3d8df230f265acba7007a03d433586f90cae106c01b83dd196a10a45b382db03ee0cd461ec3b5250e324a5b3cbc7009e31bc0ab8213187a0d0c11091b4900b03f416f8b830dee1be40d992568e93332c32b865f127a301c07a86b50dca335c21781590a5212343f587e910be21bc402874909fe13f4257928108360f7465a8041094a2e9c8d381a101fa2d9c5c1809901754a0625786f70bca32fc2598bc719b6058404a80fd08f2149a934c6570cbe45f431b85b50c7a246493a88d3127a169430d86b508ca332c60380f524d21b9466b81590a524a3420e928b01fa02540b09280a51b332c66b842f095e497692e84fca4d349a4281809501fa4a2c2618cdaa4d311949345289855e084a49ed267127a1b923b1c86d0ec54a0637b86f90a4e0f4c5e181b11941498637b9280927b05ac93048d38bea179402a805b08f2234c36f9289251624f242bc87510ae194a945cccb197e119c5c1493d8cd2015c02d865f09c624f466b84b3197d4a2602b8bc691a7179402a805b08f2015c37b88d3178e4a241a18c6ea513016461e48d391ae234c8f488dea50f4a1c4d283a513394a1e1d383a913e51d063a08074a50b49fc094928390061d664378758a503147465d527f885613fa93ed26b0e7949ee402885f24f31dd40e4527782c604f28d7d1af0e9149d693a86f70df21ffc57b49f185ea0bdc4f847a990ce1ea293ad253194d49ce343885990ce2164329527190be20123a9c86d0ea549be1e982bca4af0f4465347ffa4ae29ea2b3c6a3096a1ffc2b3526d8fd249ae4378748a4cf05b4930c1030129495e1de8a4892332464925c5ad0c6d24668be9257123208fc2da8638a2fb16cc31b4919a2fa492c31e8ae10df2324c48c82e314e60e9c4d84919922a246404a5257a2fa492c32f86570dc616d42d98c9324c2)) (q (ReplayFast.packedGroup 6 0x122a999c6950cee4c82998c883265f1cd437d532d8bea19fc37d52a18e6e12dc9508512a65702b4070532984a246b2993c1eb05194c5e24a9316a64b4c7c29653238d5e1c62990d1450a22171c2e686fb239a1c1a98bc681258245142888883262d4c7e40e881b0e6a44ec98ec6fb2637170c3835319a276144498bc5cd0e0d4c562bf86e0a62715fc1fd8574a6232054289530fa39a1bf2986c1d503e91fde3fb887aa6170f7420b5309835212da983c6fd245e0df2982c6af086e10fc2ba530383523cca980d025203a119c70152ff846e084297ec87b0df54bee0ec8210a5f3129476152f7a3ca144297ac3ef0f9201d2979d15308f14bc64128860a5df15fc35d52ed8e6a1fea1fbc60107ee4562975c85711054ba605580d8a5cf044409e52e58e6a218a971c11925c3058409e52df848616ea96ec6790b061af296dc251073948c69609230a5b30ebc1ce52d78cee13cc96088630d7d4b562dc92d3847e0daa968c73d0f1a0812161c2c10586095410a52cf896a1ff440852cd8f461cf2965c257072d4b2605580e0a58f1cf43d182d2a58b46f437e52c38bf21bf2960d1e50e6a2f1a95fc1390ec61cca95ec0ab24414aee05580daa57346f437d52b78fce204a95ac4f30a554ace0d5852e8a1b130c28652b19c0606c46eb52af847207f2956c2410b754aae2228510a553129c951c7f510214a7e08c813ca51317e48fb525f8cf613cc35d52498e7a1e8c16a524789be137424d813ca48713bc35d522d84960e0a909c6a90e311f963f287fd096947fe07e80dea38f091c2eb5095a12a159489051c187ba106a8dcc8150a21462627686ba96cf00ec5b345198dea1462422c3bf108945fe12492a2a2a7015494f45678a6a159a8a4c3bb24852f1e377924690970b244254881878a46e23cbc5350f2d21d607a925e90df1bdc909486d847e45fa433c6f522a5219637c8bc690bf1bd48a4485d80b24a2242dc6f524912156379922c90a705841b5413f80ae04fa428c605238d21261dc91c0907b1bc48ff482f820246222b5c5350ad50dfe37a837e8a8f14cc2a34127807a049a0f3c03f03cd078e01f81e283cb00fc0f241e1807e07821f8c04107e10fbe02083ee87e701041f940bd807602f205cc03b017102ee01d80ba817f00ec05f4139809e04e2095c03d0255034e02680d2840f0144103420980a20822102c051040904b601e812c83d300fc0f4420b80a2082a094c03d025110160298404880f014c203440380a6100a204c05308111c2e378870a8ad314d42b447f390ea1fca414c87510511d0e4408742904b220441747f991021fe23b6c8810ed91f4642487d08f1721243c5477f90921dfa3a6c8490e991fb6424883c8f4321243d047db90921fb23ecc8490fb5006e42f801a8f9f217c3e7478990be1e223b3c85f0ecd1d6e42f875a8f97217c3ec47ad8f961eb23c8c7cb0f211dc63e587709003209440047f7904a1fda2ebc8530bad210642988509057219c43247a590ce1e923fac8670fe91f4e433882a8f931f243e9483f8f922102405c7c910151fbe3e487ee8fbf1f243ef4819903220fa3e3c8190f8d1e8e40c87a28f1b20643c6478190321e02398c86f0e611f3643787cc8e5f21b4397478590da1e12329c85d0ca51d1642d86528e87215432940758e8a01d239ec74300e91cee39e80748e671cec03a401b8e66006a398c73100354a9e1e1817506fa1944378837f0baa192c2e791d51106203e43a880f0a2d4806378920086f71bd41bd43838dea0e0a1bec6f506f90e0637a83808df71bbc37d47018dde1c0228ac6f30a29144637985108a271bcc28945178de6145a2a4c5330a91152e299854aa4eb016c93a522580aa4892375c5ff0dd549de02b9276906b1bdc41a522180aa4882952c5fd0c79481e3029206a2871be48a1520f8dee483a8dbc045236d46c602d91b0a3fb015c8fe51ad8df246b2237c05b08dd468611891a0a34b08dc8d2421180b20842109c0590425085602c82148433016410c441b80b6106a20cc05b0831105e02d8416883b016c20e471d8dee1c7238dc6f70e351c7e37b871e8e331bdc38c47218dee1c8210bc059042d07de02381f6873f1be41cf41db8a82076a1f3c53f07cd037602a80dc81c30154070457d8a7a15f20a0c0570281051602b81448287015c0a140df80aa037a06cc05501b1036e02a80da82670114099413d80ae04f22acc53b0ab1157629d855c8af714f42bd45798a7a15e22bbc53d0aed15d629e857483eb011c0fa41fd808e07f20fcc04703f107ee02381fa87f301241fc43978df20e5a1ccc6f907310e6e37c839a873b1be41ce51518dde45422adc53b0ab5157e29d855e950b1bbc5424b1d8dde2c7277ec0471df9155e2fd855698df17fc63751eb80b247aa89fc049227d4a8e1d3817522d644f26abc26704c6355a950c1a90a591cbe397801aa53f0364056929d815e17aa94dc075024e1d6439e4f759eea3f440d58e16a533395c0d58fb0a52f2bbc4ee82c913714a5620d853f07c619ca942c67302464a12949c5e304ba096c33992918932126c01c528d9ffe43b429490f0a50b178c942526982aa010493452858bc202d48ed527587c21062919c6590cc21b82912c0af01b52a1637986f5150946e630b80d10e1e46e415351bb8d1616b4370516f8bee077c1364b1d8de6) (ReplayFast.packedGroup 6 0x44ec8ea54c585fe04bc19954c38cc61b9aa60c683074a1bf29c9c60327254ece37c93b2906f1a0437d47ad9dea080c41b87ad069d4bee2d592fb0af952fea159276a97b16d40118094a857046c08e86c98da61b24339413b806600b409d942aa9770c3c0f054b9823a046c33954b788964f12a5ac03326895276a4e8732a8e3058ca3854b3894a0424095539b8b764e6c2e054b188c211642f554af80320fc2a56c30104b60e72a55c12729530d7ca53c7b50ebd529621083db025249941f754a38aca081aa50c161046a0dc2a4fc3f90c02465aa4ec785040a0a5c06c549b807603c4399549981da00ec02781090e81525e039806f00d649ec27c54958d1e157aa49c4a507b60fbaa48c053009e3cfa3d1c73d0f460b423bcc52922691626028803f039e162410387850ef21ccc2c881e2a91f0fbca46c7c90ea1522e84a9136a7f7023c9fd5489a4ca04a29e2c6052789521e2198b66a4cb1f243b051398c4a44e22c4c03f0b12160493251d98be24762a42c4270e7d520e04982eca9030574973547f844e00fc027814d236551f626185068e8b48dc3a2547b8aa60fe208fc11f0ce551e60848128a8ef07540fc547584620842a39c127002202e2a38c4cb028151be2578506a8db1b7c1b8474f8f021d3aa35c74b017151a605680daa8c7042c0945003a006518c80354678eb204a2a32c0110175518e2179004a8bb1e143bc5003a00a10c480584292002108c801945d083e517c28254618f021d7aa2fc3dd2382168c1fc545da00a108c80184c32011516e04c80d2a8b349ac05d5457814603e406d5455a3aa514e8a6837aa8a308e40fc51d9a3b21beaa27c23b03ed5136081917aa437012490d544ba36601d43b487df02720064201448d885e14a407a848ca8931be4943d287141226e41d18a7aa88f12743395445936e0e9c53c54438d3213bc25a54418b864752a1fc74310c150f692b8546a877192c1bd5439807a010401f8e8aa86f10bc663543582ce0cdaa19ccb9186a1594668543181fa0acc40291528b3f1cf440c859ea85f05841b9542da5ca1bfaa15d29109c150a638a8726a84f02241b9542581460362a11c09106e5470621a91c0a843073c0f0541f84f607daa0ed15907ee4702a0dc2b301fa0b92a0cc6a12759489e37c8257244e0e7299bc39d266e0e62a0bc5f90e015056128839aa827124c254541182be050aa07c0fb01bd50363ac87649bef06d46fb540b85e64e2a437c3cd10dd502612b9372a6d34da45635407879a095c8f68665073d501633b86fea807124c9cb54018d024b0a9ffc3990cca1c6a9fec74d0eb94fee04482eca7f3095c1cf53f5a3664fd29fbc6950e154fd640384faa7e74a4c1cb53f18d3e1c2a9f7c11902814fb632493eb8b9a14429dac257276a4b2a9f4c25107620e5a9f3c6410df54f961e7871aa62b13a498a536995de4da45788aa9262e4f8e3508a44a7b3205c40a923b11124f629f0c6b3082a15d29efc1df0d0e15229eec3c910794f6e1798858a7b30f0c386870b0b9e192c1c153d787964f4a9eac3a510bd4f4e30b870ca7a31a0437f53cf8d16157a9b4d36914ee05d49e893cf0a254f46522936914ee0eec17b8817102a48ec43d88670b922bbc37d868115514da6382936915dd4f3e24a8aa8a79b1a5c42c53cb877e092c43353c9877e092c40b923b10cd4f1e1268290a78b09342f542d583820a9c07a8423043e0b540a592cca78705d41c053c18bf226d24dec5f50bf226f29dfc4950a254ef61e68720a77707cc19b5369a6d22bc299cc3af05f64ce49dc5373875e46b29b4ca4526e64da29dcc3af270d4dce38a9372a7670bec94991aca6e724944908aa90d024b043fd93b30a362a5c48c881510f61bec37f85f50bf20e8456e937313694ede222861908d94da6522936915524ecc96087faa6d34edc28d86b1152e47b44ec80d10c321114554891910261e643f3846d07f64da40ff82030afa2b929b4c2a7054a091c9b453b7876e0f144ec886f84ae47b44378665276b06441cf53b395a62aa49ae8ab8a6d34da44da53b18406487a9d7d1f90bd5194e3d68652a75b1bec8e6870aa7574a4c1ce53a9889647d29d3c68f22b14e962e88510a7470e7c9d0c191072d4e7e0518038a73b17e437d479781a21e5a9cdc6ab0af94e66179868327154e5e09b939589da12da8a2d14523b94e4e0f98558a72320cc77a538f8d6615da91cd23906914e3621886eca71714d43528858a713062c1ce538785f60e629c2c8230e15471e30c91c6a70709741cd538183520d2a9bfc57f0aed4df622d85eaa6f70eec17b937982ea0e0c2ea922aa6ef1a0c37f537590561afa151c0d10c320a8a9b9c251239e49141cb5371835206b4796536f8f861d6c093536d828a47f408d8398a6d71d0c4385369858e481a9b3c2f7243d4d96049808f0a1d4d8e34d92d68a1304dc35384930a114d8609b9218a6bf17a4148535d826e1a9c2759218a6b704dc3539218a6b31114068861908d54d5e17b837ca6ab058c0a1535381fe118a9a8c60103ed4d3e225851ea69b08d410b486f84ae21ba8f0c71323c246629a5c16b06e54d2617d8332a5b70ec496d53479e9606bc7274287850e17aa9a2c15f02794d0e3ac873aa68307cc99fc6030abd4cf61288396a6770bec3395339873a4cde12b83d6a66b10c411786ed8dda))) (q (q (ReplayFast.packedGroup 6 0x57a604d80baabcf1ac428d8720abcb108c20155e382da578607d81caabbf08d41b548358e4620d2aeec437082d576e3b981c8abb3090c1ba548580a6521200fc01f004e025200ec01d004a0252194c329063619caa39d26b28e5575ea53812ca8cb0224046850e8fd31fac3f4875b24d6519409355d58d5a1aac20d55d3848616f2195c133063a0cac33955d18aee4702ae7c15128c502a605380a90bd5573626393eea8f710f4a3d551b8462546a3a0c03d0e81572e01e8155085e1d02ae4c28105cd571e04c80b8a7df058c9f755c5808603fc04a55c388420f6c20183ef2b831f343eb55bf8a364ef2adec51b241d56ee23885ea8e9f0ab42f540bd817a1d3ca1055b982160c3c0935585811e02442b885be84df0884ac2426b84d6172413755b7887215c493a45518aa20ce2adac163098e0502ad9c73d0f6a0d7a941c129250613e2ad8c473244956be08c9276ab5b11d420b5169811a45a2ad5c02f01b156a610e81cf03c9569e121823b0ab11f6623a92ba800f1f648d980070805569605682ad01b9568e21a8475261556861588213005e0372acfcb5b0a522d7264ecc9d0a523262acec0ab23b5566e5ee852917b553ce24a94f28e931d2453e83bb14951d261e18748ab3329c41de8a3eab2f08fc429559598c2564e2948c64ab23559c6068c5906222e3aac7c0e716f156363128bfaab172e1c0aa8bfc9603161c580558981e202faac3c30d02a6049aac2c33f06bd560e3a687c4aac7161c56d555faabe32c42148cc69843558c6108c1cab030c44a10557f8c6a16daa11d4230b7955f60ac8151173955ee10f9248aaf3466c10a557781f25092abac04700860a4aab9c7b306c955c6076956f813602e2ab6c53b0a825142ab5c1690a1d55a607b80e916f1559eab38b9306162e22ab3c30d061e3042ab2cc7f0a52320aa1ac36d286a0dcaab1c22904463022ab0c041007e304aaafc431085a32aa931c1cf24c555763ad87c2aaaf555c39d555b81da03d45ad55598e7e1cec3a594738eb251caaabc7590259555601e8041172d554e07e82b305d955461938b20aa9f331c2948cd0aa73028c06e47a38c4a1e8a611cc23189a087c61d4c23845a088c611497780a225dc61d4ccd886e54e25ffcbff1987330c2948cccaa9b2e742948b9aaa97042c9344b09811602241ba4b05960a1604584552d8b022b9a592c4230e752c8629d85412a592c7e5908b1f0b1e2c92590c5830b0e2c825e8cbd117960c3c5c255498a8a2fda924c0f32491551e29e8541042955162ea8516aa8714ec2a0823d03f1550665984a519a954fe5fb84a517f954f624b8512aa7714ec29f83f8aa7314f429f84c308351e8e14d87a2aa6f49ac05c553599aa33242948c04aa2f0114a8b4979981a151462e49778a7614f44bb89790b0225eaa99c21505794b3696682ceaa5f05bc04a823f2a5d54c619c82bcaa5f08ec147552d847607e2a93cbed17ce0c3c5c35517822602948ed54a18a7614f4048808f0b754e4e40b923b06f92e0e34793928aab013c2aa8dd692bf177c160495183b20c124a4c60322b123060b184cb086e142a45dc7d107dd15ce1ee83f88aab014c72395270ae6014470b80531c8e469472b88bb1ca215540488093086a05047228033022208546df895f094a254435c83731c51155645d8e5100a6391c0288e17234a395c0a2857300a6391c01a80330222106c6df895f0aaa1a3c1fc8e45094a25444a486b90a8a38a41948e0e8aab15cc0288e17294238a435c8951118212941878e451c1e15541fc495f80a6391c32a868d227e1a2ca8b8e451c1e12942a289489177014c72380511c2e469472b857302c610dc0a0850b02221a3489f86d70d1636fc7228e290672383c1878545117515ce0288e1700a6391c5c18b8112be058c2658437028200d4a5c8573083554aea5c813caa53134c26d867292bf257c0298e472a4f135c72a55258ee6548e3ac812692bf014470b80531c8e257c2b98b8117062616a5c814492bf39440288e1700a6391c8e08e452a4645e48d28e0f0aba395c2a2894912be13b44c25523a34a548c0b086e8aa4705048d280330dd2548611a8214aa3f04440ae8140aa3b15c42b986e0a36f05748db4917916222440ef8916aa3707440fa5069853e41a2a8cc233048215eaa21c4972885545e0fc8339047a15daa8ac30104b60e5aa89c57d25fe15d2a88c55f047a4562a87c60107ea157aa86c6050525532e33c94caaa17364c82a8265214954260808462aa0f1b1c3688672aa0b03ec9745503892e145a9bad3751109540635091d4a9ff169431b54fd89e648c2a7dc69f092e4c82a7cc49729e953de0dd8df4a9eb1bec8de92aaa9e720349555161a2c24ad2a78c69909de53be37d92e50d7553b617986a70e854ace24184450c1617c437d887910e221ec3f392030e6e11ac9598514a9d720542f892fca9d310549f094e109ce15f493b823729cf00cc108458984521622a72c161028520964128870a9c7022409e54e1882a1acc26e54df8d3e1c1a93cc73f24f14be62c786baa32f14f48cb5119a2324be489a54dda276488aa6dd23b11164752a6cc23905c9535e07782cf017249ac3ce54d58f4a20ac42c831509421afaa69c6b30ae9534611e81fca99f168c37354cd902a21ec380482990522132a65c58f0a8d53264148862a98f) (ReplayFast.packedGroup 6 0x20864208820ae0f0124023855eae0b058c27357038d621372b80c0fb22a55bfe03c8038a72b124c9ca53cd8a6a4f328abc5fb0c76455c2ac56fd89da4624b78d6f1094d5bee334866d2c895be68de932cadef1ab434682fb25264b62881c62522055bd62a283f0aa231a2ca8854c38cb6530a96cc2fb25b15bce218873eade315fc1f49158addf1aac2ba56ed8cba199437356618c025982a65c6190bad127e35d849f2995293e3058a4eadd7016402d857cadd317a414756e78126084ab72c2fb27f149b693684888ad3181c2c386970ad15b8e3009158adc3042c09356df807a010425556dd8fd61f3c1f856db8b0e1a5c35e56d98c02156ab6bc68f2755495601a803724a95b5612c825500710fde34783f6ada700dc1fa9510a31319ec8c456d18baa0dfab56c67b2d59462634c91888b83023c2e048299052189a9bfc79910820a8431481ff26fd5a1e17e9686ad9f1abc2bb45d38dea204440b88592476174c1c154d58cf65352b43c24f2d0d5b362ee85e905254e5634c9394ad9700d40be56c9823e05f29ddc68f27754f6e34d93daad8f023c04482e4ad8b0cbc19982390d1e07dab61c18705255b0611f82e4ad7f07ac1494e2f9e4a06bc717566d9fde59b478e4fd9894a3f62994c3ad26515af60d48f16a84f022ca1356bb879a117e12b839a88af115c22f85eaa7f30f349fc56b98d5a1382b5bc23f06e55ad621d83f8ad67168cb58c6ab0aed5abe34585a32c4d5ab634c84ed0d7d5aae2bf81dd0ab15aa60b48132ad4f016c2098038ad4b468415e82c504725a52979c5e30bd24bcab51c16302815a8612082ee9657161c595569f892a145a1f2c3e509395a7615e9221058946ae8d5927709cd5a6e01880daad331bcc24a8856ad2f0dcc19a569581fa0bbaa88c55f2a2207d297bd4df092e4bdc4415327849e4c9ab49c57f0c515a4612b91acad1f53940a1815d06655a362fa867f0a915a2e0238085008a020c8c1832ead1350d419843e3806e0f8cb37568783d6076ab42c2fb25b548d637e922f24695a0ea5692db03ed5a062c18ef4acff09342ff85ea8a3305d4386870b0b9e17343248518acfb10e420b567b8dfa47349ee54518c0a5434a288290a2df0ea412382c922a245bc3c8c79110f94c3e98791d4a4731a9410192392cf14f56a60922f27a959e62c08ef49603163c580567786ae1a6c35e54bd8b6652f2001c04f00054eae37c93aaa7e71be49f940b38bca02ca998c5f12661519e0aa9466817b087405e432b82ce0caaa55c15329554bee33292fa891b056424653978d4e4e5a949c6f925254a5602d9294908b1bd442254db8d42536ab34c68f2cd1543e1d9950e8277020c09d5499829652623d6c6a50f595076300941ca8071a9ca01484b8c1a212aa80c6092a0115ee0a7857aab73054cadc5581843a5602ad0c0fd2b4159d60a88128a9271094a4954b3829e52caa51c223294552ee11394baa8bf10f4a2f52dd8d2e4b72b32c1632cc9512e11e944aacb308f4b2c546d848651b2afdc2372bf556fe35895bea8430874a1054cb8bde532aa2dc0e528b5507e11c941e937b17c44de485d84662172424c6f5109120be11f882e8aab01342aa4573886a15caa9cc0f92a7159ce21d953aace31abc39053418d1e4d02985c435261507362ed81cca36310d48d851a1808e4682a6dc3bd29b64712b37c6af2a2502ce08f80b302f959b60d78e26a6634cc4a80564985fe5922b35d1e3248a05e41ce566983e64d0422e950ca507055494153c785b64f1ab20d23b10fa1bfa2d7c6a92c810fde2d783f6aa1f1a3c0f988512a1e094c127803905fe04bc19b54558b861724a2a566781a218641e591d5110e1e643f3846d854e1754236524f847e493ab32c4cd028157feb1383f8a89710f4aff457b8966043c09c40078d6615ea001d44b000e000c3b48138acc7013c0a7873ea74f07d49d381f683c7088c2a281cf03c559863458558ab4b03f406e95a525395236039806b017e52341f8565f84b24a72b2ec63b2cb7177423d56598aa607e2b2bc15b0e7d59562ff863a87df01043e7873f001e0fbab29c0fd25d159462f4847eac9f49acb1451afa35e0722b26c2b90bd51dde3d08776ac9702cc05885eaac930bf401c5647806e07daa3ac1d128e9591622585fd0bd5590e358871aac831c8c38c533b8df24cea8ccd2db233258fe0bd817923b558f62fe844b206e58ee3a7963981fa454ab1bd1cb0c5958d68ed913f07ba19cc1808038ac6721e4416854aa253393c8948467223d159e20085830acd51e60a49478ac6346cc40384fcac5f49acaf4562d8bf61562090c5770835047e090811eac530264b14562b811e022c0e5562981ca02eab13c6010ab158960e78204ac47010421491b2ac4310dc04a561f88ea515ab0ec7df00e9586e15d92e8ac3304640d356178d9e1b14a5c5615813657aab09c43702da51f2b08d4852c1f1d2c05d560d813603c460395eaac170c3c1b256098ebe1ed41b2560782da143a14ac6b506d90a2e14585df0529581621f850eac0700d4a3d560182da5712a33c4fb28ce200aaffc5530b7957f60e494730ee554962949525039151b60b7946cabf715c410a55f9887a0fe2afbc439083557d60fa894903f157ce0b786df2be310fc28555ef8faa101c2578142aa47548c3eb55ed8876141aaf5c0f10175)) (q (ReplayFast.packedGroup 6 0xd3c35a82f70dea5ebc2828aef0e5a5dfc6698ae92f3a1abc33d869b05ee1bd442b943f0ff615fc2ba83fb026e12e2bd7c34f15795eb62799774af57479442a57918d1e13cc33d88572f215ea6029804f09715e6e3fa882b2df95e3e2418e4a921324249965779810a011c022808306e60cbabb7c5a10ab524262c197a88963182c2418626893f181c313434f8cf65eacbce864f09e650b4bcd86b10d361ad417b86f5121224144fe849f13a20ee4bbc89ad07665e3c561936b265a5e9c43b8ac50f5220ac258925f06a215fc2bb81ff28ea0d3c428832f026a093c1298131025e5dba24fd79b0cf65eac24f864f09e650b44fe82f707765de4b8d89acaf575e6c56557a9a5ca497abd3d32d104a5a02978d2f124bd127ebce979b0cf61a6c35a82f7158e193c2798acb0e5a127cbd195bd10f62a3c39b84830a555e960b1952aaf471bec37f939d0be20e94492892115ba2814a8789b4af4328144e082c913395e7e1ab89c0a85b1a6c1ab83a5285a1afabced23f159a5e6e24a867b0d361eeabccc7c90ec2049a3ddc3bb0f755e560ba969ea0630bdc81857918e86218c3f896f1ade2497abc4cae30b1e2bc2a2ac6b328a94c3e16d82bea47f4c3c91f537b85b65952258c82b0f521a6c1a583490d7e1af496e84b103fe15fc562938f15614c3e1de869b05ee4dec33b930f2f1226a42e589acaf134dec33b82f70d360ef444187352f125e44bca85cb2f2f4cb45525795af22220cbc9c735265a2b0abc8c677077a1a6c17b868f0c065c1cbc785cb11f6543abc7c68f0c065c1c484950eaf134decbc483a50cee0ef434d82f713f2172c4fe5545a2964794aa2537b9596220c8a591e526f55ce6241862cacef1824313564184ce535a4cfc137133d4c3e1d39788a5f319f4b3b52a785ee1bd424a97388cf319e497c514dac824c3a28cd2a7229a1462bc5c24d05b60af2445d23b11161efc40a849723aa173428b57898d365e22095d34302555e2633b91c4a8ab1054273530f8c2a47528e2c2f7077a515437e91c5261d1d16138827d0bd5169e29a87451de910362d386b3081a15d2bbac64f147d5bf633d96fcaed303449db53db84a20b92327d77515b22b5c33d8ac10c9e1bec2f893db15a5193e327887710e21ff4901978912325da455953db95ae5dd456c8ac12f164f6c1e689d30c9e0edc33d85fd25821e543fd9789156656f45488919102a21ec31e86fb058e17241515775aeea2b5a327d3db0d6a1c9c39687152f164f6c1e689d315822b5c24a86f32f161a6c33d864f26d62b3c29d978d0df64e742e289af10b247bc408891915215e3637993a48c9f17f4379978b122224349ed83b70cf6193c17989ff2e1e26bc2fc8247273a21e443b879929961ff45489789089640dc55991f5019a2b441018613054d5e2e560849514e21a6c9ed83b70cf61eea987d455261d172e24a85caa38b21c42e7916323895e2634d84ed26c15b5e17d96d6af07009cbc147bb85ee1bcc3dd54c782360512a20c5ff0c711ede3db837aa46b0e9c91a45cba88217142e594c70df55d2ea0187fd2e95127e2f886ef0cf61bec9b5887910ee20b4415849eaf0f1e9418957858be21beabc1c07b02654dae299936b26595e0620783e6a9b70924a6d4b0f892a124c58753a590ee21c442c920327495dfe29a8587287d5df63049330aa8b55141c1577ba4d602fa24fc67b0b1e127abbcc249074e5d5c917837aaeef2b641e48a3eae7348fc44288590b965ce2bb8c3bb05ee1bd424a87bb82ea5dc428b85d50ba21eec43354418dde215c42c888310ee51029edd3db15ae2b6451f97758d364c5c56053db95824f6c559849315ae28fc96097738ff64e5abacc877178d4f6e56b86ef147e1a6c33d95e715222b0424a89191022205443d977114e25d6437d93290b8a4f6c4ff577187760bdc0ba85d2aedf4a44b5384e32c0a15d2bb6c695108d5dae30494deae731bcc38388852e72220abb4d5bd152150fe33d8493287d5d9e29e97658b6e3372b7ec4932df94a8e25492a30a21216e1d3885b2801532e22294caaec717ec8ac5441a8821beabb0c3f507cd5d7e30a8706aebb160c9ef575b8c1e15b2bacc67b15822a444d785f92e3d4ae62fc92b8a6271a6427684930ffa20ac25a931323115d5e1d3940090bf0e9442f5755a37a4efaba9c5ef0bad5d468b193c2ab4308ccad0574f877e4f52ba6c0fb01b50ba611982e8937b26f437d574b910a20f2ba4d0f121ea1ae486557478d6219ca91ac2492469216e917885aae8b0c7c3395743808e011419b5741882a1acca89573f9fae3c440d78e1cae7b185c987573b8b424f829ecc17527b2144ab9cc85923ca4e92b9bc61723a9531ea638870ae6b1cd437f5641a2be4aaa42fd64110bd5cce87890e7094a3acab98c18f08c55cbe21d850eae5b138426f849908315cae11982e4ae5358f495256d589c2137c334866d0936126402d96d4ae4f067464957258dee4832a41c08d29055c8e72881af1e995c86a6a8876ae3f4ae448c438d871a17aab8ec5a10c75438638a90e0ae370eccb8956d5adaa17aab8cc7c1277d5c5e17d83af25955c562258462ae270b6cb88c24d24095c3e1d982fb04a2466442881eb2cd55c36b539512a2c3120c8b08918ae1705b40e55709849a21422e0d605087e1702965c3cd259550fe34c943f2311) (q (ReplayFast.packedGroup 6 0x19d427986bf0fea0c1c256892f295d28c653f86950caa488c383870b2ebe170c1e18a6b14f628c443b8836946329d4415931324be15fc518543b878650ea53fc68d15565f7c3e785f514fe20dc438913b0d1a4f7452356f9a39a1c32b62c5f5106d504e275941294ff1a3453f8af4a38b0e9c8e2436f848e0dbaa1dc70d0e16173ca1d4a7fafce29fc34697df0f9e17d433a971f155545fe12594ca94ff1a34bef87cf14fe5be45558175277d29fe8bf97990d1e1a3432c86572d8a5f0c53f851b2c8a5fb4bfac2b9206d5f0e8bf97990d1e1a341e68a990a365fb2b62d5e7153145fe34697df0cea5f0cb6297f522fe0edc9ce887124064efc0b993b914f15b1624a97df2d8a1f3abfac68d136e29e4bcc868d0cb2195c128964515315b160ba96f90a2545fe13097df22fe1a34555868d14f25c5cbcc97df0d1e1a3433a96c5273a21c490193bf02e62a64bf6871527715b1632a87190a3e0ebc24a97990d1a19d432e86590cae2b5455d8a4709d64d743fd87f32c8a4a94254825b2d8e0494b5b96c4afe74b1448c57718d4e5dc2bf8c08d2fdf02440e557ed889640dc23b95770ae6589abf5c49309d6129abf4c77f0f655f9e3468ac8afcb1a8452352a78d424a9abf1c69f262d5e663468a472f320f24bcc97df0cea1a34bbe8aeca29b1a848a657e18c121c32bccd7e32fc21a3454c87cf2fbe17d4bcc868d0e5a2aacade883715762b2443b84eb0ffa4d6c52357e38d1a2b52bf0c7cf2fbe17d434686752f865c7c56457df8d1a2bcabeed3fb24795f6e0b98516afb30e841ce57c38d1a2aaabccc68d15e9127e2c0849eaeab12542fa94f4ad171044a8947cf8d1a1a3c3e78ade978f1a848e24845a406458c42247cf8f9e1a3c5524b05845e13cc2958431295d1f3e3e79774904b17c441b47cf8f9e1a3cbe147cf960a2094438883727a20e843e785ed0caa5bac347865d2d165c3c9264825a40613cc582868f104a13cc582868f060e19d4561849525822f1c9df8511103a21dc223852b0fea129c254842902160544bcc83f0adbb18c42f553b79232034440987e7276d12b601e8041095953bebaa88368f9f5dd434794ef0f9d52be296852b02ae03d4ad947cf8f9e13cc582868f104b48c456147cf8f9e1a3c56147cf89e62c1434783070cea4b0440e92b501ea07143e796dd104a2b6a3e7c49527a24e745e383ab10221f0c3fa875b0f9e12a42538127085252bab6ec49510ee21c43fa9203094e4aac8a084290916111cb6e57d78bfa5d6abe1ca7329df0d3c52048258d2e17c42c394ee8ad317c42b488250df54ade2418919256e4d62585d6c724792c1e22297c2960b1a3c5704b0396062c2c2c18b0696032c0458253258d0213cc34a9324afab10dc20d57d38d5a1b9abe8c6832565492e2fd924a818f17fc06357cfac965b22be6c10305dd4e169fe9478a5fb208c8ee93850e1a205432085c325f95f2e0168140af930464be3c0ab02f95f1672a81af1ea15f0e30a92f690e7120c2f8852b10e61beabe0c2f30d12215abdfd2c111055ef632286fa9467148423b4a31946628c2bddc7270c7d465e32a86570aee465cbdcc23303ae0aa41084a33a7c228cabdbc6a90e41498e10e9262af6b050c09e86ad29715ece21d804900aa03f492757b1a17a3a7c25290b0acd3405c81484a51d0904ae0aa810b02554e9608082eea44f080c575519f95ee2b348cf89bb0cee4e744389203244e2464557519fa44e11949d28a7d0d3609441d88acd15b22abc96b919f2cd24b62bc3d1510752077cbc38876af5f0f5c9f457a382e64b62b7ecaeb27c22afa913ca9d0d6a1c9c9d28a7d0cee112cbd1887710561fd4913857f242e15fc57897890b0e18045578aeb27c22afcb7e96ad0d1e467abd1d39d265a26ec8e78ae2a44f19dc9d28a7d0d3621e443b882d246e20ac97c86bd14160d441d792270bbe180496c8ae32d1a07740c5832ea44f4e9453e92f914160ebc22586f9127224d4bd18257244e58fc2f557a3a74a29f437c89df1dea2bac8cb825b2e822afc8c48aaeaf3b125c9555257ad1a495c9965669959a05cc54e84450a2a2054b34887b265a2b8abc8cc072ae15dfe0848740aee70e94505451987861462baec5f72eb95d9e29d9766aeb71be490656f5885a5bd2b69c6012da504ee03d813aae3b17ecb8e56358d3a5d6ab13c5fd2e294f7e2fb93dea93b0144a4e51e18df24782a64c05b2c6950b62fe8638a74b0d3c91f8aaea5bb17dc2c193df29924b7291ac1510e812cb62c18b2ca33f0d5c50545c5892a4e9437e85c50b8e2164408914098c71abc2ba4bbd8f2a0a9a327c5f924690d66a3a9626869f0d642498495069e2ac225cc1d704310fde157972a86b319ec1fb97ad285a1a6c37a82f726d60d3c35a8505097214d42e28cd30df61cb443b861b0fea20ac25484a70d7e1aec216835b06b2166441d8759024e041c0848145177912e6327867b07ee5eb4a16869b0dea0bdc9b5834f10b2204443b939d0df65e8c63185c710aa2b0c25c89fc98c72ad447f890113f6543c4d544b98bf65e421fbd7ad069e19ec34d86b505ee1bd41fb836d14120d5c35f886310ae141463143f7af3a12e41a797730dee14cc29a8ae115d217ec34786af0b4215d42bb855907ee467cb8e91a3055251d2bb9c34f157a19ec34d82f70dea215cbb944b9af5a) (ReplayFast.packedGroup 6 0x56ce4e882c91359548e36b91a886b70d6c4095501af5a1afaa74c32506d516ce2d985b501294496898912508ce3952a6ec07b00fe16bc28754cb80b60154a57c44b08f14a6635796eaa05f4a648175453886e11daa1ed02b0aca40629cbc5a52ddd0dbe2fc836ea70710dca3884cb006a105a273c05700b6139a8d5c665235523ee3a7915291ef23dc47d8094a6d7016cb105171ada245c29b3d27109fd1fe630987f8a6c3185c384532fa40619349555313a9ba21c2978c3bb26cd4bbeae08406a54303649749382911706ac71d4383892e222caa283831106173c8ea528f8c8e1bf2917c197066d47b62999752a32f03f417648438a6617d4421887ea31314f429d85bc9bfb20b49ef47098e1237f432394529bfb47543208708987b0ef4a804a7f8be21bf21f0c57d0aee0f84b3e47f9877240c41018c3d05411fce11e81f68fb70c0412d839e8f9f099477d47b79c563fd40d78f228e57043419b833304764d2a347cf27035e38ca33cd1ed05cd159e1e2928e814b029401c44058c361caa1f6c6510c8a173c2e187b687d70434023804506690d660868085008e01140419696854b16841ac8576821b0c1c33a87cf14fe0a9433c8699092613b434786f30ace17d4996936b10f221dc438882d0fea1ff4415920307da129c25486bf0d760fac08681530b06246424984b52a4610122b3ca7f0f9e159c3ed858f15dd1f6e2b3868f14fe19e415287cf0cea0c1c24984ed0d321aec43087f92f5224ac57787f32ee9159e3478a7f0cf20a9427684930d3219d4bba85670d76218c430886b23ca1fe495045678cf21a3c53f87cf054a19542b38a9b0bfa15fc2c1863b232e2ba22b3c4ed092624642b3881126262ba2347ca7f0cf20a9424987cf0cea2b2c51e93970bea4cbc3fd468d9bfa06ec77645678c22159a2cbc75b0036018409344ad89261a6427686ef0bea5b149b5887910ee21ec41687f50ffa20ac39b83ed095a5ea425b91892d5a165c19e94ae88db0d3c53442a58fb629fc3e786792eea1a3cb628877105619d4bd692ef0d361aec2bf8909245e0a9432a868d151e21e43f38799158a0f14631857707f607fc23652ef947a1f6e3e78a7f0cf25dd49b0868e8d83112c23b468f94921f3c53f8679245e5dd4347869b0b064bc4b40468f8d1a2a6c53f86792f5a48bc152867515d21a6c5658919276e20441fd882b25de318a346c6c1245e0a5c152868f0d1a195428d87daa337466c10b53c78b1e160c572446d8c32034423646c195622af43e7932d10e2480c43b867914fe0c1c33a86c12ee94c667148f21035e3fca921ca6d069e28ea917d22f24864c629b0d6c510e2480c43b83070cea1b0298cc7cf0cf229fcbba96c510e2480c43b83070cea4c64360c9190d814c6633c8a7f249328f41a78a6ea4870a94b8b87cf0cf229fcbba96c510ee0c1c33a89d12eaa1b02917c9dd054a19e453f9717245b29ec1a78a48a33f0894167879f0efa1cfc2a3c00d03c10fb61f685950a8d1f6e38c97ed0e591b0627984950fea129c1f684a9265a53f4960887102a2207490192b5277e03d408581270eba1f6c245858f0d8119e655687cf15424cb44389163240619e41528a6b02ea48ac28985d5088a194424b8867153e0edcaf38a8aa2ff05d49e186510a251ef68cf85168deb48bc43f4481877e05d422281bd09021ef4409922c890307140688619088a0efc12586f50a661e643f3917f06b60a8c15393590bde087c2409248837b05d422281bd0ede47948a5922d8a2e1944916467995422ab432a82a52e2e29fc3e78533060e19d432d85f511ea23e44e68aa3265a21e443892030cf22a2c9218a9f0a3653a451c97a7154d490e996887b0e6e21dc41587fd0bea1a64a7884ef0b2a165c9b094af0d7d19e63798445299619e428a519f902e1dc40e0515f8d32490a58cc3a713750d6e299835a90d317fc9e347f3892a17bc434886310d620b442091e50fe61cdc2a385490a22144c254852b0a5a0fb42e6810b090e07143148127044a4d0a582c1c5038e56ca484c697121128c62fa943d2659279e0d28462854b29fc152898ba33e292a360c4f32d8a21dc3fa84ad10f61cdc4158879105a17d492f85472d1a1b04324869b07da089c25494af001652aa4b3c3c1078e28ba4a0d2032631229648c915f2ebd17de51b841514750d6e2fb91c6854b29fc152977506b5220620784768cf30914bd142a5854a0d6e5568a7f0d2a1f3c33a85f5275a0f2451c42a5854a28c45248a7f09e61a543e783070cea19742fa96c5262e4eb498f8877076e0f2c3fa882b276a12b492f86bf114a2c12152ca3114fe19d434a84f327ba221441586bf06b61f3c92f85970b06165444187352d8a19e4444873723ca1fd4295852d095a03d4152898b00ea1fbc245891916310a9632a868d0e0a29fc33a84f30d2a1f3c9ee8885105619e444187352d8a497c2bf858311121cdc295852d2f3203d43fa84ad0d7e0d6c2cb859523ca221c3cc83c92e96250448c89e7054a07fc2bb42a581a218541e4966711020a9402982472491250625686ed12ce4f844a0579984ae2ba457797bb26e60abc2bb4a3194fe1f3c51893dd247e220c39a97992d8a29eabccca7f146248fc5354a318f9e28c44418735265a2ab451888890e6e220c39a88850f9e5b1453f87cf10561a5492f85970b2a))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc05581130071231e2f182bd0f56328a462c5e30a7a2312461c377060e030c1da884f0bc614f446188c5a2f249ba461c5e30bb24942427cb2b13bd1f4ebd196a08f5714f42a0815d846e0852061cb2b2f32030c0ae8c7287d7282cbd48ae282bb030462c83eb02ba1f4c3d597f68fa703043e98c5907d62314bfb47d38cde316429e865906620ccc8bc8b2c82bb030433786590fa62ed40ae9481066505760ae8a0a8fa705740608c590cde14ec29e85410cb2013c1a1814d1852085410c82bb22ee45e410d823716e6310c1988c8b01d2230c5138a2b0b0a4b1a0aec0c118b20fac29e854106a60574614821504320aec8bb9179011e2dcc6218c112b224b9c5da81b517aa545c5a882650132535a0aec0c118b20d5c183853b0a820d0c5da87d3027a023c0ae81f92acd1f4e18380c118b2198429d85410cb2044408c956717aa550c0fc8c8b0126159463d97ff0dce2c6c0ba8a8887d7015c02c8b228187030429d80c307d6009c03d8efd118e04ccac843eb8186466457b40c3af322cac06085e30cde14ec2ec85410cb20cc419981dd1272277c57183eb0afe1fcc57b85f501865a3414888690fa60b1c578884f1667181c31443ebb04e0304337865907d6198437197f714fa2bdc1d389bb2e361ca2598cbaf178a15945dc4b2da9022c8a595c2970a7a489c29e8541052e08641eb8c2a96472ed41a18c28962f0244049837295ff0244049836a92fb5d7c57844ab964632da060caf7018259cca1185d9095633749198637165614ec29e8aed165a2cc2255c0c10a7615cc255487590ea10cc2188cc090eb50dc66844abaf324c3ca11943315fe1764a118729018218ec11f930f0c361c9c35a8b232a7602441b5842500a62ccc61083e90cde14ec32c84ab162e067491744ab8a5221d407a897d09552c8e663856518652c5e5f4856518052bfe394861b018254ec65b853b08ba2d640788b33182a00fc9878c3100a2508c65e843318420fa458b84ab15fd2c5e046852922f62fe2255c68116462c5c247932d092a1fac43b873f0fea05542554b3383ba03041f48b3315ee58ce2fa867f2c664cb2ba5c42d086632b2a74c16729d15bfe0b786dd06e54c3e29e85412a4103060608c4d8bc217644f348df896658c2453c41919510306453955111be229c0608c4d034214ecba58b44989b17842ec80b708c5237e45385e30bb2304c63b81a10526605c5ab48a7914e0304337853b0cb2237c19b8aaf304a2b8c4c68c13172e0c44505498d8a8a30642528b8891bf178429d85d90a82237ca0f846292af2d5c5ae84a51675237e2a0853b047607dc2f19204914f05bc45386dd06e6024c28748a7b05a508c2ec86368183508c66e80c1025f1b7439340c1a84632c4668812f0182024445394e911bd229e09780c101220daca118cd1196260b44538957064e237a4abd4230a7a150410a8c3b0bc6176414682db244d229ea118c8b025e0304048866f0a7615040fb8c1d230626ec13481a116c504bea1185e30bb208ec11f8c1d189a04bc645828d04c626ea097d423196233440d188de8183508c6588cd108560104c16853d0a82085461d805101820984453812f131a0daca74830706462e8c60e8155094a498c4ab80e301292636a11898c825f14f42a08215284630ec453812f131b059c46f48a78bc614f402a930f114d04be2ec85e32aea025417196548183508c4c6816729d20dac02285410a7607dc0608939012903066458c1d025e5bfc060982a931b508c6688cb111bf5fec5d148a791be263410188a6b05b508cc16872919b960b65978af0b057605c5b1553faa7e2e1ac14d5491805609e4c58af4a44f489c4ef5825990631dc2528b92af775eec62457f78bc619bcbfb5227a44e292aa11d42315b1608e2ec82df0c7960860b0801f25c1508ec1094230db61b7ca9a944d30296086a1186db0dbe5e8c8bd9534a84714f4121853b2845607e21f981d84824622c0dc53b0a825bbac0ccaf72ee629f2c0bc2691375030e49c80450bc619bc2a0853f2a2e0e7453e83a7137604bc0618038b02b176431d86db0c795506aa08ba4b0272d0c5f5826517cd5bfe2a0853f01025bfac08c29b037d2ea65d48b6d035e2f22c07c237042560369ef980b8fa621dc8a8580981860a4a8ccca0b126a178433785d92ee60ea453e91991375601e2118740b00b0e7c1da4c0b844e08ac6055803888a1452c00cc0b0a8a3112bffc53d0a7e132c20d4c099812151461757fdac7e0e7abfdc4a5155d5fe69da83b4afef58fc1ce5549aa922f9abf4d56517e128ae29d853d14555f9e01f822724f15f7e21f939aaf870c3c60c4a2b944e160451557bb971a129462257a983be26eabd3c19b08c5314660f8c5104ca2d92bd1c53b0a7a023404585baaf3314f4575579186c25fa4a104b2b8a7a2caabc4c18507392cbe29d853d165e2b8abafc9df059226ea599c53b15c52cbe2c08aea96572cac2c7858116652cae29d853d16562cbaba9c62518a15d2e2a28ae2ae8714ec2a082792ddf08e40fb558d980656345f556eb8a763374bc48af4ada32fdc5ab8bd701da0544bc856c5802259d2956c6e5087e4ab2acec1192b395a5e21f85baa5df4bbc1f8567d85be18e29d9c10d2e864ecab1ac5f123d120ce91188332c69599e7e08d4d04ca3f8ab10d77515a9570628991bd27a1) (ReplayFast.packedGroup 6 0x15c29d853d083e2ccc658824325be1b6c04a861b008e010c62882d096571e6c64a8c2f00a200f429d853d16561cec20f8b331773574c6584b2b8bc6055465695af079e4b641b6496782c2022c1b98c2f0f3632540b0803d12ce32c4599835f02aa32b436e814307ae131c90749678db632ca42cc161185e014401e853b0a7a0a5c42c8c45043e0a6c5ba813d005a036404680e301f62fdc65581510e7621b6217955f195a1b7cae94859852e1e6c64a885910da1c54659486d847e50bc617803d0cc214f438c85af10da2cacb7f82ed196232b4071815506bd216614b83d68f37058461783b70f360a5c42c829916ea311407e8bb9018208fc14b83b72d820dac9948966977308fcb5b883505d91e6e617879d0f36311410f8cab01ee32cc1698bb58a7614f430d862519621b6c2db4b5181c603cc596c1cb17ed1e6e3cd8cb293df082c39d479b847e05846178051007a14f44368b2b19620dacb7f82230ccf32b40aa873b195619bc29d85410cb203d40788bf716ae507c8c0420b843e088c622820b196116362c68b7501fa0acc9748bd7035245ec5fb458d835e51345fb435f80a2088c39d420b8a7614f465986db2afd0656081819506861ebc5db4195832a199c65886b9195a08160b6923c832b08140ca923d18260d44330866f0cb205b40b286e7172e0cd418789ee832b040c0ca8297048232cc31a82ec840b065414b822100a214ec2a08239283e55b45ab830706c21ecc659803b02060bb431a8cab2abe03c48d94195996606540a38157247a2fda0cacb2d196216341af853b0a7a2d445db820501c6082c5fb81651482290c2c18194840b16343cd822100a214ec2a08b6b3036507c1308b5700761cec399926b0f0a08145b9c01301712dae0288c132ac2073c9684b51a9020d7a2c6c58d06bd2cb61af853b0a7a55fc33386350db25284bd18cad02b606542c6c34329022eda0caccab06a219bc29d85410cb20654183858d01ea03c45fb8b57283e0664198479b8a7614f43cd435f86a2198432c879f06be0d0c5db8b2d083e2ccc5958cb1303a1b94bff8cab084632a2596ccb3165a2fdc1a8879f06be0cfc64a8b9718260c3c3378659066a054caaa822100a214ec29e89c11402280c1598b7501ce46cc93187b304c20d941aa858319612cae29d853d083e2ccc5958cb09667107cba58427165f5ffc6544b2d86a21e7c1af8343176e297e08187af82be072a3cfc66f0cb25d0c199956c86bf2e5c0a982211826073c18782050f0a1ebc1af4195844255b460981cf040a1e143d7879f17ee065452f8b9702a60d7a52fd56d0f3e065c5fb479f995603d40ab8c13039e558411080510a7614f410287850e661e6e20f8b2d2abd1e26084929a832b0c1cab68c13061e0652333c6b50a7614f4abf8cb28b2b107cc0e955e8b1b32ac110805106c21ebc3d98785040a00140e791b31826557c211804704724634654419586162e5c0ca8c7687ff066c5ab420b84160d0c110805106be0d8c3c48c132ac2073c187830b040a2e5c63b87850f1a1e6c1ff80ed033e2d5a1ffc6b50a7614f439e841f07fe32c42c6859514bd0ffe29d853d0b6e607430d82d31889082e1a1822100a2198433786670a7a19643d787b30ec61e14544820b000a005c09c84af195603d48d9841f07fd1e261a1822100a214ec2a0835f06c60c1cab681fb2a8631141308cb101e60b3c3cf87891512082c002858d0e7d2cb66598b2b848218d42dd4b2382a2049a1ffc3ff252a32a258dc26928412a2611083430409231e16288c30581216629e8541052e0a7c10c8c2e909f178c2ec98088fa724549ef888e8b0b2a240d481ab16d5030606083b70b0a277c3e98a4b0bc619bc49a83bb2ffa29f23e9c5e300aa0164162458594960f14060453184ca535a1f6c629239629fa1f5c6610cb21b8c37281690b6503060608a4a86ab18d43e9426b8c0e4762061cc9d17e50306c138b2b13be213c061893907da231c49a853d15d61a9429d8ae315ee19fc2fa86ef126e24e44619743058e0e8406086610cde14c432c887f10f221dc416878f10822c6c578863505b60b7416f86e7184226ec5918585165a0cd450583eb2c7e0bcc5e88c0d0a96305c5c4826b10b20d5408584a301e21d02596c1692ce652049b58c0912f20d0c5984b23818219bc29d865918d6307461d83eb06860cd4a408bc4963714f45758b2f16650fb629e8aeb0d4a14ec5718af70cfe17d4377884f058e030c1d0853114fa0bdc43f887910ee21c4420885922c60fb41bd824913760b6c5788b2f0c51231e46385d90046608c330865901821b8c372866d0cde199ca5e905d02d258fc43281a52509231e060853b0a7a23142db96ea918b198429d853d0cb24ab437148c38a7a15041198214909f213c46288c711860f4a462c8c51187230c06183af141523162bf80c11186213c0618b2b0cc214ec32c8a0b118a2c8c571982716a21b9c58d8b2c96a315fc06086610a7619645719827300259cc3734b2dace60654aa44b23818219bc32c88c506692c6e079822d0afe0304330853b0a7a19645758ae3304e24cc49b8b2f118a161437392c72ce6055c4bc4a89975606d45b748c395ee230c18386830dde0bcc06183a10a7614f45758ae314fa17d443f83b110f221dc1f5882d0f4a4e2c2a5831709462aba515c0450a82)) (q (ReplayFast.packedGroup 6 0x1d2c39f81552ce62ff2453cbed1806198432c84e90d721b9c453435f98060d7c5f6822f17f610c4330853b0a821964b398bfd0dce056c35c88a7283e606c5a182610ae603c45fc805316cd229e2ec958d0c762bb21afcc0317f614ec2a0823b164255440fb830706462e1cb398bfd02aa117401e82610862178c2ec8b43052203c4a39835f114e2fa24f1c0ef16cd230e06988c31809278612191a69187005c5c080fb2fde54ea069c01701a621b429e846523622fe42338bfa81a7005c069886d0f462fe242ec53b0ae632da069c01701a62fec0cb8a2b198e109c2f083fb019a11e42f1853d10ba32644f088c3095630cc162829f13c5278664c8cc7019a178c29d85d90a7a18ec62382c1053a27844f1858113c921765cd85e1019a11e4337853d0a82196458f885d09565134630879f182e0cd41878a0e963f00f4663804d019a311cab4822d2ce633040aa873f0e9628c622e962916b51d4e0a4977e89171094b2b40d3802e108c4368a2b01d654ec22e8b43013202ec3a387510ea61fbc069848b052e186ca41958c945714ec29f95f890db21b400b49ef874e1bf2436d7f12a75216638a85228f573374ba98cc88f4714ec2b9478b8cfe28c22c6c4372ffd005e00b8b9729022edc00b8b97032e16345fb475580aa4e7a2c6c017172e06a40d78bd7031a2dd2168c53b0a7a2c7a142c11123b507860a6834315120d8c0cac78b0f65063602a8a2a814b13e4bd684fc802f005c0c68c5d024a08ac1138c450f3e304a00bc18d18ba054c00b8bb7021206545ab81e1024e1d5405241e1831a317429d8541060e0c3c1868c1318ee0a140fd4195802e2edc084804f1956063462e81530a76150407880a5024e0c1c1878c132a8607ecaaf826116cd0296084804f1956063462e8153007a14f429f87570eba1d8c8d9841f2abe108c654841b095e04e41a187ab185d005e655818d18ba054c01e805710b221b43ae819505a22dd4026873b0ef61e8c609830f2b72049c5eb8107002e07840528b5704d21632052c5410a7e010c05247a39956065442c818d18ba054c1688b7510da1d74092866f0cb21e8c1838333024e042c0c88bd68f470634092879f188a013462e8153007a14ec2a083392a8607ec6178cb104c21e8a168ccab032a21b43ae885900ae063462e8153007a14ec2a082d1188a27bc60980472b3a2f5c0858127060e0c3419c954303f631dc6178cb104c20a141af8b5724d61e6a4f7c86d0eba0b446228cab032a216402b818d18ba054c01e830f2b72049c5eb800b002e567439d80430ef62d5c13281e085a3015c0c68c5d02a604943cf8c13061e56e40938bd7020e0b44ace4195831a31740a980e301ee03ac07880f5188a2dd45ab8bf7032a028c61782b101b121b63aa886c92cf08cc453c2b123d521b601e8cab10b2063462e815323660144617818d18ba14ec436833918260c3c458486d824a19bc29e865922f20cd242cc41f085e108c5978cac8f3b09943cdc09b01de02e2333c465080516360c88c7687ff0a3c1da42d1810604f2105c2b325d1063601e930f185e01443aa818d188a087c1058bf702a20ffc14b829b16ea55dc168820b261e30bc0c68c45043e0144333803d16ae1634b6842d1831a31149878c2f007a01443aa821f04162fdc0a88cab07fe0a6c5ba829705a24ba4964808d011211942468cad19661b7428743ff99560b4433392c685a32ed4659420b831a3114105875524d60ffc2c6956f05a1163629d854104c20994a278c12831b082c3bd930f185e1d54935879b16ea06345ab80990b1a2fdc05c826130361e74609458d8f362dd40d98c950b1a06ac5db92e317ad06363cd8b7510b206345eb819903562fda42cc5410a76507c609820b0eb231dc188818f03362f5c5fb882f82162c8a3cdc20b0eaa1d6402a8859182620bc5fb81510f36010c05191db020e069463b8311024d1e6e01e930f185e082c3bd875510b2304c10e866700a220bc5fb815116ae1e6c63b886d04c20644b68486d9826087407e823f05ca506c1778297192a2dac1a38bb702c25adc41a83c90181216602a823f041649ac29d8541008e2c840fb941f060e09845ab94732ade05245eb959d176d20be105877b261e30bc609819b16ae1e760ce8c770f3709a4ac04755995603c407a8b5703362fda105d30f04150b460c28bd68417049401e8c2f00a20b445db81490416199c39d8cab01e22d5c337853b0a8203dc07a8c4517ee08fca0f819902d6460a333c41f0a7614f44368caa85a31d540b0879b192a21641688c450f3a199c5ab896716ea0acc06c802d0279199e3aa885905a23114453841f010e1e7411f816106d65adc02b8c2f00a21e1c092803d0cde14ec2a0941f1826460c0e7821d105e081c2d98cb10aca32a421b866692cf1d5442c82d1188a229c20f81612d6e30bc028803d01ca050c2808cad02aa27ba453c79d047e60823cec53d0a7e023407e810116ea32ac5ab945b08ca119c45342d182c230bc028803d0bc614f429f82c7043e259c15f8b5105a2023406a80fb08322fdc6558ca902a22c92168c16116a230bc10f885900a21e7401e853b0a7a2cac5fb81510e76107c59982d117712cae0b081ca92cf259c07180ef01d22d5ca128b7492cf30bc10f885902c201443ce803d12ce2cac168873b02a22cb2168c2c702c2) (q (ReplayFast.packedGroup 6 0x1e740c28b408f3b038c0db81b516a62ce423a8b5b01be03dc1598b488f1b038c0e5475184122d0c3a8806901c65c2c59e8b3b0212005c1f4895729491d46104819716850826aad875101ea038c3ce80a3031e2f6c3f781ad193101b60e7806d00d61e343c08819041256a41ab859a87071a8417b83828fdf0acc06c475181e603d462340bda4d61d64b6280ba802f005cb3980bc8ccf03b4ae784aba7fa57a2168c42323650a1621391b2831b04b43ac95da817b005c515818d050a02f46688223261e30d205ec285031a199c14282d1044612ac0c680bd0fde30cc29487508fdf4c3c0c6475180de01ac10d853b0a824c3c5c58b4718422c840fb830704c257f2168c4ab050a01bc035821b031a02f429d85412a9e2e8c1688b2103ee0c1c13087512bfa2d8a105c0fd04151d460c682850ccf0b4429d8541283e4c3c61144ab850a0634aa882d1a61e3082142c18d002e21d405e804905a2330466880f50956199c22e95512a762d740c5808d01262f740d495e9177e1d4414287ef0346213c247861b0c4a0bbc624466785a22cac65c84ab017a330407a8cd12afa2e7401e9485164d12ae00b853b0ae606341a884ab164a0b445ae80bd002e330407a8875165a54ec3338bdd2bd21d2c0e2873e8ccf21d416884ab16ba06341a88b25165a02f466080f50a761504049818b2afa1cec93580bf04c207dc60c826903225592168c017017a2c4405e82d1031a21d45958b2d14620564591803d0e7601d493587590fbe005c59580bd0a5232dc661815900921984336845d16b6217405d9629002200545bc967500aa567427584e30cce147a591c0bd05a214a40c6801710ea2cac596815906a211745918b2516b61626b17873a85a3005c05e8b11002e21d40c68a3116562cbc59680bd02b20d4459984ab164a0b4439d807524d61fbcaf485891732062c5ec4589968a5544a9d8b2303160234049848f08ce2f2c5b6861b0c4a2f3c177896705da09845e682970b112d162328b9b170a123c233862516d24af45c642d1965a02f40ac8351164a01d43f7880b107e0b42599c875031a2cac59680bd02b200f439f8b278eea2cca168c0bd02b214f45ad8b59091e119c30d862516722d2407e823f05de259c17680a505a209845a38297080216242cd9633164d2cce0e480bc965f2cb405e815906a2005c024953b00fe1174aad8b250e7601d493587ef091232dc5ad95e917b602ecb14800116f212ccace8bba964b00f401f803b164a2cea596d30f13c92c4622e955a9463005c29d8573017a005c66380f52a9e056443a8cbd00a612ac5b1803b0e7601d493587ef2a76023405d96290912025c5bf846501b51e8e08381408957117400b418d802e12ac0c687a308ba2d8a453c10b0e811e8e00b84ab031a198432c86e7017a11745ae8b5b16961ae42948ad48957178c29d85d90a7a150410d84ab045a08bc1148223187e303461281f72e8655e2255c21b0a7a15046358221042a30ea0c6c4ab017a229c43a818d017a03b401d80170a7615cc5188cbc831b005c0c684ab017a03b401d88a710ea1e8c62f8a3180a649e20c6c4ab017a03b401d86610cb21b9c45380170a7628c45888b9d0ae632e4a42874b03192c8e5cd818b17b528c625580bd0cc2196437388a7002e21d43d18a3116231ae456a4a31946232e2255c0bd114e005c43a853b2a9e2c8caa684ab18ca28c42b98cb8946308bc05e80ed0076005c02994850e9600ec39d87590a761504a9d809301762d9c0088261024e07dcbe144ab817a005caa78b232a9a330c076803b0cc2196437388a710ea0124336853d0a52318435c822f10ba2cac65b8053290a1cec03a874b0eb2202c59684eb146254ec5bc807f01265674aa384e309562c42596c5e128f213ec5dd84af00ae567423c851e96571e8c00b485d817a005c076959b10ba026c01d9610964702f4076803b114e005c29d85730316566c04d80bb0e962c8ca428cb90a5232da591cb23045e564a0c6c0bb2c52026c5bd818d17b92c965a2955116952c8e117822918c2554460b428580ae0a123bbc42f0912496c27c42cf83921ddc1674b1f80a6109493c4a0fa6720f4a4f2c05300a230c2461d6211545229e0ac886d82ae31923cec0f52b1d0d7e56a97751425034e11594aa817b21b400b88c301a62dbc29d853f2bf2300c1af8be7045200fc02a80490a7a15045fd843113ca59cc5fe80bd17d6229c07b879d0efa598c5d5811123b6028cc09952117d2508418391b68f3b06345e4874b08ba1e745a140bd97f602f4078845d168502f61af8be712ce2fa40e780fd13ca59cc5fe818d18062fec2188229007e015402485e30cde150429f80bd1686028c01c81111756053ca4e834706862fcc5f682b3047e059ca7496b705da0e7439183d2817b2fa40288bc918062fec2188be7045200fc04d80bd28b21cea05ecbc901362fa4b398bfd02b6053c5f68bab236e0c1c19280bd04d22fc24f2cc0317f610c45c3845d168603c44f28a0f02a605545f697b317f9283e1af8be712ce2fa40e78051180608a401f80490e7649ac50795e91791283e4b38be901fa0154055959d175652741a3820b17e527965fd845d168603c45c38c0308620d7c5f38229007e015402485e30bb2563431d9813051e22644f2959d175605245b349e591322d0c5c38bc92ade) (ReplayFast.packedGroup 6 0x247446cc8cd06ae23624a3c5f50512227c9ea8289077e227a49ec04700922cea2bbc2110aed008e2e589350e46008a3e9c88f30161f4a46cc2031279235646c88d4920b429c6bc826920891fe6144889f111e0b24144889f123a238c466824b0ff11e363c690c906223a9a477c841008e0124b83855d0bda5a4a474c10d22b92366022804706160c3474748d5808a011c82683111d51172e2e5892c8f1b0c2c3c64897808e0124b6c43c1874a0f0412593608e130e9c38445cb8b96225a3aac5fb0ea9172e2e588cc91730e849e84755808e0124bb747438512227a2e5c7430d421a04144889f120a22bc1e382f30b951d4e0868cca8e871d0c08686a10d020a240228047113e238c1e3973722ba220c1d097348e870bdc1de86a10d02172c482455b85e62c9a201c847239a5e1218bc60907924cc218ad163227650ea174ce811d7614a475f40238bfa008a144c3150512100c1748c6f049a225c3aa88cd1242238c4968c3d239a0c5c021804714fe0e84a864403862a0a2444b8755111e233418b892d0ab61a848e243178d0224b2144c897062a1d540418081008e01240428087115e1a243a98317122a155c345855d0abe168c496892105de177c48e8289076e100a18bc92d111e077c29988970eaa0ea443f887910ee21c441687a5228e233434486f10d420bcc3a184a3062d1d4e18a875518de24843a989150c0a24b42f780430092118c22588ef23d224123a9c047009228aa2add28b11c50dc6027875286b31aac2d286e0862b225c18a8755125a24a434a931711a90c563aa8929247e2ccc49689290eaa1a5418a85330de22ce4457915107520d5c1799720862b2ce43aa892d125219dc34a86f1010601240428b3d10ee20ac1ac83710ab6251c46c88b906ae0ea418a86be8ab70d6459e887122761d544948047009223a42ad85fb129a22bc59e887710561d5449689290cee1a545a08b2f0d7d2d064968b3907520214041835906e22cf443b8755125219dc34a86f10092233418ac7a506ae0bcca6a8315094a316a4a6d76d129923a659e8877105624b449486770eaa1a542bf86bd165e22bc1acc929008e01241ac88e90c025252474c94711b20d3c4744b3d925a2ce42fc89290cee1bf41d09779125a2ce48a888ae967717ec2ad4b39911e31bc490824d0eaa24b449486770086011c02486090be218141479575058e0e8453f8879108218a42bf858f0ab62452599c35911c52cbe1ab88cc86270d5c1798312965b013c95f435985f60d62595c5fb0abd2c9e2999272964b099c8204b2389de1a6435f4b118be21c024c7d22b0baa45fa4c0c1b51ddd25be7d983111fc923fe7ae8df71dc91d563aa8935112e1aa4041808111fe01dc38d83b7039649f41d08905119a238c24a82f702ea24369c9851291ff243439189210e4625bc4778905125a17c496094ef0ff605d447195bf119a4d7447f496f808e01244b78905125a1a04959496f92de263c34097552e3e26042f693ce94571a2c99f49938c0a0a3a44ec1571d49226e2f894ee8eab24a43aa889711c60d3c46648998d2e161c92f47558eaa225e0438083010a020447b4755926a0f34a04892d0eaa588244ac5f50bf222523aac8cd120a22bc3aa89288f0719dca784403a2ea0af2174c3ad20e10a262f891f683c758a4233926c832703bc13281e30f061df43e4874b2dea005405c40dd87b601d43ef946f08050176028804d29223c2c6e980dd00ba064c69288970bfa18048d082891e023d3c1748f1304ca22645158f4485d303f417448978c0a0372144c237087215c42dd419381ba177c5e18bc1296101760268dd300a23c2c15d8f2f05623c4c14b805d00be0184032899322f23c0444b826105123c94145919f0622398c0c381931daa06b47774289912e03741448d2504c201346e980511e160ac478982970012018ca6b489780a23c2c4c991791e0201346e982b11e26225c13282631a4a069479248979622264c0268dd300a23c2c15d9491112e2264591889d0e425edc358889b234a161c7a74b2380a2014c4194b118bfa03724c9c0dd0bfa52440288f0b0ae23d3c0268dd305623c4c49186251e8903760268dd300a23c2ca488bc31782037404680fd1e8a2c4415b82bb01aa3cbc2f595b724ea3d3c31d9671145629141e48992962301346e980dd1e8a03e469280fd1e26022c0288f0b2922084410b947503ae15c4780828f1e9e18ec1328a2b113103760268dd300a23c2ca488bc317822c4406e95bb03ae2c8c1084a2b945618947894b23a92201447858b230ae23d3c7a282331e2618ec3128922964752440288f0b16222f0c0268dd301ba2f0425c95ba81bb0374018802f015a02bc8d196e708312c460268dd300a23c2ca488bc317820adcb2f95bb01b528c615882ec9457186c0288f0b009a374c1588233232d27aea5d8979a8c256e24abc62508624b1a43ac3c31391217607596228f1b0c3c758475586ae4d8a3a8c75103421d440c78751041219b433781230eaa1e345b780eb17f51e360cd87508eab010c2a0853f0ea91d463c6875101de0394078820901c6005c337865917f62eec5bc8c471982259c619917b18c20d0c0e5816517361e7c19a84a5182e0c3c4f5478d8ea203c41048bfb02da1e323cec01707d21514604897906862eb23a8c75116b22d7c59e82091686)))) (q (q (ReplayFast.packedGroup 6 0x22249fb891b10f61c2c386883d0c82170c37d8a6692372224bf0887b123e249c49592010e161c3432085c30df6246c531492b91124fc2493c8891079247e444883d11121c34444887b0b86247c9f3870a923f22248f98a60923729548b68a50922712a435f812506a20cca1d6c4f32de107ce1d6968504a20bec9dd860303e65b0a410c52b1042189a485c44b2a1203f48e0847891fb11341f348ed8d8a30f2413c6010df217ac8eb825d2da600e23f8c03b007e010401e8cfd08ba3a2a2a5c91b124e24ac481854b123e30cc47a454b92061fc447e854b12661a7498b88f48a971c8c92589130a96209c90187232b7a23b448c88f48fe324ac481890b007a311c47a94130fe21fd49019758988f1a0447a454b807e01042fa854a98671a0461987f72f0931162d68b82988708ec1b54c3d822a5aa261ac5531f8130ce24a96de8a9719fc2a54c31847630be0b083b898575604188877f0fcb1d740114611843e0d0c18694aa87d71a8c2008611088a125c3f28468804300841f54c29804258fa60ec0212fed16ce01085b2982b00849b54c1380424eba604c0212e192fe601096d697ef0084b6a4bf380425bda5f4c0212e1d2f7601096a697b30084b354bd78042543a5e8c0212c912f3e010924e979b0084a644bc1804254ba5dfc02127552eee01093f2977300849484bb7804247825dac02125252eb601091de973b00849334b9b804247e25ccc02123c52e5e01091da971b00848ca4b8b8042463201cc021007102560108094970b03443de4b8184ce098c67340dd884203725bfcd9504ca415a5bdc6f72e8d2de612b86f92d3a0b1415e80ab015e18cc432866f2c7526161d783308cb719b433186690cb626122e7c5c90b9e5be437d4b75a56206ec0d98ef28b2f00f42cb44ad8cf612b22e2c6ef0b890b4602982d096df0f149d848ef82d623ba05ac0ed016902f607680bc8917014c245498d931a005a0f0c22103c12db617d93b286df1bbc1b748438dde210a5b5c671235506f61df81bc96d31a14baa4b638d065e1a5afc6812e3d2d7634097f2968f179c5a3485d809a217243ac3cb10e927be2fc89ee8ad319dc2b440238292008a5adc10b2b0d021622980848fdf03f43f74b59843a58925abc4992f012d4e086934896a3043499d4b4b821a5312198c10d06610cde0868336866704341994691821a1a4202ec04f00b92d2634f9308968f177c9794b45821a5a3a5a0d53b293d217e341885e8167178405943ef804210fc120926680470424093401587de1d2c05d8009002a008a2a8c10d0aa10b4607a82d0967b40b488281b31ca92cee39a914b05ea53042e4837a967337f444349958aae2652599c5dd08f12cbe0d981bb1dd52c9e0e5893c96131ab42714a7f82b2055c35f4a2b896644a250bcf3f08ce3d124a6c1b30362374a4a3ce4b035e3d1249ec05b00aa40846ff8467203124d641291cd2ed524b690b92a50bfa112c29f853d0cc2005cafb83e908ee11e4b139509284a0acc38d85209253008490b92a50482112c81b84772e5203f421c918d0cb219b433091890a06417427049218232538c974491d839e27aa48ac4730bd50cd6086833491ef131c9aa48ef9612072a471c6d10d8e52e246cc6d1021a0db246ac10d236d233607d917a915f058409e814309b252e244fc89f1b4e10946d0489f884610bc6d148978bfa53fa2d4c5a90c712256133879a911f03f497480db08961d3a2c4c03b0b1121f61ed842107e51fe601d80f10e791f4e214804101ea055c39d47558802510a3a9c08d011616fa3a1c6770d06285a37ac0ed2bd1172e21484312215169e01e803b19f515de010866b248a483228bc1612f6a04341b543b990a650bc08697b48513055407a95248427043417f8336816b46bcab8408584b2035c05a40838f7e48ec40a887d0a2e171c380408184ae0af2024c021012a493c12086e2808f5acca8d96ae808b1a04962969e8047010421492f4804302040118289113e238c0228021010602141b94021809202042e582890042021410882130aee24d444f88cd0d520bdc1dc804706a248e448e96cf0db64f92023c2130512227c0118045919a24b40248045008e0cbc1d086f5206115de04085cb051224d449083ed879e20d2109c08111c5012604088e30046012410993411229084e01180470092084ca4a89148427223c109892d074e0fb449683a70e8624b4011810d122a24a42fd867712421bf430682c911de21e21f6c023010204340238049122a15742fd85a30ff22482109c92d0046011c02485ed292a2252040c7530045010e6f8829f1f85008e4968043111e0a2444f88af004615fc44b821322de2452011c02312421d0c457860d125a1a0c2f88043111e0ea416483ec80870a24040808500460bb4021804700921814251828e8ac33884855829f20d9128e2f4846287a31a0cbc2421380462482043c1b303763b7a011c8af0b9624d4042808300460dd414480810042021c49686ef0d06227c49485610afe0f4448a875511ee084c48e88cd0d2e011402482f306ae169c101907309463a421e8c9290ac215fc2a1894711c615dc31a862f0fa6010c02383d08aef15842bf88d5119a21fc97292f88ac324f448a894d0512008404285610aee24722b0c289113e00840428561042623624a6c289113e008404286af0426) (ReplayFast.packedGroup 6 0xa746db466b8eb21f4a301c0b1057d179e26b81448b3b057caf0412d82a652a40964005800a07822bac60309bb1a2c8ac400f82a2573c453875d001e22ea097c12f09ba15d466d8cc5174203d42948ccf086e05a40c586ed034255ac5ef850716c21b6436e84cb19b231a437a805d02ae430c3a5412f89ba336c37b859d198a14a40978cce8b3b31a42ce84dd02a200f42ba8cdb198a03d42948ccf086e179c0d2819116c22f7cb0a874b0a0a141c36c816319b2017486145e7824a19ac19985e726aa2f0a2f3cc87061a05442f385db167606c40d781a90ebe32845be8bdf0f6a082c0c78c4b05222d84133899f2325167626e81510aea1bdc37c84af198a14a466784cb178604242ce8c872b0e1d5c3b181b1035e04e46508b7d06860f6415d8c388b3b06440d48bde89bb13746004575983646342f2847709ba336c37b865f1802331465d80f5232e04bc63481570e4a15d466c822f195e1ad4376859d22cb186c39446ed807a00ec5d081a116c1167621180530e7a1bb440c84670b3a2df42b295a1187132be334865f0a1e5c1428247258c6a1b643924c1b99b61bdc3348c1b22ca1c9a60dc6f709ba336c8c6812f0cae176c21f843b22b2107c04985e508ee19ac9308053180233146578cd901ea01041ed8c6902ae08bc03a87c913ce118cb7a81a10196306c19981fca31b13746008cc50a52333a26ec4dd198a46348c08ccf030a065c0cd819d17be2e845b08c8702160554078809b01761d2c3ad9587024e31a4183816b23320daa8c6c5e50bb65e9a8c0c16d2bd913768d09727231a48f437b87290e4e46048c686690cbe139c2f285db232e18ec26e85a50b6646c49a951a1a31a19a432f84e719b6065c8d191a107421bdc33585e70bb61c9c394863b0db616d419995c5052251228d1d18d2479468637b85db234218ec39451a18cd2197c21f843909b946661d0866b0476165c19b9448a32f1bdc2ed87270e521b6431d5195809e03dc95f5181a3024636334865f02be05b427051818bca578423d517f88525832530c42907b629828bbc5d90bc2118a84ec3210ce541e6028804d1bdd3f2602980511f9141b69298c2ea0cf41b4833822d043e41e2833d06d20ce088c84e506d844208bc115906ca2eb41ec10f909ea2df088c1178fc49f9f3f3c1108ff0a2c734e41108d3ca0930c341889048a2bb013468f8f291e623cac04c822f2bd649ac3e95147861a0eaa885d26510f9196e268865aa1b3055cbf350c982c63052861c22f2de542ae113960aa0e70ac4838c23304211f1eb7083790ebe1f1c1d5506189de4d6a5b5c30316d5417624a89569bbf3b3c7ae81af1bbd41561e289c8a06340c40dc81ad036e370a818c8ff035606a46e649819e0626040d48dd29f870ae49954f039ec626046ff4d379a7233ec68a8d3d1a6e05241a18221061e5e4200cc09b01323762008d269094a004400c8a609aaf087c1158f0281734e1405c4c5187ce2f425bfc2270456411200ac429002924164828d5716fd203685c906121b23144876464d89de2034bce46438bf2091c37784450c32190c2eb881310f24aac322939c8c87193432194f48ad3080c2b44fb1892e4b3cbce437b874e09242fc928f06f51eee24b87ba9edf1c8c9254f3f94f621245244eb19732475a1c1c17507051c36126853b0c0617aa2bbc66f0aed011e023849525824f4444188710e1a480c9f54047892a4ccc38283b707920f0c98b97e327a21a7443c8871105a480c8ee891902e628bc5238a371476290c99c914327c2011c4f489a30afe4f7c5204b73a77e46f4a00470984921c22421c4450c16210a0f4c10d2e89079e9c891fa80d7008c3ae874d0efe07a40f3806b16e53abe0e981f49d5705540ac815b1ced3a9e2f084789d4b12741f281a107be118a139c273050256ea74dcd4104ca3ee2748c0ab01620b02747c03d2ab13a2e07d95ad08ea5a6a4f0c05b087227823a2c1d100b2154c8d08b990e890eb633d83ac986751d411b8c32930306ac4c0455f8a76157ca88803303aa511a736cddb1eae06bc76441d983b20852182d295060a106a710cf871cda0c3c7b74e078a523af26fec0fd012937de6fb8d0b01de3a6a6fbc0f101ee34026d3cff321ba14a486c4da38aa653426d0c1752e324f0a6aac059046e025267ec1d503f5289e3428689144d339ea858b25964a098c1348d76964b2c946aa4cd18ef244c2665c2f70492219a663c2690a8a26c2661cf811f5218947d84cb984ca364265bcb811c0e09946774cb3ab560842658d00b0a8a4002182c035006e0c12656ced5035e379a655c093011e141a654c545085a167a496c5c70c8a1442494c929125a5ca2651d04f21860c3c7554c9d878605d497e4c9985fa07da64ac0e101be00bc045821098f73d44a7290de98ef08ac93c4c7381120daa637c58127bd318633d950098bf3abc187905498bb0d5c34d86be98b71684bb14c5184c60c2c4ce4c49887a311e1ef83f88b2f08fc11d828a8017003c006800b0012165ca354c3386620bf41084b3b8212561a53fc03b01de46ca533c3a51675298e07a86bf0d7629fc99a48218c16120c4104a61a91e57aa52ac53b0d1619ca4abd31110791c2e41e870b0e1a20549f6492b845a255a493c1692bd9247e11c833092371a8441e88150de2125428885cd0ba24754be08882907b)) (q (ReplayFast.packedGroup 6 0x62399cd2d1e05006628286cf0d8a46343908db70db23a9c2ba8cab0dba1ad48b482610dee186c302846308961134aee83b3033a068c78f82871a0e3a8c91282ed23560a5c157801924661cccb36822f1e9d1cce2e58f070e662d9c3c28981151100668d582871a0e34dc89980192a6d493e9198f4f0c4a491678981a91efd46367538605269e118a862c287202a286469b8dfd01e22d9a78fcf1f2bea00cc1f24ff985024a026efd3051bbd3c7e0f48ff09d4f141436c86c50d9e10ec37b850700f63a9caff803707be00d475883b3249d3a9e37b845504ed14fe29f85e11e3d37be1208d2e999b06b40d88ed6945333347534a1185320a746f7432d94520fac50889f713f627f433f94f8851f0cb414742938bb2178c149427584ea0a0c2f54fd58bb2178c1484fcf9faa18947fc4e5b8bba4d7a143ce5b1f9d09de13b82869b6f058c6db50c3815e038284cc2412d29412e8c689b6908709241d38842803f412c631401d803e007282ad6bb042140ee1dd90549d3340ec84c830f1d31414601780ad2a65412e26196709d5b27a41d489a29d471774b744e8d93ee120c4ff4e7d94ea16045394e7993960b244d343eb95b62ad454983eb158539c636c95f092df25bc7388e77061639e2514ca291d463ab4187905094533a8c186830b1d1928668618e7c942328445148a1d07d62862751d04b1d460c4486251eb805e495213cc27905cd341e01e80410076341a7f8d5f528ee47aa6b9cd7324893f960d881af1c6d3e4e0d48f929f9f3f3c72c814d1ced3c460d881a91f293b2676481ad03523c42764cf7903623b227d9c053009e3cf22c7c58f2ac62b7a625cc4b1ca534f67f48fe51fe23ecc6638d3c9e3f106c23b4d9da4a6052c0ab8f0f0c4a3c7a6b7cd9d1add35ce0798d72a48b35cc07b80ef1a89433601896ca9f5b0e443394f4f9f5a06a47a74d2d930234b492286252465421ec149813136141d6805862520093f16187806a9c0338047e28ef08a1b10dc2864fc58376402a78cc4c30af9172e21185ca9e133c248668f2b0686421a784cfc51e320cfc7844fc586820d1c83a4dc186820d1c7e248ff9b8223fa930c25f24ab00cc0be4d9f9b3e3f6c7dd82631ff1494e0a581571e314946115821f1f892e5e0918b96a49f14fc92a458f8b1e54b2922cc4b1bd10c1637b82bd2d9e1c4c182523f836e3d6a91cd5cf28f23b42919cfa703523d12917cedf0c4a3bc27dcc14d2c4651fc7dc51e1809e4782861cfcb1fd63d7c48e8fba965f373c5978f2aa06311f4228841a9f43010407a90c29e0f013c7834dd99e7a06a47d048ff91fe40c46ec81bb1d893a0e7418e7ca44f0cfc76e520d835206c47cc42cf81e60b3a72dc1511cb537566e786251ba9469e8d38f12a3f71bdc38983850ce5367e7758e7d1ff23eec6158fca9b3b367c3128d9ca3f334843128d26a3ef592c01c4f7382ae013c0d491b506863dca67eccfd03f647ae2a08672a087089c1179042a18710a493c4e839cea18947414fd39fa618947f84fbf844e430a7c2c6251f7d267e4cf8f84a3c7280c2c08a00a1870c3c8614f0780a6014478351e180a201346e24dc3809e370a658ccb11f6d477e02c82330129476e68a8d3d06c234e280dd0150862108cae8901a92df25bc186830f1f69475671281b11b9138366258e0ca38b47147c04d319a623de40dd8ec8a397388c7c081b51e2934c60dc81b51e2133ae6758d19036a34c28e2cfe303523c528ccd1991b8e469c0d887151c39464e29490ba8c070f3c301817c9c7f464c7bc4b7596ea38fc80681af1e6546de2ef8255049a4e9a8d0c2231f99370e0268dc2a32f03c40728e4ca2df00f4aab4daf9ca258a46d7489d9d56227275aced303623e5a69dcd3b2c5237c272fceb50362397a8aec0f5234144ce80a90791bfa1cea7e7c15302a205247704e6d835e06cc8ae8f169bfb45bc7e74d2d9a5a465a699cdab2b8e393205cce031a9a026405c4d2f80aa37f2696c7151cd92a266978d131a6634b40e78a889bbf11bc6314dc1a062377c0d981b11b813f267f990171f923d9c812815322fd449eb2683ce86c30d0c1b0511da24e44cc213911ca24f10c421191269ae746dc07680f51ae546de69d80f11fb546ae8db91cb238937ee8d58dfaa39703c40758ce4a38b35140728dfaa36f03b407a80e719e546c68d891b7035e06a46f551b79db206ac6eb51b19ece380c0da8ef2a35f3f8c71181af1e2946ae5979004a34f06bc70f401d803a05f28d2ce4d035e3d2272dc1570296396a8d1c05501f20252736c9811cd946860738e4ca333021c0d78f10a32f40c473651939fae06ac70e40b99a9a3a1405c8ef2a31b0b244ed4c5180aa56c423a8c509b7724747e84bdd9cfa397c0d78dba81ab0354082441185fa0bfc5e883e708222f7428f5159a01a3e740d58e3e9f533ea481281a91e912e860a88ba0a187054caeb83649d1f096494e82be9cc71b643964e6183b245e419b4db78dee050438994b89b6b099c05f4cd9821204e2657c9b105922752643c6dd0e5931a61338e8e989706bc7a74c39835e398a60dc1af1a492e860aa81491dd91c965d087251b692f0e0a581591cc12e860d781b31cb92df60d781b31e61267e0d48f18850b014c14248bb935e0b244e9418d82a20632453c2bb28e91f4eb0b81408e4b06c46dc46ed8532) (q (ReplayFast.packedGroup 6 0x3c82544c221210107660ec8ed11bc606ec7ca41d9951207646e74a89837206d47954a29a6aa254250cc9af075227fa4b7c2b323fd25460c48cc303523ea48e286251ea5249e6bc8db30c4a36aa47dc8fb1f3a06c476c48fb835a4c0a39ed2410d5e46142be83850576539c4a8462188e623ea29fc6f708e6449a1f5d1a520490cb668381a91aae34a48bf8f3a860b186c29e853b2d2e1eaa0ecc1b71c6d06268c58fe2812f06c40d98dca80330c140b480970032186c1968113031204cc0ec853f0a09076608691690e2a1c442838d2d19564c1421b82ef03b25f1c059847883b304348d681d9168d0cb61828169012e0cb41f5453f82d21bdc36286cf0a0e34b4a2985e108a2114c08a8c3d17a2511a196d169060a547c0b480190dee186c38a8711124e39c40e5850719561414643841f260a10dc17786b50d9e06840d196e31ffa35cc69b84a3187a0c1c7ea821720ce3c1c3018d9d0e7a1ed41b28ec90f1a18944cf4305860a188404b86f70c3645a41f585051cc6024436286cf2f6e25bc19680ab25d20aecb67853f2d911846084861092df4ef49749036865b02cc23d4305a6aa45a4310809700321bdc30d8e63190e1cb46968cab2e161b1436797b705de0fac048896f089640dc23b8a1901ae0aec15c866d2d9e0c1409094b1283a0c1c01b81f7249e0cb250cc621012e186c73191690e5a1b14bdb83eb01220f3c4b7ccab2416112c81b847701b200c40178a888f6752b482a4621812e1414367801922d2186c65582ef1cc634b431087110e2a1bdc0c787b308ea02ac9748c6303b205f4774811e8f67025c310844b0322063c28286cf003245a430d8cab05de5c2c6438e631a5a4fbc38887150dee28a423c811f086e1ecc866817d024200bc74882108f671bdc08f81730c3647445a9951503ea209c108857308c617b43d98e6d233232dc94b95b3103f53bc4d447b39b3e405469d41d98dee30a40bc8257057a08540ec901a8c434d5404b85050d6a00648b4861b19560bbcb858c871cc61c54274828711fe11d463186031d921e34079822d0c4a18847d98dd91cbe109c2a592790e7614ac3ac881f103a48e43fe8735106e2b2c5748abd092a1a8c78884b68f1b33347cd81a91e61180e3018733a00a3bac0db8f5e8c0748bc20b862520ea06dc7b244179fae06dc7ab43eb8a0e112ca29432da0ce0a1c7e78d451fb628641328fba864327cc4fc89e9069e281a0c9d4750669025e0c9951f0326062c0c981a1173e32ac6969169032605a404a9305083e305449385050d9e1b7436286d90d6a186c00c82ef0a3e1bdc2748d371f0a072c06f80db1ae6482c15d802d012e419c09983071ffa5b8c19081a307d635cc69b924f06590fae1f5902321ae3dcc7a3432d9e0e419c69e922f029a3ee46b787b30e9602ec8ed419383264fbc0c7916903262e7c28286cf0d8a1b6430d801919560bbc28f86f725760cb405990cd1d4e105c0ec95470ce6047c24e4417879e0afc30185e3023d0cb600c851f195645a430d82ef0a0a1b6436286dd0d9e064c5cf970b25761bdc69681910e6613a45a983cd18520e441c98179082e19cc1f2849d0bd600dcb6985ed03ea0cb48d38e8d0c4a1e3470647339ae61bdc7f0958d023e1cccbe790cd2042180422d849d065e33f44b74733879a105c10b90211d063264399830d1fa52e7e28286c50a3e1c82399c28720ce3f3c8104193803245a430d8cab05de141436786dd0db21ad428f909d1e9e064c6db90c90a8214f42ec96732aaa557cac68215274e45dc1049067173e27940d2815118ce46ccac895728327006428f85050db23d3c8b4861b19560bbc0c994570e6525bea1c828712de44ca0c9c5050dba006428f86d90d8a1b3c84e8f4f050e45a430d8cab05de1ad437b8d731f0a489406f80db1f864ef415d8031005e463483395dd2dc6341c78381f7034e0ed4183924f1fbe43148998fcb1f763a6c6a2819320453e1600c851f0a0a1b647a791690c3632ac17787328947177c2514dc3875e0f3a69dcd071ae60a1c7418dc31fc23f4c39f91330e960c1c1878d3b03fa3e128c6d67326f94276282851f2f6d0c8608a832103ee406e339803709393f5615e96a51fa93ff60d091769f9f35cc2d3901a9087355415d810487d70fac2c08a7513662a54574884315890cbe197833299333f3c7fe432f99320cba463c5e3118d00660658018972f48b4556466d8cde19b45cb503997a20cca7eac1d90661377e74c8311061a40e2696c07f00f6141a00cc0190dee141436286cf1a5a05a4493850700fe181423185e12d9a113c22688ed022a07ac01c4d2d8a0a377c30d801922d232ac36786c50dba3d3c0d38fd505da4824b84879f1a593f5600c85051e9e069c30286cf0d8a1bdc7ea92072f9d406e80d909ca267405484ece83245e013c3c44f1f855e0bb26efcee90a0a1b3c38880190dee377c4768927022a18142318ea5213a5b326efc5050d9e1b6465591690e221c5400c861b0c0a3d3c0d3913308c617a472d96cd1bbe112c17692bd1e3d44ce30286f708aa475cbe74f4fa2d25c2a78fd179058900660d280191dd359cc8bb4ea798c65b3cb3895dd2c3611ea751c053009e3ba26b7d0671e0e1cfa69bc041007635ba696c6f70c0a5f3a544c211024100660c88018882f4c1463196cf082e00dc1084019834a) (ReplayFast.packedGroup 6 0x24523f8ccb71d091cf61ed8421080d0ad60ba905c83130ad40c443d9930232b4781432d8896489206ec6030da61b6441081a30c061b7c14380dd034a35cc0c883d90db2186c7d48077238a46c4261832d0b4e3fcc6a68f67203a3a8c11595e90846301a196c43f0a06015404a86d900ee130c25e85bb0da623ec5f291a90e7a0cb4291473d81aa4bea196d39b0e7a210c6e140dd8c06037436c86d31041037630181910db246c43018237047a06946b9819103460f6436f86d90a063ea403b84c301ba3a147f98f671f82599c6dd40dd80ee08f43f882370436022c21f88fb01ba116cafc803101b2036c15c8be51229037678391c5050e0cb45268fa51f3e120c06e45b182ea24321ecc191034a068c30186d30db20e841ec85b11043131c66d8e0c8b631b7c36c86230b6246c2311c2870b4e40947f18e851fe635347b38ef32c2a08ac027874b22fe1d6c80b95b9186916c636f82870c02168c36986d90a0610fc2bf84e90b62118c2f2844f24ea03847d488fb00ee47141db88430a4646a43118f07280e0bc41968ad11042330a2d8c6d908aa23ec03b8fc30a461bdc8c643d9834a180430185b10a86112c231855307b2131c265847687b306440d281a30c061b7c36c91b107b23a147f98d4d1f82599c7e28ef287b3180c36c95bd03220694281843f00aa025406a88fb00ee2f9448a838707b120a626384cd19b654aa301c6030322067441446038c062e9e30d872c8c07067430140dd80a60372599c15116662e9c71b4603832220a40ce91650dee06940c881a30d9e1b7428197b5050e3a5c26187150c063b243c68ed90c4a08b479e91f91da23ecc75c4ed99d921e340d481b10c4a3e5275cc4270b112f7e5ef8c009d4f4aec74dd7c5205939be75c8e6f036e39924a8c261076920a64a884c710513a6635886f72f493a5e9278d9c9d233e9c0d690fa802b03c400a41e38846078a717ce2f1ff5355e9a68d569d1b08cc78f489d82a222724c0c17313010e0e1de83829d0f054c8554ccb8776332a005c0ed00153a0e2f884b099b3052466c4bc382a22f0a738c44d2ec12d5e2288b569c3b18349bf4bb787222eda6f0c03f233d04ae01e812a8b1303b42c441e381e2078a495c0f7125530263598c08979b1be45e64be98c0a2fa25ecc5e917b1371e70e8dc7036e376a000c03b0e7e1d2c05d9629013600046f04bdf994206b45ef4e6d8d3a4c5a043d73f010e371c0d88df08f9f1f3c68f4e5faf6a49dc34580352d6938de36b8e0d8a065ed26f1d01d2b86405a6efc6d92c093766367872c9b9f34541328eda9b6f419ca8d9042895703c42554829a26244e485f4549905215226d9c15702963c726cfd0fb220642a215ec5df057936768158fdf0c4a40826b7cf571eca18947af42d985b203d407990b685b33f7c07b902085af0b6416b809481cf03d40738e4a9aaf51d410c82fd066135161c883d89a7b08e46904cbf807a32fa69bc5ef0be626c2690c32f03f901de8168faf03523d4200cc50500ee00649094cf3831e46c2661ca9b151629a434093069897312c8154c9981de03c485c490d892a2432633c191236130a618689f69753469c7ef4b3382a2055c7544a4d850e34dc1968f891f3e08ac7d04a29a48a3f7a0b4c68f1ffd01de0b4818b00ed271e5d48e98924f2f4419b407780ee1412406cd21035e33ca29fcf15036242b219cc7171f590bbe07380ed19ed01de0b4818f0d520ce436981690dee186c21f85072942047c65581730032147c38d934f032201dc29f97cf02fa17b4302802f0b7207dc4e340778da61b7c21f86a90dee0e4c8f78b5300ee463417785ba80ef1aa436986f7023e01dc1c886c90f570f8c24e453f8da614ec2d1811f2f8e147c86697cf2faa2cca19cc169031e3d3c35481692b9a05cc00c86f7269e1c6c6968cab22d2064428f8a29219a1eac32c810d0d161b5c14383390156082c3ec80d9057614fc6b98927296e116c0fe880d20ce3c1c2e5890516cd0ce6345810d22d232ac30d8479086e44fc09084631e3e0ce42f68605138d28a60b986f70c3601dc614839323de326497485eb08f217b43008c1502de0cbc0fe89c7920a26a44dc94ef13591eae37180b302de305423c820b2f8e1eac08f455f949a03444e3430587be1272177c6012da6157a0c4c1d7042105a600c8cab22d2186c0c480cb05de0c1428286a902d21c6c9aa970b0dee46c415c94b08313006428286a902d21c6c9aa91692e1632ac28f81892be605bc60a94af056625420c4d1692e16147c00c85050d5205a438d935500ee32ac30d8a29060a35cc8d88475057614fc78386012fbe0624661892720ce367488e858894531bdc46282ef296e147a0b4d1692e1632ac00c861b05da05a4af98a2882d345a4655801902d255dc28f970b089634f20b4c0190a0a32ac30d916905da0c14b8586a90dee147c38d8d4508ea03648a98031005e00b4302849d2d46319c28281692d52141c086843f0dc5319e6b983050dee069c1438dc3076a0e1410886c91e0e249c661911d18cd3516225916919565c2c69ec479219246c2568cad115ae2b0451f8aa31a771a942e2c6810b8934de80b8d4d1fc63d9c928917e996f3f246a64ba99bbe3a5c1858e868b0b16145d44c9980ee47bc17342918c0a0a42633d0670b1130f61a3834321a12e7e7998f0d067e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x337e23d965d0b4a40c2661c0f704562d9a04fd51b013d2f1e36a8bc6997b38ec7cc81b51e5d2cce0a781551cb91a36599868c9973393c0d58faa81a70c340694ca7825e52c2445cca7035a222a653cf990366379a36acca7241a3b52365c6d50d9619ca65bcf671c0606e48064cad9eb206e47f34ca9995206b40d48f2a99533e540d88ed0994f06b40d48f2e8c4303f4319862098cf4dc475a4c4da20a06c47a84c39987236f260dcc1b19e930d671d8f2f035e4022603c43908f9300e79b81af1c812f960a7815b1dc12f860ab814b1e352dae5b590531972428a5e3cf63036e3bba57ece0b1e0206bc7de465f9a722bf46a546578cae197c3734bc58d9a1b0c339409f9d5e0afa04ec09f013a175a5b9cd831a460d0c6b14b6b96d635d4134903e96d7099c1318d52966706c40d98dd0962b366487b90ff198e416257ec5651a852b460a68eec942b1a0433f868314290b5e2fc82d695072a0c54f84f315752a0e27784eb155529760d78e4894b726a41d38a6a86f7452c39a837a8c070da43014a59adda0cc2529c5b30dc129461148ca8949f4fec9694a4da3ce53ea518c9fd075226b24f3c4eb225124e634289b0925b2b5c53883a513fd23ee6ff81bb1ddd22e62ee863c803f007c95246ed8dda3a4c14d8db88cf31cb433c4865a3d6433408c91f690873b2c6ee81af1eb11b2600b842d084232f21c5c6950cfa4f741ab9374856b28dc1ab89f6803b0074280953b1899007eb1d8478803b0ad400e86f90d5a007c391871b0b5e0e1425e86c9242d081624a92a2803f007442186cf11720ad44328205075e140c356850103220e2c291801f07b10e2e37c964529960e2c5da48b98df23832421c01d056a210c45c84bd0df2591490b838b0d9122e615a8843003a219437c963c9087219400e83af0a02140c291801f056a06442fe8523040a1be431b94bf07b115665cd847a856b00741d8801d10ca1ab4000855905ce4da49de401d856a1ab442187230e36219428185af247a131cade896f0a020f3c16e82df003a46c2421c001074223ec55442b591720ad449c4519a7ba28ba15ac843056a0e849e88871062a0e8449642b587420ad457e851915050ad653d8acb0ffe0ad249cc8b910ca140c2808aaf074224e45668af714fa24340ba8b731375260616e82df012924b653d8a6f0b964c5c534869d22da29d2486c2e105c6025245cc00115520e840008aef0d0222e453b8bc7148922e60008af090cb243443286f70d5a22e4391871b0b5e0e1425e86c9285922e60008aa9121a21944968dd9000222e4af3851b23f6112c25f847691732bbc56388b9152d24b64868865000256f41d08aef158e2a5c5ae83b1278122e648c91bd117124364328001121a24b4554490d90ca2434496c7232549243600083a111f729dc5778ac702ea1254ae048d3a7ba28f2432c74f0ab1210e5508a6b193a2ab2414c701125a1bfa3f8c6f10d3a4bac911474fa54a1b64311c5fd0c75180e1b380948bb7125495489188b97479c8aa86fe8ab300041d084e915de2aa45788559162a4c5c3508a5a8ab34f444389203158e15649df81ad2461170624a93e32641156696088830e1513162fa83c085af17d44d8428198062f840d48bc48003000413cc5e10bb2005c1f489e681bb48943a74049ab322b62000c19101ba176c16b861b0002579c39485c1098a11cc26180fd0c0609e4156805500920ec47fc8749194d012606e861b0b72172c28088d3009109e607e80550c364fec13c948305ce37bc14085591ff1176e0c880010b82186c16b95e70e52131c06e8205236117060c880010c360b5caf387290b82037410280768b83000426586c085af037410280010c360b5c263851b0e5217041598c6685af037430d82d728620accae442d7a06e0002157c44b13cd007e02a80fd24424af48ff8def23be00c416b938f08320ed45b5886480030374163861b074213a40ce8191000237643948c871cc61bdc3588623055e25bc158801f0e42131c8d482f10bb62b442418a9b146e2a2c5478d3b1529176e78487f10bb6297452c8a5129e6294a3f8c607149d0abe30d87290d6237641578721098e23fa157c715055d188e30d80010e52064406e819d23fe188c263871511fd188e30d80dd23fe1ca46ec82af9d320f62000c19101ba067431180010d62483c263871b056646c2000c1910c4603740ce861b0a46000402a896f01fa489403b8bdf099a4f1442185ca8003148c0ce8b3d033a06440d181a50c46148c74d8163226220a400083b107a5000608680dd055e3a6c0b18cdb0c36172c71b868b00024abc72f94388b9716e4a3292290a1d00067ba8657099644948d586d31cbe40bc2e582230fe2132c2aa84af166600046d84623832203740ce861b05ce47fc1d888fb079e188c26391b091f7148c1ea8b3c91a7197408698049087140c280804905ae197408697f8904306b4882471d8be24852311c6b10e390aae15585ea8c071acc8f895191461176e2f896371621156632b8cdf009215642c745c185ce0ec41ea40dd81ba17642f0967313cd03760ce80dc8b7f34c46e340dd832203720c4c5db11a503760c4861b01ba1cb20c4c1a50c060374b0281632362186c21f9605011e16fc0b1816f0b825194ab58601065a188c23188fb08aa01dc5f281891f8646320c4d1f10312) (ReplayFast.packedGroup 6 0x4ae5fe8b8717923e14095400f8fe60044007412b916a04aa007cc0b19821ad400b954d2b36030c00784a518ca56e4a538e86850329c44d783a715ad004600b83e90bc217640088462818730642948c168023068400880c1802e0fa42f085d92e610046008823f0a7615041ff80c1034e507c33783372fd2178c1ce9287109e030c0b09182818719bc19b85e3073a22cc33640c187fe54d436d8bff002208fc00b83e9034a25dc140805702c2167c42988c70e4603041e980c310ea260422088e789ae050a429c3af10a5167e1d9885285035d0c36d930f184208fc6608cd50d6a005c0208751175e0a0439d926b11ce2d0c13083b5060e231c30d8a510b3e30645c48bcb131a04aa463c72905ce5a5438a88c6968755bcac48bda92ef567c5a148e7847e178c33783b1073e506c2c243ff80221ad42f1866f0a76150413c839d187e24b419b941f034d004600886db0bc619bc4bb83ff073a239c9028bea91cf239cbf443ff97fe1b6cc0a801707d2178c337853b034a1ca438a80c3073e0ffc1d98323210e06b4acd497780221b6c3f9981519824c3c4bb8c2318192fae00b83e90bb2150411d93a68fe708245fd80f717d5004629d86610cb21b84a9a86b50bc619bc2a08011073a30fc47392050fe50046a9a801087ff178c2ec8b2107fd239e33783370bc6176414692869167239c45983a5126130fe00b8c831726552c5ea4c0d99aa1ad400b8041236649e44038bfd1f0a49fa605cc3f18160894606486d9eea21b45fe4b7780a601345bb4cc1802e10a42158cc099ab55f4ac54011834a005c66a842b0d6a005c66a8cc9174a00445b24f85802e0fa4a9f4f7582b605645f64c3f981630fa5d7c051009e2eba6f0c27b29b12ec61328de097572ec45f6814d17552ec60a5815717613dcea59926529253cde2fe8e5b26563dca795c8b908f1396e239963b0c792e7e26c84d116a111b62368a9886832e7c1a08f36946b0f141df8a349bd710bc79541d78bbe075c2d44de59bca45d265bccb7036606b46f5428b8d6614820fcc28b1cb6473c0fc4f738bd624548614ecb9d9606dc0d88f589d973b840d68eca9b933b2420b8ede8a9f153cb134843908637246f981b51dc137260d581a91b913d9e37c8ded0c6617aa7b0d34f08f13b367b08ecd247e3b8a799cfe706863f1a61ed08b187a3cca5bece3d16fa402a766c1b1035a3b327b0cff51e4606a47c54e2ba9ce04f2678c30f1bc12f967158f23036a3e2a5f0c1b519e12b465f28be115a23fb27afc00100313d4eb13844b2382007a757ceaf23a607f2386c70d2a353d1e15c89149c372ed41cf429d853a386a796cf2d22593cf6217925c850b088c1424f3b9aaa609a79bc34720f53cbe5798a0906ae2922072c2ef01ca3532796c625226d16a62d482109e23177c31e4f09acb618f22d4c5a904313c0e212842b22192a261178a889cff08bc11490469cb315c4c074e0b95aa3c444ff4d558d2a5f9214ec29905392f0e83e90a1053638aa5d0cf0321dd0e3637c838c829f2f0c0a74aeda0962bb2091c3030245276e4e2979f13b513262649258829f2e84705814f1cb110b673f8f09225610b488747539aaa15c43a94eab9d56407c215900e9d5710bc21490109cff10bc796489d913a3aac73f4be582b22f9273fcfed02a6055c73f4f2d885210c488a4f2b884a10ac8844f09885610cc8884489885e122492d8f089e3f28fc56c8ac1229a2a42750c5030a020252744d2271dc138468248e8906163a8214ec29d1c213c6e1278bb89e230d5c51f4f0d94f20d5c51742b5856a2a62784c42f09f9386e8348e1a98e7022c639495fa5aa257a783c16f0a0d3c0e87585291ff51e0e8af878310c6171cbd54f018afe0fec6318a749ddb2b9410189d89dd7125cbc64c5d8cfa317242fc85f13a13ba634a867708053b66ad98ac68a9317bc2a44ed3892e125454f4ed193f22aac1ab8a389d730b244e64eb585d618da751c03708353a664fe8a3d06ae2b222adc6a70ab53a4e2fc91c69ccf2a7c9218aba9cc728f4550834f1591397e16489ce8fe314d43f845ab821a397a107c20f0b565ac235dc6770d75397e30186e495031a0433b8a80877b0ef451e4b97972e2bca724d1cd28093906340868313f138e6b138e37a3821b0226ec3e909b9383633286e49bf315fc0ee962c9beb1aac34594ce9bdb095c9ed4ce59bf237d46f68cc719c922ee45d8ad298bf317c8634bc784b60c040ed429f853a0a7c83546d5978e1b548044e0b97862e8473f4def807a4d0c5ad4de5844208ac83740e585de03947014951807646cc39d875d24d65b84ab7830712a1355621c95851aa9376600b83e922ed37462c78add278e2bb24deca15137902c60589260995339640db8e668e6732a43994a5b94b62ab26e3c45f2541319e6338f61200e06dc7764d3b96a6433481c45979a76165c79681b51c71165e0db81b91ba10dd62cb828b064e0dd266fccdf197a06dc6e946318c624262386c70d049a54c204fceaf0a9a245404f4dc38456535a6deccd1205936ee32c86610dcd358e31186c128be589a6a9c1d32ddd32b66568df29a9720848164895912a3eba69dcde51f2e06ec7694d39a04e06b487e4895912a42fa66fc1b9197922566d88ec321e6225486f40d38216034a44acb5b27fa2252603ccdf180e5972698c5dd0c75)) (q (ReplayFast.packedGroup 6 0x2fee7318a6e97e35df451e4bed875e2d4a5f5d7850d022a825f3c681062e28f2022c1750d020bd41d286fd008a21c42ea975097c705cc38e4bdb8d5a2ee445e46538d4e194a5eac0af0bd52f2ebb88a46979328f410189d0978b04dc5244bb7a5d23a6a05ec0bd1005003e0078f46975f003c72d4b9f801e2e7a5d5c00f2db92e960078f529747003c7574b93801e3cda5c7c00f2e012e260078f66871b003c1c644c9801e132204fc00f013d2e1e0078ca68d97003c3654621801e18825bdc00f1789007e007801e84eb003c13a4b77801e541a432c00f10c90aae00782aa84ef003c13b4b6f801e3ac20f4c00f03d11f4e00787d296d7003c8934b65801e41b25a8c00f1d1d09ce00782728e8b003c3a24b45801e30ba5a1c00f186123b600788ec904f003c4134517801e145a1dcc00f077122be00788ae911f003c44748e3801e238a22bc00f08ad245600789149663003cbeb4b2b801e2dea590c00f2a452c0e007963a9603003cbda4a51801e5f3a511c00f1825287e00791ee9427003cbad4a01801e592a4f2c00f2e492636007963892ef003ca5b4967801e59fa484c00f2cbd231e00795a4918b003cb2248bf801e58f245ec00f16a102a600780a8823f003c08f48b7801e56ea45ac00f2c2d0ca600783288657003c19548b3801e54a2455c00f2971222e00793c490db003ca154853801e52fa427c00f29611fce0078bb68f3f003c8a94115801e04523cec00f231d1d4600791a88e13003c8ce45eb801e17aa339c00f0ce51b262f896768cdf0f1452545c585e60ea42e246538a6a194c5b7446d88da28da336caad12322a6a335c10d03de2caa330c10d05f6386a32cd1cd2fc118e61ed84068bc71904bc245e18bbe18da2ecc145028600b404480da8b6f003c37b87131f5916a64e883c71479167e0d98f168b2b389470983431b990ce600786f7067116362fd863a851f17fc12682db051e21a22c2c167064e48722c1d4eb300503768ff800f01fa03722a3d347204d15061ec95531d2d14f600782fb2a0e2d4a29dc3c91491110672f89aa882310444458f63037237fa208c88b20110ffe32e8e0c86c30f244e2435f876e32da1aad0710b510a4e0b98cde84f3531c5a241d7af72075a010c22b004100460a6801084e309c46a9426b8ce21042104cc5101b5045e08b8ea48257414416140c3807a45fa060c03f14a100861a88db6802f17e4384401184420d82007c021018209e40078011002e0fa42ca80c31ffa003c00b83e90cde14ec29e879f0666564445889ff140e28245018a01121260a42c1925704121104635859f1745030e007801707d214ec29e981f2afe54d47fe800f0cde1e7c199959106bd0306008827904d614ec2a080c3283e03040d340c3801e08fc33786592869004600880c2824f2a0c5b540c582a637ba061c0c50bb2030c31d40c5818a003c39640c58186003c29d85d90a7a18e414940c3801e030c21f93652311030e01080c307fe0312061ccd504f2003c00b83e90cde33043f980c10a8e0cccaa19591181604ac1af81272aca030c1aa959b04c6042cbdd88b50e81151e29d800f0a7a2c5cae943ff801e176431d872c86ab55345c340c58bb20d5431c80c486ab003c29d85d90a7a18f42db42939ba25d92135c00f02ce5ada062c00f002e0fa4aa080c52ecd04ae33783352a4e04aa062c00f0a7614f4580800f0a7614f4581404b894a0dc2007c00f0043066c6ec400f8a8e0a4c13c800f00421b64062805904d6016c36480170082012c02b875117561cec3ac835500aa16121aac05b00b2015c337853b0a7a1e7c19a9591115622f445f879d166231ac6458b3b1745031600880c484d709ac1178223184909ae635822118750316149854704f2003c01086d9002e0fa42f085d908c61e7c33783350bc6307442880c5031e4a1c2c68bd517e22e4c62c8c11191631fc73f826b06a9008613c82930cde0ffc199802100aa015c2c2c18b0b090ffe010800f004e5aa42a3956d0526008400b83e90bc21764231804b07fd00862a386610cb20a4c37188c50bb2003c00b83e90bc254242318021297a058c062c0c5031e19b22cfc22722dd0a4e2cf800f04f21b7436f955103420a4c335459f8a8e14ec2a082790cde167c19b941f1bb1167e2a3859f001d19ae00b853b191e33745b28cc7183d167e0b792d28a8f09e400b83e90cde151c2cf8ffd0665167e2a38dd9001e1b7c2cf80cb17d5167e13c801707d219bc7fe83368a8f376429d85410a8e032c0fd45478a8e176413c85e3051a0044ac8800f0b3e1b642ec863b04f237642f1866f031e0e7429d853d140a4a1c8f18c8a8b3f09e42a38dd9002e0fa433086590dc6550c7fe959111620ffe0c783fe8a8f178c2ec827916420a3400786dd1bb219bc0c7839d250e323a220c15102ae2e3a1ffc017180a332460f8ba517c631b411383558cd656e2007c0c1001d09ae5bb896713c9003e0078011802e0fa47fe400f84f2003c0088dbb0cb2198437283550cb2198400886e51b7618d4163866f0666550cac8857f10da1ad4130826b024e2e1c7c28bed1f7e2f9a093ccc1002e0104104954d2b36030c08581270eba1d643bf83ff044e56521ffc5470e7509ae29d853d143e28845098a23144a1a14135400f998200446dd866f0666550cac887f3181604ac00788b71819) (ReplayFast.packedGroup 6 0x42d426c8107035606b471190ad25c2173c19c90bd0b4e185629490b88b4f42f41a985a72171173e84f821b1bca2dfc0e882150576544a2d3c0f5007a2c7a2afc145020f145485e8353006a00b4083811102323e040d581ad1c4642b4268855f08ea42e485a852900a6169ca7281431d3e42f462a80910112036415d82b91bca572c5a097b08b4f42f4217846502223a7c08384af25061226bba84888abf04647c081ab1c46044474f811d0236041c01680350a2a42f462a80db011a022485c8529085e050c25784d925065ec41fc8a551185145647b90be89a303d485c43538296054478a8339a9023a7a0f6d0bf038642e429490bd031e23dc8e241d584862e2a09ad1972b1234ca05cca171ba5012e635802f04a20ec4a568c6d0c0a1c242218a1f2a2a0edc90386f9111e05cc42881d103da0b1c06582611906012c09a92e114be11540ea8523269e1c5c42c95cd09a2135c1e683390afa1a44374857f0a2a0d4c05c4515954614542af89d30c2a173a2afca570abe169a30ac2f30f59173e57d8b851625169e24a87bc8a2b270c5068a210f2e27b21a9cda7251a0bb41868c8e85db381c76041d598d600bc12883b1295a31b43028709143e320ca8a92070096115422186f9111e21440e881ed006e07541768b1d026a0edc0b983b106a614545668aa1158627f456592010c2a1a2429985f5110e173c2eb45158a2a205c40a877110f620f40e08af7155e034441289df2e262bc21a9ca9d1516417454742ed94be4b8409a83b702e60f3409e91fd2b5e4fec907872311862e8464782ed0a523aec18690d485db436c1868ebe850f14a486d41d5a40e297c06583b118da4b8450f825110a208e413080b914be41e468391ab25c209840ea87290e4e0b8c31a90151bfa0a1c75096a2850f46ac44e8a4e83ab4b8413083cd027a47f4048814727f612bc31a865e817341e47428d4d202e3f448128ff3085208840a98c7e80970ec4635825110a20744a8a94ad0c0a00bc90386f9111e31b43848a1f019606148d584550d1e4784130804b028e0a1c05c88590c6a352480a880c81730ec49038c6b2a2a52b4302802f0df2223c50f80cb04a221440f68c6d0e12320c0c2804b050e5c4c04491ab08aa1a3c0ea8261176e4d3c176966901710bb628186910ea10a1e9fd83cd0a461ca474d404b876231ac01b825110a207b40e89515295a181401792070df2223c6368709143e320c065818523561a3c22a823904c20bb4486885d009621646a4966d1c5e3a0405f874b0eb62cec777404b850e46ac2d391e11d36148c9a78717095e197c2dd8c511d56012c05f8b670e961d6c3b38bc106a639dc1108e7286a70d4c0848ff72b0e3fa25e0cee104423b721a9c02319b251e41a984a51fd9012e67d8d411a2a351c8b1804a8cbf37f480a96cf00ea2d9c20c87df1a82197c31c8d4290bb4b4c90342ed876231ac128885103da0744a8a94ad0c0a00bc90386f9111e31b43848c830d1e075496982ec901b312c8d08b6685db107c06583b1240e06148d591e1143e0944428823904c20a1c176885910ba35241e68b67290618d46fe42ed811a287c302880d22fa322c176480d850e107c8d591e104c21be434888c3101a58142828dfd0ea2293e5b38d48901b1be46de8da7269e1e7498082b48d1f0ec46358a1f005e0944a568c6d0c0a1c24a8a885103aa11543478c1b240e09441d8885118d6070c01794ad18da18143848a1f0df2223ca8a80370472032c1308c390a464d3c1e684af15fe0dac5278c7306da2f040a3861b112e1ad420c8c03194e2034b914ca783860fac2949722980737ac601842914bb29747a1480d838646ac0528f3d10065dec4064c39a40e0ec46358605295a00bc37c888f1d35306e903885910ba0f3452785af06d921761d88c1a8d1f032c30283b118d652b401792070df2223c50f8c832a2a09841bb868f10b2217260dc7292e265eba42ec1c32cda38bc61c8c1a8d1f0ec46358a1f005e0944a568c6d0c0a1c246418455240e1be4447885103a2110c0b9951504c20ddc42e8523079a070c1db868f1e4e3994647830d2631323e4fb89fd13f227045c2c49517091a3e1308377038606bc6df868f191e4c6242ec1c3050e3b0c87990df191e451c7858dd31e8a3ce43e2822110b9323e8a3955d1675322e1e685231d35320e1d8818b295931fe8cb8b66987303b461c80bf2b06451a636c30302f24b6a635c0cb07620944a288bd9239d307e1db8c1e98cb04046f046b7803a5f4a0aec15d2a421b9a25fc4bf097a1b0225bce170686375a1a5c34b0d6e12da62cc8ab24ed203e1518445101e1e52628cf19264508163408204987f0b6c391863c8f231bbc749426d8bf24b0c3c8826c9877015c8424c31a5c25bb2102c445040930be4558144984b0f5c8a14c2389d6305a610c3d70735307e0b9905c983b0f1c350973c94cf0f0c18ac3a5062a299c4388883229d2f569958bd501c1306658084e28747092417a83a31b41305e40a8737100254f429681a9243128460b1972e808728440214b1994de0e9c4d64b0d963229f2543c3a9137528b65868a87008a28b2609cd4b1f5d2ede5db8076982310047d84c0d821a5a22155c2ab0c79302eb6396ef2d6e0cc2329c4970ca530162de863691032e6c4408038877b0ef45374bff82c2577a5fec18b25b1))) (q (q (ReplayFast.packedGroup 6 0xa8e50489f31c8227e41519773254e27a2151c2a314123904502978510e21bdc4f9928712ee21144e042a385461c8c19042a393f22824720892d13e656f44fd92c110c6485c2bf915f054506f6222849713e622b4458928704c20e840ba95031026205c3cc87e70ee20ff450297131382092c1df861901a2203c0de935905aa5da21fec5f116be27e2151ca0713fa27fc2ba81753006205c91d881510f6173c3b888130fce1e641bb928704c2169c12581bd05f24d64bb481c507fa120c02988ad077e034430c82a32af60a9a2d3c1753006205c91d881510f6173c1bb9287141205d4c0188172476205443d85cf0742480c40d881310821aa42d389c12e2628122e7c1750d52173c89e837d0b92191c37e89f08b9f0edc38d45758aea27da2d3d2b309063a0c33a93150a550be60ba824b077e06f430c935901a20a8cbb493cb109203cc21182a703820be410f814b115a2cb22bac9ff13f215d40ba89fc8aeb1aa438d83b706ee169c2e793bf102e48ec94385748b9f287442d89a08b4f112c1db95bd0dee181406585eb048a27ec4fe93bf1022205c3fa923b10ce191cbf583e92e2915d61bf93570492266a2afd0131c8606bc79c455182ae03cc63b453f9bf63f945974515845608bc314450d9f36136679881b51c7902a6054808489a32bb404e44cd81fe072a260cbd516a2036a25bc3bb14ed0d7679281a91ff50d4ea4081a686374d14a0886b111550bbe62c84cd26a90a2608c9344850b10dca3e421d82ce04ca09ac111028259941444029805238cc0c880291c66067402b91b0805304d4701819b005100ae94b809c805304d4701819719ee12dc71480591c2e015c6eb807b1b7e01ac7078029188600ac03f83f91b7e015c6eb830700461d743f680591c2e01ac70784b71c520c6c0a481351c060e8402d8e4700fa15542a193bb0aa6395c1118565084e29fc2cc809d0c365f32014ccf700520c1c10e402980ae375c02c8e1700d6383c0148efc843b016c7238e4500ae375c01187570faa08747b98e50843b016c72380571bae052408494a500b6391c21084b71c52016470b835d1a5a395c25785650c7101ae1348c2a8053391402b8dd70292042409a8e03096e38a402d8e47005201f403f854300d6383c0fa821d094a3944b0386df0ae908768858128826b016c72380571bae00a403e814b026a087470781f51dfa09842a1828519ee0bbcbc18dbf06a639141ed948d00b6391c722842100ae375c25b8e2900f601fca4c84a51ca20d742ba850e86a7016c72380591c2e15542a98e570446109c5b3428580ae070c679421d80ae375c0a5805b1c8e016470b803f043a0d4c0d082851b7d0d4e02c8e17026a015c6eb8cf704d230acbc18dbe850b0d4c268875c826b457418380571bae13046df80230eba1f443a68759007a052c25b8e2900b6391c02c8e17005615541428e5709b2383c286873b28f6391409a854306ba21f209ac0591c2e087c04e802900fa07dca0f8261026a33da286c05b1c8e00ac210947b1c89136618380571bae13046df80230eba00f40a5805b1c8e016470b821d09a30b4472644c1860e12dc71480591c2e0c9c70784c1034233dc1348b1b0efa1d2c05f44c183420bba25bc05900ae12dc468442984420d0c596435d894a05bc72843538622008a035c269062201aa0ccd465003a45a2083c8d5034d02761a9809d1fc6066408391cb01f605940e54199813a3f8c083835323963c547c081b7215a233484f90bf1d3e0d746bc81992c3e55dc85390b505762cec837875706861d8c2bd95e321790d7604e8fe3033a3a7c04e8fe3020e0d4c8e58f15119a427c8538b3b0eae1d743b1835d19b212bc04e8fe3020e3c541a98f81217e472c07d95e3039642f4048857b1d1642d21aec09d1fc6041c1a991cb1e2a3e040db90ad119a427c85f834320de0aeca3a90b919324114214947e86a702740c28fe286730c34b048b3a865710e472c85711d4507b60e895fa820f041c0c28f80820f1ebc85c80ff1af2041c3a59614820f065c74f8c552c562d1484f81530eb607b4083428989820caa114c77506ba4d9a0f6cc552dc22d6c188909f16864112083c19d214d02760e18107238a0ce40838f15038647148d790bf03163a7c084853f0322429c28a90b9085213440d4804f06a6314c62781ed218218fc114873f236648d43a5875d00464da430e861f16ce02ec04e83a910264efc56541ed820e3c540e191c503163a7c0848191214e07b485c84d902de42f4bd88289060e0c44822947b006e59620b7c16f0dbe581226cc1ed020e3c5485f90b909a20d4c08494790eb21dcc0e48529217a05bc36f850d2e5e42d4a5290b0845308a41119045114e41ba0f6c1c3020e471428a84d9213e070c08391c5235e145478a90bf217210a405584d100aa013c1a981ed1af2062c0c88e9f1a76429c59d875d0e9a51fc8d990451bca546c13095888a2b00f401d8e9f030e35e226cc1071e2a42fc0e191af09a20d4c84f90b90852013c86c90450a7e49e44538de4885310bc2118429217a42d4858847509864c2a083c107217d0ce60c78d78820f145485e86150a2a42f42af84d7216a0ce47c0818b1d3e00f4268842500a60d4c93c85150abe12bc26c8107213e37941178b7f2182154437290bd2c42525a083c10725c10ce628a855f09ae) (ReplayFast.packedGroup 6 0x1562301c0070cc116ae00385aa8b67001c75045a1800e34ea2cac00714a515f600386028aef001c4324547800e2602287c007121913f6003903889cf001c493426b800e09aa26ec00716dd127e00388268933001c2bb448f800e58021f7c00707dd113600385b28853001c5114401800e2fe21f5c00717e50f960038be887c7001c5ec43e1800e2f5a1aac007179d0cee0038b6c85db001c90d42a5800e2eea143c0071771083600387f283df001c5da41db800e2eb20eac007173902560038b9a80f7001c5cc4039800e00e203cc0070129016e02d807b0e2a01e49b94193800e0ebc5b6407b800e016c39182fb021a17f437b807b277a07bc0c99427162e1e7c81b8287176a230c0ed972d170e07520edd3652dfd0756003805b0e46064c58b807b117a0a1c24c82fb0dee04349de82a507f2126c2fe8bb50bd62e6446194270f3e45ec0f78307041a15f49c781db099207544f086350646051c5d08ba90a8e0bb4294894685db46ac8f08d491d023aac634821f1f99083617d810d28ea0834176428780f61c849de86f700b61c8c0c981ef050d0bb61d79434850f17f4a13917b0f3e0a1c45e810d05da047c96c428787260f620c9c1ef00f64ef439086f7050e064c19d90372aee38e219dc8bd021a17f45ea8bed022a0bb41c9819707b10bb62fe83e50bd5064e143807b277a1c8445e82fb0dee0f8c17688c503250bb600382fb021a097412d8387007204541994193821a17f437b85eb0f560f8408a8192850f01ec00382fb021a2ed45fe8bec83df01ec45e9481023a4b845f641d783ae370479941d79d123b92089d193216d01fe14390d480fb43f429490fa80f7016c389937300b61c4c03cc00704b6097499493b9075e062c0bc8d3b031e23a401c84a304760fd40fb405b875e001c17d810d060e17f430d86f725964a9402d84af241e590c3588b9f16562efc3ce898d0ea22fa4b63923d00f21ad47b78a530dc2312407180c90316053c03d8aa300fa40a452e8c03091e3b043f5875b0fd2008c691407d9bd63cf427e8bdd100612943ac80231e6901ee03e807b0212008c3ae874d1b5e37aca3384a5194e380cb148d4080f701ec7a6407d85da461a03dcef30a523d2203cc00705f64b2c952805b2c861ac40868bbf0dee2fa4b63920f0f3a01ecb5b857d1866318a02dc2fb259604342fe80790b5e225c9a78d5700b501e617d92cb0bfa01e4a569685073a0d54b638c0b0bd25adc2d0833104720b94a84944b0c6d01e603c82fb021a17f437b83930bd6113403d86af230a047c24e407b800e1bdc2fe83930bd6113450082fb25962fa400385fd2d8e5adc1998331022608e401c82e503de02346024079906a1c7c2fe86f70a3e4d3c00f8b31075e1bdc462825b03ae485c21c8a1f254a17f403c86af0e2e2e940c793fe80f30bec08686f7252a1684605405b8dee1aa42d787230f72147c8be9295003d01660dd8ed480af17bc24f40558bea5062014c14d0851001ea65800711e601ec03c81cb00aa016c980802900ae0fac0d784671e81009ead4945d16b1009661283d4800f001c01294cb0a4500960038715126200943919369004e01ec03c81cb0be2015402b88ff02e6016428d893f29de24ea02cc05b00aa3d8428f4027a6d201fc2f8802709062d7c551402792d6120c4b84025800e532c38a807b00f2072c3968059004e009402a805700fa23fc0be8b7906e6228c46888f301a20f142ca40b9831623fa03fc07b00f2015402b81cb0a7d001e02a805b08fa23cc003807f12d6015405c8e4b090601ec03c805b00aa072c49e85292252537449240b980aa016c02b80b900f601e40d78b2680ff001c94c807b00b60154488833b225201fc241911b29e6377c4a586e50dbd01fea6e807b00fe26442878ddf129e1a045af8b690bb617b426e89828677001c19d805b00ae13a426f89008677244402a805b00ae02e4257833b09060064515911a8677244424b84af25325e7440887fd0676262420086a30cbe12d219dc05b00aa1c8ca6e912909d613bc4a940078da60cec3848007149a25fc257807b00b6015403f850713ce2562003c33b0e121b4c03d807f000e25fc4b48c3b09d2143c4ac868116d2176c439898707d22652003c33b0e121b4c003805b12ba58d44b189430d1e4e5c98b869d12c1001e19d86d30e1201ec02d805900fe30ec8f3850f1bbe1ab400384e709224c84350869d11b51c263698955132e229435088dc867725cc4a286d300f6016c02a807f0d0225ac4ba868f0676256c28389e6867701ec02d805918761ab46ef86dd09ce001c36f849112da1fc437288d7211a0cec86946e580b201542b28e1508ce424236fc05b00aa448c7298467225d1b4e02a805b08fa23ca347c05b00ae01ec03f850f09be0154894868f12a613bc4a1468faf5a13ac4b2465f92c613ac4a745cf8b9e42ca31cc6cb2bb1187e30597388c3b22fc3a746159fde3c740d48f86897f12fca2a816327c258149f084bf28aa058c36984770bca2c022e7ce1f08ce42da2d3c2e712fa02722d0c5a12d9d0ff622583fc8aeb04345e8867287fb18142f5436b8c0a17ac1298f1a85f31a9c77542d593f628ec1ab8aba854705ac1b541bd837a0a8c4fb41bd93e6282494383a1088a06f416a97132456270440988170f321f9c3b8923b05f10b5650483fd1409)) (q (ReplayFast.packedGroup 6 0x27487680f3045602dc66c84af114e420c07f8297125643d4a1f843f047a0d8c0f091a30f62004ca2c8d9481ff02ac8b480d8816f0d0c45390828143432c6498221045608bc84190a721ea580c3a2409980a61554ad190e880eb3acc0ee90cb0e0651fc3f2406d830a3e42033c4ab28c5010611c81d4807f00fc01e803b00822e4201fcc8d007e2ecc03a8bef190a06c4638806d18fa14dc29a871510b214842328475095e31e421184090fbe019a036c07517de00fc0368bb280eb31f401f8bb3009e14e429b818517a6043c0cd8b4f007603c404d872f0e8e57a2036c1af16e1019e01f8bb3009e019c0d481af03622f4c5b88c71041631040798075043e08b41128c271912303c0e882bb25fd01060d08b4e807f0fcc036828917a6042c01f8c7500ce14d4a0884af00821f5c39e8c7909963204252948905290106036828917a6042c01f8c75008214e429b87cd052a32042658c7900a6052a036cbef00da0264a408b91007e31d4033842b094a05443e687c910061d8427c95cf095e47f45e94099814231f201fcc7d013200fc5f780a18a5201b61768c80807f01b45e99481172200fc6208b3702be50449a28035006600b408d80a1191202dc0808c5709fa1dfcb2c875d01fd0286a0884af02be00fc6208c7d0a6e14d4299822d086218942cc88390faa321420388e718f10266a408c7d007e310429a85330132057ca089345023602843f6877f0202322411684310c4a1662080c02d006600d45c88b37016e315c27e822b03ca596460740a181324d1408d802d006600d4a08815f00da2f4ca408b91166e1d740508c89016e315c27e965901ff56e460740b789361b2c31c821306521acca2540a1900e0264a0884af29022e4401e803f188231f407b8067045a10c407f80a519010266036948108ba069a036d481172200f401f8c4118fa03dc033828925c656bc8fe8bef18ae32042578529045610bc0368809100e1e0440c82d1236607940e98c7900a2303c64481ed184d01b603380a4807f01b401f8099095e2fbc63e8c810a5210bc07a8c8117de019c93d80a4813301b45f7809916e2051408c81ab17a5026604c8b4f00da2fbc05187ef18e2051408c81ad17a50266a8f806d028a02dcb0c403f80da2fbc1dc8c5718fa2cdc0b1843b007e322404c814110da142a04cc4c7190900fe0b180f500ce14e429b822f086200fc607823900f234bc0808b71169e013401d949b013203fc3d1872e807f08bc01f80ff27de547c5e98b9112f20792036c3b918ae081c640843b07de075409a8c89151208e46138c0f26aa00fc29a8533014203fc03687dc840f040c0af83b918ae31f403385390a6a10bc21e91df00f2309c10d8241047201446448c0f03a600fc41c883f103201d43c287f901d6081c5a78b71052e509221ec42f02be14dc29a843d086a322463c81d32bde20e21dccb3702c208fc1dc43f3a9022e42187c161253e069a176c8f719090a56215815083cb14e4299830f03c908ce12082ec83a714d429986b9045e10cc2cd41518a6e14cc25283f282971cc404d819b169d04d611981d481ff132c63c805300ce0284213961c814314dc29a84af099631e4213840680e310ec1f796591b4608f40e9848f0521019e0338bef02962ecc0a88b9102ae315c0ac8c81028e2cdc09a406780ce0a245d9814902fe2e42033c06718ae054c0a68b9129022eca033c197172205245d9815519022cdc033806f821a0bba033cbd3032e2e440a48bb302aa3204085806700c201bc0a385390a6e20345a780ff00e220e43c2872f01422dc43f887f3184d01c6a368c8900e201bc29a8533052920365e9819717220554640946d1912042c033806100e201bc29c85370a6a14cc04d873110760a5614a859a8fe714e429a8207052e036401692768fe303ec11a94b5171a3054a0894d32a411c963928e7a8fd7052401e804f084a237a3f4c0352b591f4e5f08d1e8f7b1be402447ad995a06b40d98ddc8f3b4b2c2fe84988bc722f41e9455b90f2221c2f188468a8718043ba440f9a5233dc0d78d4c802f0f0c00b41238a86156c3ce8123155e606453e8175277e205443d887f15ed048e22585fd0df2284c46297ed04ba096c29082870246007c23c8b470c42022431d8ddf0e4e1ab43668c1882471be4462825d04b60a1c2b9840f09ae589c01c81a1031e048a3d5c5fd1d6a4a923cecaaf0f3a4cb457b479d953a17be43892031231156e2ad85ef009629f22adc7990bde29f4025855b153a282c5578af70bea2a1c5ae455b95ee1bcc2a18aaf144e1254505879d22a221dc43c882d0f5660342bf8a4b0ab65bf23d5cc6f281629923cec6f912ee26ea3ccc7290b4d17be1bb8aaf0f3217bc505804515ed1e6659a85f514591e5e38a90a48f07186c173809d0efb3ae44d447758896284a3b8c38f03dd1d9e2d6858c8b5713ac53545958b5602442ca424f849e5afa2a4c60b090615223b1c115023e069a3abd1b910791c6e12198208dc7148429184d708f101fe03f8fee86b34e5c35585a5021a0d6437184c3195645a41b48c148e134f6432883c326f109b61d3824904d91b9641a85ff187e0f3a370c2e7013912fe20a84be8dbf058c3e946d380f6222a347c6770f0515d60ac93f4800f001c2ba436b800e0daa025c0070095198600388808cbf001c5ed4559800e) (q (ReplayFast.packedGroup 6 0x56e37c853c82a319f418940a9940202a20a5c66906d5050601b968a826b1bdc18d412d87ca012a080c4bf29c103fe9f091f1046e105425f847f057608443599247011256aa07cc16706e903563388208817b01ec24f40b78d9e23b2052c0ab111d02860bd8038813f0d0461e4073851201ca038cd3d065e01c4503409987920eec4fa4075a1a2440435c910680e70e64181934480e33844651406d827a050c24d811b165501062fd8b032e3900ee15891fe80530aec6594015887e0d52009c01301fe066c04c8013802638cc00a8f2700e205a2009c01321e204d4014801321da4a340c280fb1f22066c6ca80410076004c87881411d6600547938073013601b2039c21b014205ac03c406d807a598cb07404181f65fba01dc013002a3c9c0a08eb302925ccc0334029802643c403990e902823acc01d8041002a3c9c0368fff03523e440b481b121ca082c04e80292f5a1faa036c06d00e643a400990f102823acc01d80412e66005479397ad0fd606d405088cd1c6501ce01d80151e4e0504759801321e201cc020973321da10bc22e8d95029202940c288032c5e3e42039c14100260104b99845d086a0f7400a8c931186069c080913f2baa05a487987630156133c5e6817c8083004c87880151e4e05047598109026a4a0a01dc01321e2005479381411d66042402780410076572c876403b802a3c9c0a08eb30212052402081290ec2202c00990f1096643a487984af192601cc27f86b500763ffc03a90cb2e9208ac1108439214e420c237832b0ea60aa45d5407580ea43d4116944d214d01d600a8f2708723a2c7198071836a01b2020c01321e2005479384b321d212bc0a0973309da040456a403b8386004c87880151e4e12cc87490f302d206a40d884751f22439405e92c88053087c1129083114e415a009d0f30076061401d8029002643b400a8f2702823acc0848149007a3ffc0b496532592027423a812921d21d74168821f044a420ca3a9056807700547938f91007606a47ff403b9f2200a400990ed02da005479381411d6604240a4804f036a38ccabb940f247a23346ca8475013a432c07890e90456601a014c01321da005479381411d6604240a4804f005205b401d8f91036a06dc71990e5247a233415d809d2196420c6f280f706861d04094812d083e01043ae403b830a00a600990ed002a05a400a8f2702823acc7ff80f5052e04240a4804f02521d743ac81b10f421dcc87281c905660aec04e9083043e48d424282d2802743b400a8f2700763ffc0b481a903623e4487990e5041602740148075011245a426190e900e2027c00a8f271ffe43cc0d890e503523e440b492c92b7a004a038c22d045601c487a4013898643a47ff80151e4e05047598149007a324c168875d0ed2008c0098d451641027e07c8089041602747ff90ed002a3c9c0a08eb3029200f4027829701aa02f449582d121ea1d743b4816f0026008a03ac0151e4e3ffc0d890e502d206a47c8820b013a43cc07a81411d66052401e92bb25d21f6415d90e92106108c10f82d10eba008c183818f052e027400a8f2702823acc0a4803d009e324c49592cd21ea0984482823d013e07f2014c0151e4e00ec7ff81b121ca05a40d48f910416027487990ed01ea05047598109029200f4027850528ca12bc26192e921d20a5c15d84231256420c87a802900e305bc865403b82da43b400a8f2702823acc0a4803d009e06140cd8f911b2a06d40db80f121e638cc8729613247a2334874809d2196108c1158075236600ec82b8769095e02dc66c4041860e005479381411d66052401e804f21961c0c020809d01ee08ac8d996230862439c03890f4817b25bc15d80bd013905060cb8fff03163e4400a81a91e4d005600a90f281ff03fc7ff4101a38244fca2f951d2d61030e0ac80f509121dda05ec21f2105005647b80148077030c8c090e6802b00ec00a80999b2a03c4876403b8076365400ac19b002900ee08090cb21e2056c0a08f91017a43a426b81352a3e3acc87680670076432c878815b2e660264ad180a11c66593c39d40bd82823e4404d803b0202432c87880bd0916583a05ec1411f22026c0809481014202f48764101802a052c08090e4829758ac5b24101820238cc0a081b91f2105060c280148203167400a40bda1ce5ccc5304015802a23dc9464015817a53940a090e9017a3ffc07f90cb02ae052c878813502a211d4ad194572a3e439cb9990ed1b2a0404031801482a3052c87881351ffe02f407f85552a3e04020a5c14121d257347c88437017a3ffc0d595b50fd238ca0a0c8f7017a547c87884251ffe014c05e80ff29ca0406759803d1ffe43c40ac81012e6649e4050d0cb044e0282080cfff007a056493c90cb1ffe05640e48229031902f67ff84af098e135c87890e900a61094a408eb3007a050486581011b2a4a342a880bd214d02860509056817b3acc8788425192602f4b99845b08aa43b40f18b031c6502f60ac80bd09f10406a4084c709ae43a49468eb321e2109425781512506042c0804141828204040a5814129023acc26390f109ae43a421284af02164a0c0a8c45d2e65052e263928c828352041874135885e43b2080c18f1f2103fe07a90ec807f0cfc137819516b1004e092870321960c24793804f007a3ffc0ab8c91007e06c40b490e50416) (ReplayFast.packedGroup 6 0x1c0432286470b92020c1c0421f9c9614a4727416782ce02720f5c2fd2d0e07ac19882351819073e14e8bc282fb276c069c0d302f901661498cbd00b2379a034c3af02fe01a20cfccad0f5a3e0c0d58e2481e33b2c7c196bd1fcd03b60d981ad1bb5028e8548e1f03663f7a049d1d5035e167a03ccf871c4e06ac7f7406985f61caa013c77d1551005607380ed05b2005413d8239180200fcb4a40159f7a039c16c80ed002a40ac600957728ae0a5c15882ad05663f3480481cf004e0984141827f04ea22dc7fd8229203215e4a1e94a314ea1e1c1bc877b1ec656040c38e80804f300407682d901ce00fc0139576807f55dc15688c528ad009e07382d9055a3ef407680152056300422b90130a8a5a5407382d9056640241588fcd052e03b40718093047e00fc7de8069004d00fe19f803f1fde08fc03c40699f7a3fbc1859033033e3fea01fc347067e3bbc0b08fee802b01a4600902105b2039c0788d4904420a5c15882b31f9a402410f827b04fe3ef47fd80151fde0c2c01f401585b2039c13a827f05060b6c07180a3002a08a44968dbd0db61cb2114c2b3228605e4a8a809501b9087e07382d90482087cb4a4221a04203c46a482d90482472416c821f8c6a40b207ace8129023bba075ceed1489028e05180eb01db40840788d4881d703d40768da881cf039c81080eb1bfd028e10f82d901c6088407a80e7198a028a110c21f05b2038c600902101d637fc051d53901465b0413f827b04ea11440d084e6843f087c81080e701da36a416c82ad198a213a10fc0f501d637fc0788d4918020b64156884e840f043418c86728227044c7ef416d879619ba0a3c36113bd04e67cd8f950c4a3de2094cc5f06f2388208bce912041043e1988243181901c6952810f00e204a417d86f902720e742ef85e1249609c419881170d9504e60c5810e8253016c356833b026204e4280812880e3043c17d8071028e16146064147821e0bec9c482fb0662095c2f0827118ca154c251410f80b60bec19b810f073a095c63281a6821f0bec19b833300e2043c99491ad2d225b1c138924b06e5043e37c8393021e231429141398d5a0f5c16f8168821f0bec08783328253151c1eb410fa5c6082c74d40f7978a2af2074d3a7066d034e14f8e150532387a062c6f90852097401c407586d204c45a94071847e247a020c04f007a1e22018c44d0c7d00a61af9158804b05cc1db92fc802317c4222860b1d06120c30f979d08d611a4295852f045a03a42138574800b21dc442931c800705940af8003036a33e4160816b1a3606e406687d302e6051c044819d1a3a2d6c186875f0f6a34a400283650d6a50a2002c22b045e08846758d271a2e18d4746400382be000c671816b1a3605b40b28cf9167e05cc0a38089011e067468e8b5b061a1d7c3da80051a3e371c1bc826f1a4a1f1c4f98d172b620984730832f008237d43968d28800b34745ad875f0f6a0c340a3808f0626346411583650d6a34a4a148d24800700440db831b009e057c0b5816502da051c0ce80250006365c6828d991ada362403a8d7a8007024404495b1021e05ac0b2816d0006340c6c18d811ad210bc07b800501b2503c01880ad08ea35fc259802928ce1ad4a148d8680532d342528b411af900165a682b9057617ac6ad821f06e2129422d8d7c80070674087804f02ca00a40388003057600141a18cff1aba35646b08075845610bc07b80c4800b0a5c087815f02ca05b40a38091000a034c7458475095e5d3409c80310eca10643ac938f02522cecadc84a51a9e51ec6c54005809e342c6fb8d0119fe10bc11580052369000e014815f02ca05b40a38089011e0364a07802f08ca11d444f807501a634246fb8d01096608ac00140d381a635ac6b88b5b281a15ea069c03d113e043c11580d31b1e08a48ca407586860f5c10887151acd00a60af816b02ca05b4044808f1aea34346c880d300522dca038c6b52f5a50a4688809d0456081cae58daa804b05cc6768ce10fa633bc6758b5b061a08ac3af87b504fa0d92008c1b70636057c0b58165011206740388ced19c21f4c6778b5b061a1d7c3da802507ee33a413e8010804b2d6c3af87b5061a05cc03a82db19ee1c54012427d8d6a50a467b40759d1a33a400886b50e5a33da038c16b02ca05b4044808f2b620c4c6828b551af62c0c038826104fa17fc6a893fb123a0ac46af4071ad2a18c431985fb0dd201d40384313900a0c4a18dc08f16c233d46cd831b1aee0c4e189941a863705ac6c281651a1e0224047819d1b2618440148d648627554c15985ff13190b060da8d2484b3096448482c0815302a4330430f84c2546a184ce691efa12947bd41f9aa2a07e2176c19b05510b4e355917885a3062c5a942a984a20a4214acee31a2a3b9c7788cc71db508f62fe846280fb01f48044237a6de0eaa114cd1d1b1a12cc6c84227a0023e4c79442139e5238d40d790008413143ca20420781ee03bc6d541ed90f61a642778c1683cb09241d3817522d6263c1c088150c8e21ec4f741e382ea50140f0d16b10e2480c4c741d58e16220c8a5883d102a1c220e9c69f092e250443887010b86171c97b402b85ce00aa0e8c3b5250e004a0caca3d026e2ac20c6cf03222e1084890417da11242a414d8e3a82df014c028908e818714a40614169821a16520b3c4411571))))) (q (q (q (ReplayFast.packedGroup 6 0x195409b8167026a47f49aa816082cf14147a541619a723eaa0aec0a725920e7a0a8c6af0d521ac434986650caa058451d8ab7157619dc0b389ab02ba273c96583a1258621dc3d2882b075e0b544fd92dd2db61af40a88ab51bf22ae20aec1610d62059c4d586a9157619dc3578ab71476195414b815d02de0e84961887910ee48dcb408ab50bf6090c1d789fa82df1ac4354816702c20a5c0ae89ab0cca0634009816f0752177c4fd839d00d201c20c6c6b114761abc55b8203052e19943888713072e12e41e2908882df26ac00983a913f601c4585863c82cf058435886a915761abc55b8a3b0cca09440b389cf040615a455c85ff07624cf438b87132336425a0b3c665079a4fa20b0c6b115790576396816681e719cc4a4930d0ab900c6a4082570df20db4639959715fe539497092e3168a05845ff86b5055a1b5c38d8035005a0c0c471839d0436083c11d868b006206741fc9439013a057426b82bf031a05bc25780db08ca076407996691bc503ce0798159018608a49fa41d9a26e42547968ae482bb36f488c8aa2829f125c95588110ffa1a3ca2187551e0104e63ed845f07360e6412e83031811047e09787bc822b2b3c4ff980d135d04167d78f51036a3952074c7270025038e7568a488167512467e40a784ae4caa026c9c5146e28f432189a2808319c424e9647066d00f61b486c70da21b7436d80410e52148c290803d25c6029c02680e307a61d240c880b30f6e11e429f840b0afa063c08286330a1e29441408bf50a52327a071c8bd05f607bcb7d40a7815611d4271866909360a1c462825b2f8d00f602087290a4614848b684650c361b1c36886dd0db6283c3018749014e233423a803d09c619a43108622807b22bca4092e11936325c5fa8ca5172a327c0198053007a057424682231859029e05388af0bca1b8a053c36911fe013691e862280830da418386d10dba1b6c391871500da029c26681cb247a2334071819d032e06149c385bf03b2165c21780e9022a09fc599850d045a01346e680411b710136026811f008206d4735411f9a3e31a472e411583b216fc3128115023e37a40db8dd4823f06ec0dc8ed6822b16fc0ec862509b204e2074cbe504fe18947c781b91c61029e36887150dee0d9c36386db068e029c08a83af0ce246b49c395150676177c08f818b060a03a208ac367068e1c8c368836900da1b6c36e86c70e2a029c08a819106a20c8c47f969518ce0694192814f060e5984109820704fe28d41138225199a06b4764822d1d8e344c13282ce844b3b7c68a8edb1b9e3bc407782251126521a113c1b7036235ba103d1bf044e013c103878d01e606a4219822d008239aa113cee51e623b3c3e78d1f086608b444985888427089c13f91bf04261f3c4da422787420c1c69b822704d2013c0db81b11eca105c69582c1086608b44f1426984d23b2476f426984d234546548dcf1d8a1e6c9fe96e084d333340d681c70866097c7638d13052e2ec2113d1bf04263b947988ecf0f9e347c219822d11221622109c04f040e14a439942079a7e400c8058f5d1cf603bc1168950822b19c437b8367040e089c13f867106d201b437b836711fe319c76696950502084c08a83270342598413487330a520a540db8d6e84d31bdc13542278ce20da403686f706ce081c47f8c671d9a5a5414091bf14b613c427a8213022a0c9c0d082692cc226c4113826b860a116c62384550a3617ac0469468844f089c658878d038e08b42a2889116ce3542109c337034e213c22e91b72aed081e8f58a5103164d4419b40a7868e1b441b4806d0e2a1c8c37b83670d8e1b7436d88bd16ee0ca4103831d05fe0d74b3080a7034e5f1c528845b0a7e09ac3db87250426296c2528b1484d71a3413581b3036214a41408dca84d7380414a81bb19c9097e76c929701ab53bc01340a785fa4e9442780a70192117413580d50586097a1a3c6f7068e0d545bb835d85fa0bfc03d43558766177422c934f089e093c14343478766032c36886f70d8e0d1c3b186050296147c1829714868f1c5499486d10dee1b1c5bb831d034e1814528434387a62cc41eb434186ba3e3219fc6ef27310af653685ab14e109e66a48d25035234d2054c303007100fe20886d52902069cabb845f06820cfc5ef8749007e1ca4882403faaee00fc12a884e807f55dc01f82b7109d00fe01f94572aee5e2c15e92870d82043413c80a909b622aa1a0c4110daa59c4a4081a728ae579c0a28143006a024420d86c0867f438c7c681ad1ff50cce41292ed0a110cbe222915110f221c4997879086572c3457b4269865609a46b682631aa109a6134826720790cae82790a104ca362218dc72900550a7e2fe829e85b3119c7d842c19eb634ac7ac826506463d5215cc2e709a10ab60b08b0082d31ab400e8168853f4a9448587aa853b1a5c630416785ce059a149c4850b22189a141c7fb0ffa479444288550b9a537a0b6c053009e12ea0a3c16d028d09fe25b8a4484fb0ef4566420d821a4ca4106968484f705d442288712f0a191432393c90a25024e0498ee11be606ec7f342718a362ac2091c12315c509be1738ed90139090e41587a525f25aac0a8424194524b245d4423f8d463042008c919002108e61df8a2e846b10841ed92ee8457313481642299d7a444c252912c844311b454540838dfe) (ReplayFast.packedGroup 6 0x14414b800900c624bcb2094d70bf241fc1d780fc8063014402e97c90061013e0e0974c8063035c7b8402f835a3dc2006c051001a013c0188f70801b017400682bb005d00c601880d791ca05d4483400d8062014c00690f9009e3e8c06b95e70e91035e029805d28220d8a006c03100ba00340a1941126aa02440479191013359c406b400d88e20174a408031009e0034af391f5099645e40888033023641cca90833501ae07240ce80991f32438c75b90a9219e416c13189ea81330174a408129013222a20e4c05100a629d441988ea8223017426595e700624d1406bc74900fa243a018c04f00ba00c406b825702220aec0e441118062095c06b804f00ba04440e4c7db073e0c0c33094c6822300c412b86f900a6014484688b70bda013c96c80fd876e080c467892f116224dc3419418806300c402e8273005e067407e402f82220364017802d08a6086407f81448223022c0448e2a81fb0174abb80310df2013c0288053211a359423881c90116022407e906b168a01447b8805d001a41dc09e803302223a5413b8243206909de37c827717da07d20e4c05121223f3402e95771aca014c846800900be018406c802d28e2424c29481c928b21dca139c04f00ba01441a9827321123dc40d68fcc84e7013c3ed803106ca09cc72c836b1b3a188c491436b809e00c43ed836504e6396402e91432772546c5ff88b106d606b40d18e2086d7367c82d89230b1a245a139c6f901fa09ccb954365809e01740298fa321f20d4c1b1c1ad20310d4e07d80d9038300b49a2403f8576117a018c04f0382017401f80312aee0d4a018c05d00a2080c15d948126723a5483f88b100620c3483b41c18b3a0172055c02d01b1013e066817301560edc027890703821dbc8f293bf11f102ae02e97c9032202ac08c95150cc247f21b0c8e5078624da1afc05f00c201946a48fdf20662ec47de435d82462b32053c0a701fa3c421aac2d70df50d1e6aa9316868b28244dc81df15c10cf64148aa086773ebc0db8f5081df03bc6da411f823e32820ddc30103750cde1318c2a864f040c07d8f08864b07cc02543238d2a1bc424993952d5a0cf442b431d889603fa17ec61b0e5244c2176c9b314060ea45744115822a2b5a175c5ef27a10b3e4cf8fea858b1bdc2d78723106a17f49a782aa858716e496a806d0d6e426447f40c785c6031a020cb5306ce0102160d7dd05d90a5628d847a82971964412407b893601ec0a54285868a15b213fd1e50e6a5ef4955425f8dfe1c04320931a81031c542ef80810ce24e82040c5df0e5a1c5401488bd04be116c0c8817b276a54540dd808118e61f644af4081a76a19740c89515010216e414286e7213257ec1624081832254549da91d101021f64afd8089050a5bb212fc029117a0b9c2f685df0e2a05cc0c5825f08b618040c2819102f605e4a8a8397037607ec2f3827f18e64ba4043427f938e27e450494ef13f909ae0de89fc84d35f2c06d424384ca27aa114c02f015e09dc0fa422783da5012112c0131e461c5479242238c2e536a10fc51b2bce1bdcbfa88c48437146c81b4213892a4522107c7e10f26183406891c2840f0f1409b9811243d06be7db8efb035e3822101c029277907668f287351051075e24c93b4837719c418188fd007106367ec8e7481db38fc0768f571c7e03b40dc8df082fb286456b416f8da222ba0a8c441252e3b64a66953c821f091c1b78bbc814f3c4417585e0813f434471481bb1e4100a635488c30052043c04f81510d52029c0b789a2809b0134524416f8d6219940b783a1259605f489a871722020e649b68f4d036206ec81495051ca105f633292cb0d621c4438990fd07324db47a581b10376409ca828e4e82df1abc35486b10d2619540b783af148e292452189e922a221e443b882d10565d7435d8a410afe161c522962d2ec645e48e0948b0e22424c2b2911e82df004c38890ee821f027c014866527d21c5c389913502a21aa4053c4ef148d027e35486b10a0900a635486b10a0a00a40a886b10cca027c9f492db0e2647f4908409f8052054435486b1013e1c4c09b9211226a31eca8f94e509d62fb4768409f80521abc35886650caa027c053806d028a47f40488089006a00b49fc839f01b2106cb2840a78cca029c0ce81850731029e04f810f005219940b783972a2a0e640bc80a70ab105be0c886d4821f19949da409f8cca4ed4014816f031a05e40bd81d7021e061404f410f8d5e1aa435886630cca0db458b83af26e61074a8a871f0bbe17a401c872d07ce18ecae98553021d027e0c686af013e08640c89514813f19940ae80290d52027c0be805b0e59075e332815d005205bc35786a92d8e45ccb5b923d03ae01f40d9821e831b00a43328399033a1b520bec36d02fa01fa0b7c6b10cca195409a806d23fa02249fc80df082101c61d7807080531c4438b802902a21abc358866527d24ed428f829f05ce02749b481678666009a053c5e90bbe1abc3589577014e38dc231402982ce1c4438b86b10cca19540b7813500da05148fe8089005a4fe406c802882df05bc0b387110e2e054435786a90cca027c8bc89851e5e04dc790416f82ce1c4438b86a90cca0db4a13917b26520ebc96580710055059e0a886a90d62059c389816f09de2bca0b7c5052269059e3548af302a213bc0a886a90d62)) (q (ReplayFast.packedGroup 6 0x5c0cb67903708310086004819d021e04f40368009052e1c5401d87972c5606140cb819b0f6652b40fa8f131d3a41ac6bb806b20810026087806d0e5a1c5409e82970df2014c004824114522ea41c483912aee0aa4852817d0226006436784c90d810026087806d0e5a1ad438a813d052e00a437c80532902021cabb89210156069c25783851ebe0ec40518d0701da134c5bd8b771ae6044c216889d2136008400496312175028e05580a301db491c04486c101bd028e89f88b2810f5204087806d0e5a1c5401486f900a6021c1c28f5f071203b408980a3154622cc89f8309023206347ee41198356387a076c72d052e30bc0a181450d9a024404780350066084409080a388fa03b2043d481021e01b43968715027a00a437c8087295a069c427804b08c211741c7951103f6028c0f78c2e8147236436789c7022627fa043d481021e01b43968715027a0a5c37c839302f647f4ad7929f25c602440478087050e134ca6180a30b46085c5e3854d0bd6112c076c1130b9e2a42051c57f25c60edc14b8053273607fca3a818f1096264c4e3899c810f4a7c047806d25c656bc8fe817902f60e440b99481021e1cb438a813d052e00a437c80530b6e2954b818675227e028ca3a8217138e4ea404340a3811e014c0258d21138e2f1c01c8b57010f044c5128a1b0b062832036c13d052e1be4029813f00da028c04380ed0cb647f4a40929f02324b8c0bd84d70122023c0c8951500c200e4108804b07c62e8c73889c70b76478c2b0406d827e0a5c0368dc90322043c09f82972aee01b46e492c900521c8409e817925d20224099815d27d2014caf3808b08ea05ec30686f92a2a0e5c01c966f03ea128c18283f50ce61a4433a86d1138e28248f191d882bb11cc23a817902f61be43388301072a00e448a845b07cd01b605595e702ba037c32e808900d902ae0a18145011202aa09fc297027e03ec0ce92a0827f06142df819d00e504f6014810d117a0bec1d7813d27724dcc152872102f2177c28f8305001904f6087810d052e1be438a872d0d6a01d45808f13027a2ea4514824125d20e4c045844b031617ac5f68e9d08b65bfc08490af2176044c934413d80ea072c07d8e1f036a06147bf4139890611aa087c10f052e014c09682e7027200ac04e82c90882059c4d1413980a656f408d829705ce014c2f8826f013a39e4241827f0fc64d62095c297151e12c4107857f03fe2f249c78ac482372b2c54d92b71559043e0878297023622ec96d81298602047618184dc82370a5c09686e0822329244128a38821f05cc14b812d00a609bc3c1889b005503f654d916115e5035e0ba80d681e74ca40fc40eb8786075200fc44b003d01d61d7807481b71bdc1fe40d7a2d60dfc2e49170816b17f45d240a181e63fc204cc0dd0981019637b8b92803f17f400f4063805219e2029c05315510186a8a966f0272104c0bc80a080bf0e941134055879a0ec476c405395de015453b8ac702ea01140f2805280ab01844ec805f15722bbc3408055152e56fc57885c1158d01565778ac716be17e44da804b00c227645778681265207cc1db83cd15ba291402a8af080c32bbc5638061152e2da43218add064a26d2030cac715de4b0444193d715e21e5424a829700be2ae434086ef089656f428d95e7143e1cb41db80ff136a2b9452280eb0bf24e74123861329de21dc150817307d6502cbd0405f95a613ac5778ac725821fec9ad8a4480a753bc50289b50bea0f8456e404582ea01141d282f50b92171c1c087c12d3d014628d831c809f1ab445e83eb09225f6a024d4c723fa4fe201dc3b1058100c6167830b1eda3bfc0d48fba805f5114579402d9e0a0a6c6e6400d831e5c52005d03b04722712004c00d005e325401782bb052e014400584e9001a00eca2b805d0012018c02994810bb200b487c8ca1219e42a46cd8eb709a6136cb20804f21c6416c8bc823103d215c438682291a625d3403e8d9f12f500b602e9481005e0aec005800d007600b49a2813d011e022495d80db025659c435980310092045c294890e809300bc14b8051001a00eca2b805d00a64064600835f09a607a4114402d80ba520401782bb056e0a5c028800b09d2003401d9457001200d4019802d0232046c08e80db2e9a0e7c0458215022e59c43598049022614a403f812f1a920d7c6e18007061d014600584e9005e003402e92e325c23254019802d02360adc15d95212e9a0e7c04c404f80be0184032826519e1002e005802f001a00eca2b805d0012018c0298c95052e013c9c190bb1b5a0144298906280a30174006805300c6002401794570076002c64a8297009e4e0c85d8dad2a360984a6b404fa1663694a6b826104ca546c82f400b805e003401d945700ba014c0869481192a0a5c15d800b19760bbc88f400b821a0c1c02e800900c64e0c85d8ebf1b5a59048778051009e0bfc18f8319268a0d7c8318265001501468fe941102c1013e2658ccf116500c601f8360805f0034017940f00a20174006802f25923dc409f80511f9a0174029908d0996424c848852900a23f34006802f2a72359406681ad00a230dc03088a1125e23c405a89070c321114087402f801a017402780511f9a00c4844802f00a20034a2b8d65052e002403192bd20d6535c133819120fd00c6028800d28ae3594159906b0062) (q (ReplayFast.packedGroup 6 0x7063a78052837b188c02941bba496014a0d7cc5b00a5065644b8052831b2cc4029416f96f2014a0b3d67d00a50586206805282bb11340294151a72e014a0a4c86900a5051690b805282873dbc0294141af16014a09fd7ed00a504f68ab8052826b24a40294133ac4e014a094d71300a50486b8d8052823b259c02941198b5e014a08ac8c500a5044e45f8052821f53fc0294109a2da014a083c6eb00a503de8dd805281e7155c02940ed906a014a06ad17d00a5034e3dc8052817b4a9402940b9839a014a05bc5ad00a502ce2d2805281570b7c02940a98e46014a051c63500a502863178052810f17fc02940818bfa014a039c5fb00a501b62da805280d7186c173406385c6014a030c2db00a50156170805280a30b7402940498c7a014a021c63b00a500ee31b8052806b18fc029402bae7617ec01a80270086609c01d8f2f143e1dd4071802b13b60f1c4ce87432511010e01a80270df21ac4af3851b2b7e086c46288bf2aee1dc42a78622806b17ec02195e70dee112c10d803516d5010e79798271e764c5c768403b9406290c1ab8ae6806b00242fe8f2f006a1dd415a82eb1da100d602580090bfa00c401486f90066579c28d844b118a0a541c98771070e55dc5c78107068100ce4ed8f2f056a0134321899d06ae26da018c2d51e5e382c0ec87fb0062281c83089e88063125c377868326ee21c490188550ba207b4a768a46805b009c79782d5005a281c4f486771c1641843fd873500964e744ce402d804e012c015cf2f075226dc1ab80e2804f3cbc0de83a51e19006618080a880130024096971700a60f3400c8f5f074221bc396802b2b7e06740c893b503ae009c18185ed0c0200b42bf8c310e6618946e4402d822a00b45888879108212c44fb89a7301a2a4a016ca09068a2b8454d8aad0d121522015c009079a00640c8800904064d3c4f2851f00920f3400c93f9033a069422d88ff010a11d40dd400980122774015800900a617c44e889cb16be2732015c00913ba00ac396800913a2273400489d3138a014c2f88495104a53bc199887702e6273c1f595e70a360c744e0833f13ad00ae0048053025a0b9c015809d1176271401695bd08820ccc3c1402d85ce014c137802b013a17c473c8b5f0f05009e173806300325b94161865d27f1006600c802d259621bc101802701021262016c02702e60024029899913ba17cc4e894ef1399009ea8a80092d764e1c1cc865d060602f4a0a8999270e27044ee83a92a2a07ec4ea81df1ed6413c0d681b71f6a01cc77c4019aa2a047499e4009852e002409682e6802305e4a8a817b007200a40a080610a3d002600882970076014c00482c9135a043c14b8019252e22ec00881c30052268c01393b9133a5f4417983d1134e21dc43887210a361ea43b682071355009e02982c913460f1414b88bb03861c5401680270ede2074418852f0c4a3bd44d9903700a203344d58137037d009e94b92c1004d00b614b8053281e269c068978e80330614008c05300120b24087829700221c543968019005a00c494b85f1006600d40b980d5135900d64d192971176014ca56839d135a09742f889a9106e0ccc24a887708824ea432f89b3067e2672019c0530592268c14b929711761be41d08387089617ac3008caf10fe21e491b9679136601440b389aa80630ec4128802d0552063c1ce402d80320024008810f0e2a0a5c18083850606025401682a92aee11ea016c10f071e1be41808303012a17ac2f68715072219c41c282fb0cba014c39682c90c1a0a5c01488bb252e22444ce83d110f2210423d9577034e520413c8341017a087405b8caf016601fc5688293198600c200cc05300120b2414b801905f60c04181802d02524a5c4d3899d2fa226b2016c05300120b2426e89ae8033014c00482c900220a5c00c802d252e269c4d485f116be26b2016d2db031e0aa200cc3890742014c164829725b64a5c4d389a90be22d7402a401180521c8400c8009021e1be4396816f002200b4a0a929f011e063c079402d80a60b2414b88bb252e26b4a40936d16a6579c4ce97d1134d00461d08053021e1cb435a82c9052e00a437c83b111764a5c4468891135a1bbc58881d910e21f8c40e884d240600444d3851b135600b424b885502e617449dc8c2f1346267433a94ec805b014c94b85f102a100660298009052e00cc00c802d25fe14fc3128e0116fa06c40d98dd4803300cc0048035003200b6180825b2745006601988ff003206440e74019806623fc0bc817b001200b4069810f0e5a1ad402982cb059200a437c83770032147c143865f01721c940a48109067208dc04983110db6321c36881af09c608ec5e680a0803300cc47f8009005a034c087872d0d6a014c165851b0032010c56880930672062c376404380a60024019802d01a6146c07b85f111fe0654087872d02e60b2401e804b103d00d602181b103660a646e24033852e00a4390805300120b2401993b90fb6450c39988bb252e26744d184830dde1a0c17989a708ea146c4d6966f1356194c4d94033852e55dc029800905924b24974847508e6146c04580332a2a03ccb3782111356268c27289b2806705cc02983a107620e342f6815080431b3c1774009821e0a5c37c806d0e2a1cb4004962b004250449a281350f5e167401a8033093622d4366808d0422) (ReplayFast.packedGroup 6 0x20e9968ae3016e020c5c1981926ee282a041c32b282e26ea030c061193a009428c888303b20e84094928680c329f40f289bb00c201e41d0971080f305d40f08082806700cc1db83c900f2488c0538173025a477440a887b01c6097a053c45f0742290c2e581d30bee054203cc883104607640b983a108bd00ce12b870b1106208c040849903b205ccbec40258066095ca04802525b100ce64e8a2f0d424c5c535401781522b3456588d3110a220c3d4873500f227f40538a6f0786005c1bd8ac5135a034c01981ff147a4bc455840a781522b3446988830e6a2b2c09689ad0bf220dc55040799596299c5379151135a0ec409440178c1e0f0c00b8a6723e626b44fe888303925e4a039d22315d101a61dd8a4880cb2af42758aac809b05d453d4033876600ca01fc67700be13bc09b868f28862c8c296852b084600e61178b04806709340438061051a07c499380c70b6600cc10a83d3028100ce086816101a602cc2be80c4805305ec12e8c20801f0044393800f250e0f5ca8a83e3005223bc013806880532dd43718b3c801f0044393800f250e00a4b2981db017900a63938c210372029a007c011250e51241b68027005205f43938ff3304e3cec07183c927ba434486f88850f52003c99b8f8905e24e02007c3910a4614846d3800f0ea21804348402981f64a1c013836d00221c9c2ce962b03963c840b281851d5252b401f845f03ea41ec159809d066e4132008c011030a4a1ca5696bb002258ac10881f51616009c1b681c302fa024c0148a09137200cc01c9577281e578c592851b024d00e601c826302a500e60d98e05036a3bda019d48102be16744e384cd1702099c14d8d5a805300440e1817d146200a450394fd13f100a60e183a9136e53f44d44011a50e00240be80112d760db401380292902069cabb8079033e50a447b8da68053210c30a80f128520192008c02700e64a1c019951500521c8401c836d0022086402682ed0ace024e4e089dd0752266201cc0332bce01cc0c79287001251241b691fd0072024a039d287001208ea019d28702fa0f341b68027006650a403f95af28ca4ba4b364033a8924a1c1c8802900e619cc013836d02fa1c640198da680e74a1c013836d079a00240be944900e607aca32936505ca02f20f5d287289205f41b680271b4e01ce1e68009285201fc34895af00e651943cf966c83b70024202802303730a3c1188ee904e5036637b888a818b1b9c1698a58816347f48b281b9037902368b2818c8073045405680d901160234040844b1606010c05e823d0162096c1ca80c502f200e41fa83df16f616f43489185051619ca062c11504b60204225823d08ee0f740bc80c483730f5cb29809483673da44778f54816b046428d80a90dee065405e844b04ee090c13a80b4826f05d424b869905ee1eec09b83bb2a8a1e9c3fd834a830f06cc0c388c30372076c461818722c22ab20edc8c3037203f457c41b982ea17c433b92b329de2a2a0d9c18715420d3c51e418795e62b242f8818702ea53bc5554187801229e20abc7430dfd054e7bb8f0f036a38620a4c3a504d504760ce801281f3204443b93d10679016602c80ef8daa03bc39380fb01de5c2c0e59165012203e405186cd0d8602cc050811d0cd21e7c12c974d0292137c2388bf6829319c433492950d81047607d96b9023e1e7c12c974d0336077a07cc0ef22ca03ec8bd970b0cae02041968b03008503be19d910481cb197417740bf82aa019a03bc72700ed027e290809582a630d2034ce2921a2027c0dc81b31f120a247f9402380965a141d880230012021c03481eb041a01c2011c04b2d0a063c12883b1009646b4636811d25c20c1c1308377012a2e9c00983ab0f8a1d343e1875b2d0a008c1058069017d008e00980f9013a03bc68880231a5102fe07280bf081d0476025968507620b4204ac04b2d0a05ec12883b1235a02542d0818704060f5a04ac3b1009609448d683d70762012c0f98251235a5a1463686f900c204740a4826503d62c5c0ed80952ba6178ca2b856f057d03d607a8db31fdd0536292814d02a7253447d414d8a4a30d204bc7b7012e0a8207ac157029a054c07a42a1a9ee3b8a14fd1050372395214cd3bf15590a4e2f8861f109a1cd413f8bea80a71a0441287f7282500ce25e850480631944178864b122500b6128933d183e0e72015ca49155a2af4bb88a7a804f3a64013802d0061009e74c80271da23cbc19080451e19009e74c802700a600241e68033056a146c015813e80673a642328032804f014c7688f2f0e86579c7058e99056a0bac95983a1004e08ec019c04b0065014ec138ed11e5e3a6479d9316805700ac02940098c360022147c61b0635029e0538052850f0c9c029427987da014a13bc2c500a509ce30d82b8843f087c029426f8686014a038c07100a5031e063805284cb4dec0294243853e014a0b4c16900a5090630d826e847b08f4029423b8f3a014a104c20900a508e63728052846f1d9c02942318c361e62114c35900a5089e30d85a680b7016c029421d8c3a014a10bcf2b00a5083e1558052840f19ac0294203851e014a0fdc61b0a8107e65d78052816b02d4029406580ca014a0f7cb8900a507a6788805283bf358c02941d7980e014a0eac61b1379073eb2a8052839b22e4029401f803e014a0e4cc4500a5)))) (q (q (ReplayFast.packedGroup 6 0x8400d8e41009600642f8802b008e0c5c071402b9c8227e44d483a92cf628e2010c01b003200840158be307d500ae00088c28043006c00c800115665f8c551401980122b64000c02b000e00642e686090c0e0004534802d14fa29d443892030a2221542488a6d0a360402000c0190c12173400d800900d6031400085430a422b8cc13932d10e20d74901804e8033006c2f88021001201ac06280010eea148422d8b57003205cc39c94ef155d006600d8009018a01ac3ba84610df225dc12b854325b202140ea8123003221c49da913b076e1c2a010c02d10e244ec00380210a3229f2010c0070042006c016887b0e6e14b4438876d10f248dc43b802b14d2112c03486ef14d60af424a82952bce146c06683b701fe11dc0df8a7507f628bc9c586a505090086015801b000e17c40e181c5038e01ec242852900a623844728a69005a01a443c887710e221043fa9203227602fc53e8a6b092a450444d84a70952111c0d681a907d2031c4d2809d0eba20bc183802103a102763e891b307e20b342c9862880432e9c37b9287076a02740108224818f032c25180da813b4a1c1da90e11741014e00d800900d60274062854300a621c489d8aaf017f1c740d6870a80f7071c0e2801b0be201ec004806b018a00042a18521095e0274029887910f6210439b86270c5a14ac2bf8433045a4f842c786b50a9623e49fa409d803601ac12b8009018a150c44d92c102e606b444192d90e16048a03dc1c30056006c00385f114d200b443c887110f62104901913b0e6e189c295857f09d201ec9df92b5057a05cc0d68a7927c21c2c73e8a7d0c021a2c37b95e70a365f4cad382ad03f501ee0038a6a80d3006c3408a6a805b001c016801a80a75e5c00d402d904a29aa015c01b000e17c423280c516be00245354007803601e400d8377029217c40038a5b07c22a9433f802b10f21bea015c377003605240038a5b07c22a941d0802b1516111430586ef23da091490282c705262a8a003c01b0be220dc5af88712406001c2219794800f00ac00d83a7134e0e841bb81490c0a032c1278681005600b406c89cb07c22a4c3028879246e061c35486f7146e0bdc17c9679151a2a54b3785eb00f6104c1298006805b006c062802b8896006c0ba871d113609ec0f28aaf139a03644d4401b9596006c55e802b15ee2b5cbb588890d3e308c556401b80a600b44dc802b15ee1824524870f1106452c5658ccb14f600ac57b801b155a417448d817307d62822029c02b0a762bda016cacb155a00ac57b80eb14f60ec401682fb00562bdc075804b14f500ae0048a7b005626e41248aad1596084c524402b80d2014c5048aad159600241f08ae10d0a00aa034c05314122ab4565800914f605d49df8817102a48ec43d80691372332c088406980362b2c556800914f605d49df881724761aa437b80cb0c0a0ecc12780692e121b4c03d8329169501a653d8acb02ea3cfc4ee405380121bdc029809d00d2579c4bb83ce80d3014c0048a7b05ea2ab43448acb15ae2a6c3058483088a2ab448c88130fce11a41fd88172476210400480cb092a29ec08d817513ba093403485b110ce174c1d085c905220b1c315857f0ac6318c574409d80122ab4344802b1595014e0048a7b13722ab41d18aca8037006c0048b968037014c00d8abc80a72ab45798ad715ee1a54bb688851056497c44c857f15d24f8407e8aca80372bdc5798aad09da12bc33d8ba72ed61414442888319a61ff4415873506460442000c05322ca006c2ad8ee91082000404e80bf1f5e06146de40bfa2ca3b0c89a8cd1205a066c6d882fd017e052c1db81b71ea202ee2ce829e813b44d40d0818b032e36c47d7902d0dea1de40ac874b0d9249c421984fb035a052a000c01b1dd20004029809d153e2a8455580c50e3a1ab425f8173154e1a74201867f1c822a942008c9d14d502768b284e90036014c2f88681106e052c201887310f61a7439b852d013a1c745588a8f097e2b1204ec3b71041006e8b28001002617c45668aaf018a12543408825258253bc2258877103a05cc3fa801b09d214b425481c3024a069c0658461044e284c195401b959a2abc41288712406450422484470b9a4b0442688310be253bc04e80c5126e014c8b2913509e213d400d81a1032e36c481687790b12189c116862c8037459489a84f509e22afc49b89331d864464085845d05fa4ea46d8848715d602ec3a587cb00361cfcaf282010b1615aa000c05322ca06940ce81a3032236c48168ec31f5e199c0d6814b157e00046684053818e12bc02982fc818f2b3449a8aa080a7031c8b280d30a0a1ad402940d3a26a36f4275819b032e06146d88ec3017e3eba029c0c709d2014c557976b0d3e305c4444053890a121c06391651da6031422585f12fc620949608053126e21c43fd884d240614442e684e928a611dc78383fb21be12d428a86a7197d031e54f8abf262e1a8451d40c5813a2a2c54e93170d4228da04ec5f123d22d7c557406b801245940ed80c700d608c43c1809d0e3a5f8c0b9844107d60312063c009018d031600480c5018f30940b9871d11362aba062d1650f065efc8b282310f064f5c049804680a34a1c1ae80a9023203b41db80d7145e27cc53989a505e660345b180b5010215fc1a8851f006a059c37480510b65029e0548061002d) (ReplayFast.packedGroup 6 0x8bca01816d22b600fc464938c80af00ac027c04f00a3579c1e6851b0062000437b821b0102016c3cf8b8f06da009ca32807e809f00acaf38001043e0f3a018c001016900ae00080310056050c02b823905ae09e40278b1914b653bc5af817514d1013e00080530152004c0b480ab017900ae00080310286285402b80ed076e00ac027806b00d229a2015c00102861c1411c8051005629ba035c14901ad013e0278a6e80af000401880a900a603b41db8143025a0f340228a1500ae0204087806b152a27dc54789a7146e1a942e2406b85ae01ac16b861901a201ec01b8ac5135a2b0c5e48247196a1e4c153407b8dde1254222891916ba204c40880e305da14d4a058791133901ae4e8809316b9015e5458aa113f226a419789cc808b01c40c283ea80630004018805b00ae01140188aab025a00441758ac880af0004018812d00b6015c008c3a10021015e0188001025a015c022805b00d60bac51e406b8d36009c63092d7105600dc07c4057800200c40228aa10cee04b44d485f9273a190ca7a827f10e2273432486510f4e480c4379717079a05bcc0181ff1472009c1a681b7069101165458a9900622a3c00097ad2582218c51b805b18ba27da018c22100ae12bc022803100d64924550406b8cee00040258a6b2f5a2da496082eb0bb608144f9886307424a1c1868129053a272411a93b6806312bc5fd8031021a19dc0008081024201acbd68919092a2da45af92c10bb6204492685f910c60fa43fa83ad035e1a5c4d9406b94b60212018c06b006201ec042c1e314d501ee52d8a6b11f223d41f08481154900c633b86ef2f5a246424a8b6925820bac9db85db1022218c1d082350fea00c49e6406b9392078c1d38999139a0f845b489d480d329ac5b48a72808b2b245558a79088a48ac40a887b03ca011450389b7265a0f8456f405780ae29e402b851f00d2281c5648045155501a655d80010a0a1bdc0868ac9150607940ba823f136e3eac57380870d5e294202bc50500d601a473380010a3e1a64277808100ae05d4347864d05b23eac2bf8e4f257a010a02bc10d060e2a8455884ad15860f84bcd805701f101ae33b806900d61a64277814901f220ac01386be80d701a45588149280a21c49018ed3255501a6537814f14d9019650a93ac8043019428280b9004204d2032c505000245a465580530382008410e86c1206e01940c490c90626063c07740658002141401090370d8207042258f4f00a61b64362843b0a0e058c032805901620ac4ae8402180421412032c00104dd017681b81130626047a02bcb191595014e0008119016a147a027cacb10be27f2025c14903c500e634c884510362184295852d0d7e457c2188038807f0794448888d007e26aa020ca7b14de26945368a6b15024e7434c8c2310f500a6b1580010a3e046400d8029030a4ce4151401b8206006a014c0010a3e04640cb962b17da04b40ce8185033652b40fa8ce71376269c4d58b071359006e000801b002a45ecb158ded0082028cb76802880830ffc014c19d2f1100560108001002a04640278aa32eee000408c8b0f1e3d005600d812d0002008400a80810052095c0c68499073a012c22a83e31b7a05e40c582070082056a014c0010042046400a804f0051012e00080210036046400a804f010200a412b818d09320e5c22a9337076e36f40798173002e0d747698956805300a41eb80e100960532027c0810df240dc08987752aee077a00ac021075e0052010c0010042147a00ac0010232006c1bb83a1009e39040298057002a06440d181a51ec63a046a481550216026caf4874b0e8e1d6c3b5946302ee13ac0238abe80af0e8437f8871240614a40c88fa7034a068c0c885290df200041748da9022e199c1c384eb0942045454692ab1561014e37c902703223eac65c8d3903520e1c7a581150bb1013e55e8af71596019424b9027032214ec7d5883d10022d22025c5d923fa104201bca311595006e00d86f9000200dc0548521043900de000801b0df204d4000801b004302d4290401b80020084076852722d23d3c00d93ef02c609a42084021a6aa000428f8f4f004245a437c8ea7005b0f6404080df05760262010c12d0df2000405486c50d9e1b6436e86df0a3e32ac8b48f4f01ea00841ec832d011a037a010c0a90a3e006c02e86b50df205e41c892bb0ce6312c182849d01e6157c01b80e7018207dc57e401b8daa4aec04f40198d165f4a004c9392715001e24a87568003001c004800100362a845f38acc800f001c000827d0002001c566801b15421a045f84007800e0064016800115422a3c00d82970d02240c4838021135a03642218ac10d025e1443c88410fce182c1498e8310e604e411684f109ea033c966402180360004010402d8032006c0008aa10d021bdc0038977005726b4010c64f1479006600d800115421a0400385f113a218341258019135a56cc120975704da2e9c43c81dd0d5247642bf966115860efc2c08e1d15890066003800113a2092c00d85f12e9e0efc4fe800107c22b0c299860501962744306801b15421a042f886ef1582209443c88770bae1fd422180190906118c54783e90ae65fac13886c08033006c412887b0e6e21e44208871019618141d9824f00020f8456189d10be2015c8ad8ac515625d04095400794de0006000800714e2)) (q (ReplayFast.packedGroup 6 0x13426b8cd7003d01ae579838b149101360268acb008e3d3481481a903624174556404d805628248bd81cb21ba0594760830d0239008e0008503004500ae000802b00e200ee0238acb005b03ac53d402b80562b2c01680470ffe0f2ca0489dc805b06149dc804d1f3900ae00c802b0002072c91e828701f6085c02884d5099e01ba015c13102d62fb401c4019809e00b2004c01900fe000402380b700764cb443892030afe1e2c1f486d9014200d448c802b0012112c23180c902b9006600080b3016e15fc035801900da2b8453d8aad0d0a4a9c524406d800202cc05b806d265a21c489d80790e1501b656d8e6d154901ae0008017158a27440f38a3c8033000400c86db00da02dc17d8bed075e0cc40c596828033000405980b70afe01ac00c812d010a2ca45708a0915d201cc53d86870d3a220c17a969915590216000812d014e021491188830e6a0764996814914e5021656d8a0314ea13144eb401980320b5c50a86fb10e244ec9118adb140660344d9406b8002005c5658ac313fa27442fa83c114de04b4c0689ac80332b844dc8a09167201ca004c00100120244035816b02be01f404280b7003102162b98c47161101f6000819b026501ae004801100fa01ac006c00101021ab405c801f01ee07e426b8573001a46c2035c00108960214000807f0012112c2578089008e01ac23c808d005e000404084650f3e002c64d8c9f01862fd2046c00101021be4046879e80d70004004801100fa112c0408089011e135c23a88ff0322062c006809702e215cc1b4823703de01aa03ec00101021ab43609037025e04ec45b80ad0cc2096c12a805b001601f2004c0950002023c028813f001208da04ac001008e02043ba802f00fd01160008044812702542bb841080bb28541aa40098012017202cc00900b1020e0048082811b0024046408780120d72042c00904dd01fe0048acc80f70024195407980121d2203bc009024501d6004814680df00242f1406b80126062034c009131501960048a3280c3002499c405f80121c9a02dc00907a9015e0048af480a7002428e405180121482027c0090a4501260048a7c808f002457b40418012282a01fc009137500ee0048ae2806b0024557402d805a061401d8105001200b40ce8197030a066c01d805912de233444a402d801200ec018800101720204016809500b20294024402d802236f401d8031000202e401a90f3032206640164035801200c401d8035000202dc0ca83d300120edc000812d002a011401b82ed06ba20f434e88150cda0b5c03240358002020405c803501ba3a6a01dc031000202e40088081007e36f4429803a807f000452f80bc804f0db401390de8063002439380010022148c66d8041008e00fc018822b257a5f240f48dbd01ca4e8a01fc009008e0104393852319b600044b7803f039a4b24040820e808f002402087270a462cf401f8047071200e2023c0090e4e148c0208b3d007e40b4be292e321be004466d80e91b7a01bca4088c11d864494614404180121c9c2918047008236c472a962b00020204b14874b0eb6013c0828f51030605fc0748ec326962cec86f404f8002297c024404b80120f5a023c0090e4e148c66d80012e9a02b405780810bd501060048727099a06040af8104807f002439385231f5e000403b902d03563954a2b896f039a00440408dbd1422118a01cc00907a500c6004872700b2304c05d8fae805f00240304025804a2c62015c009153900a600489de8023230c00080108047021c08380d502ba0822008c6b500122b645608ad500462b5c008812d005205f40238aa28053002400880150a4201d40e5923d01f6075c014401180222b045388ab3070628fa011cad51546004456b8023005e04b40be802a805f24b4015c0471581008e0118ac1092a4f6453840238d5a04b445e83eb092205cc5608681135e4ae4289401195b200260088aad00460024008802b15e5008e00486b5004600449164009802229240088001001200bc0a180ed00620f3456586f3155a26e45708a9b13ba2464222835a805f00445658011155a00bc004801100022bcc34d805b004e00e440a88011232500c54d8051157900e64358c60801300445cb8011159600440008a7b05ee04640548143150a05d401c928714b64efc1148495042620441248009137d00e60ba82f7000203b41db801106fa1efc40a8298805f004456b402b800200ba008c0010022230c015802f825a08e2015c0010022230c0a182d70152014c0188aa3005601140be8a9116ba2b02015c011050229c40008011118603b41db80d715820046015804f005600c4541802f0022008c000803f155629ac47a88f9153e19dc025813700be0ecc01c8129139900fe0178ed3005600c454180010022008c23286811cce00fc5e58a78807f1a04a7e869925821fec40e886326b605b429588cb14c500be01580310022008c5fd40118022015c0178aa1156203e43fe8509147900be0158031005e000402b801100b61d0c04087751da62a0c28280f903b2055c3fa881d10e214b49018513035600fc25383e9055e04ccabb8e2c807f2aac0f68a9e802300bc01580310002016c008402f80ae00ac018802f17f601e40208a78805f015c000802b006211947338b19005e296c76986990d1e53f496092d7038e07143fd881d10c6) (q (ReplayFast.packedGroup 5 0x240068007025a0014001805f0e16220c41192c103b205cc4d483a907d627e2005c009000e000c02f800d000a2b2c41e8815001628241f581730531002e0028a4900122b2c48d8aac8013001429d80010006017c00686ad000e0edc0c98005001200cc03a40098002005c2d4400780f200ec00380050016002438588832582296c0ec400980762c64002801314de28f44e882231359001e003810d0006017c006800f0022002435b4011801e000c02f80090021003e01c8079000e000c02f800d0d5a1b741b3804f1942145c270849b001d0046003810d0006017c00686ad0dce2d2c93b800f807201e402780592f8e061461a400b8006017c00680070002072408680cb001204cc0e7857300c6015436085b3007a5f4a003c00b000e29ba005c00b000e00141e1831513f9002e565800780020014007802f193a002c00389c8801f00b4002400d800a00440068abd155a2b2c34f828322ce22941fd8a9b08960192006c00f001a004e0008003014e017a007c0010006020402f8009008600040078053001a002c02d8ca10102231c0498a5f030a0162007c0010006017c0048011037a01440978112801b0004040800300be002400a801b00850016007800300be002403f8005008e0034096803f273a21c490188790f1e00040238041075217e401a807722821a2c2ea813c801f01fc023800d025a00fc2fc806102e653bc01a400d800201fc023800300be00bc0248083005221144384005808e1a0401a40038006009c0028ac900ae0d1c5554005800a0062003ce4127a6220c39a86ff0df605242e38a6f000e29aa002c001000a02e40078001037602e400f800d0269003e0008051026900160008027001e007401180050376004c02282d700f6296c0128b1910ea1a0464e9419145d003e0008020800b000400e8109004606ec009805d010e4c4c176400380d2000435a8031028a15fc22580110006009c01583a10d2a19dc002882b24be2a848a2817514d604b4038818d001d000e00080270d2a1ad401886770022070c0c2819b032e4c9498f852f0a5a13dc04080bd028a112cb8a810304662a840af9145000605d40338a6b1cde0634025402b8d2a009c01585c31c921c1a015c0270cee1bf4438913b27ee1ad40188075000219dc37e887122764fdc040877500f1009e008802700562bcc2798aac8057000405c802709d200640a28135003e02dc028800d801a15cc03e4027800200640268027017204d2013c04d0056009a026c02b141200640238051009a130c03580010172007a026c02b009a0004083808b141201b40dd834503fa4192036c06b008d013600080510032) (ReplayFast.packedGroup 1 0x800300be003400386ad0012005c002804b0325001600080050012000c02f801713a2002c003812d135a17e44fe80370d06307451e40098016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33796 : (runProg 6 (evenMask 217) (s33796,get4 s33796 0) p33796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h91 h96 h102 h104 h110 h112 h119
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u102 (R u78 Z2383 78) 102) 110)
  have u106 := (R u110 (R u102 (R u78 Z2392 78) 102) 110)
  have u126 := (R u110 (R u102 (R u78 Z2394 78) 102) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33796 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,Z7453,(R u1 Z4 1)⟩,⟨Z921,(R (R Z5346 u32 32) u96 96),Z921,Z921⟩,⟨Z1782,(R Z6340 u47 47),Z1782,Z1782⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6944,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u68 Z164 68),Z3881,Z7595,(R u68 Z164 68)⟩,⟨Z1117,(R Z5548 u106 106),Z1117,Z1117⟩,⟨Z2035,Z6549,Z2035,Z2035⟩,⟨(R u57 Z2952 57),(R Z7079 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4436 u32 32) u96 96),(R Z7790 u64 64),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R Z5774 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2276,Z6736,Z2276,Z2276⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7212 u47 47),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4678,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1472,(R Z6098 u64 64),Z1472,Z1472⟩,⟨Z2667,(R Z6833 u104 104),Z2667,Z2667⟩,⟨Z3495,(R Z7342 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3761,(R (R Z7476 u47 47) u104 104),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R Z5398 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R Z6400 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2872,Z6980,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4203 u32 32) u96 96),Z7643,(R u1 Z186 1)⟩,⟨Z1151,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z1151,Z1151⟩,⟨Z2140,(R Z6592 u47 47),Z2140,Z2140⟩,⟨(R u57 Z3012 57),Z7119,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4454 u32 32) u96 96),(R Z7826 u64 64),(R u65 Z431 65)⟩,⟨Z1322,(R Z5839 u112 112),Z1322,Z1322⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),(R Z6758 u104 104),(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,⟨(R Z3263 u119 119),(R Z7247 u64 64),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z5080 u109 109),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1500,(R Z6160 u47 47),Z1500,Z1500⟩,⟨Z2693,(R Z6863 u104 104),Z2693,Z2693⟩,⟨Z3548,(R Z7377 u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3800,(R Z7509 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1865 u104 104),Z6453,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2914 57),Z7011,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z256 78),Z4303,(R Z7687 u64 64),(R u78 Z256 78)⟩,⟨(R Z1179 u119 119),(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨Z2219,(R Z6654 u104 104),Z2219,Z2219⟩,⟨(R Z3078 u64 64),(R Z7166 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4547 u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1347,Z5966,Z1347,Z1347⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6785,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3355,(R Z7277 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z5195 u32 32) u96 96),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1568,(R Z6222 u47 47),Z1568,Z1568⟩,⟨Z2718,Z6901,Z2718,Z2718⟩,⟨Z3596,(R Z7410 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3858,(R (R Z7556 u64 64) u104 104),(R u4 Z145 4)⟩,⟨Z1076,(R (R Z5501 u91 91) u126 126),Z1076,Z1076⟩,⟨(R u110 (R u102 Z1970 102) 110),(R Z6510 u104 104),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u121 Z2936 121),Z7048,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4369 u32 32) u96 96),Z7736,(R Z333 u79 79)⟩,⟨Z1221,(R (R (R Z5641 u32 32) u96 96) u126 126),Z1221,Z1221⟩,⟨Z2238,Z6713,Z2238,Z2238⟩,⟨Z3099,Z7191,Z3099,Z3099⟩⟩,⟨⟨(R u68 Z580 68),Z4604,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1418,(R Z6020 u47 47),Z1418,Z1418⟩,⟨Z2613,(R Z6812 u104 104),Z2613,Z2613⟩,⟨Z3420,Z7302,Z3420,Z3420⟩⟩,⟨⟨Z885,Z5262,Z885,Z885⟩,⟨(R u65 Z1698 65),Z6286,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2747 117),Z6925,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3680,Z7432,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3730,(R Z7458 u47 47),(R u1 Z8 1)⟩,⟨Z941,(R (R (R Z5350 u32 32) u96 96) u126 126),Z941,Z941⟩,⟨Z1791,Z6350,Z1791,Z1791⟩,⟨(R u53 Z2808 53),Z6950,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3885,(R Z7602 u47 47),(R u68 Z168 68)⟩,⟨Z1122,Z5585,Z1122,Z1122⟩,⟨(R Z2052 u38 38),Z6561,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2956 57),Z7086,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4440 u32 32) u96 96) u109 109),(R Z7797 u104 104),(R u1 Z389 1)⟩,⟨Z1291,(R Z5780 u106 106),Z1291,Z1291⟩,⟨(R (R Z2291 u106 106) u112 112),Z6741,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R Z3233 u64 64),(R Z7221 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4696,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1476,Z6114,Z1476,Z1476⟩,⟨Z2672,Z6839,Z2672,Z2672⟩,⟨Z3501,(R Z7352 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,(R Z7482 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R Z5410 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),Z6410,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2881 u64 64),(R Z6991 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4255 u91 91),(R Z7657 u47 47),(R u65 Z208 65)⟩,⟨Z1156,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1156,Z1156⟩,⟨(R Z2159 u46 46),Z6602,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3026 121),(R Z7127 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4458 u32 32) u96 96),(R (R Z7834 u47 47) u104 104),(R Z462 u14 14)⟩,⟨Z1329,(R Z5855 u126 126),Z1329,Z1329⟩,⟨Z2472,(R Z6763 u64 64),Z2472,Z2472⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),Z7257,(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R u15 Z706 15),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1518,Z6170,Z1518,Z1518⟩,⟨Z2699,(R (R Z6871 u47 47) u104 104),Z2699,Z2699⟩,⟨Z3575,(R (R Z7387 u64 64) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3823,Z7513,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1891 53),Z6474,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2921 57),(R Z7022 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R Z4313 u91 91),Z7695,(R u102 (R u78 Z269 78) 102)⟩,⟨Z1186,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1186,Z1186⟩,⟨Z2223,(R (R Z6670 u64 64) u104 104),Z2223,Z2223⟩,⟨Z3086,Z7176,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z548 4),(R Z4567 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1363,Z5982,Z1363,Z1363⟩,⟨Z2582,(R Z6790 u47 47),Z2582,Z2582⟩,⟨Z3373,(R (R Z7282 u64 64) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5222 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u15 Z1572 15),Z6234,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u53 Z2725 53),Z6906,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3613,Z7416,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3862,Z7568,(R u4 Z152 4)⟩,⟨Z1093,(R (R Z5510 u32 32) u96 96),Z1093,Z1093⟩,⟨(R Z1998 u47 47),(R Z6524 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2940 121),Z7056,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4398,(R Z7753 u64 64),(R u4 Z340 4)⟩,⟨Z1231,(R (R (R Z5645 u32 32) u96 96) u126 126),Z1231,Z1231⟩,⟨Z2242,Z6718,Z2242,Z2242⟩,⟨Z3103,Z7195,Z3103,Z3103⟩⟩,⟨⟨(R u68 Z587 68),Z4620,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1436,Z6030,Z1436,Z1436⟩,⟨Z2635,Z6818,Z2635,Z2635⟩,⟨Z3427,Z7309,Z3427,Z3427⟩⟩,⟨⟨Z890,(R (R (R Z5314 u32 32) u91 91) u96 96),Z890,Z890⟩,⟨Z1712,Z6298,Z1712,Z1712⟩,⟨(R u117 Z2751 117),Z6930,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3690,Z7436,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,Z7463,(R u1 Z12 1)⟩,⟨(R Z964 u91 91),(R Z5371 u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1803,Z6362,Z1803,Z1803⟩,⟨(R u53 Z2818 53),Z6961,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4139 u32 32) u96 96),(R (R Z7620 u47 47) u104 104),(R u68 Z172 68)⟩,⟨Z1126,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1126,Z1126⟩,⟨Z2083,(R Z6567 u64 64),Z2083,Z2083⟩,⟨(R (R Z2998 u106 106) u126 126),Z7096,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z7806 u104 104),(R u65 Z415 65)⟩,⟨Z1305,Z5808,Z1305,Z1305⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6747 u64 64),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3243,Z7229,Z3243,Z3243⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4716 u126 126),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1485,Z6129,Z1485,Z1485⟩,⟨Z2678,Z6843,Z2678,Z2678⟩,⟨Z3534,(R Z7361 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,Z7490,(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z5420 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),Z6422,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2898,Z6999,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4263 u32 32) u96 96),(R Z7666 u64 64),(R u65 Z218 65)⟩,⟨Z1161,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1161,Z1161⟩,⟨Z2193,Z6622,Z2193,Z2193⟩,⟨(R u121 Z3037 121),Z7135,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4464 u32 32) u96 96) u126 126),(R (R (R Z7841 u47 47) u64 64) u104 104),(R u78 Z478 78)⟩,⟨Z1336,Z5865,Z1336,Z1336⟩,⟨Z2507,Z6767,Z2507,Z2507⟩,⟨Z3319,Z7263,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z5121 u32 32) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u78 Z1534 78),Z6190,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2707,(R (R Z6882 u47 47) u64 64),Z2707,Z2707⟩,⟨Z3582,(R Z7397 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3829,(R Z7525 u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5462 u91 91) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),(R Z6490 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2928 57),(R Z7030 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z301 15),(R (R (R Z4320 u32 32) u91 91) u96 96),(R Z7704 u64 64),(R u15 Z301 15)⟩,⟨Z1205,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1205,Z1205⟩,⟨Z2228,Z6682,Z2228,Z2228⟩,⟨Z3091,(R Z7182 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u4 Z557 4),(R Z4579 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,Z5990,Z1394,Z1394⟩,⟨Z2601,Z6797,Z2601,Z2601⟩,⟨Z3380,(R (R Z7291 u47 47) u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6250,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2731 53),Z6912,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3637,(R Z7422 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3873,Z7579,(R u4 Z156 4)⟩,⟨Z1103,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1103,Z1103⟩,⟨Z2016,Z6533,Z2016,Z2016⟩,⟨(R u121 Z2944 121),Z7068,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4427 u32 32) u96 96),(R Z7762 u64 64),(R u4 Z347 4)⟩,⟨Z1235,(R (R Z5649 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2253,Z6722,Z2253,Z2253⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7200,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z595,(R Z4636 u109 109),Z595,Z595⟩,⟨(R Z1444 u91 91),Z6061,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2649,Z6822,Z2649,Z2649⟩,⟨Z3467,(R Z7329 u47 47),Z3467,Z3467⟩⟩,⟨⟨Z901,(R (R Z5325 u91 91) u126 126),Z901,Z901⟩,⟨(R Z1735 u38 38),Z6310,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u53 Z2755 53),Z6934,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3707,Z7442,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R Z7471 u47 47),(R u1 Z16 1)⟩,⟨(R Z969 u91 91),(R Z5388 u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1814,Z6382,Z1814,Z1814⟩,⟨(R u53 Z2822 53),Z6971,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4175,Z7633,(R u1 Z176 1)⟩,⟨Z1134,(R (R Z5605 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u121 Z2123 121),(R Z6578 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),Z7108,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4448 u32 32) u96 96),(R (R Z7816 u47 47) u64 64),(R u65 Z424 65)⟩,⟨Z1315,(R (R Z5830 u109 109) u126 126),Z1315,Z1315⟩,⟨(R Z2321 u47 47),Z6752,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3258 u119 119),(R Z7242 u104 104),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z5060 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1496,Z6142,Z1496,Z1496⟩,⟨Z2689,Z6851,Z2689,Z2689⟩,⟨Z3540,(R Z7367 u47 47),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,Z7501,(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),(R Z6440 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2907 u119 119),Z7004,(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨(R Z249 u14 14),Z4290,(R (R Z7677 u64 64) u104 104),(R Z249 u14 14)⟩,⟨Z1169,(R (R Z5621 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2213,Z6634,Z2213,Z2213⟩,⟨Z3072,(R Z7144 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z517,(R (R Z4468 u32 32) u96 96),(R (R Z7852 u47 47) u64 64),Z517⟩,⟨Z1340,Z5954,Z1340,Z1340⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6780,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3341,(R Z7269 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R Z5125 u32 32) u96 96) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1564,Z6206,Z1564,Z1564⟩,⟨Z2714,Z6892,Z2714,Z2714⟩,⟨Z3591,Z7403,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3837,Z7534,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z5486 u91 91) u109 109) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z6494,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u121 Z2932 121),Z7038,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4346 u91 91),(R (R Z7722 u64 64) u104 104),(R Z328 u79 79)⟩,⟨Z1211,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1211,Z1211⟩,⟨Z2234,(R Z6704 u47 47),Z2234,Z2234⟩,⟨Z3095,(R Z7187 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u4 Z564 4),(R Z4588 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1403,Z6002,Z1403,Z1403⟩,⟨Z2608,Z6806,Z2608,Z2608⟩,⟨Z3413,Z7296,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5243 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1605 u79 79) u91 91),Z6266,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u117 Z2738 117),Z6917,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3645,Z7426,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,Z7586,(R u68 Z160 68)⟩,⟨Z1113,(R (R Z5518 u32 32) u96 96),Z1113,Z1113⟩,⟨(R (R Z2026 u104 104) u119 119),Z6541,(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨(R u57 Z2948 57),Z7072,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4431 u32 32) u96 96) u106 106),(R Z7779 u47 47),(R u68 Z361 68)⟩,⟨(R u57 Z1254 57),(R (R Z5715 u106 106) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2264,Z6731,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7205,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4655 u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1450,(R Z6078 u104 104),Z1450,Z1450⟩,⟨(R Z2662 u119 119),(R Z6828 u64 64),(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3488,Z7334,Z3488,Z3488⟩⟩,⟨⟨Z914,(R (R (R Z5342 u32 32) u96 96) u106 106),Z914,Z914⟩,⟨(R Z1762 u106 106),Z6322,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2762 53),Z6938,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3716,(R Z7447 u104 104),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,Z7454,(R u1 Z5 1)⟩,⟨Z935,(R (R Z5347 u32 32) u96 96),Z935,Z935⟩,⟨Z1787,Z6342,Z1787,Z1787⟩,⟨(R u117 Z2786 117),(R Z6945 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z165 68),Z3882,(R Z7596 u64 64),(R u68 Z165 68)⟩,⟨Z1118,(R (R Z5549 u106 106) u126 126),Z1118,Z1118⟩,⟨Z2038,Z6550,Z2038,Z2038⟩,⟨(R u57 Z2953 57),Z7080,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4437 u32 32) u96 96) u109 109),(R Z7794 u47 47),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R Z5775 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2278,Z6737,Z2278,Z2278⟩,⟨(R Z3183 u46 46),Z7216,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u78 Z681 78),Z4680,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1473,(R Z6100 u64 64),Z1473,Z1473⟩,⟨Z2668,Z6834,Z2668,Z2668⟩,⟨Z3496,Z7344,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3762,(R Z7477 u104 104),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R Z5399 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),Z6402,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2875,(R Z6981 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4204 u32 32) u96 96),Z7647,(R u65 Z202 65)⟩,⟨Z1153,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1153,Z1153⟩,⟨Z2145,Z6594,Z2145,Z2145⟩,⟨(R u57 Z3013 57),(R Z7122 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z436,(R (R Z4455 u32 32) u96 96),(R Z7830 u47 47),Z436⟩,⟨Z1325,(R Z5842 u112 112),Z1325,Z1325⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),Z6759,(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,⟨Z3295,Z7248,Z3295,Z3295⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1505,Z6162,Z1505,Z1505⟩,⟨Z2694,Z6864,Z2694,Z2694⟩,⟨Z3550,(R Z7380 u47 47),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3801,Z7510,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,Z6454,Z1871,Z1871⟩,⟨(R u57 Z2916 57),(R Z7013 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z262 78),Z4309,Z7688,(R u78 Z262 78)⟩,⟨(R Z1180 u119 119),(R (R (R Z5626 u32 32) u96 96) u109 109),(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z2220,(R (R Z6662 u47 47) u104 104),Z2220,Z2220⟩,⟨Z3083,(R (R Z7171 u47 47) u64 64),Z3083,Z3083⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4556 u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1349,Z5970,Z1349,Z1349⟩,⟨Z2560,Z6786,Z2560,Z2560⟩,⟨Z3357,(R Z7278 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z758,(R Z5201 u112 112),Z758,Z758⟩,⟨(R u15 Z1569 15),(R Z6224 u47 47),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u53 Z2721 53),Z6902,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3601,Z7411,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3859,(R Z7558 u47 47),(R u4 Z146 4)⟩,⟨Z1087,(R (R Z5504 u91 91) u126 126),Z1087,Z1087⟩,⟨(R (R u102 Z1973 102) u104 104),Z6513,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u121 Z2937 121),(R Z7050 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z334,(R (R Z4370 u32 32) u96 96),(R Z7738 u47 47),Z334⟩,⟨Z1224,(R (R Z5642 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2239,Z6714,Z2239,Z2239⟩,⟨Z3100,Z7192,Z3100,Z3100⟩⟩,⟨⟨(R u68 Z581 68),Z4608,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1419 u32 32),Z6022,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2621,Z6813,Z2621,Z2621⟩,⟨Z3422,(R Z7304 u47 47),Z3422,Z3422⟩⟩,⟨⟨Z887,Z5263,Z887,Z887⟩,⟨(R u65 Z1700 65),(R Z6290 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2748 117),(R Z6926 u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3682,(R Z7433 u64 64),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3732,Z7459,(R u1 Z9 1)⟩,⟨Z942,(R (R Z5351 u32 32) u96 96),Z942,Z942⟩,⟨Z1796,Z6354,Z1796,Z1796⟩,⟨(R u53 Z2809 53),(R Z6956 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3886,(R Z7604 u64 64),(R u68 Z169 68)⟩,⟨Z1123,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1123,Z1123⟩,⟨(R Z2053 u38 38),Z6562,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2974 121),Z7087,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4441 u32 32) u96 96) u112 112),Z7801,(R u1 Z392 1)⟩,⟨Z1299,(R Z5783 u106 106),Z1299,Z1299⟩,⟨(R Z2292 u106 106),(R Z6742 u104 104),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7224 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4703 u126 126),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1478,Z6118,Z1478,Z1478⟩,⟨Z2673,Z6840,Z2673,Z2673⟩,⟨Z3503,Z7353,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,(R Z7486 u47 47),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),Z5411,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),Z6414,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2882,Z6992,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z212 65),(R Z4256 u91 91),Z7658,(R u65 Z212 65)⟩,⟨Z1157,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1157,Z1157⟩,⟨(R Z2161 u46 46),(R Z6606 u104 104),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3027 121),Z7128,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z464,(R (R (R Z4461 u32 32) u96 96) u126 126),(R Z7835 u104 104),Z464⟩,⟨Z1330,Z5856,Z1330,Z1330⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6764,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7259 u104 104),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5118 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6174,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2701,(R (R Z6873 u64 64) u104 104),Z2701,Z2701⟩,⟨Z3577,(R Z7389 u47 47),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z88,Z3826,(R Z7516 u104 104),Z88⟩,⟨(R u53 Z1038 53),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6484 u47 47),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u57 Z2922 57),(R (R Z7024 u47 47) u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R (R (R Z4317 u32 32) u91 91) u96 96),(R Z7696 u64 64),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1189,(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),Z1189,Z1189⟩,⟨Z2224,(R (R Z6672 u64 64) u104 104),Z2224,Z2224⟩,⟨Z3087,Z7177,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z551 4),(R Z4572 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1364,Z5986,Z1364,Z1364⟩,⟨Z2585,Z6791,Z2585,Z2585⟩,⟨Z3375,(R Z7284 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z5236 u32 32) u96 96),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u15 Z1573 15),Z6238,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u53 Z2726 53),Z6907,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3620,(R Z7417 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3863,(R Z7575 u47 47),(R u4 Z153 4)⟩,⟨Z1097,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1097,Z1097⟩,⟨(R Z2001 u47 47),Z6526,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2941 121),Z7059,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4419,(R (R Z7756 u47 47) u104 104),(R u4 Z341 4)⟩,⟨(R Z1232 u96 96),(R (R Z5646 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2243,Z6719,Z2243,Z2243⟩,⟨Z3104,(R Z7196 u104 104),Z3104,Z3104⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4624 u109 109) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6034,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2636,Z6819,Z2636,Z2636⟩,⟨Z3441,Z7310,Z3441,Z3441⟩⟩,⟨⟨Z895,(R (R Z5317 u91 91) u106 106),Z895,Z895⟩,⟨Z1720,Z6302,Z1720,Z1720⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z6931 u64 64),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,⟨Z3691,(R Z7438 u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R Z7465 u47 47),(R u1 Z13 1)⟩,⟨Z966,(R (R Z5375 u106 106) u112 112),Z966,Z966⟩,⟨Z1805,Z6370,Z1805,Z1805⟩,⟨(R u53 Z2819 53),Z6962,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4163 u112 112),(R Z7624 u47 47),(R u68 Z173 68)⟩,⟨Z1127,(R (R Z5602 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u57 Z2086 57),(R Z6568 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2999,Z7098,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4445 u32 32) u96 96),(R (R Z7807 u64 64) u104 104),(R u65 Z418 65)⟩,⟨Z1310,(R (R Z5818 u109 109) u112 112),Z1310,Z1310⟩,⟨(R (R Z2318 u46 46) u47 47),Z6748,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3244,(R Z7235 u47 47),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z689 78),Z4719,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1487,Z6130,Z1487,Z1487⟩,⟨Z2679,(R Z6845 u47 47),Z2679,Z2679⟩,⟨Z3536,Z7362,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,Z7492,(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z5422 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),(R Z6426 u104 104),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2900,(R Z7000 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4264 u32 32) u96 96),(R Z7670 u47 47),(R u65 Z219 65)⟩,⟨Z1163,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1163,Z1163⟩,⟨Z2198,(R Z6626 u64 64),Z2198,Z2198⟩,⟨(R u121 Z3039 121),(R Z7136 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4465 u32 32) u96 96),(R (R Z7842 u64 64) u104 104),(R Z490 u106 106)⟩,⟨Z1337,Z5867,Z1337,Z1337⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6768,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3321,(R Z7264 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z5122 u32 32) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u78 Z1543 78),Z6193,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2709,(R Z6883 u64 64),Z2709,Z2709⟩,⟨Z3585,Z7400,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3830,Z7526,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5471 u91 91) u106 106) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),(R Z6491 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2929 57),(R Z7034 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z304,(R Z4328 u91 91),(R Z7715 u47 47),Z304⟩,⟨(R Z1207 u32 32),(R (R (R Z5634 u32 32) u96 96) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2230,(R Z6685 u64 64),Z2230,Z2230⟩,⟨Z3092,Z7183,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z560 4),(R Z4580 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1396,Z5994,Z1396,Z1396⟩,⟨Z2602,Z6801,Z2602,Z2602⟩,⟨Z3382,(R Z7292 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z6253,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2732 53),(R Z6914 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3641,Z7423,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3874,Z7580,(R u4 Z157 4)⟩,⟨Z1104,(R (R Z5515 u32 32) u96 96),Z1104,Z1104⟩,⟨Z2018,Z6534,Z2018,Z2018⟩,⟨(R u121 Z2945 121),Z7069,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4428 u32 32) u96 96),(R (R Z7767 u47 47) u64 64),(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z5650 u32 32) u96 96) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,(R Z6725 u104 104),Z2254,Z2254⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7201 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z599,(R (R Z4644 u109 109) u126 126),Z599,Z599⟩,⟨(R (R Z1445 u91 91) u96 96),Z6062,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2659,(R Z6823 u104 104),Z2659,Z2659⟩,⟨Z3470,Z7330,Z3470,Z3470⟩⟩,⟨⟨Z908,(R (R Z5327 u32 32) u96 96),Z908,Z908⟩,⟨Z1736,Z6314,Z1736,Z1736⟩,⟨(R u53 Z2757 53),Z6935,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3708,(R Z7443 u64 64),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7472,(R u1 Z18 1)⟩,⟨Z970,(R (R Z5390 u109 109) u112 112),Z970,Z970⟩,⟨Z1815,(R Z6392 u47 47),Z1815,Z1815⟩,⟨Z2859,Z6972,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z180 1),Z4179,(R Z7640 u47 47),(R u1 Z180 1)⟩,⟨Z1135,(R (R (R Z5606 u32 32) u96 96) u126 126),Z1135,Z1135⟩,⟨(R u121 Z2125 121),(R Z6580 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3003 57),(R Z7112 u104 104),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4449 u32 32) u96 96),(R (R Z7820 u47 47) u104 104),(R u65 Z427 65)⟩,⟨Z1316,(R Z5836 u109 109),Z1316,Z1316⟩,⟨Z2444,Z6753,Z2444,Z2444⟩,⟨(R Z3259 u119 119),Z7243,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z5073 u91 91),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1497,(R Z6146 u104 104),Z1497,Z1497⟩,⟨Z2690,(R Z6853 u47 47),Z2690,Z2690⟩,⟨Z3545,Z7368,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3794,Z7502,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),Z6442,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2908 u104 104) u119 119),(R Z7006 u47 47),(R (R Z2908 u104 104) u119 119),(R (R Z2908 u104 104) u119 119)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4291,(R Z7679 u47 47),(R (R Z250 u14 14) u38 38)⟩,⟨Z1172,(R (R Z5622 u32 32) u96 96),Z1172,Z1172⟩,⟨(R Z2215 u47 47),(R Z6644 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3073 u64 64),(R (R Z7160 u47 47) u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z523,(R Z4516 u106 106),Z523,Z523⟩,⟨Z1343,Z5958,Z1343,Z1343⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6781,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3351,(R Z7271 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5126 u32 32) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1565 15),(R Z6210 u104 104),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2715,(R Z6895 u104 104),Z2715,Z2715⟩,⟨Z3593,(R Z7405 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3839,(R Z7536 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5490 u91 91) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z6501,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u121 Z2933 121),Z7042,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4352 u91 91),(R Z7724 u47 47),(R Z329 u79 79)⟩,⟨Z1212,(R (R Z5638 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2235,(R (R Z6708 u47 47) u64 64),Z2235,Z2235⟩,⟨Z3096,Z7188,Z3096,Z3096⟩⟩,⟨⟨(R u4 Z566 4),(R Z4592 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1404,(R Z6006 u104 104),Z1404,Z1404⟩,⟨Z2609,Z6807,Z2609,Z2609⟩,⟨Z3415,Z7297,Z3415,Z3415⟩⟩,⟨⟨Z859,(R (R Z5244 u32 32) u96 96),Z859,Z859⟩,⟨(R u1 Z1663 1),(R Z6270 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2739 117),Z6920,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3647,(R Z7428 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R Z7587 u64 64),(R u68 Z161 68)⟩,⟨Z1114,(R (R (R Z5519 u32 32) u96 96) u126 126),Z1114,Z1114⟩,⟨(R (R Z2027 u104 104) u119 119),Z6542,(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨(R u57 Z2949 57),Z7073,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R Z7784 u47 47) u104 104),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R Z5733 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2266,Z6733,Z2266,Z2266⟩,⟨(R (R Z3179 u46 46) u64 64),Z7206,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4659 u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1469,Z6082,Z1469,Z1469⟩,⟨Z2663,Z6830,Z2663,Z2663⟩,⟨Z3489,Z7335,Z3489,Z3489⟩⟩,⟨⟨Z915,(R (R Z5343 u32 32) u96 96),Z915,Z915⟩,⟨Z1765,(R Z6326 u104 104),Z1765,Z1765⟩,⟨(R u117 Z2780 117),(R Z6940 u104 104),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3718,(R Z7450 u47 47),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3727,(R Z7455 u104 104),(R u1 Z6 1)⟩,⟨Z938,(R (R Z5348 u32 32) u96 96),Z938,Z938⟩,⟨Z1788,(R Z6346 u64 64),Z1788,Z1788⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6948,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u68 Z166 68),Z3883,Z7597,(R u68 Z166 68)⟩,⟨Z1119,(R (R Z5564 u109 109) u126 126),Z1119,Z1119⟩,⟨Z2047,(R Z6557 u47 47),Z2047,Z2047⟩,⟨(R u57 Z2954 57),(R Z7081 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z384 u104 104),(R (R (R Z4438 u32 32) u96 96) u109 109),(R (R Z7795 u47 47) u64 64),(R Z384 u104 104)⟩,⟨(R Z1282 u91 91),(R Z5776 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6739,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3211,Z7218,Z3211,Z3211⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4683,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1474,Z6106,Z1474,Z1474⟩,⟨Z2669,(R Z6836 u47 47),Z2669,Z2669⟩,⟨Z3498,(R Z7347 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3763,(R (R Z7478 u64 64) u104 104),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R (R Z5401 u112 112) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z6406,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2878,Z6983,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z206 65),(R Z4223 u109 109),(R Z7649 u47 47),(R u65 Z206 65)⟩,⟨Z1154,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1154,Z1154⟩,⟨Z2151,Z6596,Z2151,Z2151⟩,⟨(R u57 Z3014 57),Z7123,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z440,(R (R Z4456 u32 32) u96 96),(R (R Z7831 u47 47) u64 64),Z440⟩,⟨Z1326,(R Z5843 u112 112),Z1326,Z1326⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z6761 u47 47),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨(R (R Z3311 u112 112) u126 126),(R Z7254 u47 47),(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z5102 u32 32) u96 96),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1507,(R Z6166 u64 64),Z1507,Z1507⟩,⟨Z2697,(R Z6866 u47 47),Z2697,Z2697⟩,⟨Z3566,(R Z7382 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3803,(R Z7511 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z6462,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2917 57),(R Z7015 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z4310,(R Z7691 u104 104),(R u102 (R u78 Z263 78) 102)⟩,⟨(R Z1181 u119 119),(R (R (R Z5627 u32 32) u96 96) u109 109),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨Z2221,(R (R Z6664 u47 47) u104 104),Z2221,Z2221⟩,⟨Z3084,Z7173,Z3084,Z3084⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4560 u106 106) u109 109),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1355,Z5974,Z1355,Z1355⟩,⟨Z2576,(R Z6787 u104 104),Z2576,Z2576⟩,⟨Z3359,(R (R Z7280 u47 47) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u15 Z1570 15),Z6226,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u53 Z2722 53),Z6904,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3602,Z7412,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3860,(R Z7560 u64 64),(R u4 Z147 4)⟩,⟨Z1088,(R Z5505 u91 91),Z1088,Z1088⟩,⟨Z1977,Z6514,Z1977,Z1977⟩,⟨(R u121 Z2938 121),(R Z7052 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4371 u32 32) u96 96),(R Z7740 u64 64),(R u4 Z335 4)⟩,⟨(R Z1229 u96 96),(R (R Z5643 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2240,Z6716,Z2240,Z2240⟩,⟨Z3101,Z7193,Z3101,Z3101⟩⟩,⟨⟨(R u68 Z583 68),Z4612,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1420 u32 32),(R Z6026 u64 64),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2623,(R Z6815 u47 47),Z2623,Z2623⟩,⟨Z3424,Z7305,Z3424,Z3424⟩⟩,⟨⟨Z888,Z5264,Z888,Z888⟩,⟨(R u65 Z1703 65),(R Z6292 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2749 117),Z6927,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3683,Z7434,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3733,(R Z7460 u64 64),(R u1 Z10 1)⟩,⟨Z947,(R Z5366 u112 112),Z947,Z947⟩,⟨Z1799,Z6358,Z1799,Z1799⟩,⟨(R u53 Z2810 53),Z6957,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4137 u32 32) u96 96),(R Z7615 u47 47),(R u68 Z170 68)⟩,⟨Z1124,(R (R Z5599 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2055,(R Z6565 u64 64),Z2055,Z2055⟩,⟨(R u121 Z2976 121),(R Z7089 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4442 u32 32) u96 96) u112 112),(R Z7802 u64 64),(R u1 Z395 1)⟩,⟨Z1300,(R Z5785 u106 106),Z1300,Z1300⟩,⟨(R Z2293 u112 112),Z6743,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7226 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4708,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1481,Z6122,Z1481,Z1481⟩,⟨Z2674,Z6841,Z2674,Z2674⟩,⟨Z3505,(R Z7359 u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,(R (R Z7487 u47 47) u64 64),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),Z5414,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),Z6416,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2883 u64 64),Z6996,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4261 u32 32) u96 96),(R Z7659 u64 64),(R u65 Z213 65)⟩,⟨Z1158,(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126),Z1158,Z1158⟩,⟨(R Z2162 u46 46),Z6610,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3028 121),(R Z7131 u104 104),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4462 u32 32) u96 96) u126 126),(R (R Z7836 u64 64) u104 104),(R Z466 u14 14)⟩,⟨Z1331,Z5859,Z1331,Z1331⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6765,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),Z7260,(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R u15 Z708 15),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1531,Z6178,Z1531,Z1531⟩,⟨Z2703,(R Z6875 u47 47),Z2703,Z2703⟩,⟨Z3579,(R Z7395 u47 47),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3827,(R Z7521 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5457 u91 91) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6486,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u57 Z2926 57),(R (R Z7026 u64 64) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z281,(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7699 u104 104),Z281⟩,⟨Z1195,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1195,Z1195⟩,⟨Z2225,(R Z6678 u47 47),Z2225,Z2225⟩,⟨Z3089,Z7178,Z3089,Z3089⟩⟩,⟨⟨(R u4 Z554 4),(R Z4574 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1365,Z5988,Z1365,Z1365⟩,⟨Z2599,(R Z6792 u64 64),Z2599,Z2599⟩,⟨Z3376,(R Z7286 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z811,(R (R (R Z5237 u32 32) u96 96) u106 106),Z811,Z811⟩,⟨Z1594,Z6242,Z1594,Z1594⟩,⟨(R u53 Z2728 53),Z6908,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3633,(R Z7420 u47 47),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3866,Z7576,(R u4 Z154 4)⟩,⟨Z1098,(R (R Z5512 u32 32) u96 96),Z1098,Z1098⟩,⟨(R Z2003 u47 47),(R Z6530 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2942 121),(R Z7065 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4425 u32 32) u96 96),(R (R Z7758 u64 64) u104 104),(R u4 Z345 4)⟩,⟨(R Z1233 u96 96),(R (R Z5647 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2245,Z6720,Z2245,Z2245⟩,⟨Z3105,Z7197,Z3105,Z3105⟩⟩,⟨⟨(R u68 Z590 68),(R Z4632 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1442 u91 91) u96 96),Z6038,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2639,Z6820,Z2639,Z2639⟩,⟨Z3460,(R Z7314 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z897,(R (R Z5320 u91 91) u112 112),Z897,Z897⟩,⟨Z1726,Z6306,Z1726,Z1726⟩,⟨Z2753,Z6932,Z2753,Z2753⟩,⟨Z3692,Z7439,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,Z7466,(R u1 Z14 1)⟩,⟨(R Z967 u91 91),(R Z5376 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1808,Z6374,Z1808,Z1808⟩,⟨(R u53 Z2820 53),(R Z6968 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4166,(R Z7626 u64 64),(R u68 Z174 68)⟩,⟨Z1128,(R (R Z5603 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u57 Z2089 57),Z6570,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3000 57),(R Z7104 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4446 u32 32) u96 96),Z7810,(R u65 Z421 65)⟩,⟨Z1311,(R (R Z5819 u109 109) u112 112),Z1311,Z1311⟩,⟨(R (R Z2319 u46 46) u47 47),Z6749,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3247,(R Z7237 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z690 78),Z4720,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1490,Z6136,Z1490,Z1490⟩,⟨Z2680,(R Z6847 u64 64),Z2680,Z2680⟩,⟨Z3538,(R Z7364 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R Z7498 u47 47),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R (R Z5424 u91 91) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z6430,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2903,Z7001,Z2903,Z2903⟩⟩,⟨⟨Z225,(R Z4275 u106 106),(R Z7672 u64 64),Z225⟩,⟨Z1166,(R (R Z5619 u32 32) u96 96),Z1166,Z1166⟩,⟨(R Z2210 u47 47),(R Z6628 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3052,(R Z7139 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z493,(R (R Z4466 u32 32) u96 96),(R (R Z7847 u47 47) u64 64),Z493⟩,⟨Z1338,(R Z5871 u126 126),Z1338,Z1338⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6776 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3331,(R Z7266 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5123 u32 32) u96 96),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1548 u96 96) u126 126),Z6194,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2710,Z6884,Z2710,Z2710⟩,⟨Z3586,Z7401,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3833,(R Z7528 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5479 u91 91) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z6492 u64 64),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u121 Z2930 121),(R (R Z7035 u47 47) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z317,(R (R Z4338 u91 91) u109 109),(R (R Z7720 u47 47) u104 104),Z317⟩,⟨(R Z1208 u32 32),(R (R (R Z5635 u32 32) u96 96) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2232,(R Z6686 u64 64),Z2232,Z2232⟩,⟨Z3093,(R Z7185 u47 47),Z3093,Z3093⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4584 u106 106) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1397,Z5996,Z1397,Z1397⟩,⟨Z2606,(R Z6803 u47 47),Z2606,Z2606⟩,⟨Z3384,Z7293,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5241 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6254,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u53 Z2735 53),Z6915,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3642,Z7424,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3875,(R Z7582 u104 104),(R u4 Z158 4)⟩,⟨Z1105,(R (R Z5516 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2021,Z6537,Z2021,Z2021⟩,⟨Z2946,Z7070,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z7768 u64 64),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),(R (R Z5651 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2255,(R Z6728 u47 47),Z2255,Z2255⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7202,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4648 u109 109),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1446 u96 96),Z6070,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2660 u119 119),Z6824,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3471,(R Z7331 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z911,Z5339,Z911,Z911⟩,⟨(R u102 Z1744 102),Z6316,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u53 Z2758 53),Z6936,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3710,Z7444,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R Z7473 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R (R Z5395 u109 109) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1816,Z6394,Z1816,Z1816⟩,⟨Z2865,Z6973,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z181 1),Z4187,Z7641,(R u1 Z181 1)⟩,⟨Z1137,(R (R Z5607 u32 32) u96 96),Z1137,Z1137⟩,⟨(R (R Z2131 u106 106) u109 109),Z6582,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z3010 57),(R Z7115 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4450 u32 32) u96 96),(R (R Z7822 u64 64) u104 104),(R u65 Z428 65)⟩,⟨Z1317,(R (R Z5837 u109 109) u126 126),Z1317,Z1317⟩,⟨(R (R Z2448 u109 109) u112 112),Z6754,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3260,(R Z7245 u47 47),Z3260,Z3260⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z5075 u32 32) u96 96),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1498,Z6150,Z1498,Z1498⟩,⟨Z2691,(R Z6857 u104 104),Z2691,Z2691⟩,⟨Z3546,(R Z7369 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3797,Z7503,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),(R Z6448 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2909 u104 104) u119 119),Z7007,(R (R Z2909 u104 104) u119 119),(R (R Z2909 u104 104) u119 119)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z4292,(R Z7681 u64 64),(R (R Z253 u14 14) u38 38)⟩,⟨(R Z1177 u119 119),(R (R (R Z5623 u32 32) u96 96) u126 126),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2216,Z6646,Z2216,Z2216⟩,⟨(R Z3074 u64 64),(R (R Z7162 u64 64) u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4520,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1344,Z5962,Z1344,Z1344⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6782,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3352,(R Z7272 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z5179,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1566,Z6213,Z1566,Z1566⟩,⟨Z2716,(R Z6898 u47 47),Z2716,Z2716⟩,⟨Z3594,(R Z7408 u47 47),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3841,(R Z7538 u64 64),(R u4 Z143 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5492 u91 91) u112 112) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z6502,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u121 Z2934 121),Z7044,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z330,(R (R Z4364 u91 91) u126 126),(R Z7726 u64 64),Z330⟩,⟨Z1215,(R (R Z5639 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2236,(R Z6710 u64 64),Z2236,Z2236⟩,⟨Z3097,Z7189,Z3097,Z3097⟩⟩,⟨⟨(R u68 Z574 68),(R Z4596 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1409,Z6010,Z1409,Z1409⟩,⟨Z2610,Z6808,Z2610,Z2610⟩,⟨Z3417,Z7298,Z3417,Z3417⟩⟩,⟨⟨Z864,(R (R (R Z5245 u32 32) u96 96) u126 126),Z864,Z864⟩,⟨(R u65 Z1689 65),Z6274,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2740 117),Z6921,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3649,Z7429,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3879,Z7588,(R u68 Z162 68)⟩,⟨Z1115,(R (R Z5520 u32 32) u96 96),Z1115,Z1115⟩,⟨(R (R Z2028 u104 104) u119 119),(R Z6545 u104 104),(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,⟨(R u57 Z2950 57),(R Z7076 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4433 u32 32) u96 96),(R Z7788 u47 47),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z5766 u106 106) u109 109) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2267,Z6734,Z2267,Z2267⟩,⟨(R Z3180 u64 64),Z7208,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4669 u112 112),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1470,(R Z6092 u47 47),Z1470,Z1470⟩,⟨(R Z2665 u119 119),Z6831,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3491,Z7338,Z3491,Z3491⟩⟩,⟨⟨Z916,(R (R (R Z5344 u32 32) u96 96) u109 109),Z916,Z916⟩,⟨Z1770,Z6330,Z1770,Z1770⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6941,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,⟨Z3719,Z7451,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,Z7456,(R u1 Z7 1)⟩,⟨Z940,(R (R Z5349 u32 32) u96 96),Z940,Z940⟩,⟨Z1789,(R Z6348 u64 64),Z1789,Z1789⟩,⟨(R u53 Z2807 53),Z6949,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z167 68),Z3884,(R Z7599 u104 104),(R u68 Z167 68)⟩,⟨Z1120,Z5583,Z1120,Z1120⟩,⟨Z2050,(R Z6560 u47 47),Z2050,Z2050⟩,⟨(R u57 Z2955 57),Z7083,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z387,(R (R (R Z4439 u32 32) u96 96) u109 109),(R Z7796 u64 64),Z387⟩,⟨Z1288,(R Z5779 u106 106),Z1288,Z1288⟩,⟨(R (R Z2290 u106 106) u112 112),Z6740,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7220,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4692,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1475,Z6110,Z1475,Z1475⟩,⟨Z2671,(R Z6838 u64 64),Z2671,Z2671⟩,⟨Z3500,(R Z7350 u47 47),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3775,(R Z7480 u47 47),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),Z5407,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),Z6409,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2880 u64 64),(R Z6989 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z4252,(R Z7651 u64 64),(R u65 Z207 65)⟩,⟨Z1155,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1155,Z1155⟩,⟨(R Z2157 u46 46),(R Z6600 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3015 57),Z7126,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4457 u32 32) u96 96),(R Z7832 u64 64),(R Z461 u14 14)⟩,⟨Z1328,(R (R Z5845 u112 112) u126 126),Z1328,Z1328⟩,⟨(R (R Z2453 u79 79) u109 109),Z6762,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),(R Z7256 u64 64),(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z5116 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1509,(R Z6168 u64 64),Z1509,Z1509⟩,⟨Z2698,(R Z6869 u104 104),Z2698,Z2698⟩,⟨Z3574,(R (R Z7385 u47 47) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,Z7512,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1888 53),(R Z6470 u104 104),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2918 57),(R Z7021 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z268 78),Z4312,(R Z7694 u47 47),(R u78 Z268 78)⟩,⟨Z1182,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1182,Z1182⟩,⟨Z2222,(R Z6666 u104 104),Z2222,Z2222⟩,⟨Z3085,Z7174,Z3085,Z3085⟩⟩,⟨⟨Z546,(R Z4566 u106 106),Z546,Z546⟩,⟨Z1358,Z5978,Z1358,Z1358⟩,⟨Z2581,Z6788,Z2581,Z2581⟩,⟨Z3372,(R Z7281 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5215 u91 91) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1571,(R Z6232 u64 64),Z1571,Z1571⟩,⟨(R u53 Z2724 53),Z6905,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3603,Z7414,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3861,Z7567,(R u4 Z149 4)⟩,⟨Z1090,(R (R Z5506 u91 91) u126 126),Z1090,Z1090⟩,⟨Z1984,(R Z6522 u47 47),Z1984,Z1984⟩,⟨(R u121 Z2939 121),Z7053,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4372 u32 32) u96 96),(R Z7747 u64 64),(R u4 Z339 4)⟩,⟨(R Z1230 u96 96),(R (R Z5644 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2241,Z6717,Z2241,Z2241⟩,⟨Z3102,Z7194,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z586 68),(R Z4615 u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1435,(R Z6028 u64 64),Z1435,Z1435⟩,⟨Z2634,(R Z6817 u64 64),Z2634,Z2634⟩,⟨Z3425,(R Z7306 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z889,(R (R Z5290 u109 109) u126 126),Z889,Z889⟩,⟨Z1706,Z6294,Z1706,Z1706⟩,⟨(R u117 Z2750 117),(R Z6929 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3684,Z7435,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R Z7462 u104 104),(R u1 Z11 1)⟩,⟨Z950,Z5368,Z950,Z950⟩,⟨Z1802,Z6361,Z1802,Z1802⟩,⟨(R u53 Z2817 53),(R Z6958 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4138 u32 32) u96 96),(R Z7617 u64 64),(R u68 Z171 68)⟩,⟨Z1125,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1125,Z1125⟩,⟨(R Z2056 u38 38),(R Z6566 u64 64),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u121 Z2981 121),(R Z7094 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4443 u32 32) u96 96) u112 112),(R Z7803 u104 104),(R u1 Z398 1)⟩,⟨Z1302,(R (R Z5789 u109 109) u112 112),Z1302,Z1302⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6745 u47 47),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R Z3237 u47 47),Z7227,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4714 u126 126),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1484,Z6126,Z1484,Z1484⟩,⟨Z2677,(R Z6842 u104 104),Z2677,Z2677⟩,⟨Z3531,Z7360,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R Z7488 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),Z6418,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2896,(R Z6998 u47 47),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4262 u32 32) u96 96),(R Z7664 u47 47),(R u65 Z214 65)⟩,⟨Z1160,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1160,Z1160⟩,⟨Z2189,(R Z6620 u47 47),Z2189,Z2189⟩,⟨(R u121 Z3036 121),(R Z7134 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4463 u32 32) u96 96) u126 126),(R (R Z7840 u47 47) u104 104),(R u78 Z472 78)⟩,⟨Z1335,Z5861,Z1335,Z1335⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6766,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3317,(R Z7262 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u78 Z1532 78),Z6182,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2704,(R Z6877 u64 64),Z2704,Z2704⟩,⟨Z3581,(R (R Z7396 u47 47) u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3828,Z7522,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5459 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z6489 u64 64),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u57 Z2927 57),(R Z7028 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z290 15),(R (R (R Z4319 u32 32) u91 91) u96 96),(R Z7702 u47 47),(R u15 Z290 15)⟩,⟨(R Z1203 u32 32),(R (R (R Z5632 u32 32) u96 96) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2226,(R Z6680 u47 47),Z2226,Z2226⟩,⟨Z3090,Z7179,Z3090,Z3090⟩⟩,⟨⟨(R u4 Z555 4),(R Z4576 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1367,Z5989,Z1367,Z1367⟩,⟨Z2600,Z6796,Z2600,Z2600⟩,⟨Z3378,(R Z7290 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5238 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z6246,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2729 53),(R Z6911 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3635,Z7421,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3868,(R Z7577 u64 64),(R u4 Z155 4)⟩,⟨Z1102,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1102,Z1102⟩,⟨Z2014,(R Z6532 u64 64),Z2014,Z2014⟩,⟨(R u121 Z2943 121),(R Z7067 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4426 u32 32) u96 96),(R Z7760 u47 47),(R u4 Z346 4)⟩,⟨(R Z1234 u96 96),(R (R (R Z5648 u32 32) u96 96) u126 126),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2248,Z6721,Z2248,Z2248⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7199 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4634 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1443 u91 91) u96 96),Z6042,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2648,Z6821,Z2648,Z2648⟩,⟨Z3462,(R Z7317 u47 47),Z3462,Z3462⟩⟩,⟨⟨Z899,(R Z5324 u91 91),Z899,Z899⟩,⟨(R Z1734 u38 38),Z6309,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u53 Z2754 53),Z6933,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3696,(R Z7441 u47 47),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R Z7467 u64 64),(R u1 Z15 1)⟩,⟨(R Z968 u91 91),(R Z5379 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1813,(R Z6378 u104 104),Z1813,Z1813⟩,⟨(R u53 Z2821 53),(R Z6970 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z175,Z4171,(R (R Z7631 u47 47) u64 64),Z175⟩,⟨Z1129,(R (R Z5604 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z6576,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3001 57),Z7107,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4447 u32 32) u96 96),(R Z7811 u64 64),(R u65 Z422 65)⟩,⟨Z1313,(R (R Z5822 u109 109) u112 112),Z1313,Z1313⟩,⟨(R Z2320 u46 46),Z6751,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3256,Z7239,Z3256,Z3256⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4732 u126 126),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1495,Z6138,Z1495,Z1495⟩,⟨Z2681,(R Z6850 u104 104),Z2681,Z2681⟩,⟨Z3539,Z7365,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3792,(R Z7500 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),(R Z6437 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2906 u104 104) u119 119),(R Z7003 u104 104),(R (R Z2906 u104 104) u119 119),(R (R Z2906 u104 104) u119 119)⟩⟩,⟨⟨Z228,(R Z4287 u112 112),(R (R Z7675 u47 47) u104 104),Z228⟩,⟨Z1167,(R (R Z5620 u32 32) u96 96),Z1167,Z1167⟩,⟨(R Z2212 u47 47),(R Z6630 u104 104),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3068,(R Z7142 u47 47),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4467 u32 32) u96 96),(R Z7848 u64 64),(R u15 Z512 15)⟩,⟨Z1339,Z5914,Z1339,Z1339⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6779,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3337,Z7267,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z5124 u32 32) u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1553,Z6202,Z1553,Z1553⟩,⟨Z2713,Z6888,Z2713,Z2713⟩,⟨Z3589,Z7402,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3835,(R Z7530 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1957 102),Z6493,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2931 121),(R Z7036 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z323,(R (R Z4340 u91 91) u109 109),(R Z7721 u104 104),Z323⟩,⟨Z1209,(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126),Z1209,Z1209⟩,⟨Z2233,(R Z6688 u64 64),Z2233,Z2233⟩,⟨Z3094,Z7186,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z563 4),(R Z4586 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1398,Z5998,Z1398,Z1398⟩,⟨Z2607,(R Z6805 u64 64),Z2607,Z2607⟩,⟨Z3412,Z7295,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5242 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z6262,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2736 53),(R Z6916 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3644,Z7425,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3876,(R Z7585 u47 47),(R u68 Z159 68)⟩,⟨Z1107,(R (R Z5517 u32 32) u96 96),Z1107,Z1107⟩,⟨(R (R Z2024 u104 104) u119 119),Z6538,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u57 Z2947 57),Z7071,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4430 u32 32) u96 96) u106 106),Z7771,(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z5652 u32 32) u96 96) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2261,(R Z6730 u64 64),Z2261,Z2261⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7204,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4651 u112 112),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1447,Z6074,Z1447,Z1447⟩,⟨(R Z2661 u119 119),(R Z6826 u47 47),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3472,Z7332,Z3472,Z3472⟩⟩,⟨⟨Z913,(R (R Z5341 u32 32) u96 96),Z913,Z913⟩,⟨(R u102 Z1750 102),Z6318,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u53 Z2760 53),Z6937,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3713,Z7445,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R Z7474 u104 104),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R Z5397 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,(R Z6398 u64 64),Z1818,Z1818⟩,⟨Z2871,(R Z6979 u47 47),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4202 u32 32) u96 96),(R Z7642 u64 64),(R u1 Z182 1)⟩,⟨Z1146,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1146,Z1146⟩,⟨Z2138,Z6584,Z2138,Z2138⟩,⟨(R u57 Z3011 57),(R Z7117 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4453 u32 32) u96 96),(R Z7824 u47 47),(R u65 Z430 65)⟩,⟨Z1319,(R Z5838 u112 112),Z1319,Z1319⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),Z6755,(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,⟨(R Z3261 u119 119),Z7246,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u78 Z695 78),Z5079,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1499,(R Z6158 u47 47),Z1499,Z1499⟩,⟨Z2692,Z6861,Z2692,Z2692⟩,⟨Z3547,(R Z7376 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3799,Z7507,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z6450,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2910 u104 104) u119 119),(R Z7008 u64 64),(R (R Z2910 u104 104) u119 119),(R (R Z2910 u104 104) u119 119)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4296,(R (R Z7686 u47 47) u64 64),(R (R Z254 u14 14) u38 38)⟩,⟨(R Z1178 u119 119),(R (R Z5624 u32 32) u96 96),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z2217,(R Z6652 u64 64),Z2217,Z2217⟩,⟨(R Z3075 u64 64),(R Z7164 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4524 u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1346,Z5964,Z1346,Z1346⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6784,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3353,(R Z7275 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z5185 u126 126),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u15 Z1567 15),Z6214,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2717,(R Z6900 u64 64),Z2717,Z2717⟩,⟨Z3595,Z7409,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3854,(R Z7549 u47 47),(R u4 Z144 4)⟩,⟨Z1070,(R Z5494 u91 91),Z1070,Z1070⟩,⟨(R u102 Z1969 102),Z6506,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2935 121),(R Z7047 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4368 u91 91),(R (R Z7731 u47 47) u64 64),(R Z332 u79 79)⟩,⟨Z1218,(R (R Z5640 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2237,(R Z6712 u64 64),Z2237,Z2237⟩,⟨Z3098,Z7190,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z577 68),Z4599,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1415 u32 32),(R Z6018 u47 47),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2611,Z6809,Z2611,Z2611⟩,⟨Z3418,(R Z7301 u104 104),Z3418,Z3418⟩⟩,⟨⟨Z882,(R (R Z5246 u32 32) u96 96),Z882,Z882⟩,⟨(R u65 Z1694 65),(R Z6284 u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2741 117),Z6923,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3651,(R Z7431 u47 47),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,(R Z7594 u47 47),(R u68 Z163 68)⟩,⟨Z1116,Z5539,Z1116,Z1116⟩,⟨(R Z2029 u119 119),(R Z6546 u104 104),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u57 Z2951 57),Z7077,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4434 u32 32) u96 96),Z7789,(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),(R (R Z5773 u106 106) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2268,Z6735,Z2268,Z2268⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7209 u104 104),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4672 u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1471,Z6094,Z1471,Z1471⟩,⟨Z2666,Z6832,Z2666,Z2666⟩,⟨Z3493,(R Z7340 u47 47),Z3493,Z3493⟩⟩,⟨⟨Z917,(R (R (R Z5345 u32 32) u96 96) u112 112),Z917,Z917⟩,⟨Z1773,(R Z6338 u47 47),Z1773,Z1773⟩,⟨(R u117 Z2783 117),(R Z6943 u47 47),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3721,(R Z7452 u64 64),Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33796 ok33796)
