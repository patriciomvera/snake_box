import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s41608 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 2023543) (lf 8117306065240637866006) (lf 286725)) (node (lf 52228882915343) (lf 11677319175) (lf 52228882915343) (lf 52228882915343)) (node (lf 1531963) (lf 9150566947541339553850) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 124807321206846) (lf 1777753) (lf 1777753))) (node (node (lf 1812045835) (lf 3211529) (lf 6494001599448057430048) (lf 1812045835)) (node (lf 1026913085091496068) (lf 12214255644) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 105015844192430) (lf 125358956118106) (lf 105015844192430) (lf 105015844192430)) (node (lf 123160135155916) (lf 7969714092754625363980) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 5570207763) (lf 3473717) (lf 7231952435987167510576) (lf 5570207763)) (node (lf 59926403915789) (lf 7600977379558972555294) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973286983) (lf 1022424877485293588) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777063) (lf 7969669057857863204878) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12416458905) (lf 3457383) (lf 12416458905) (lf 12416458905)) (node (lf 11879686289) (lf 11677630510) (lf 11879686289) (lf 11879686289)) (node (lf 131405532684431) (lf 828752499644497956) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484325) (lf 6936696429023057936404) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 1335435) (lf 66528440164409) (lf 855766398881218582) (lf 1335435)) (node (lf 105014032031887) (lf 13691297868) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 13690896460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904298930329) (lf 5534662810227242549260) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 42334217707533) (lf 3277077) (lf 7231952427191074488352) (lf 42334217707533)) (node (lf 127005875364007) (lf 13825064988) (lf 127005875364007) (lf 127005875364007)) (node (lf 499761) (lf 666609717308719116) (lf 499761) (lf 499761)) (node (lf 1843297) (lf 8117360102938608271372) (lf 1843297) (lf 1843297))) (node (node (lf 46731190542357) (lf 3375425) (lf 7231970454783723536440) (lf 46731190542357)) (node (lf 103915460010125) (lf 8043744273325080887326) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 1022424877619511318) (lf 5302231115) (lf 5302231115)) (node (lf 13282196222757233557544) (lf 7969714093854136991758) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 120409073901723) (lf 3375481) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661720085) (lf 1135009369000722484) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008919579920498832) (lf 1130524463889874982) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16040927409) (lf 6936768486617095995412) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 188423) (lf 9187586568371679461560) (lf 720660609083113498) (lf 188423)) (node (lf 6509830169) (lf 1026943867054456837) (lf 6509830169) (lf 6509830169)) (node (lf 4094074909) (lf 119860592590926) (lf 4094074909) (lf 4094074909)) (node (lf 120410684874907) (lf 6936642381429482881036) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 81605370723237347941498886) (lf 3178785) (lf 855771896439357472) (lf 81605370723237347941498886)) (node (lf 7046897705) (lf 1035951066443415580) (lf 7046897705) (lf 7046897705)) (node (lf 1613893) (lf 124803965763596) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 8560136003903971360780) (lf 1859683) (lf 1859683))) (node (node (lf 100615582834835) (lf 3473749) (lf 7231979464182001549372) (lf 100615582834835)) (node (lf 34637770711055) (lf 981879282806980652) (lf 34637770711055) (lf 34637770711055)) (node (lf 42336231399437) (lf 1130506870898262042) (lf 42336231399437) (lf 42336231399437)) (node (lf 893027) (lf 7010609502809062080526) (lf 893027) (lf 893027))) (node (node (lf 33537051025421) (lf 95666437472284) (lf 33537051025421) (lf 33537051025421)) (node (lf 101717107957911) (lf 1135030259721961524) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133264076821) (lf 124806381682736) (lf 51133264076821) (lf 51133264076821)) (node (lf 111830139851395718072385586) (lf 846758100114833428) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1253511) (lf 1139548161054703804) (lf 8117423161029972967450) (lf 1253511)) (node (lf 11476983971) (lf 10603446300) (lf 11476983971) (lf 11476983971)) (node (lf 1564735) (lf 15435874388) (lf 1564735) (lf 1564735)) (node (lf 68725718605853) (lf 675616916227932172) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 2214731789) (lf 3375405) (lf 8117396144929766834212) (lf 2214731789)) (node (lf 3959775243) (lf 819741997224329246) (lf 3959775243) (lf 3959775243)) (node (lf 1026932878649892996) (lf 1130524462279262222) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108474179749) (lf 5682263785514463297550) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 2214797335) (lf 3490139) (lf 882809986878046270) (lf 2214797335)) (node (lf 8781505959783715651750) (lf 119858310889516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906480269) (lf 1130506871300915232) (lf 15906480269) (lf 15906480269)) (node (lf 1859787) (lf 7969669061156398088212) (lf 1859787) (lf 1859787))) (node (node (lf 85837127663781805736230924) (lf 774706006386376734) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9076653868811560468630) (lf 119858981978166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641372183) (lf 124806918553656) (lf 52232641372183) (lf 52232641372183)) (node (lf 9224480056518695862450) (lf 6936669408524805292054) (lf 9224480056518695862450) (lf 9224480056518695862450))))) (node (node (node (node (lf 286739) (lf 7986798679) (lf 6936804516513626652694) (lf 286739)) (node (lf 52231030431767) (lf 138547525812276) (lf 52231030431767) (lf 52231030431767)) (node (lf 94905178115550791936065562) (lf 123157785346106) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769431) (lf 1022435875822960708) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 10403029131) (lf 3178765) (lf 8117315077937450762272) (lf 10403029131)) (node (lf 56628003266595) (lf 1008908577555300380) (lf 56628003266595) (lf 56628003266595)) (node (lf 4228358201) (lf 125359358771296) (lf 4228358201) (lf 4228358201)) (node (lf 138553499295948) (lf 6936714439023520940044) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 12013707411) (lf 3408183) (lf 8560118009296671146032) (lf 12013707411)) (node (lf 97318390292645) (lf 9298077834343338311710) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047159881) (lf 1022438071625023508) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394310) (lf 5903651735997144842254) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1269787) (lf 3457387) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 8412724199592309817390) (lf 3959857203) (lf 3959857203)) (node (lf 13893214353) (lf 1130511269615927332) (lf 13893214353) (lf 13893214353)) (node (lf 16980484269) (lf 7969714097152671875092) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 1597603) (lf 66527500640313) (lf 972859989193064470) (lf 1597603)) (node (lf 855771900802187414) (lf 1008919575289135182) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1548349) (lf 117661435084876) (lf 1548349) (lf 1548349)) (node (lf 1117012018962432152) (lf 6493893502061884063756) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 81000834017446539126980612) (lf 3227927) (lf 828750298675085344) (lf 81000834017446539126980612)) (node (lf 8486322024707362447494) (lf 126450682986524) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 466977) (lf 1022405085738827788) (lf 466977) (lf 466977)) (node (lf 6510338137) (lf 7231952416195958210572) (lf 6510338137) (lf 6510338137))) (node (node (lf 83418980732527781374738436) (lf 3162439) (lf 7231979461982978293816) (lf 83418980732527781374738436)) (node (lf 6936768500368374268044) (lf 9150566932148176764958) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893214411) (lf 137998776385558) (lf 13893214411) (lf 13893214411)) (node (lf 15638257865) (lf 6936714440123032567822) (lf 15638257865) (lf 15638257865))) (node (node (lf 981871590588432522) (lf 3539321) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 93091568025196665124454420) (lf 1117005965339246644) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5704933443) (lf 1022418282294476848) (lf 5704933443) (lf 5704933443)) (node (lf 1941681) (lf 6936804515414115024916) (lf 1941681) (lf 1941681)))) (node (node (node (lf 1237127) (lf 1024123) (lf 6936768489915630878746) (lf 1237127)) (node (lf 123705863954577) (lf 15301910628) (lf 123705863954577) (lf 123705863954577)) (node (lf 8389107741) (lf 136353267253326) (lf 8389107741) (lf 8389107741)) (node (lf 9224362949183415074970) (lf 7969660049559096819724) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 113810124955787) (lf 3359011) (lf 891800693458386976) (lf 113810124955787)) (node (lf 15637749927) (lf 1117018059967332380) (lf 15637749927) (lf 15637749927)) (node (lf 55531042021443) (lf 1130488178395004942) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876195) (lf 855760901323079692) (lf 1876195) (lf 1876195))) (node (node (lf 118209782161559) (lf 3408215) (lf 8560145037491505184828) (lf 118209782161559)) (node (lf 105015240155307) (lf 100067101294636) (lf 105015240155307) (lf 105015240155307)) (node (lf 12249124504285601153036) (lf 1022438072027676698) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 811051) (lf 7969849201842958352398) (lf 811051) (lf 811051))) (node (node (lf 33537319477269) (lf 102263507337244) (lf 33537319477269) (lf 33537319477269)) (node (lf 101717107859607) (lf 15435874356) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 1022420481854636088) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007251) (lf 8117423157731438084116) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1253509) (lf 1024121) (lf 891797394923503642) (lf 1253509)) (node (lf 55528894275619) (lf 1135001672419213340) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228309039) (lf 119861129461846) (lf 4228309039) (lf 4228309039)) (node (lf 68725987057741) (lf 6789095450437302304780) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 10805715087) (lf 3506477) (lf 855774095462613028) (lf 10805715087)) (node (lf 11611234443) (lf 1026907583170379806) (lf 11611234443) (lf 11611234443)) (node (lf 98530627489893313900199942) (lf 1022401787740766228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 6789068429939049660430) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 3825410069) (lf 3375457) (lf 990896377935134782) (lf 3825410069)) (node (lf 8781505959233624260750) (lf 126455380754476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1695823) (lf 1130511269347491872) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 6493947549655459119124) (lf 1663147) (lf 1663147))) (node (node (lf 34636831121435) (lf 86870478979102) (lf 34636831121435) (lf 34636831121435)) (node (lf 8120639543) (lf 9298276005921082507318) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748119) (lf 1022421581634715708) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131093) (lf 693636812295585814) (lf 8121131093) (lf 8121131093))))) (node (node (node (node (lf 1204357) (lf 16712130775) (lf 828744801116946454) (lf 1204357)) (node (lf 88521357615255) (lf 1008906381149601846) (lf 88521357615255) (lf 88521357615255)) (node (lf 105016045559963) (lf 136351925076026) (lf 105016045559963) (lf 105016045559963)) (node (lf 103972048137830297584074776) (lf 124807858077766) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 11476787339) (lf 3293453) (lf 6936768493214165762080) (lf 11476787339)) (node (lf 88859811120685952419553286) (lf 963882476215304220) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 516153) (lf 9150621013826612281444) (lf 516153) (lf 516153)) (node (lf 53332690001999) (lf 6936723446222775697420) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 14161207443) (lf 3309881) (lf 8117423173124600873008) (lf 14161207443)) (node (lf 95119232770189) (lf 8043708244528061857822) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012103) (lf 1022405086409916438) (lf 15638012103) (lf 15638012103)) (node (lf 9076870067985174806694) (lf 8117261024846317568014) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 50031738740763) (lf 3482023) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388627) (lf 136351119769646) (lf 12282388627) (lf 12282388627)) (node (lf 15101190289) (lf 1022418281623388198) (lf 15101190289) (lf 15101190289)) (node (lf 7449731119) (lf 7010501419716539875348) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 172037) (lf 136905775325369) (lf 6051252716781923729434) (lf 172037)) (node (lf 1318945) (lf 688133) (lf 1318945) (lf 1318945)) (node (lf 8389107771) (lf 9298167931624653324364) (lf 8389107771) (lf 8389107771)) (node (lf 52233044189211) (lf 8117206980551277395980) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 774698310208405636) (lf 3244315) (lf 7969840204539308245024) (lf 774698310208405636)) (node (lf 3288670247) (lf 1008923970718318620) (lf 3288670247) (lf 3288670247)) (node (lf 5570650179) (lf 1022418279878557708) (lf 5570650179) (lf 5570650179)) (node (lf 6510321697) (lf 828739303558807564) (lf 6510321697) (lf 6510321697))) (node (node (lf 83572884127876) (lf 3457357) (lf 7969876246530466807864) (lf 83572884127876)) (node (lf 8707709974640019669132) (lf 123155906297886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198019) (lf 1022407285701640218) (lf 13893198019) (lf 13893198019)) (node (lf 15638241481) (lf 8117315068041846112270) (lf 15638241481) (lf 15638241481))) (node (node (lf 8043618172539877081226) (lf 3391869) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638441930775) (lf 136347495596084) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134467) (lf 1022421580829409328) (lf 14430134467) (lf 14430134467)) (node (lf 958547) (lf 7969822183543728963604) (lf 958547) (lf 958547)))) (node (node (node (lf 598021) (lf 2056411) (lf 7010591495007622332442) (lf 598021)) (node (lf 1008894837821472912) (lf 15436144742) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 68723570745373) (lf 1117012562409111636) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555817037) (lf 5682272791614206427148) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 7600770206283894702214) (lf 3227941) (lf 8560280130087163756576) (lf 7600770206283894702214)) (node (lf 12416589993) (lf 16912449564) (lf 12416589993) (lf 12416589993)) (node (lf 97926090784102505085681668) (lf 1130500273023090702) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 891789698342109196) (lf 1876069) (lf 1876069))) (node (node (lf 118209782210711) (lf 3211609) (lf 7969885255928744820796) (lf 118209782210711)) (node (lf 105015240155279) (lf 112161729380396) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832738507) (lf 1022407286104293408) (lf 14832738507) (lf 14832738507)) (node (lf 1941731) (lf 972855591146553358) (lf 1941731) (lf 1941731))) (node (node (lf 51131384602653) (lf 9060384796) (lf 51131384602653) (lf 51131384602653)) (node (lf 100617327796375) (lf 112162400469046) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400518164) (lf 1130507972423172152) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023635) (lf 8117459186528457113620) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1384593) (lf 3195139) (lf 8560280126788628873242) (lf 1384593)) (node (lf 88255274378863047984037892) (lf 102258474123292) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576148511) (lf 125358687682646) (lf 34638576148511) (lf 34638576148511)) (node (lf 51132995575837) (lf 8117261023746805940236) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 11879456909) (lf 3457327) (lf 8560118003799113007142) (lf 11879456909)) (node (lf 12550758563) (lf 9150404802561591132190) (lf 12550758563) (lf 12550758563)) (node (lf 127008023044291) (lf 1022408384810631188) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 666610816484802574) (lf 1892455) (lf 1892455))) (node (node (lf 5973155865) (lf 3375461) (lf 990900775981645894) (lf 5973155865)) (node (lf 3288719377) (lf 11677368366) (lf 3288719377) (lf 3288719377)) (node (lf 12322920488879339945998) (lf 1022438072430329888) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7315693613) (lf 7231817312605183361044) (lf 7315693613) (lf 7315693613))) (node (node (lf 52229017165847) (lf 94566925893676) (lf 52229017165847) (lf 52229017165847)) (node (lf 136901614297257) (lf 112162668904506) (lf 136901614297257) (lf 136901614297257)) (node (lf 118211661586583) (lf 1022435875286089788) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 7010483406417541988374) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 1204359) (lf 16577650871) (lf 8117414151631694954518) (lf 1204359)) (node (lf 105014166282391) (lf 1135009369739460666) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015911276699) (lf 981896874993287244) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509721) (lf 1044959922616074328) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 7453250302387237781643) (lf 3260687) (lf 792721501656055840) (lf 7453250302387237781643)) (node (lf 127005875314855) (lf 1117004865827602460) (lf 127005875314855) (lf 127005875314855)) (node (lf 4094107697) (lf 136354877866086) (lf 4094107697) (lf 4094107697)) (node (lf 52232909938719) (lf 6789194529629104635916) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1220629) (lf 3473723) (lf 8117540266714912718896) (lf 1220629)) (node (lf 130304007577765) (lf 1026907583170641950) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777865) (lf 1130500273559961622) (lf 1777865) (lf 1777865)) (node (lf 57731273498665) (lf 6493974567954688507918) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 102815008776339) (lf 3473779) (lf 102815008776339) (lf 102815008776339)) (node (lf 29140480991253) (lf 981884780365135924) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101173905) (lf 1022424878693253158) (lf 15101173905) (lf 15101173905)) (node (lf 16040911055) (lf 6494001592850987663380) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1220741) (lf 136904835801273) (lf 7010483408616565243930) (lf 1220741)) (node (lf 6509830175) (lf 14362386518) (lf 6509830175) (lf 6509830175)) (node (lf 33539064438813) (lf 136353133035596) (lf 33539064438813) (lf 33539064438813)) (node (lf 104576584816600607743361050) (lf 5903624713299868942348) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1171471) (lf 3490077) (lf 7231979448788838760480) (lf 1171471)) (node (lf 3825541157) (lf 1117012562409111580) (lf 3825541157) (lf 3825541157)) (node (lf 13624729795) (lf 1130511268005314572) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 7305757406889440149516) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 47832447049751) (lf 3490127) (lf 972878680890736696) (lf 47832447049751)) (node (lf 26941189316623) (lf 136350046027806) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698504331) (lf 828747000475746330) (lf 14698504331) (lf 14698504331)) (node (lf 16712016073) (lf 7010591488410552565774) (lf 16712016073) (lf 16712016073))) (node (node (lf 51129505521691) (lf 3506557) (lf 51129505521691) (lf 51129505521691)) (node (lf 65425170161703) (lf 1117012562409111604) (lf 65425170161703) (lf 65425170161703)) (node (lf 981902380672499858) (lf 1130512369932877872) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974899) (lf 7010609506107596963860) (lf 974899) (lf 974899)))) (node (node (node (lf 598057) (lf 139104664527069) (lf 7010609509406131847194) (lf 598057)) (node (lf 87650737709102135901454371) (lf 16912539772) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 16912982202) (lf 1135030259721961556) (lf 16912982202) (lf 16912982202)) (node (lf 68725718605909) (lf 6936651388628737638412) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1187857) (lf 3162407) (lf 8560036937906308562980) (lf 1187857)) (node (lf 3154485291) (lf 9297933719155262193694) (lf 3154485291) (lf 3154485291)) (node (lf 918844288368394372) (lf 1022424877082640398) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280612) (lf 990868890144440332) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7896026205551489900678) (lf 3359067) (lf 972880879913992252) (lf 7896026205551489900678)) (node (lf 105015105904783) (lf 11543412780) (lf 105015105904783) (lf 105015105904783)) (node (lf 15906480325) (lf 828750299010629664) (lf 15906480325) (lf 15906480325)) (node (lf 1958115) (lf 6789077440436839301140) (lf 1958115) (lf 1958115))) (node (node (lf 51131384569869) (lf 126452763508764) (lf 51131384569869) (lf 51131384569869)) (node (lf 9076653869361651925158) (lf 12214501430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317923927) (lf 1022435875017654328) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056371) (lf 990873288190951444) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1646761) (lf 3514795) (lf 6936714450018637217824) (lf 1646761)) (node (lf 125905692565667) (lf 125351036878876) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015911309471) (lf 138552827412566) (lf 105015911309471) (lf 105015911309471)) (node (lf 139103322218715) (lf 6789122472035066576908) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 1450129) (lf 3309873) (lf 855775194974240806) (lf 1450129)) (node (lf 24741897609229) (lf 8264979101420431556638) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 1022418280415428628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 6493929531958414721038) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14563877015) (lf 3539301) (lf 14563877015) (lf 14563877015)) (node (lf 11879702701) (lf 102266258800686) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 1044959918857977888) (lf 16040714439) (lf 16040714439)) (node (lf 1941733) (lf 8559982885914686996500) (lf 1941733) (lf 1941733))) (node (node (lf 17044242358287) (lf 819750798753185838) (lf 17044242358287) (lf 17044242358287)) (node (lf 136351858475160) (lf 8265105217603160948794) (lf 136351858475160) (lf 136351858475160)) (node (lf 1108004270019068054) (lf 1044959920737026108) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980582645) (lf 8117288050842128351254) (lf 16980582645) (lf 16980582645)))))) (node (node (node (node (node (lf 155659) (lf 8121147495) (lf 7305658333195195957270) (lf 155659)) (node (lf 52231030431771) (lf 11678048302) (lf 52231030431771) (lf 52231030431771)) (node (lf 94905178124558541550665770) (lf 119859250413626) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348821) (lf 138001460740158) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 1812062219) (lf 3227913) (lf 6789149504627947126816) (lf 1812062219)) (node (lf 1026915284114751620) (lf 918836583665713180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 105015844192414) (lf 126458467762266) (lf 105015844192414) (lf 105015844192414)) (node (lf 138553499295962) (lf 8117288045344570212364) (lf 138553499295962) (lf 138553499295962))) (node (node (lf 1812127763) (lf 3506485) (lf 7969822198936891752496) (lf 1812127763)) (node (lf 90673421238059478307651620) (lf 918821191039942686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028807) (lf 1130511268542185492) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288167) (lf 8117243010447808053262) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14563942553) (lf 3539303) (lf 14563942553) (lf 14563942553)) (node (lf 797232803100295312) (lf 8265105211006091182126) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071970524325265550) (lf 1022420480512458788) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 15906676941) (lf 7010483405318030360596) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1597579) (lf 8121032793) (lf 8117450180428713984022) (lf 1597579)) (node (lf 105014031999119) (lf 13690830855) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150619963546) (lf 8265105227498765598796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117015867454570696) (lf 5682236762817187397644) (lf 1117015867454570696) (lf 1117015867454570696))) (node (node (lf 42334217805837) (lf 3293461) (lf 7305739403486046912544) (lf 42334217805837)) (node (lf 6715398561535624495238) (lf 119852807913500) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 499745) (lf 1022398488668962828) (lf 499745) (lf 499745)) (node (lf 53332690051161) (lf 792710506539778060) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 46732801155093) (lf 3547567) (lf 7969840217733447778360) (lf 46732801155093)) (node (lf 130304812884133) (lf 9150548917749667250206) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107537483) (lf 1130512368188047382) (lf 6107537483) (lf 6107537483)) (node (lf 15638257893) (lf 8117288046444081840142) (lf 15638257893) (lf 15638257893))) (node (node (lf 120409073868947) (lf 3408249) (lf 120409073868947) (lf 120409073868947)) (node (lf 64324987297813) (lf 12482723892) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 124805710594086) (lf 1728595) (lf 1728595)) (node (lf 1958065) (lf 7010555462912068419604) (lf 1958065) (lf 1958065)))) (node (node (node (lf 319495) (lf 1121531562716496056) (lf 8117306067439661121562) (lf 319495)) (node (lf 6509830161) (lf 1026943867054456839) (lf 6509830161) (lf 6509830161)) (node (lf 8389107765) (lf 123159127523406) (lf 8389107765) (lf 8389107765)) (node (lf 1126020867820241098) (lf 7010429357724455305228) (lf 1126020867820241098) (lf 1126020867820241098))) (node (node (lf 96217938927759) (lf 3211553) (lf 8560145022098342395936) (lf 96217938927759)) (node (lf 11342766245) (lf 1135030259721961500) (lf 11342766245) (lf 11342766245)) (node (lf 42336097181763) (lf 137998105296908) (lf 42336097181763) (lf 42336097181763)) (node (lf 827491) (lf 7231979437793722482700) (lf 827491) (lf 827491))) (node (node (lf 118207768879251) (lf 3490133) (lf 7969849227131725791292) (lf 118207768879251)) (node (lf 91277957943850287122169894) (lf 1008900880973856812) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132458688525) (lf 1022421579353014298) (lf 51132458688525) (lf 51132458688525)) (node (lf 893003) (lf 8117414147233648443406) (lf 893003) (lf 893003))) (node (node (lf 51129237069837) (lf 95666571690012) (lf 51129237069837) (lf 51129237069837)) (node (lf 105015777091751) (lf 15033172020) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 138000521216048) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 8560136008302017871892) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1384583) (lf 1139548161054572732) (lf 855768597904474138) (lf 1384583)) (node (lf 12013887651) (lf 94561490010140) (lf 12013887651) (lf 12013887651)) (node (lf 4228341815) (lf 16643981396) (lf 4228341815) (lf 4228341815)) (node (lf 53332555767885) (lf 8559964867118130970636) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 3288473613) (lf 3391789) (lf 7010609514903689986084) (lf 3288473613)) (node (lf 11745468587) (lf 837756396002246686) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 137998239514638) (lf 1630279) (lf 1630279)) (node (lf 130307497435301) (lf 5903624714399380570126) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 3825410071) (lf 3539291) (lf 891817186132803646) (lf 3825410071)) (node (lf 8781442908838841073806) (lf 9298167914032467279916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793800333) (lf 1022421579755667488) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859755) (lf 8117243013746342936596) (lf 1859755) (lf 1859755))) (node (node (lf 1302559) (lf 783713205641134110) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 123157516910646) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 138001058086968) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 7010456384819777716246) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 548883) (lf 7986798647) (lf 7010591492808599076886) (lf 548883)) (node (lf 52231030431759) (lf 1089588) (lf 52231030431759) (lf 52231030431759)) (node (lf 94905178124557991190806554) (lf 9150611983537613340730) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769429) (lf 124807723860036) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 11476770955) (lf 3195149) (lf 747685505382268960) (lf 11476770955)) (node (lf 56628540203047) (lf 1116994970222805020) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228358193) (lf 126458870415456) (lf 4228358193) (lf 4228358193)) (node (lf 53332690034775) (lf 7010501415318493364236) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 14161191059) (lf 3424567) (lf 8117414165925346115632) (lf 14161191059)) (node (lf 103915728511147) (lf 112160789856286) (lf 103915728511147) (lf 103915728511147)) (node (lf 13490512069) (lf 124804502634516) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394278) (lf 6789095451536813932558) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 32437673631771) (lf 3506539) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959873587) (lf 123156980039726) (lf 3959873587) (lf 3959873587)) (node (lf 15101190345) (lf 1022435873675477028) (lf 15101190345) (lf 15101190345)) (node (lf 15906480301) (lf 8117288049742616723476) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 7158066364012550996100) (lf 113643491687329514818043960) (lf 990874387702579222) (lf 7158066364012550996100)) (node (lf 855771900802187406) (lf 13825515598) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4094124085) (lf 8265123241897275113548) (lf 4094124085) (lf 4094124085)) (node (lf 1117015867454455960) (lf 6789041407241773760524) (lf 1117015867454455960) (lf 1117015867454455960))) (node (node (lf 81000834017453136398098436) (lf 3277079) (lf 8560118000500578123808) (lf 81000834017453136398098436)) (node (lf 8486322024707295297670) (lf 136347495596060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 401441) (lf 1022407284762116108) (lf 401441) (lf 401441)) (node (lf 53332690018337) (lf 7305739392490930634764) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 83418980840614172431630340) (lf 3260743) (lf 7969849224932702535736) (lf 83418980840614172431630340)) (node (lf 8707709976289488486564) (lf 9298140884738121613342) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980291) (lf 1044959918186889238) (lf 13758980291) (lf 13758980291)) (node (lf 15638257833) (lf 7010501416418004992014) (lf 15638257833) (lf 15638257833))) (node (node (lf 981886983952621714) (lf 3187075) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93091568025198314593222676) (lf 13825065012) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5704933395) (lf 1130504673351368752) (lf 5704933395) (lf 5704933395)) (node (lf 1908913) (lf 7010591491709087449108) (lf 1908913) (lf 1908913)))) (node (node (node (lf 1368199) (lf 1007707) (lf 8117360110635189665818) (lf 1368199)) (node (lf 88521290481808) (lf 15301927012) (lf 88521290481808) (lf 88521290481808)) (node (lf 33538661785629) (lf 138552290541646) (lf 33538661785629) (lf 33538661785629)) (node (lf 1126020317460381850) (lf 8117234002149041668108) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 113811198697611) (lf 3424547) (lf 8117540257918819696672) (lf 113811198697611)) (node (lf 11879653541) (lf 15301640220) (lf 11879653541) (lf 11879653541)) (node (lf 46734412161093) (lf 1022405085873045518) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892579) (lf 8560145011103226118156) (lf 1892579) (lf 1892579))) (node (node (lf 100615985488019) (lf 3424599) (lf 7305793462074738245692) (lf 100615985488019)) (node (lf 97318524510351) (lf 8264979109117012951084) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939107644646129676) (lf 1130524463084568602) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 614443) (lf 8117423154432903200782) (lf 614443) (lf 614443))) (node (node (lf 51129505521685) (lf 102263641554972) (lf 51129505521685) (lf 51129505521685)) (node (lf 135802102669463) (lf 16643981364) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632852) (lf 846777893270290488) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007219) (lf 855765299369590804) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1384581) (lf 1024097) (lf 8117540254620284813338) (lf 1384581)) (node (lf 55528894308389) (lf 11543085084) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228309023) (lf 8412724221582542372950) (lf 4228309023) (lf 4228309023)) (node (lf 53332555702301) (lf 6936669403027247153164) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 11879456911) (lf 3522861) (lf 990882084283973668) (lf 11879456911)) (node (lf 11745452195) (lf 1116979577059967006) (lf 11745452195) (lf 11745452195)) (node (lf 127008023060679) (lf 1022405086275698708) (lf 127008023060679) (lf 127008023060679)) (node (lf 8707908163813707907236) (lf 6936642382528994508814) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5972893717) (lf 3408225) (lf 1044939574134685758) (lf 5972893717)) (node (lf 1450033) (lf 136350985551916) (lf 1450033) (lf 1450033)) (node (lf 52232104501263) (lf 1130512368859136032) (lf 52232104501263) (lf 52232104501263)) (node (lf 9224444023323630321834) (lf 6789095454835348815892) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 52229017165851) (lf 1008893187010068510) (lf 52229017165851) (lf 52229017165851)) (node (lf 3825639465) (lf 136351656640566) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415303) (lf 1130507972691607612) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131061) (lf 6493974572352735019030) (lf 8121131061) (lf 8121131061))))) (node (node (node (node (lf 1335429) (lf 16712130743) (lf 7010609507207108591638) (lf 1335429)) (node (lf 88521357615247) (lf 1135007170716205110) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399648939) (lf 138550948364346) (lf 103916399648939) (lf 103916399648939)) (node (lf 103972048137830297449857048) (lf 1044959921408114758) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 13624270987) (lf 3326221) (lf 7010555469509138186272) (lf 13624270987)) (node (lf 96218610196643) (lf 981896874993221660) (lf 96218610196643) (lf 96218610196643)) (node (lf 4228259873) (lf 126459138850916) (lf 4228259873) (lf 4228259873)) (node (lf 53332690001951) (lf 7010510422517748121612) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 12013756563) (lf 3359035) (lf 855780692532379696) (lf 12013756563)) (node (lf 103915460059277) (lf 113260301500446) (lf 103915460059277) (lf 103915460059277)) (node (lf 1646789) (lf 1022408384944848918) (lf 1646789) (lf 1646789)) (node (lf 1908841) (lf 693632414249074702) (lf 1908841) (lf 1908841))) (node (node (lf 50031738707987) (lf 3359091) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824099) (lf 138550143057966) (lf 12550824099) (lf 12550824099)) (node (lf 1695889) (lf 1022420480646676518) (lf 1695889) (lf 1695889)) (node (lf 1958119) (lf 7231862348601457147924) (lf 1958119) (lf 1958119)))) (node (node (node (lf 303109) (lf 136905641238745) (lf 6493974574551758274586) (lf 303109)) (node (lf 18144022470673) (lf 1089620) (lf 18144022470673) (lf 18144022470673)) (node (lf 33539064504365) (lf 123158993305676) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357961290) (lf 639588119208902668) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 918813498284261508) (lf 3375389) (lf 8117414157129253093408) (lf 918813498284261508)) (node (lf 3825541159) (lf 1135024762163740700) (lf 3825541159) (lf 3825541159)) (node (lf 13356277955) (lf 1022420478901846028) (lf 13356277955) (lf 13356277955)) (node (lf 6510288929) (lf 8560117989505461846028) (lf 6510288929) (lf 6510288929))) (node (node (lf 10000416900) (lf 3490125) (lf 8117450199120411656248) (lf 10000416900)) (node (lf 8707709976289488437388) (lf 9150611968144450551838) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698537163) (lf 1022408385213284378) (lf 14698537163) (lf 14698537163)) (node (lf 15638241449) (lf 8117360104038119899150) (lf 15638241449) (lf 15638241449))) (node (node (lf 18143888236565) (lf 3416479) (lf 18143888236565) (lf 18143888236565)) (node (lf 65425170178103) (lf 688180) (lf 65425170178103) (lf 65425170178103)) (node (lf 14430134419) (lf 1130507971886301232) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 8117396136133673811988) (lf 958515) (lf 958515)))) (node (node (node (lf 598033) (lf 2056379) (lf 7969822186842263846938) (lf 598033)) (node (lf 123156108083344) (lf 16644087928) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021037) (lf 1135026961187029076) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725987057755) (lf 5903633720499123699724) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 7600842263877932630150) (lf 3260709) (lf 1044923081460269088) (lf 7600842263877932630150)) (node (lf 15637815465) (lf 774706000816341022) (lf 15637815465) (lf 15637815465)) (node (lf 97926681079912863791333380) (lf 1022418280012775438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930430971941) (lf 8117540246923703418892) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 6715326495144419672198) (lf 3227993) (lf 8117459208518689669180) (lf 6715326495144419672198)) (node (lf 131404458762415) (lf 113261241024556) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758980237) (lf 1022408385615937568) (lf 13758980237) (lf 13758980237)) (node (lf 2056429) (lf 990869989656068110) (lf 2056429) (lf 2056429))) (node (node (lf 33537050976269) (lf 123154362794012) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015642742935) (lf 9150512902146787754038) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1022424879901212728) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 891794096388620308) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1646737) (lf 3227907) (lf 6125057710773940551712) (lf 1646737)) (node (lf 88255274414894044227608580) (lf 112155286732828) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 34638576082975) (lf 9150621006130030886998) (lf 34638576082975) (lf 34638576082975)) (node (lf 68725718556701) (lf 693631314737446924) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 1187981) (lf 3522863) (lf 7231970444888118886438) (lf 1187981)) (node (lf 12550758539) (lf 9297978755151535980574) (lf 12550758539) (lf 12550758539)) (node (lf 127008023109831) (lf 1022413882368851988) (lf 127008023109831) (lf 127008023109831)) (node (lf 65428391796839) (lf 5682272792713718054926) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 10268893333) (lf 3424613) (lf 990910671586295896) (lf 10268893333)) (node (lf 11215841098488869093392) (lf 8264961095818015064110) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100949364644899552838074382) (lf 1130524463487221792) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389501005) (lf 7969687075554907602964) (lf 8389501005) (lf 8389501005))) (node (node (lf 34636831121423) (lf 94566926155820) (lf 34636831121423) (lf 34636831121423)) (node (lf 136901614297241) (lf 113262180548666) (lf 136901614297241) (lf 136901614297241)) (node (lf 135804116066455) (lf 1022438074309378108) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564565) (lf 7231844335302459260950) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 1335431) (lf 2039929) (lf 846759199626461206) (lf 1335431)) (node (lf 105014166282383) (lf 12483338298) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911211163) (lf 1008918473160163404) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762043081) (lf 138003474006108) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 1155085) (lf 3293455) (lf 8560081971703559094304) (lf 1155085)) (node (lf 100617059360931) (lf 1135019264605519900) (lf 100617059360931) (lf 100617059360931)) (node (lf 4094107681) (lf 138553901154406) (lf 4094107681) (lf 4094107681)) (node (lf 52232909873183) (lf 6936768482219049484300) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 29139004465171) (lf 3506491) (lf 972874282844225584) (lf 29139004465171)) (node (lf 103915728511117) (lf 1116979577060229150) (lf 103915728511117) (lf 103915728511117)) (node (lf 1908937) (lf 1022418280549646358) (lf 1908937) (lf 1908937)) (node (lf 66527500755017) (lf 6789122473134578204686) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 120407194820755) (lf 3506547) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538930286629) (lf 1008906378532012084) (lf 33538930286629) (lf 33538930286629)) (node (lf 1679505) (lf 1022425978204897318) (lf 1679505) (lf 1679505)) (node (lf 16040911023) (lf 6936723450620822208532) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1351813) (lf 1121531563521933528) (lf 7231844337501482516506) (lf 1351813)) (node (lf 2214830105) (lf 14362402902) (lf 2214830105) (lf 2214830105)) (node (lf 68723570860077) (lf 138552156323916) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825607806998102042) (lf 6051198665889813790732) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 43433863667727) (lf 3522845) (lf 7305766425083811184672) (lf 43433863667727)) (node (lf 7046766629) (lf 1135026961187029020) (lf 7046766629) (lf 7046766629)) (node (lf 14161600707) (lf 1022425976460066828) (lf 14161600707) (lf 14161600707)) (node (lf 15101304993) (lf 7969840193544191967244) (lf 15101304993) (lf 15101304993))) (node (node (lf 84022336846697872777953286) (lf 3375445) (lf 990893079400251448) (lf 84022336846697872777953286)) (node (lf 34637904994319) (lf 138549069316126) (lf 34637904994319) (lf 34637904994319)) (node (lf 8043708269824413548682) (lf 1022418280818081818) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712016041) (lf 7305739393590442262542) (lf 16712016041) (lf 16712016041))) (node (node (lf 15944730714125) (lf 3539325) (lf 15944730714125) (lf 15944730714125)) (node (lf 93696104730989123407855654) (lf 14630469684) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369477) (lf 1022435874480783408) (lf 48933972369477) (lf 48933972369477)) (node (lf 811091) (lf 7231970434992514236436) (lf 811091) (lf 811091)))) (node (node (node (lf 79791760605869320014184452) (lf 139104664395965) (lf 7969840201240773361690) (lf 79791760605869320014184452)) (node (lf 11208532131) (lf 918821190502694940) (lf 11208532131) (lf 11208532131)) (node (lf 138551150198956) (lf 15033172052) (lf 138551150198956) (lf 138551150198956)) (node (lf 51133398294557) (lf 7010438364923710062604) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 1140973581) (lf 3211559) (lf 6936768495413189017636) (lf 1140973581)) (node (lf 3959791659) (lf 94568603549726) (lf 3959791659) (lf 3959791659)) (node (lf 8412634141899923931268) (lf 1130511268139532302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076771388835266596) (lf 8560280119092047478796) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7896026205551422750854) (lf 3391835) (lf 990895278423507004) (lf 7896026205551422750854)) (node (lf 105015105872015) (lf 8412679162496524402732) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758931085) (lf 1022418281220735008) (lf 13758931085) (lf 13758931085)) (node (lf 2056431) (lf 6936651393026784149524) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280084) (lf 126452897726492) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9076653869361651925142) (lf 8265105215404137693238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775720983) (lf 990893079735795768) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 8560280123490093989908) (lf 1859795) (lf 1859795)))) (node (node (node (lf 7379454317793767374980) (lf 3547567) (lf 7010501426313609642016) (lf 7379454317793767374980)) (node (lf 125905692598437) (lf 138546787024924) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015911243935) (lf 9298167939321234718810) (lf 105015911243935) (lf 105015911243935)) (node (lf 139103053766861) (lf 6936696424625011425292) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 1204243) (lf 3375413) (lf 990883183795601446) (lf 1204243)) (node (lf 26941055082509) (lf 9150422816960100646942) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466157489772093574) (lf 828743703551475732) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 6789077437138304417806) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10805780629) (lf 3359079) (lf 10805780629) (lf 10805780629)) (node (lf 11879702697) (lf 112161863598126) (lf 11879702697) (lf 11879702697)) (node (lf 13893165199) (lf 1022408385884373028) (lf 13893165199) (lf 13893165199)) (node (lf 2072813) (lf 6051252713483388846100) (lf 2072813) (lf 2072813))) (node (node (lf 34636696870935) (lf 927837189810274350) (lf 34636696870935) (lf 34636696870935)) (node (lf 1116994424628641944) (lf 9298122885732774887482) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 9076770979996205891734) (lf 1130531062436134972) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114405) (lf 720658410059857942) (lf 16712114405) (lf 16712114405)))))) (node (node (node (node (node (lf 286731) (lf 8121147479) (lf 8117315072439892623382) (lf 286731)) (node (lf 34636696838159) (lf 102263641554996) (lf 34636696838159) (lf 34636696838159)) (node (lf 94905178124558541550665754) (lf 8412724206189379584058) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106603593) (lf 1044959920871243838) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 5033287691) (lf 3260681) (lf 6936723457217891975200) (lf 5033287691)) (node (lf 1026915284316102788) (lf 102260219002908) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 105015844126878) (lf 136354072559706) (lf 105015844126878) (lf 105015844126878)) (node (lf 1135030266232520908) (lf 720652912501719052) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 10134659219) (lf 3522869) (lf 8117396151526836600880) (lf 10134659219)) (node (lf 90673421238059478307651596) (lf 8043699237328807100446) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286981) (lf 1022425976996937748) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 675618015739559950) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14564139161) (lf 3309929) (lf 14564139161) (lf 14564139161)) (node (lf 1466419) (lf 117659421818926) (lf 1466419) (lf 1466419)) (node (lf 15101190349) (lf 1022421580024102948) (lf 15101190349) (lf 15101190349)) (node (lf 15906676909) (lf 7231844334202947633172) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1335443) (lf 8121032761) (lf 8117459187627968741398) (lf 1335443)) (node (lf 7010483411371519295630) (lf 13691314252) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9224218816401005428890) (lf 9150548943038434689100) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008925627905540248) (lf 5903597691702104670220) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 80999653353768227677749252) (lf 3162391) (lf 7969822190140798730272) (lf 80999653353768227677749252)) (node (lf 8486285992611741450374) (lf 123151745450012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 3825606689) (lf 1022399588180606988) (lf 3825606689) (lf 3825606689)) (node (lf 6510338141) (lf 6936804511016068513804) (lf 6510338141) (lf 6510338141))) (node (node (lf 46732801187861) (lf 3195205) (lf 8117414170323392626744) (lf 46732801187861)) (node (lf 130303739076749) (lf 117658348077086) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107553867) (lf 1022435872735952918) (lf 6107553867) (lf 6107553867)) (node (lf 136904835916005) (lf 720654012013346830) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 120409073868939) (lf 3424633) (lf 120409073868939) (lf 120409073868939)) (node (lf 93091568025198314593337380) (lf 1135019264605519924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 137999850127398) (lf 5839167571) (lf 5839167571)) (node (lf 1941737) (lf 8117360107336654782484) (lf 1941737) (lf 1941737)))) (node (node (node (lf 581639) (lf 1121530463204868280) (lf 8117315074638915878938) (lf 581639)) (node (lf 87046200935750735069642768) (lf 15033475168) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4094009373) (lf 125358150811726) (lf 4094009373) (lf 4094009373)) (node (lf 1126020867820241050) (lf 7231790286609372577804) (lf 1126020867820241050) (lf 1126020867820241050))) (node (node (lf 113811198713999) (lf 3244321) (lf 8117450185926272122912) (lf 113811198713999)) (node (lf 11879653543) (lf 15033171996) (lf 11879653543) (lf 11879653543)) (node (lf 55530236715075) (lf 1044959917515800588) (lf 55530236715075) (lf 55530236715075)) (node (lf 843875) (lf 7969849200743446724620) (lf 843875) (lf 843875))) (node (node (lf 100615985504407) (lf 3539285) (lf 8117423179721670639676) (lf 100615985504407)) (node (lf 91277957943850287122169870) (lf 1135001672419278892) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132458639373) (lf 1022424877887946778) (lf 51132458639373) (lf 51132458639373)) (node (lf 892971) (lf 846754801579950094) (lf 892971) (lf 892971))) (node (node (lf 51131384569883) (lf 8925904924) (lf 51131384569883) (lf 51131384569883)) (node (lf 105015777091735) (lf 1117018059967332404) (lf 105015777091735) (lf 105015777091735)) (node (lf 51132995510293) (lf 1044959919931719728) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056437) (lf 7231979442191768993812) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1646727) (lf 1139548160517701820) (lf 8117450182627737239578) (lf 1646727)) (node (lf 8338730055520019054755) (lf 837764092583575580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228341807) (lf 16912449620) (lf 4228341807) (lf 4228341807)) (node (lf 68725987057749) (lf 5903651734897633214476) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 3288604689) (lf 3440941) (lf 8117414159328276348964) (lf 3288604689)) (node (lf 11611234467) (lf 86867056164894) (lf 11611234467) (lf 11611234467)) (node (lf 47834058006599) (lf 1044959917650018318) (lf 47834058006599) (lf 47834058006599)) (node (lf 134705543946405) (lf 6124985643284297842702) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 5972893719) (lf 3244383) (lf 8117540274411494113342) (lf 5972893719)) (node (lf 8781505959783715651726) (lf 123156845821996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629901) (lf 1130507970812559392) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056395) (lf 675621314274443284) (lf 2056395) (lf 2056395))) (node (node (lf 18144022454295) (lf 86870478716958) (lf 18144022454295) (lf 18144022454295)) (node (lf 3825655861) (lf 125356540198966) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038389123694614) (lf 1044936275599843384) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389599349) (lf 7305604289999667413014) (lf 8389599349) (lf 8389599349))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7986667575) (lf 7969822184643240591382) (lf 77978150488493595035746308)) (node (lf 86441664369572614550798358) (lf 1105972) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105016045559987) (lf 125356808634426) (lf 105016045559987) (lf 105016045559987)) (node (lf 103972048137830297584173128) (lf 1044959921273897028) (lf 103972048137830297584173128) (lf 103972048137830297584173128))) (node (node (lf 13624254603) (lf 3244301) (lf 8560036935707285307424) (lf 13624254603)) (node (lf 88858040197222780681601030) (lf 12482723868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228325425) (lf 136354475212896) (lf 4228325425) (lf 4228325425)) (node (lf 53332690034767) (lf 8117306059743079727116) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 10403111059) (lf 3473719) (lf 846773493277622320) (lf 10403111059)) (node (lf 97318390292621) (lf 927828390294700062) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646791) (lf 1044959918052671508) (lf 1646791) (lf 1646791)) (node (lf 8781695141208057757862) (lf 6936669404126758780942) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 50029859676187) (lf 3539307) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550856883) (lf 125356003328046) (lf 12550856883) (lf 12550856883)) (node (lf 1695945) (lf 1044959919126413348) (lf 1695945) (lf 1695945)) (node (lf 7449927759) (lf 720657310548230164) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1089541) (lf 136905775456473) (lf 8560280124589605617686) (lf 1089541)) (node (lf 855771900802154638) (lf 13825531982) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4094124077) (lf 9298140910026889052236) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 6936615359831718608908) (lf 1794139) (lf 1794139))) (node (node (lf 112711552835723) (lf 3293463) (lf 7010609512704666730528) (lf 112711552835723)) (node (lf 1384489) (lf 138546787287068) (lf 1384489) (lf 1384489)) (node (lf 11806195463340117327904) (lf 1022408384273760268) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 6510338081) (lf 7969822179145682452492) (lf 6510338081) (lf 6510338081))) (node (node (lf 83418980840616371656237060) (lf 3375437) (lf 8117423177522647384120) (lf 83418980840616371656237060)) (node (lf 8707655931444491223180) (lf 119857371365406) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698520779) (lf 1022405086678351898) (lf 14698520779) (lf 14698520779)) (node (lf 136904835915977) (lf 738668410522861582) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 981886983952621706) (lf 3219847) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1499191) (lf 123151745450036) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 1022420481317765168) (lf 6107619411) (lf 6107619411)) (node (lf 130857723297968) (lf 7231952420594004721684) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 1630343) (lf 1007675) (lf 792718203121172506) (lf 1630343)) (node (lf 123156108132504) (lf 1135033558995271782) (lf 123156108132504) (lf 123156108132504)) (node (lf 68723570810925) (lf 14362001492) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810525) (lf 666609716973174796) (lf 1810525) (lf 1810525))) (node (node (lf 113811198828687) (lf 3178789) (lf 972865486751203360) (lf 113811198828687)) (node (lf 12416524453) (lf 15435874332) (lf 12416524453) (lf 12416524453)) (node (lf 55530505183301) (lf 1130491476929937422) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859779) (lf 8117450174931155845132) (lf 1859779) (lf 1859779))) (node (node (lf 118208171532435) (lf 3473751) (lf 7969876248729490063420) (lf 118208171532435)) (node (lf 105015240155303) (lf 102266124582956) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124504285601103884) (lf 137999044821018) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 109412288176133264657432618) (lf 855762000834707470) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 33537319477261) (lf 8926167068) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015642841255) (lf 16912449588) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974708232082422267924) (lf 1130506872911527992) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056439) (lf 8560145015501272629268) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1646725) (lf 991329) (lf 972862188216320026) (lf 1646725)) (node (lf 55528894341157) (lf 11677319196) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 8486511197877514797142) (lf 4228243487) (lf 4228243487)) (node (lf 68725987057693) (lf 7010456379322219577356) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 1187983) (lf 3359023) (lf 8117360117232259432486) (lf 1187983)) (node (lf 12550791339) (lf 1134993975837884446) (lf 12550791339) (lf 12550791339)) (node (lf 118211393151171) (lf 1130491477332590612) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003056068993060733092) (lf 7010429358823966933006) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 3825475609) (lf 3440993) (lf 990899676470018116) (lf 3825475609)) (node (lf 3288719405) (lf 138550008840236) (lf 3288719405) (lf 3288719405)) (node (lf 12322920488879339946054) (lf 1022435873407041568) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8389501029) (lf 6936669407425293664276) (lf 8389501029) (lf 8389501029))) (node (node (lf 18144022421519) (lf 10604290078) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120639541) (lf 138550679928886) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 1022424880169648188) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 6789122477532624715798) (lf 8389566565) (lf 8389566565))))) (node (node (node (node (lf 1597573) (lf 16577781975) (lf 7305757412386998288406) (lf 1597573)) (node (lf 105014166282395) (lf 12214902838) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399648923) (lf 113263388508236) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509769) (lf 990910671921840216) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 11476885643) (lf 3211535) (lf 7969786161343779700768) (lf 11476885643)) (node (lf 100617059377319) (lf 1008918473160097820) (lf 100617059377319) (lf 100617059377319)) (node (lf 516145) (lf 136354743648356) (lf 516145) (lf 516145)) (node (lf 53332689936415) (lf 8117315066942334484492) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 14161240211) (lf 3391803) (lf 8117450194722365145136) (lf 14161240211)) (node (lf 103915728511141) (lf 963857187447930910) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270277) (lf 1130494776001740822) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755045) (lf 6051252710184853962766) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 50031738707979) (lf 3391859) (lf 50031738707979) (lf 50031738707979)) (node (lf 12550824083) (lf 927841584031383604) (lf 12550824083) (lf 12550824083)) (node (lf 1679561) (lf 1130506871703568422) (lf 1679561) (lf 1679561)) (node (lf 1958095) (lf 7969732111551181389844) (lf 1958095) (lf 1958095)))) (node (node (node (lf 565253) (lf 136905641238713) (lf 6789122479731647971354) (lf 565253)) (node (lf 2214846493) (lf 688135) (lf 2214846493) (lf 2214846493)) (node (lf 33539064504349) (lf 125358016593996) (lf 33539064504349) (lf 33539064504349)) (node (lf 104576584825608357357961242) (lf 5534689831825006821388) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 918828891447050372) (lf 3440925) (lf 846764697184600096) (lf 918828891447050372)) (node (lf 7046766631) (lf 14362001436) (lf 7046766631) (lf 7046766631)) (node (lf 13624713411) (lf 1022421578413490188) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600517664) (lf 7010609501709550452748) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 10201768068) (lf 3440975) (lf 7969885253729721565240) (lf 10201768068)) (node (lf 1433647) (lf 125354929586206) (lf 1433647) (lf 1433647)) (node (lf 13893197963) (lf 1022413882771505178) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899593) (lf 792711606051405838) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 18143888236557) (lf 3441021) (lf 18143888236557) (lf 18143888236557)) (node (lf 31339772698647) (lf 1008923970718318644) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569923) (lf 1022424879364341808) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 828743701605318676) (lf 974947) (lf 974947)))) (node (node (node (lf 335897) (lf 2072701) (lf 8117396139432208695322) (lf 335897)) (node (lf 1335331) (lf 16644104312) (lf 1335331) (lf 1335331)) (node (lf 12685099180) (lf 14630469716) (lf 12685099180) (lf 12685099180)) (node (lf 53332555816989) (lf 6493929530858903093260) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 7600842271574581174406) (lf 3309861) (lf 6494001601647080685604) (lf 7600842271574581174406)) (node (lf 15637881001) (lf 6862963501421172195358) (lf 15637881001) (lf 15637881001)) (node (lf 97926681115941660810297348) (lf 1022420479036063758) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731139018789) (lf 972854491634925580) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7895918115861830975622) (lf 3277145) (lf 891816086621175868) (lf 7895918115861830975622)) (node (lf 131403519221903) (lf 963864884029325356) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793849485) (lf 1022413883174158368) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941707) (lf 1044913185855619086) (lf 1941707) (lf 1941707))) (node (node (lf 51129237020685) (lf 125353251864604) (lf 51129237020685) (lf 51129237020685)) (node (lf 135802505322647) (lf 113261912113206) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232775721043) (lf 1022425979412856888) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056419) (lf 8117540251321749930004) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1384601) (lf 3416479) (lf 6493992592248802672672) (lf 1384601)) (node (lf 95119098552483) (lf 5637570588) (lf 95119098552483) (lf 95119098552483)) (node (lf 34638307647519) (lf 126458199326806) (lf 34638307647519) (lf 34638307647519)) (node (lf 68725718491165) (lf 6051252709085342334988) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 11879587985) (lf 3211569) (lf 8117414160427787976742) (lf 11879587985)) (node (lf 6862972516324592599178) (lf 100066161770526) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7896134315035445444742) (lf 1130500273425743892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 65427989127207) (lf 5903633721598635327502) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 10805780631) (lf 3457381) (lf 1044953867785846872) (lf 10805780631)) (node (lf 97318524526761) (lf 9297978763947629002798) (lf 97318524526761) (lf 97318524526761)) (node (lf 13893198023) (lf 124805307940896) (lf 13893198023) (lf 13893198023)) (node (lf 8389500973) (lf 8117261028144852451348) (lf 8389500973) (lf 8389500973))) (node (node (lf 52229017165839) (lf 11543814188) (lf 52229017165839) (lf 52229017165839)) (node (lf 101717040758936) (lf 1116994970223018042) (lf 101717040758936) (lf 101717040758936)) (node (lf 1108004270019068102) (lf 1130524465366270012) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7852564533) (lf 7305631311597431685142) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1597575) (lf 66528440295513) (lf 7969849206241004863510) (lf 1597575)) (node (lf 87421577519247) (lf 12483354682) (lf 87421577519247) (lf 87421577519247)) (node (lf 102816351084699) (lf 1117004865827668044) (lf 102816351084699) (lf 102816351084699)) (node (lf 136903762043033) (lf 127558583386206) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 42333143932939) (lf 3195157) (lf 6936804522011184791584) (lf 42333143932939)) (node (lf 127005338427555) (lf 13690830876) (lf 127005338427555) (lf 127005338427555)) (node (lf 499769) (lf 138555109113976) (lf 499769) (lf 499769)) (node (lf 52232641437727) (lf 7231916387398939181068) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 46732801122323) (lf 3522875) (lf 990888681353740336) (lf 46732801122323)) (node (lf 130304812916909) (lf 1134993975838146590) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638143177) (lf 1022420479572934678) (lf 15638143177) (lf 15638143177)) (node (lf 66527500754985) (lf 6936696425724523053070) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 102815008776331) (lf 3539315) (lf 102815008776331) (lf 102815008776331)) (node (lf 33538930286613) (lf 12214255668) (lf 33538930286613) (lf 33538930286613)) (node (lf 1843401) (lf 1130512369261789222) (lf 1843401) (lf 1843401)) (node (lf 16040714415) (lf 7010510426915794632724) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1613957) (lf 1121531563521933496) (lf 7969714100451206758426) (lf 1613957)) (node (lf 2214830097) (lf 14630821978) (lf 2214830097) (lf 2214830097)) (node (lf 68723570860061) (lf 13825114190) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733439131) (lf 6493920523659648335884) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 81604190059559036492267526) (lf 3408159) (lf 7969849211738563002400) (lf 81604190059559036492267526)) (node (lf 3825606697) (lf 14630469660) (lf 3825606697) (lf 3825606697)) (node (lf 14161633475) (lf 1022435872064864268) (lf 14161633475) (lf 14161633475)) (node (lf 15101272225) (lf 8117414146134136815628) (lf 15101272225) (lf 15101272225))) (node (node (lf 84023517438318590189256710) (lf 3391829) (lf 8560280143281303289912) (lf 84023517438318590189256710)) (node (lf 25841409253391) (lf 95669054717996) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 1130504671874973722) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 8117396132835138928654) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 33537051025429) (lf 3383707) (lf 33537051025429) (lf 33537051025429)) (node (lf 93696104730989123407855638) (lf 1026943867054456884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995625029) (lf 1130522265537675312) (lf 51132995625029) (lf 51132995625029)) (node (lf 811059) (lf 7969840197942238478356) (lf 811059) (lf 811059)))) (node (node (node (lf 1106053) (lf 139104127525053) (lf 8117414153830718210074) (lf 1106053)) (node (lf 11476967587) (lf 1008893184392282140) (lf 11476967587) (lf 11476967587)) (node (lf 138551150198956) (lf 1117018059967332436) (lf 138551150198956) (lf 138551150198956)) (node (lf 68725718605901) (lf 7969669056758351577100) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 2214731791) (lf 3227943) (lf 7305703376888051138596) (lf 2214731791)) (node (lf 3959808043) (lf 9297942726354516951070) (lf 3959808043) (lf 3959808043)) (node (lf 1026930679425286276) (lf 1130512367651176462) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644037) (lf 1044912086343991308) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1253401) (lf 3440987) (lf 7969876249829001691198) (lf 1253401)) (node (lf 131404458745999) (lf 9150548925446248644652) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906611405) (lf 1130504672277626912) (lf 15906611405) (lf 15906611405)) (node (lf 1958091) (lf 7010438369321756573716) (lf 1958091) (lf 1958091))) (node (node (lf 85837127663781805736280076) (lf 1089564) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9076626847213796245654) (lf 117659958689846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 990893081346408504) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 5903651740395191353366) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1138699) (lf 3383707) (lf 8117306070738196004896) (lf 1138699)) (node (lf 774711505958748292) (lf 426012) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 105015642808479) (lf 123159932829786) (lf 105015642808479) (lf 105015642808479)) (node (lf 139103322218701) (lf 7010483400919983849484) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 1543675923) (lf 3391797) (lf 6936804530807277813808) (lf 1543675923)) (node (lf 33538393350157) (lf 9297996769550045495326) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 1022420479438716948) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 6936651389728249266190) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12416393365) (lf 3408231) (lf 12416393365) (lf 12416393365)) (node (lf 11879702673) (lf 113261375242286) (lf 11879702673) (lf 11879702673)) (node (lf 16040714383) (lf 1022413883442593828) (lf 16040714383) (lf 16040714383)) (node (lf 1941709) (lf 6493974571253223391252) (lf 1941709) (lf 1941709))) (node (node (lf 52228882915351) (lf 1008901983103090734) (lf 52228882915351) (lf 52228882915351)) (node (lf 1116994424628641944) (lf 117660227125306) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1108004270018969750) (lf 1022424880303865918) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16980549861) (lf 8560009908611962896406) (lf 16980549861) (lf 16980549861)))))) (node (node (node (node (node (lf 548875) (lf 8121147447) (lf 792716004097916950) (lf 548875)) (node (lf 52228882882575) (lf 123154362794036) (lf 52228882882575) (lf 52228882882575)) (node (lf 94905178124558541550600218) (lf 9298167921729048674362) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882133) (lf 1022425980218163268) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 9597722763) (lf 3293449) (lf 7010510433512864399392) (lf 9597722763)) (node (lf 1368103) (lf 981886979388424220) (lf 1368103) (lf 1368103)) (node (lf 105015575691422) (lf 138553095848026) (lf 105015575691422) (lf 105015575691422)) (node (lf 138553297944780) (lf 8560009903114404757516) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 10403094675) (lf 3359031) (lf 828759094768107568) (lf 10403094675)) (node (lf 90673421238057828838834188) (lf 9150503881753393463326) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028805) (lf 1022435872601735188) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 8559964868217642598414) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7969822190145161576596) (lf 3359083) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3691421747) (lf 119858445107246) (lf 3691421747) (lf 3691421747)) (node (lf 1695949) (lf 1022424878559035428) (lf 1695949) (lf 1695949)) (node (lf 16980484301) (lf 7305631310497920057364) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 1597587) (lf 8120901689) (lf 8117540252421261557782) (lf 1597587)) (node (lf 720663361889681550) (lf 963883579015348302) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 9224227823600260169882) (lf 9298122895628379537484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117015867454570648) (lf 6124958620587021942796) (lf 1117015867454570648) (lf 1117015867454570648))) (node (node (lf 81000833945388945089052676) (lf 3211543) (lf 8117396142730743578656) (lf 81000833945388945089052676)) (node (lf 8486322021408760414342) (lf 125351037141020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 466993) (lf 1022401787203895308) (lf 466993) (lf 466993)) (node (lf 53332690051105) (lf 7010591487311040937996) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 83417800140907063963435012) (lf 3342661) (lf 846777891324133432) (lf 83417800140907063963435012)) (node (lf 130304812884109) (lf 8265123216608507674654) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107521035) (lf 82470016630806) (lf 6107521035) (lf 6107521035)) (node (lf 16712016103) (lf 8560009904213916385294) (lf 16712016103) (lf 16712016103))) (node (node (lf 837756402512576650) (lf 3449251) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 93091568025198314593337364) (lf 13690830900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107603027) (lf 1044959919260631078) (lf 6107603027) (lf 6107603027)) (node (lf 15906709681) (lf 792714904586289172) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 1171591) (lf 2056315) (lf 6789194537325686030362) (lf 1171591)) (node (lf 123705863954585) (lf 15033491552) (lf 123705863954585) (lf 123705863954585)) (node (lf 8389107757) (lf 126457662455886) (lf 8389107757) (lf 8389107757)) (node (lf 1126020867820175514) (lf 7305577262904345001996) (lf 1126020867820175514) (lf 1126020867820175514))) (node (node (lf 96217938911371) (lf 3277089) (lf 8117459193125526880288) (lf 96217938911371)) (node (lf 12416524455) (lf 1035953265466703900) (lf 12416524455) (lf 12416524455)) (node (lf 55530505150531) (lf 1130485979371716622) (lf 55530505150531) (lf 55530505150531)) (node (lf 811043) (lf 8117423153333391573004) (lf 811043) (lf 811043))) (node (node (lf 118208171548823) (lf 3359063) (lf 855787289602146364) (lf 118208171548823)) (node (lf 97318524510375) (lf 11543150636) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249124504285601153092) (lf 1022435873004388378) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 811083) (lf 7305766415188206534670) (lf 811083) (lf 811083))) (node (node (lf 18143888187405) (lf 9060122652) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802505339063) (lf 15301640244) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 846777891659677752) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007267) (lf 7969849205141493235732) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1187973) (lf 9335178535360133824700) (lf 8117459189826991996954) (lf 1187973)) (node (lf 1351717) (lf 1008900880973791260) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 9150566962934502342742) (lf 4228341791) (lf 4228341791)) (node (lf 53332555767837) (lf 6493947545257412608012) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 9731956877) (lf 3457325) (lf 846766896207855652) (lf 9731956877)) (node (lf 12550774955) (lf 1008893184392462366) (lf 12550774955) (lf 12550774955)) (node (lf 56630687948871) (lf 1022399588717477908) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229124) (lf 6493920524759159963662) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 2214797333) (lf 3318163) (lf 972881979425620030) (lf 2214797333)) (node (lf 8781505959783715618958) (lf 125355869110316) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854107422429315212) (lf 1022424878290599968) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056363) (lf 5903651739295679725588) (lf 2056363) (lf 2056363))) (node (node (lf 18144022454287) (lf 927828393717252126) (lf 18144022454287) (lf 18144022454287)) (node (lf 66524279136309) (lf 126456051843126) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748167) (lf 1044959920468590648) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131109) (lf 8117261029244364079126) (lf 8121131109) (lf 8121131109))))) (node (node (node (node (lf 1138821) (lf 16712130791) (lf 8117396137233185439766) (lf 1138821)) (node (lf 86441664369572614550798350) (lf 100064618512438) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 105016045559979) (lf 126456320278586) (lf 105016045559979) (lf 105016045559979)) (node (lf 103972048137830297584173080) (lf 1022435875957178438) (lf 103972048137830297584173080) (lf 103972048137830297584173080))) (node (node (lf 10403045515) (lf 3260685) (lf 6789194540624220913696) (lf 10403045515)) (node (lf 88859811084653856798556166) (lf 112155823800348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228325409) (lf 138553498501216) (lf 4228325409) (lf 4228325409)) (node (lf 53332690034719) (lf 738667311011233804) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 12013723795) (lf 3522871) (lf 7969849220534656024624) (lf 12013723795)) (node (lf 103915460059301) (lf 7896134291938117009438) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564270279) (lf 1022401787874983958) (lf 14564270279) (lf 14564270279)) (node (lf 9076843046387410583718) (lf 7010456380421731205134) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388643) (lf 126455514972206) (lf 12282388643) (lf 12282388643)) (node (lf 1843407) (lf 1022413883576811558) (lf 1843407) (lf 1843407)) (node (lf 7449927727) (lf 8560009907512451268628) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 106501) (lf 136905775456441) (lf 1044917583902130198) (lf 106501)) (node (lf 855771350710796430) (lf 123154362794068) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094124061) (lf 119860458373196) (lf 4094124061) (lf 4094124061)) (node (lf 52233044189267) (lf 7010402336126691033100) (lf 52233044189267) (lf 52233044189267))) (node (node (lf 112711552868493) (lf 3326231) (lf 7231970441589584003104) (lf 112711552868493)) (node (lf 2751782949) (lf 688156) (lf 2751782949) (lf 2751782949)) (node (lf 4765294659) (lf 828739303894351884) (lf 4765294659) (lf 4765294659)) (node (lf 6510321753) (lf 8117396131735627300876) (lf 6510321753) (lf 6510321753))) (node (node (lf 83572884127876) (lf 3440973) (lf 855785090578890808) (lf 83572884127876)) (node (lf 8707709976289488486540) (lf 9298167906335885885470) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 1130491477735243802) (lf 13758980235) (lf 13758980235)) (node (lf 16712016101) (lf 7305658328797149446158) (lf 16712016101) (lf 16712016101))) (node (node (lf 981886983751221386) (lf 3375485) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638441930791) (lf 125351037141044) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698602707) (lf 1130506872374657072) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 7305739396888977145876) (lf 958563) (lf 958563)))) (node (node (node (lf 598023) (lf 2072827) (lf 6936804518712649908250) (lf 598023)) (node (lf 123156108132496) (lf 15436128358) (lf 123156108132496) (lf 123156108132496)) (node (lf 68723570810909) (lf 1008926169741606996) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555817045) (lf 8559955859918876213260) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 6420178585566483398790) (lf 3195173) (lf 990879885260718112) (lf 6420178585566483398790)) (node (lf 15637749925) (lf 16643981340) (lf 15637749925) (lf 15637749925)) (node (lf 55531042086981) (lf 1130494775464869902) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 8117459182130410602508) (lf 1859747) (lf 1859747))) (node (node (lf 118209782145171) (lf 3178841) (lf 8117450201319434911804) (lf 118209782145171)) (node (lf 97318524477583) (lf 8412634126500250615852) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980293) (lf 1044959918455324698) (lf 13758980293) (lf 13758980293)) (node (lf 1958125) (lf 891790797853736974) (lf 1958125) (lf 1958125))) (node (node (lf 51129505521677) (lf 5637373959) (lf 51129505521677) (lf 51129505521677)) (node (lf 105015642841239) (lf 102266795671606) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726246480931749908) (lf 1022421581366280248) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023651) (lf 8117450179329202356244) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1253521) (lf 3162371) (lf 990876586725834778) (lf 1253521)) (node (lf 88253503491431971867082756) (lf 100059182432284) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638576148527) (lf 123159664394326) (lf 34638576148527) (lf 34638576148527)) (node (lf 68725718556749) (lf 7969687071156861091852) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 10805715085) (lf 3408175) (lf 7231952430489609371686) (lf 10805715085)) (node (lf 11745452171) (lf 10603626526) (lf 11745452171) (lf 11745452171)) (node (lf 127007486173379) (lf 1022407285298987028) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074083391570215076) (lf 8117234003248553295886) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5972959257) (lf 3514795) (lf 8117540278809540624454) (lf 5972959257)) (node (lf 3288719401) (lf 1008901980485484590) (lf 3288719401) (lf 3288719401)) (node (lf 12322920480632667160590) (lf 1130522264463933472) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315693645) (lf 7010456383720266088468) (lf 7315693645) (lf 7315693645))) (node (node (lf 34636831121431) (lf 10604306462) (lf 34636831121431) (lf 34636831121431)) (node (lf 94300641405253634983526424) (lf 8265060181606887161914) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804250415255) (lf 1130512370738184252) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566549) (lf 6936696430122569564182) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 1138823) (lf 16577781943) (lf 7969840199041750106134) (lf 1138823)) (node (lf 88521357582479) (lf 12214919222) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399583387) (lf 963882476215369804) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930391) (lf 124809066037336) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 13624369291) (lf 3244303) (lf 8117360113933724549152) (lf 13624369291)) (node (lf 127005338443943) (lf 1026932871938015260) (lf 127005338443943) (lf 127005338443943)) (node (lf 516129) (lf 138553766936676) (lf 516129) (lf 516129)) (node (lf 52232909938767) (lf 747674510265991180) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 7748434236364146507923) (lf 3440955) (lf 882802290296651824) (lf 7748434236364146507923)) (node (lf 97318390243469) (lf 1008893184392724510) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012101) (lf 1022413882503069718) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498697) (lf 6125039686479826386958) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 85232590831888008332066826) (lf 3424627) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 837769598262853778) (lf 100061195714612) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1843405) (lf 1022421580158320678) (lf 1843405) (lf 1843405)) (node (lf 1958063) (lf 8117306064141126238228) (lf 1958063) (lf 1958063)))) (node (node (node (lf 1155205) (lf 136905641107641) (lf 6936696432321592819738) (lf 1155205)) (node (lf 53328528793629) (lf 1106004) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570860085) (lf 126457528238156) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608357357895706) (lf 5682263784414951669772) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 918828891648401540) (lf 3473693) (lf 8560136014899087638560) (lf 918828891648401540)) (node (lf 3288670245) (lf 1008926169741606940) (lf 3288670245) (lf 3288670245)) (node (lf 14161584323) (lf 1022424876948422668) (lf 14161584323) (lf 14161584323)) (node (lf 15101305049) (lf 7231970430594467725324) (lf 15101305049) (lf 15101305049))) (node (node (lf 1237015) (lf 3457359) (lf 8117540271112959230008) (lf 1237015)) (node (lf 34637904994343) (lf 126454441230366) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698504387) (lf 1130500273828397082) (lf 14698504387) (lf 14698504387)) (node (lf 136904835899561) (lf 6936804512115580141582) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 33537319477275) (lf 3473789) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638307581975) (lf 14362001460) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 1130511270421233712) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 8560117993903508357140) (lf 974931) (lf 974931)))) (node (node (node (lf 598041) (lf 114852565098911132447113276) (lf 828747000140202010) (lf 598041)) (node (lf 2617548835) (lf 16912523388) (lf 2617548835) (lf 2617548835)) (node (lf 138551150198956) (lf 1026943867054456916) (lf 138551150198956) (lf 138551150198956)) (node (lf 51133398294605) (lf 6789077436038792790028) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 7600842271574514024582) (lf 3326245) (lf 6789149506826970382372) (lf 7600842271574514024582)) (node (lf 1400875) (lf 774706002963824670) (lf 1400875) (lf 1400875)) (node (lf 125907840311491) (lf 1022421578547707918) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280644) (lf 8560262104693537964044) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7896026202252887867526) (lf 3342681) (lf 8117540273311982485564) (lf 7896026202252887867526)) (node (lf 96218744414351) (lf 1116987273641623596) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832738501) (lf 1130500274231050272) (lf 14832738501) (lf 14832738501)) (node (lf 1941675) (lf 5903633724897170210836) (lf 1941675) (lf 1941675))) (node (node (lf 51131384569877) (lf 125353386082332) (lf 51131384569877) (lf 51131384569877)) (node (lf 7010591510958326464662) (lf 1116992771199762486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775721031) (lf 1130512370469748792) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056403) (lf 972858889681436692) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1646745) (lf 3449251) (lf 6789140497428692369440) (lf 1646745)) (node (lf 125905424130211) (lf 123151745187868) (lf 125905424130211) (lf 125905424130211)) (node (lf 105015911309487) (lf 136353804124246) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709890977997) (lf 6493974566855176880140) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 1319057) (lf 3244337) (lf 8117423167627042734118) (lf 1319057)) (node (lf 1417261) (lf 837756397747126302) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 828743701940862996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 6124994650483552600078) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12416393367) (lf 3506533) (lf 1044956066809102428) (lf 12416393367)) (node (lf 97318524526737) (lf 100067235512366) (lf 97318524526737) (lf 97318524526737)) (node (lf 13893197967) (lf 137999447474208) (lf 13893197967) (lf 13893197967)) (node (lf 7315497005) (lf 693635712783958036) (lf 7315497005) (lf 7315497005))) (node (node (lf 52231030448159) (lf 11543830572) (lf 52231030448159) (lf 52231030448159)) (node (lf 136351858475176) (lf 12482936890) (lf 136351858475176) (lf 136351858475176)) (node (lf 972895731106496662) (lf 124807186989116) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7852433461) (lf 7969714098252183502870) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1204363) (lf 66528440295481) (lf 8117423158830949711894) (lf 1204363)) (node (lf 105014032031895) (lf 13690830853) (lf 105014032031895) (lf 105014032031895)) (node (lf 9224227824150620029098) (lf 1135019264605585484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136904298930377) (lf 5460875833932270125068) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 42333143965709) (lf 3227925) (lf 7010591498306157215776) (lf 42333143965709)) (node (lf 127005875298467) (lf 981897974504865820) (lf 127005875298467) (lf 127005875298467)) (node (lf 4094042145) (lf 1130481581190922252) (lf 4094042145) (lf 4094042145)) (node (lf 12913153249393756520478) (lf 7969786150348663422988) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 29139004497941) (lf 3350935) (lf 7010609525898806263864) (lf 29139004497941)) (node (lf 130304007577741) (lf 10603888670) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 1022421579084578838) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 7010483402019495477262) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 120407194820747) (lf 3252619) (lf 120407194820747) (lf 120407194820747)) (node (lf 31339638464533) (lf 1008908577555300404) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843345) (lf 1022435873809694758) (lf 1843345) (lf 1843345)) (node (lf 1958121) (lf 6789194534027151147028) (lf 1958121) (lf 1958121)))) (node (node (node (lf 122887) (lf 1121531563521802424) (lf 8117288053041151606810) (lf 122887)) (node (lf 6509830173) (lf 14630838362) (lf 6509830173) (lf 6509830173)) (node (lf 4094074925) (lf 117661569302606) (lf 4094074925) (lf 4094074925)) (node (lf 121510733373595) (lf 6789068428839538032652) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 81605370651179753903570950) (lf 3522847) (lf 8117423164328507850784) (lf 81605370651179753903570950)) (node (lf 7046832169) (lf 1026943867054456860) (lf 7046832169) (lf 7046832169)) (node (lf 8338874188302428700867) (lf 1130524462145044492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709823844512) (lf 846753702068322316) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 84023517546404981246148614) (lf 3424597) (lf 1044936275599802424) (lf 84023517546404981246148614)) (node (lf 34637770743823) (lf 837764092583641132) (lf 34637770743823) (lf 34637770743823)) (node (lf 51132458688581) (lf 1022420479841370138) (lf 51132458688581) (lf 51132458688581)) (node (lf 909421) (lf 828740403070435342) (lf 909421) (lf 909421))) (node (node (lf 51129237069845) (lf 125353251864583) (lf 51129237069845) (lf 51129237069845)) (node (lf 105015777091763) (lf 1035951066443415604) (lf 105015777091763) (lf 105015777091763)) (node (lf 51133264076869) (lf 1130524464560963632) (lf 51133264076869) (lf 51133264076869)) (node (lf 679987) (lf 8117414150532183326740) (lf 679987) (lf 679987)))) (node (node (node (lf 1187975) (lf 1139548161054703836) (lf 846761398649716762) (lf 1187975)) (node (lf 12013838499) (lf 1134993975837704220) (lf 12013838499) (lf 12013838499)) (node (lf 16912982188) (lf 15301640276) (lf 16912982188) (lf 16912982188)) (node (lf 51133398229021) (lf 8117243009348296425484) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 3288473615) (lf 3260711) (lf 7010591500505180471332) (lf 3288473615)) (node (lf 3959775267) (lf 95668115193886) (lf 3959775267) (lf 3959775267)) (node (lf 1026932878448541828) (lf 1022435872199081998) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134705812644005) (lf 5534689832924518449166) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1677910037) (lf 3473755) (lf 8117450202418946539582) (lf 1677910037)) (node (lf 7010555477762724118670) (lf 117659287601196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832738445) (lf 1022420480244023328) (lf 14832738445) (lf 14832738445)) (node (lf 1958059) (lf 7305586274501646270484) (lf 1958059) (lf 1958059))) (node (node (lf 85837127663780156267462668) (lf 1105948) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9076653869361651826838) (lf 9150566945342316298294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 1130524465097834552) (lf 65426915254295) (lf 65426915254295)) (node (lf 1728691) (lf 6789095455934860443670) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1006739467) (lf 3178761) (lf 738678306127511584) (lf 1006739467)) (node (lf 8412490009117514285188) (lf 1116992771199516700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 860289795624386718) (lf 9150612001129799385178) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1135030266232520908) (lf 7305631306099873546252) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 1812111379) (lf 3424565) (lf 7010591507102250238000) (lf 1812111379)) (node (lf 33538124849165) (lf 102265185058846) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899528773) (lf 1022421578950361108) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 7010438366023221690382) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14563877013) (lf 3424615) (lf 14563877013) (lf 14563877013)) (node (lf 11879686313) (lf 1008901980485746734) (lf 11879686313) (lf 11879686313)) (node (lf 113813078204559) (lf 1022418281489170468) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941677) (lf 6789122476433113088020) (lf 1941677) (lf 1941677))) (node (node (lf 34636696870927) (lf 11678031918) (lf 34636696870927) (lf 34636696870927)) (node (lf 136351858360472) (lf 8265123232001670463546) (lf 136351858360472) (lf 136351858360472)) (node (lf 1108003719927611542) (lf 1022435875420307518) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 138555110105316) (lf 6789140491931134230550) (lf 138555110105316) (lf 138555110105316)))))))
set_option maxRecDepth 524288 in
private def p41608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b0c6ae872f0f5a1b9c41e82d101f200f403d91eb14121d6c3ea87cd0e1601344298a051b2a2942502c44308622812504c75b0faa1f34385804d10a6293450c8d95085628226cacdfb1b2a1bdc6f74d5da56a1d6c6ae8daf05a21cec3d652b58f9a1f146e6c7390a3220ea6d7d2c3256a325a6d5c0f700f5357696192b90f9a1f1441e873b0e7235746e684a7095236bc9638d609abb4b0c3e287cd107a1cec39c84a1094612746d58d5d258f03d452549d793ae01ea961d2c50e5e4b0a962c7cd0f8a20ec0c2883ca5874ae49614deb9aca128c6f552c3992e4b0c31092bea587214c60687cd0f8a20ec41f87ab03022f1c21b92c19b5e12ac6b052bf90d6322295ec88b135a229a95dc4c10b8d4ae64298458a56f037c0728ccca56b292c435859f1911221602d888512a94ace023836891a3267c4684a4b9492292c03d52b181da01ea957c18500f506b63eb87cd255d06ae0d6801f03554abe30b85f8a55b0b6c21d8406a5570de4954c79706c94a9e203891d0c754a962d784bb09e94a8e1f083d9021a05dc0aa52a1856e09ba94fc395072614ba48ec91d1246258a94ec0f504a1252e4d3894a927325bc49c529b830a0b4494cc0f900f54a5e491891ca52b24344c0c991130148ae3a6922b12314a4e2798708a51f46e44d75227909a118c91351d3909a119c0c8928f080a1d2c8e952918b5a1a2c319528f88ce4612941c85325054a36922876a8dfb1b1437e528b85420d8a944c0eb01a14a1e3b087db0c914a1627386f8a507107c3e58860a5031dec43051b78cd61ddc05191b6a4ff06e40e58f6ea4fb0b441ff527b8146133c2a5524f8a2e01ea8c1c85322fe10948c18393072a493a93cc88500b545fe429876905e20bcc8bf491192ce244243ec87d11c149de4c4874ca4eb11e412552738efe14cc92d52718f2e0d82925c67910c61f243214f4f89ce3d3a4d8c8530fbe0e4c1ca924b0c9521d643a89b0a4df0e3491b526d85da1daa935c52f0ed549a64de8958a36b214c0d28539236a499e42982f3034a1092932c4f3049d498e05d8f24a4c31e548f9525f821a056a914c853071a48a2313c853071a11e421046238c4601dc3135217a42e23b2479c85311e5497640c815107c117f63bf845e85270a4c1b445f78bfa1f442fb525b8f2a1daa92cc5350a6200aa92bc6cb0f3213cc40a8710a4ab0b2416186e8a4a71b2c36782a4930f21f44c3874ca4a3215c3a689af137a261a4b0c2c5069a0e0a43cc87912c1256e4d9895aa49f14e4925524d812e068c925c537005514be297852b0055492601381a8897b025c25e81150055491e22987890655491636686cf0055490e4db8931932224c28d1c67d234549060cc819d005548fe3c591f2a47b169c32b8632a4771b243fe87810dd148e606682ed08f60d9291bc81902a20f6a479c1a107f121ee43d88f2a46b12641dd497f934e25fa919c2dd06851bf627386fca4630644820522f930226444a6522d8e9a257c915c991131148a623c841ea44f0e2c20152258b4a178a910c7590e9e4882911c5af103205442ff52218ffa1ba290fc633243b15244ac89bd1259486e0c283fea433256490bc9bd135d48564c888f0910b263c4425213896613da908c03b0586096c140520f878a0fd2906c0f504a5482e02582c5069a0a8a904c89d240f26b446152058b5e1912085c10b02121f82901c0390269093e40b824ea137480c84782c12135480e15e82bf2155480601c817d00f547fe382851123c547f636587070ed547ee12d827ea3f30b3c39e51f7809a12e429484f4a3eb1b2436684da8a0742ec28190c2a3e7214c173876aa3e314a43b551ef85620adc83951ed85620afc84651e38096478a8f5c04b058e01ea097c10702fa04ba8f4c851016202cc8f3c2e30f164796296876aa3c70a9c01484f8a3c3060412551df809a144403d51dd820e04ba8edc0b101661e2c19540b1806e02c2467c9ad119d475e16191d6a3b3060412851d78096096c153492980960b141544915935624a245ec915136622f28eac8491226246c43e8879135e258431a86370f621d0c42b420f88e602ec10751d38f7e18e28e8c2e706620cac212808901e202ca43bc26d089621da8e7c84f0f021ff443051cd8a3601ea8e4d1c910ae26bc8e5c87d1226264c20187490f8147263a087450f82100c8e3c997134e245a8e2c1050265466e428919a90ef19c426787f301461b0c36d897310ee4656472892f232a1d2c2a551c380de18928e0c9330e9a21e44c551bf8b4a180c2f151bd8f3a160a8ddc19b033e00aa8c7c5af10a2463c325853709ed46e64de8912a36f14842a451b58fbe192a8bed17d0c9546ce276802aa32b1ddc8ca51918d861fd43b89190a36305442fc51af84520d4411351ad8d921b9a8d5c8190fc146a6133836b0605469e428852d0c91469642787870a5a219c3e48648a3471e1c43251a18a2a20ea8cfc1390419467642885af233714cc321519990a2463a8cbc9b3122946560518306a3270e24201519184da1b6a8c7c53307f316bc32543f787f201d41fb518d871610228c5c38d07260a9a8c4c84b0b4e196431951878966142c3fd84dca30b212c0c88406a30719243ef8424a303111405181dca2ff19248bec5b50b6e00aa127c6cb0f360a84388424d849a01bc127517b8d2214848bcc4e70ad9) (q (ReplayFast.packedGroup 6 0x3a2a73ac2351cea3dec0dd90309bd71dc436187f5087e0e1c1f286d91bc70e946ebc975132224026e8c38d08ee370e22f841e9b7f0b6c21692269b7b00dc01d837905c60cb26dcc7f50d861dc41b682d9087e1b641818973134e23926dbc38707ca0eea6d7c459066136968e387c091db26f44764cc7998e016a6d0c34b06a2109a6cec79705da11dc1b44d89806e00ec3d6875f065935ae01c8037007a393c36a8e449aaf3c5424b8f2a9a5300ec01e90d721e21b548774d038f261c2a65cc03b007a41dc85586d521412826408861710752816409883c908f1b243fd872f0dcd006e00d8a57140a006c01b803b14121d9c3d5832d108e165c4358a44908f288452b8713108e28ca4f8c99112e9211e3f6876d007200dc01d803d0d86211c267866f0dae32e46818d8912e6269c4da885705fe0e844f84d2390a60d442424883933e220c02d4d1992e6269c4da4ce182ee01ea1a6c34d0549333e0a385f8949b0fcc03d4a27929e22964d588a493f3188403d4995830229323adc9b3132a1f0200dc01b14124ad4513875a8f8b091496988a88eb727e43d587270e76333c3e688510fae1d9c3ad87c50092011c025804d14a20d8c2fd8cdd147e28ec51b8a030b1e19646708a2d0d76139c6b547c58f9a1f1441f807b0302355c42984a108b24b02667c7ab0462214c22c8cce9a2b336c0948951113b26b444e4cdd90d6291a513ca0900361eac42880f70b3e166c33f8a271b7e12ac6b94cdb8a0a184a667c4a32581331e6ef888093f3214441c89f901ee167c2cd867f1b5d289e6f589fb8ca636f244dc8f912ce226a4fcc8390f561cec3b3875b19b618842c786171ad2477c024804700960d8c51389f91a3234a46638d23067215ac4fd49f9808e27e466e8d1519c527e651380490f9a1f6402583dd0eb61d9c0238363199e34546f189f91b8534562f08a3a999f01243e687d900960f743ad8767008e0d8c6dc89f91bad289e02580470092333c68a8d9d1b4a17842b58a2699c336fc67083391b41336e4288cdb0b4219fc6db807b030636be6e88daf1bd721446f58def989e19bc6154deb90a219a63348c2e9ba321ac6d78dbd8cba196460d4db78eca1d6c023804d0b05336e3eb87cd0b0e336c024804d00c217fc31249f9876a0ce44fc4d6f81fa04f266dc07b0c3a060c66d92ca9a7b139c6454cdb99b634de69b868b0d1a30fa69bcc430d2e31ba66dc85118fa214450ccc690d22310200dca090e4e1cec95a87cd0f8a4b1400d883f14b2286466d807b03064b2a66dc0f72595327e69e8b2b965630c432b8c589657193c3288c1e94331f343e2883f1ad228644298c9f00f603b42c98b2b0902336c2424c9f8c3a327a66dc7d90fae1f3496681510bfe0f746f784f696571f343e2883f1ad228643eb87670eca1d6c1b18b2b08fa0a9c0148cdb259a13dc30e85ff00f6086410f859b10a219fc6d78d370c6234f663d8c2d0cc6314a66dc5930b0601ec30e91e296571f343e2883f1ad228643b2875b10a6120c1e98b2b0b26160c6b7807b09da327e0c18cda96571f343e2883f1ad221443eb8853259a18742ff807b09ee484c07980f70b36008c013867f0362327c6d78d37040218c45954d379a6e129c69e4db382f2054a66dc851259a161c33f8c8f0d5a1a946b9488ba40e222a666c1af044d327e6668c9f19c2336c3568545186135be2c9807b0c3a13e42c14d698c4233462cf807a94331f343e2883f143237442538db294331f643e6885308c22964668807b02f20f6c50c4cd188c21d9c3ad8d6880371d6c9628a090e764ad43b3801b08c2296466883f300f635a6076836510a6304c676c465172533464298a199826118c5f6490b934e242a00dca0910724b14393873b140a4ad440d801b1ad22864030815d030205f40bb83f325924b4415380290042009467688530da221442c7858709b619fc0d7885308ae3342676d2c925a2214c22b8deb06b633b2668ccd125822d162208445168935a6962859301da03dc02f8a0910721c9c39d92b5258e33b41e292cb0fae1f342fc92cc99db1f5c3e687670eb64b241b182a7005213dc2fa92ce8037282441c92c50e4e1cec50286d1256a1d9c6768a1901e6006c1964cf58fea265e4d389970f81006e3eb87cd050200a400d807b01ee164c96384f7241e17ec96748fd936623f2676c76710a601840c0817707e64b2496882a704b611641954cd1866a214c963835b0906078c6688d6f1aae33346b98d691a5e33b495b803f01061abc2e08505017a184c44b8953933e254a668c4ab19ea36f46df8db719a21acc2e0850501ba184c122895325a7267c46252d18fae1f343b3875b10a60d8c1b08483019a17e4967d2cd25974b2c6bb52cd90a2321c625869718f14b2e2558dc2a593214c24092c79b6612ac6b252c58f562822961c46f17d937ee40485e3245e1be26f7c0290549377e4d6888a9b5f377c2548d729b2b05441ee4d5d8306293607a807a9413281495a87cd0eb61f143d6883d258a0b4407c8a0914ae286652c807a94131f143e6883b10a2286401e886b147a29142cb858f0d6e185c5108a2b147228245194a1981f21f143e6883d05a24b1403d87cd0f8a20ec428801d0da221ac51f8a470b2e163c35b861709b628945168a3b146e2826267865d0d2e45b2502d2b50faa1f343ad87c52572) (ReplayFast.packedGroup 6 0xfcc0a283da9ba319cc51949138d8a1e3c405828b0df521f643e89129b871f242f4883e93e71b2c478405d80ba282a19fc2351f01017652b833f00ba36f401e88471492110c3f888490eda286c4fa89f3071209b416d8491092a0e941818d299202239e4c888e693e7286c4fa838904da0b6c2018913137a238447d8303094e0e9202eca57067e36f4034806b00360bb44f983f500ba34a43e98dc29a5300f44238a49067e0bb46de801b00d201ac1fa8a1513ea37ac6e187130f9620f202ecdbd007a211c23d8d2910222924008806900ba054c01d8a1513ea27b451c83e504da04e47ff4d299b7a00f44238a49002201a402e8153007628544fa89ed07ca09b46f58fff0e2604e443588431472185c52249f3867e0bb46de801b1ba10cfe50589ff067e34a452b844308b21d643b18067007200dc01d803d00d637b467e83311c220e0c3d68dad10720db46f885c313e53b0e29291889a5334a45054e8b846a33ac6548d7d837634b2694c33f1afa1b2c6944e11807200ec67e8d83073e37226bec33f007a211c00d805d00d6494c3e787590ec21d8c3ee86cb00ce00540368a4f13fe29246be89dd1d1640c41f08427238e11b44f6925d043a068451c84f9147a160c515869709ce3842745c47913da3c547458a329afb27fc033803b00d60e0c4fa826d06da35f2745c03913ba08d40928cea867f0cfc5054e758f2a1eb26dcd0331efa06ec73b433f80ba01ac009833f054623c4694c03d108e01a403583f500ba004c1518a1513fe29245278469070e0f94361878f10160a2c69483bb0e26243c37d8923130532e616e922693130b748c948f18e4e203c681433f807a211c524833f14ae019c01d806b0036262465c838308ae27d4226826d21b609b4226849511e1355e185876a9973295c221801b067e26243b687f1109227fc50d82dd071211942018913137a26bc42b864d006e00ec01e845913ba0cc433a87691ef12626033805d0026005401d806b00da27fc4c4838313ea25d4136836d1b720a9452790d510d61bdc522858f09ee43724c4c38d102601a4033800f00ba004c00a806b05ce3c548188427054a094c1258793034247cc2cb858f0a750cfe01e8847067e2922320c975050e0dac1a1433f94ae0cfc32049758e4e25663c987ac8c83019c0358383007627fc4fa844306da09b422f90da867f006c52b8641067e27fc50d844308ca23c63b686c30fe221244ff8a1b05ba0e242018913137a25c447d89af0db60ea442b85c514650cfe40987f1006e00ec1738331085223c41c684270eda1b0c4248067001e0174009803b00d627fc4ee895908da27b40d08a3d0cc2215c4db899112ea262436c871319720a943c9870923fa15d428f80d31456355c3c8833f0e9932e61f0821d1aae0d0424b907292b300e401b803b1d1523c623c8411007200dc01d89dd1cea27b2320ca57003632e440987f1088619044ac8ec3088621246c4836b007a27fc50d846511e20c2c765cecb2291256640989591d871c9c527495985ce0e342138067001e017400a806d149e27fc4ac89dd0f261c248fe8ec30aea11b406984f513da05441164937932224da320c4430fe219044ff8a1b1f9a11946c4871321e53f36221876d0d86212401e89ff1436119495a90f306163b2e36a91408c8301ac02e80130de20a943b68813109200dc01d838d05ce109c1ec832d031227744ac88350f421f848f985a30c82147c51e866110ae486431c495983120e343b6884913fe2774761846d13da49740d08a39147a16b43308857135e26f44ac86350c721a5c28f926114553b0e01c80371ad61b547e68ecb038e430a6b5c039006e00f47e290b9038e3b0a65cccb90e4e293c65c871308c2295c2218d6b21e54ade8a58e7b037640da8a5c1b3038e39aa879c76d0d861fc44248037007a286c95b89ff05ba0e24201851f122626f44b889af0dae215c326853f1ef3159c5104d6b80ce00dc007805d00760b9c23c8331019e27b420889dd046a35ac01c8f719ece3b8c1008f8c9ad704945194cb994ae006c7bc8f710daa36241b58461102621242218cb92582452a65cc03700760b9c23c83310822277452789ed1ad632e46814f719b120dac23088131092110c7b890f325830c2c478ca1b149e27fc16e838908061e4c3848d0323fa24642ba8287132228ac4788791068543ce01c8037007a42bc75b8fbb0952071c89083c31a0627627b8c03700760b9c23c83310822293c4ee89ed1a063dc465cc23507860e7c65c4f79a1e63de452b844308b2452a95ad2b70a3e49d63d1876aa29700e401b90b71f863b040e389dc9a2b170c68a4f7988f2452a6b5c0391ad63e3c0da8f78a29700e451989ed13ba049411a8f8ea1e71b5493a806b00ba004c37882a51026295c00a803d00da006c221845921e64ad437b883b107a452c1df84f90bce1f8295bca1b13fe0b741c484030f1e48aa95ac7c90de201a402e8015007a01ac03690af21e612a437b9121229620dc90785f909f149d636a847924e93dc601c803d1ad63e140da8f70a4eb00e401e89ed13ba28cc11a81251f0937ae1368deaa40f09b46dc51e38f560cb28e3c039006e33fc65a81c71ac543c61c483a4a1df0e5c3f050d78d724832818c38d05ce0f8421383d904224782795d2951b6d3c56034806724e93a2e7c8907b038e))) (q (ReplayFast.packedGroup 6 0xa12965c7f910794b062d392b58a4a18ca956c5c7254f24fc4ae52a3804e054a950c10d02a54a462fb85f50b66054a942c5af0c8549de26786d6a4971db442b4935926a252c2f1523d81d6035290fc2d91309483e25984f8a3d321bc439498d8a4626328edc84d254d4746425921ea393214c8e851c7909247228d8c04725e90dde1bb92e4a31f1b24965518d80c24b026fdc6c51bf535a62ce8d68a2fb3ffc951517b90a245f28a5c03723d1370e01b91da8dcf1b243734da190124a126b7c851249526f6026918e93671e348bd49ad903246c24d5c7d11b85269e0e592b4934b214c6d0499f8392452a4c4c84d131126760208d6e869b012c1a6499585a226524cdc811238d266642692ac9327212c948499180664a824c7c177241d0a4e1758292931b212c91e4135806e04d24bdc2cd07e9101e42684068daf1b0c36b41278062049a37cc6c50df109c6019827084df00cc13744d3806a134a268c03509a1135601a84d4815300bc05440a5805e0292053c02f014d02ae01780aa827f010409f413d808204f209dc041027504ae018812a817b00fc05e40c1807e030205fc03f017d0a3e021828e851b010c146412d806204b2139c03304e50a460218290825300c4094496f909a4632274c04509d11bee36286fa91c726cc471493d936624f2464c9bd119122064de8880928f26f44bd492b937a251a483c9bd120d237e4c788de91a7263c469488f931e223a44cc98f1131248e4c7892a801b267c00648dd933e2372454c99f1151227e4cf889e921f248c487490592462412475c92311d522fe49188be9177248c45d494392de250a499c96f126522e64b788b8930b264493b4259934e09624b9c9a7134923fe4d388fe927f269c49f4927934e25ca48fc91f124d255e48f895692cf259c4c248f992ce23e246ac96711a921c64d68870924b26b4492486f935621ba46cc9ab11b11f064ce87c09317266c3e048cb93321f02464c9930f811d364c6874c910f262c3a6425991960962440c8c904b1016e443805a90ff220402d487390fe016a006c873001921c6438800ca5ef133c3b787f30a96026c19882670db5100e4268402881721342054405909a1012204c84d0811215e42488568c6f212c31b463b909618ea319c84b0c6518d642586348c73212c31c46d98d861b6236dc6c30db521de3bb8876a5c3013497052e3809a4b8a96ec04725b936ce0248db2a513011c9444d038d96340a00dc84f00354a9602692a4a5570b8c9555281909e4a0292ac6c924a9484e0269212a48f0b9c92352398f3a48e292fc04924bd468e42791a287f321441fc520590a248128fdc2c323f504be01c812ea3ff0b248ff51dd80724772151c04b05450a9602582a4854f012c15342ab80960aaa27cc04d09f113de02684f689eb013427a44fb809a13ea154c04b055109fe01d827ea317012c8c5464790a2191a322c8510c89109e42984268c972144325464390a2190a324c8510c91469633d91a490c7213c43140b5806e02d2059c037016509963678264897f1b3425f4133807204ca069c04701a5035e02380d68e231b2c38851c5807247120aac04902a9055e024815682b701240ad41598092056206ac04701a9033e02380ce81a3011c06840b7806e02da098c0390261054e02481528dd31b2437446ed8d921bb2387c6cb0e1d1c36365870c8e171b2c38547098d961c2213ec03b04f90a1601d8284850300ec140428380760a0a26dc03d09b5136601e84d889bf00f426f44dd807a1372270c03d09c1107e429841e8843214c210442390a6108a212c85308491bae36486ea8ddf1b243774867909e219a432c84f10c92186427886090bf213c42f52e7808e4b9a967c849259d211e3bc88469b7b1dfc6de528790a24a1a929c04b24a547d601e91f4a30f00f48c34f4f8d3a3d3a437c86f00194bd6067809125e7024c3b544bb89f21b3425d87e0a5e3394c7ab81bb1fb94bbe3b182f305e21f84976c5b10b6600aa975c76325d534560b580351a294bae3b08099248943f687e909d094e424287ec4a9095643f2974c027003e14ea973c0ed0aee4b72972c2e301da03cc1b191d706594b8e2ba92e1897213da96fc7c70f9e20ea96ec09301a14b6e176847706c94b66023804b06c523c636582a111e14b5e3fd86c90dd220f41669140a5ab1fec397883aa5a7106c3b552d18ee209b4181525d871a11e492e52cf9096321a949c8110f2a1b2c3939292908b2114966c04d0bed4b2e367876305020cb2964c4a9212d468625384ab215143761f990dca2db45dc87586d522d91b9e3fd91a10dcd4b1e25484ab1d3206d482352c5902217e43e4883ea583051c30e92c0908b20442fb88450bf14b0640885f70bf21434422c4bb09ed210e42187c3108938467638fc9038e42fa60fc18304a527e630f89f89537384454d8c1f0cb630b295ac1b3038e39c2913c17902ee20fa8e3c61d0bf5464e3e987cb228320ec41e818507e943ce30e85f6a1bb0fc403d50dba1b6072c0e78e4ca1b73f640e38ed8a1ab204c39d83f1107941ce83f8f8d073e42a2818ce7d1f06075485f4fff8092012c1f04fcd8ce2133c5974f79a07e3fe40fc8f229e2b005c00c81a89c233844338865f18a53846556865715752cbe7e7906503763b3252fca5f046a08e45614a5f965e08fc52f4ded9026) (q (ReplayFast.packedGroup 6 0x14c29e855b1cfa40c403f81292806029a1abc357290642e2a3bc18528f90d5e1ab8185213e13f49a994770a050d5e0c2806f09fa18641ab94810b4151d625984d886af161c1ab52bda57a029a1abd483217218640bf8f83030a05e4037807509fa153c2ac855b1cfa51f428185e70bd612cc90984dd28ea1e4c3858261290a0f6c1ab82a3068e424aa42c26100c201a403a87cb0dd25214151839100560ba413e548580ea0b8c13e435784c2430484f8ff11ac635941ed87e105461b94171835720f63c7c116839f05f6081c5695483830a427c28394772185520684f947728ff13f486185030a0e13b426c90b8a8fb427ca3bc7ab28ed030603f80c080fb015c0298207133a22ac44c80bf00fa01fc73e947b8abe02ca458c83909cb129c84f419781da011c02b84fd0ad2003c03e80930122021c04794751cfa40e435b90bf2182070c31888b12176140c272819702f201ec16a82d328f3427ca3bc4a7212522c602b84fd09ea174c2f681979fe2040c0fe8197027a22a4458547589fa358c6b285a10efa1dac3cf879309ee140aa39c6dd09b951c604380e701a151be3ee87cf07b951b604580f3016551ae299864aa3674bb4a2285f5029a46caa34c2cb0501519e1c383e50749493e01e924ea8cb1b8427054638902033424154618b5e17e2a2fc5b90fc151763f987f50fce2ec25a5cb4b088e301aa2dcda5131151664258c84a8af05f41ff5455810602faa29c031006a00cc7c954519c1e367c37b8e18a89f1704094544d91aa016a4b3c3c502b11c8602d89670e41512e6468715191151262d685a518a9511ea238bcb0fee318aa23c7e90fd62ecaa22d2ed0bf14d663f89358a8871f4ca20c7df0bf150fe08b802a868b0b741a2520f8a16483aa1ec31704fd50ee68683a11b192996215843f08822992a1cc35101d60e0a5adc76d0eea2d6a45ec4470862110c59f420f88e60b7410788bd080d50de27185e4a86b172c0f088bb128950ce173942b27dd50c6429838d235550be0bf9202a85b0b9c211542b8f961092a14c0a303c14ffe1c693fea84f0e5421254258c0604942d285caa84703bc05b542182ea0562a0fc0e901a9507644e88a6a8371e643b55419811206a2a0bc90711f5505604781a8a827039c05b541183f23c7aa07c8ff074d50363fb940b87ca0e1ca04c125074d4fa623593e8a7470e1c9d15407857649e29d8c7ef2761501622893218fde4c829e2c76f2789500e44788a0a8030e242158404a7ff11dc1768426a7fb148c2a553fb824a173a9fcd26911654fde08a85b9004606a29f4c139101a4fa29fac38508494fce3fc883aa7e34bbc20f53ef8f12114c43053ed85420f829f5c10d02a94fa61f2838707794e8623682d927414f9e0d59038a7cb10a413383aaa7c71e2443053e1871a1f829afc60126bd4f7e3cc881509e61c229eec26d0fea1b629edc81110754f661c38996a7af10dc4c453d58ff220fa401c803132d4f4e3a28856a7a30b8c19753cf85c60d929e6c2e30ed54f2e13683a4a79306349e3c5a70c694f1626786daa78714943c88572a78310543f053bfa4b21daa9dec90f0f814eee9778424a77320543f053558ff64d529dbc7470c654e963f8877527494ed649e8948a767021c01553478fe24d1a9d8c77310ad4ebe30385c6a75b1dcc90c53ab8272139c2f253a982e6054a9d3c28b06854a5694a83baa74b113442b53a38d8a202c4cb521f8f22487a9d0c0bb0f220d129cfc8c9135d4e7603c80750c554e6e3a49340a7330e2c202539782f205629cac9050f814e4e16382a8a7231c4c374528d834a068c20d928ca71f060c315807304a14e360c083fca2e317748b8538b831610129c4c41103554e1e81481ed1ea10c8e191876aa70b05d40a945e38b4a178a9c1c38908114e06216937f85b6101a9bec79d0ed54dee2d285c6a6f31044241537785ce107a9bac42505da121a9b9c09101ad4dc604580b0a6df060403d52f58a5a4bd29b6c65f0c6d4d564079354a6d726e49b4c8b903b94d9e3f09365896e13629b1c7f7132d4d864f886d6a6bf1c4c41d535d80420e5a9aac7250e1d495609281da8e1f1c24387874f0f3649549aa82a2a6b7097c13e5359824a113c2e7885726af250c4dc535584b61ba29a9c4b309e94d46267934f8b8e151c4988940a603062c980534d8fce16b4303933ea69719f498c472d8c3e1cb441d534985920a8a9a3c44f10ad178e30385e2a68b1e043fe885e9343251c4d0534390ea2522373c7350dcd4d0643c898aa6371e0498d533f899e4ab299ec08f019d4cee3fc92cb0a3a20fa928c52124a14ce6086817702a54cde01384f6a66b0614315533385ce1092998c2d107e94cbe1b2836705d60a9a996c5e312962572995c17d02614ca6176841ea64f023c06b5325821604c2991c679233949de3b79276a27f209c411913ea2eb45d489c52ad8cae4ab44c65219a432215a990c77510ad4c7e09f931d914a21ca98dc7fd23594c663c3885ea62f023c9445315811e0342989c75510bd4c4608681a6a61f19442918992a61b1b5c985c5c72613250c4bb53078d02217a982c7870cf6217a980c2dd26014c0e29986790c854c0621e8857251e101a97fc0ed01a94bf649b895ea5f71e1c4305175904a45d297cc5ad0cba148c31952f58cee190a928c84905ba10f492852e58596) (ReplayFast.packedGroup 6 0x1247f88585218208b42b5820713cd065e02890bf007a013c84980c1217a0d5c27e90c30a060134259807b058a0b2c1689087213e520c2a7855909ba0f4437485eb0bda179c3fd87fd0c863fc41ef83b5104a2f5c5f4865917bd049e2bd80d280a3030485e835709fa1adc2ab84e10c4a18ac2d0872f28fd013e27e804f1cfa01440cb90bb09fe42e42ad80f306ae136400e8127249d065e0278e7d00a20d5c01b80f323be049e16a84e480a313f486185030a0e42e42ad9474809f030485e835709fa358c6b2809b009e41ec01d80511f06049c86185030a0e013485c84b309ba1364372853d0aae153c85f903107a217ac2f685e72182190c7f887e12902097c14b8f1f04de00ac0478197207218c454f429780a601fc95e829687a318942c284f4852f030485e80570ba617b48608ff101fa081c09e4127809e41ec01d80c1217a0d5c27e82cf024e42e4a3288db003a2c0403d4127809e41ec16780510076026c06090bd06ae13fc85d91df01da3c7c45884ff21763e0c06090bd06ae13f4314862b0b321adc8188126851f044c3f0426f803e0064076857b01a601ec9a992130f360a5c2f5870a84ab03f40944127818242f402b85d30bda43047f880fd040e04a4a0e899c80fb097c1404051809e41ec06090bd06ae13f46b18d6500a242e428384ff218642ec03e8131059e009408580ab8dbe0a0203ec82d0bd618a2028c04f20f6030485e835709fa358c6b28131004e137426c86e10dca140c08585eb0c4a16149a9404f809e1b747c1404f87a2095404d835709fa04640559031009e42e46b5805100f600742c44051818242f41ab84fd0d6e01f2027c0ab0136046481883d104aa030485e835709fa13fc85d86b7009e3c7c2bd805123be01f639d862a80a3005427b87270c55013e12a83d10156026c08c903100fa421c12b82fb00a60144027805900fe0ce447a899104e2046c26284cd001a2234054407d818242f41ab84fd00960b2403d80151ad613fc85d90c10e0a13e427b85d30bda15a42bd8ff100fa3c7a055c3d104aa0bec06090bd06ae015c02984fd015600140048257051e0294843888d00960b2444f924f024e42e41cf8599213e20e431540ab87a2095417d80c1217a0d5c27e80ab04de0e7c84f82d5107218ac2cc90b907f6493a2ccc0c1217a171435b90be84df015c029805904de23544518891024e130e00180a487f7014c02c84fd008e007478f84dd00fe1b4458640ab82320f4412a82fb06ae13f426180ab217613fc85c924f0092011c00e8ff11e3e136407e855728f90a3e02b8053000a0024a0140ab84aa0f441ab804d05f6130c92790b909fa01ec0088015018242f402b805300b202ac4508129025a000c07e80ff073e02947f89039213e22342f6883907f623440aa84f9079209c410e86f1210e13341478f1e8157014c02c888f11a602ac26682708987015c02c82c905aa421c84f8257073e04b4a3b826e87a3140c8618507217212cc17d8267018242f41ab84fd09ba136429e87830aae1ba485f87fb0c5218ac2e985ed0b0a3fc486083d124063e0a1e8c05700a601640ea80fd0156223444888a911f204f41b981e3040e0cd497f8f1e84ab099c06090bd06ae13f412a90c30a06141c85c84b309ba13643c185990dd21fec31542558dba3e0c1e890b901da3c7c03f84ff217601c417d80c1217a0d5c02984fd04aa1334054888d1122222446888f92916002407e89911fe20e7c2f6909f107218a212ac3d1217203b478f807f05f6014c028804f00b209541388b11119a234407d886f111a130c05442558dba3e0c1e890b909fe42ec03882fb018242f41ab805909fa095412b90870e0a0a9419a88f504e60e7c84f88390b3e18aa47ac05300b2233c47a8372a91713fc85d805300a2013c02c84c510de095412b90870e0a0a9419a83728dbb0d5c90143d187a201fc36e43cb87960f043f043d187a2030485e835709fa1384580c59929150f461e8859929190f461e886dd81da3c7a1e8c4fd0da2136425b8029004e1b7403880c1217a0d5c6b18d6516023fc45888257210e167c312862b0bde1c943f083d1054d2c4617d809b018242f41ab805300b213f413888d1111a029409890310d6e522a586c0a504e223544484b01826e02e406090bd09fa136425a948d096612dc35b8591217642fc860822d0c8615ac1038b11161a195c580548d818242f41ab84fd291722c43155403814a500c09448db8dc21372060c0c1217e141485c84fd0a0242ec25985898aae1362060c5012176013428290b90a12430c1ab805309fa236c90985690af63c7ca45853d0ab6162473e924f00fe0b2416782d3210e41ec849833905f6030444a80a8a917140485d85052172520e27e947491b7193430086bf29050a3e0298059067201fc14780a91bbe236aa41d0c10d46140485d850921861bfc28290b90e0a421c0268357290603b407c8f1f06ce424c19c8b8aa9071cac927435786ae42f428290b90a0242ec25984fd09b20d5c85e85052172140485d84b30a12430c27e84dd0b0e520aa44c0890165521e25986dd0b2e136aa42c0950351520e39184f6a8ef2354451435782fe05e47f8835728ee52062b4805309fa430c28185070af642e48608f1f0966081c26c853d0ab6155c73e903100fe02fc05388959bbe2252a3ecf8300ae)))) (q (q (ReplayFast.packedGroup 6 0x33a28fac6d51acd3cae0b0813c9bb312a46f349db8166276600f813093af1f3c3ed85f89397272c4eac823104a37624e5cde7104e38624e4c86d0109271e20489c58e9618e24e1c6c90d9e0b3c14049c1a54e172a438c76f099e4c3238ccd670b8635b2360cceb0d66341a258c68b0b5a18d2042d4d729aa52a42298789010912b636486cd09b909060338071095902163e787590d921f1c042823f048220f441d87ad296a53740c28519062a0e046bc8d5114961b546b3855723e9090639d824100ce12b61c080f3231d090636486cf0e760a0439c823f0ec61b2c36682f70482354401987ab29760cb46aa8839006e157c05982b71ada136c00b80871ace437403d8ccb0a0a0a9c0ae803f01be354c1a2c33900b50906a6794c8810b02143d582408487202c234891305163caa120c6c90d9e1cec14087610fb61d8c196855f01e602cc044864b0d01021621487cf0eb21d8c36086c90d961f1c17b883d10761eb41f194b529ba0614901851906d60c6c1c08379228212b425887190f1e21c42328989123248541a28241010a27544eb4241875a38146628d791a1a0f141218241047234ac07e813b00fe229c490cddf014921c64e589c9298d021623280848e3327644ed807a896327144e3807a895b27044e1807a810b1fd41c487190e2e213416e878f1312246448b91b9242a23fc4908343068a0e9c1d284ad00860a2437a803102ce1b4c1218997130a21fc08084b1010a21c2a6bd4d7159d5366038807506fe0b5412994baa9af535432694a908a610a411f8c1129ae2f2c59c838908ce062c202891b1172495463154d78f12114ca54823f18221d64a6b8bcb29b22faca6d94dd28ae33aca6fc12518c553761bf82d50f59536ea5d831506fe52f4a698173029604c2a6cc3ad07ca0fdc6ad54d78eb21b2436594b5299e52b4129807700ea05d439e94d30f5a0de42408bcb17d60f942318dcea9ab1f1c3c4885ea9a71f3c3ee86cb0d9e0f6c1ee847d054953466c68d0d073e379aa67c06700d2094aa66c17d2405532e6f384a51b89374e6bf86d51ba552d6a5a818100ce094aa63c18500f60b44a6354c98f9e1f1ca5a8c1f107d531e166832ca98b03cc2d04dcd8f9e1f1c6e654c3833e066c92254c1859a0a02a5fc4ab19e552f66ad8d51073e33aaa5dd4b72973356c2538d54a96f12a42558da8a96b52b41fd54b386f21eb2a54c453181252a456254b1899e139c70354a9a95206240c787610fb6192c63e54af85aa0fd2a54c7c70f1252a442f54ad80e203d4077918ea9532f0ca548c8d08521f7432694af296634b4a56940108c2118ca588be301d237b412954b397860e24a5954af97860e2421494af296752cc24b9400a9671b246448bc30fea245c47f94ab09520e9aa57c64d178652a46468429295e085410994b1295a5002a58c7590fba118c2328be3171637b490693cea95f19345e18429295a50042488d5b025e52ac67554ad923622e4a5654a988521e245e18b310712119c11a8405123622e4a54864d295b076ca55c12518b552a63e3885ea94f258c94b8404a94b149431b54a38f0a46b2a50c4b309b917ce2f885f30fc1527e12d827ca93b03c4058549b871a205c1ed549985024844167870aa92f0e4c178841ea6931c449a48708a92b1bbc16791aca92705fc8ee549181d24cf293ac7a924e9523e0248047045d52360d089b12901522ea3f8424a90714b433b8646a9030684a3f842693631f7c4d8547f8ed20bc4179917aa8fb03d460f54778b5a18eaa3ac4cf11e951ce1668284a8cb27cc4ba82c5153d500e3fc93eea7c3204c1ed53ada5f219749d652bd84da26426d0c6c51b41493e3fc9280a3e3081478e50f182ea055285dd3a312b942e609c8ffa928f251c4d749b18c9614e44d84d6b8b5e17d26b2c4f3102a17d25f4c81316a92d7647981a10ed2109a5aac85327c12c4629683f8961b0684a354b0185960e0a54fc0f90705284e1f690f0942304542dc4a0f871a107a4f3c98711c12646a338387272924969b284d9096617d247cc9f112bd23d636b88db8a8e2356499897691a71dec42f48cd859e0a12458c51709c1228e1c388c8913f4cac41f456d926e15b2449c3e30c0220fa448c2db0805223e12d82a291131f4c21246e583061b8607b82508dbb1cec02e807a8bdb20cc41687e08287009400f81432889156608585588bd7044408787e08bcf021c07380b1016651c406785998a521e741ab45618aca15543b5455b87260bc4212455982f604c22a7c6ff0b0213da096c0e1005e010407e887f113a04b226ac7a50f3e1daa096c1c70251016607f81b302510156492889d00b20154094812d001609ac26a45038a221c143be91f109ed016e02d88f906e513962328469179d1346268891f1125131603c807707e9002609d800905190fee0c0825287bf0b4c42143d78a2213ea1e8c3d10c1618245aa43d196ae180c5ae43578f164f3214bc0ef183d09be40b879b05421c2a0cbc5530ac21daa060c2b9006601040b1927880a30f7c3e983d6809f013c84980f9009e424c02890b90a0e1eac8614051807a013c849835709fa01440cb82d323be01ec85d804b210e13f406090bd003a51cc0248ff1217e0d5c26c855904de1894315881110be20e41ef909f076a283c025804907c60ed41ef8a110cca284a137c0471e3e) (q (ReplayFast.packedGroup 6 0x32d6a0e8128995716843be8566994b02441a580d299230914904812898e703e48e64c57869e0a9401080d2973700d428292788b13144c2c4499f933e38dc0db8e40958f1ff414040558f121f1c02a886095530cac19880f101652a9e0479244950b50ec6fc49cd8ec6273253ac049009651ba4e8cbe308c630224e7c8cf1afe37241d08cf8939b0cc4490832e92a349e44508128929f039c04380ce92431b243679468919f233c67e839b19dd233e1ce839f1b05130e03a920284e751341394241848207240db8ce8848333f40d98d3e847700c401a8d00810b021465981c719f902160e48084825b005c02f80b281f7021c0694085839a328a02cc8ab0279015602a80850f8e1e2435b885e80ab342c11d94c9010a1a8422987cf0f8e1e2417b885f269619e4a66812d103620ec16a805504820164683816f01f633a44678ca3036a27242618ce703d2263c67f48cf863652fa07dc7cf0f8e20ec3b1948923c50166120816700b203ec0e381b3197a52246a340fb85aa0bdc07d8d47095636ec18d8cbd1392130c69281e9131e37fa261c0e10102233a07dc1ab2912078c65e80e1048a125c4618dff1bbe0884052807f19bd01660b386c90d9a137ca6482f700b203ec6c38cab0b86336c0708951038e377c2618d14820306cc07f8d1481f7016417b810080b31b2436684df0636059c1209489139a170c66d8951113a016407d410182ce0b5438994cd0d921b3426f81010b8632dc07081c7092e37f44c78b9b139235140d5822103c63364122807f1242230a080c64d02010e8e4c28919081104060b394c9299a1b2436684df28a6253c5538a85139e29d45478aa3074609ac3b78101196e1b5c24b89711bfa46e44c7940113923482080c52302ce141466d8d1512aa03fc08092790c72038490e494f82ce071c11a8cb7092e336c65a894f131e22946528cc10bb62672442c88519b527362558db481f712ac69a40558f9e1f1c41d881b2992533436486cd09be514c6a88d6d1ace33ac2e18aa9158e14140b585c30c2625544a88d1513a227344e7805501f603fc92292791a5a02240478ca901b6332a563c6c90d9a137c6b3850510365334675816b0b86184c4a8889d12aa53246a882d528a62b1c69681bb01fe32a4095831b04d6355424a8d63131e3444020927901b2037c059808719952b1e6a886c90d9a137c6b3816b0b8614146108bb3146a09ac93c80d9013e52246544aa98d92317a096c23b010a533436486cd0f8e4d2c26f8d0b29921c6c0968d511ada35e46b38ceb0daa208c2e18c5c825b08ec6e9871b0f120214a6686c90d9a1f1c9a584df29921d6436586cf0b1e53743d684f707fe0c6c1bc815d02ee0a940968d071a1a33bc6808d0519e2208c36a86f7192104b63e787db0bea1b2c0968aa9038e330465e8cbb195a175c6394aa98d921b2c5548c571b163824a2886d5158d315e3658b9b0b86315c6cc85dd18e71bdc4118c7295531b243658aa9154e1c54555412d9c3236346958e0d198a369c28285c3055e04b26eac07100de0ffa6e9c07700f20ffa685c7890f8e2efc0424c7f9c16170c6854c579a0a170c703423b8f121f1c042823b177f1aec42f4bbd82ea08641254b9b99ce170c6904b8982f6480a202c4051593076c45c891a847708ec521c7ab297508ee36487c7010a4d2c366878909be08ec3e787590d961b3c6f3883d0b1e1eb4521859d062a0dfc1bc84f71ba60a946ea8c910dee3642560c1070265290e3e3885f0d6e272a520c0db24f127260da89c88477290411d808508a61f3c36486cf0d9a1f1c3c4882510be4d2c41e867909be290c901813300ea041c14084a90d9235446b38d2d0daa302c564818f18fd290e36486cd09be2094a5d84a9062a35446b394bd0daa2f12520c23b095235e24e4c0e101020794467c0a51117222c122423d9182229409d423b8476021436486cb0f8e1e2442f823d0e7a0b4ca5d423d8f8e1f3c35b883e84771f3c99d85170a3a01dc4e19203095235b467594bd104e1c645d840858d921b2c3c480851036272411d823d119e29046ad8d7914861cf428e88271ad9290e11d8789010a272411e88cf148235e416994b89483206c36486cb0d9e0934a6794ad04a601dc03a817502f60a0439e94d329a2379c4eac3e91735233e11e823b139202143c48713119e356ca6794ad183e272a467c6c90d96233c38a83ed1779233e1f68bbe8e3b144c256423d84761e24a5a808510361c6c11e8d788e371b24365828985aa1cf403b83fe847b206c3ac882329ba486c6b6423b9392021440d87630d921b2c367878905ee535c6ec8ac1047608f44ea94c9065a0b44a2b83ff00ee12b4a298a410e2a1c6c38e8bbd1486315c43f8379024a233c1528b8919de33c41448270a9931b2436794c094831b2c64549d5810a27246ec8ac1047a08eca6b82310d962754a5d942f062a29045df83ed1962071c67c4a418d921b2c36782f70e2a1c6c38e8bbd1486290443f837f06f20fb446782a5171235fc13882891b212b0636486cb15821c5455f4dd9a9ae53244e480850f123314a658dd910360b44a2b83ff1a1a01dc0c281c71c3212b470685c31549532e3b186c90d9e0cb4a6094caa9af53243c4831b0eb21eb2a6ad1b911f55326042881b0d921b2ca6c94a98a361cf2986c01f016534c669d8d31073e) (ReplayFast.packedGroup 6 0xfa45ce558f8b4e18e2ac6c32f078e4f3aac5c049008e08b2ac4c0ed26294a261b0928906d148861c99537084d2dd62348af48e031e043fe9495007a1b243f0828f097a12dc3b585b916ea0f646a2870124412dd63fe8781197a09f41ff922102921c041f04af3a92a01e428b827d0dd12b76579846908d62b72579caf308da2dd2ac3d47f1362109aa4ac6ef292a09f288cc38d27fe16bc0d285b522fa0a6c0155115a2323e942e19114ab0b0e3423c8426ab070de491c558185da11ec213490d811202d21a1c3bb06864854486557f90d2318aabec2a12aa60f841ec80272af705dc0aa557997ee118c5ec548b8342522aabbc10502a955d6296877d251955ce175829b04c955c62968646aadf14cc946556d8c8a191c2db8539005555ae14f8264aad316d429b8642aacf1dfc173832aaacb54dc2ad556385ba1e3c1d1c84d07455586215826d11225354509555f887e0db416c92d0aabb0f94231911eaab71e5c17183790efe0d84908832aaab316bc4d6555785ce283a320c64113e55556171877f0ed5554e127826f2aa3144427a52618efe14cc930554f8b5e4bd2aa1c38d084954de0108025035135be43287551add3a26051844b1d114a0e3c482e7250554be35e884299a31674668552b871210d49c54891871210cc44846dd8e721b729ddc85327754fc642993f0a51b214c9464c9182ce3242977c85325dd12ee02684baa3a3148c8e854dd8f06550aa43c06f23b94dee284952a9a4b1fbc9bd4083810634920a1c06902854cfe2869486a55b169c95651758fe64cfa89fd13f22e9463e3a8918ea87b0594a9b4dab809236aa7cac67b1f291c0616487009a03059468049c982c2272262bc0eb18ad1cb63bf94dc8d8f203c39642598d8e0962440c6c711014736288952e8af314442bc40ab859e02aa073c0e7239927363a889cc8a9f14442a74da18f1a3682a19c4532865501633994049a0f0b2ca1e496782ee259a4cec15f13390d36162834c826b05ec09a4087810e341a447c2c3111d52860bd91dca6a7142ca5040fb81ce03ea971c50b26a51d4e28692e280371d4c00d52138a16484a8fdc03b23f555363ce80cd06d1552e0f681f11e7d55260e38fa894271fac50953d186f24f42aa3c18f0c6d5516a288708aa871c8c2ab91acaa832474204553f902e1c42a9ec51d0c554abe16892ae8c1f0b2c13e460d8eb624241dd40578c1a015c307553b81e602daa9cc5190c51542e215950aaa6f1774081813eaa6b087498a553380f201cc3cb8382aa630ad436a825704e14bce3fd86e8994b03ac0698ca525e554be38284f6aa5b185c2fb544f81fe05ac0df944eaa570b040b88882aa5303c4a72552781d64cf2a92c0f32a47165ca44552181ee094aa8fc0f30abe5222a8ec6bd2a2952d60bf94b50261546e00e84d8aa331d3c3af832a957712d426c4aa3955a2adc55186651575545e40885feaa2b03dc60f551381da034a639c2d318e51bfe04b80950ed515e637f857909ed4c960bf9324aa2303b42d0550f8f2a14a4a86c77d0ed5542e1c48a8f29aa0e9a0d1d17b034600aaa84c7730a4619742a34dab82ea36aaa83cd052a0b03ac8d8537b8cde4deaa81c5210a8d54063fc934aa9ff4d1c1c3939ea9fb1f243e8883ea9f717dc40889ab0be953e636686cb0fb61f3c2fa94f78a1a13daa7ad4f5164a2c4c34b8b2ca9eb53d461f869b18d153d634e869918810d9e0bd824a86bf0d9c3af835ea9e72fac5c8824f19313e5629687870c861f244334f939f2a16fc7c954f1871a4ca2a77c0e9262953b63e583daa9d703bca72c08901612ab6a72864f0caa194c5564c4f956e313c3398c7aa9031f7ca404c1b98362a943378a94983719d43398c1aa9d31f44a73c7c9107537ee27387151bf55396a728ac30cb22a92a72c6610cb6316212ac15f04a9538e0bb83c502a5538693c89550c21536e3bc86e89a8f13d46a384f8851f045414754d980ea01c412954d786221daaa67c07500e2092aa65c50724f152fe12b828ca973065c05954b5803200440bf851900f5222e44580a6a95b14342bd84f4918f49e44638244953751c49738a9aa8f703cca3d54a3830a382a199c6b9030618aa194c3290eae0cca380c7010f2e0a92a4fc7792359137628b84dca8d3144427c545784fa528c14045638ac602caa2ac0ef01655146259850b09b1513616a807aa80f0b1c1fa53eb84224faa90ec72f0ef21eb290dc5eb02a90f561e783d50fc1482628784f4a3c70b9c91443c7810e039c05943bf878e0efc3f051cda8e211ec07d51c3859e477a795c9ef13da01ea705c2d507fd381e0448dc29bff004400c807a9bfb097c1cb44d1801e005c03d400b8016000c2a284d1014d37be0378dd980e618aa6c3c2d50e7935b60f88f2a9a8f1e64385408b811602343b54d458586527a69fc3d3241534960fc8339017934860fc945492a300c44a84d0d84424cf2685c17927d5341e07380b0993f00dc077807a983315dc54dc57d0ed52a3e2158465131119a65478c9f0cd237ba547c9fb193d160654d8581151e19cc3378a92951f160455186751831160633086590cba2a3a2bfc57f0b021daa682c34b06aa1daa680c5dd027933f636f921099df00cc0b280410a12501a673c10d1b65337e01180d299b305fc0984ccb80e6470a660c021019d32f616a82cd0dd1))) (q (ReplayFast.packedGroup 6 0x5bf64348c8eaaab1e5caaa56fb8a2217dab7cc5f90bee16c427b56f781f6089ab7ac2c5070558e636285252c7159762fc85f70fae1f6c2d985b1009a5972b79c431085a2d8ab78c6071f615bbe33d93052ddb1f2432156eb8cb6583ab13d6272dd35354a9556e787da542ab72c449088629dab71d0a5299a3e22b56d6ad084d5b8620b876aad4f5a9c3ad56df86f20b8cb42440788ce101ab2ed65d0ed55b767a5901f03da42fab6dc51309c14e4613387fd272158ae217865b031e169c3f483892c56589ab6cc4532aad2b9e0928ae6968711142208b42ac1f213440384630716583cb2756198dfe5862b6bc1d31cc94d26ace93489bb3307c0c18dd8adab114c9bb56d191d6258a451c8071145540e32796d0a79b1e2402a93cca6134c242e551c1a382540ab69c03d00761bba4eac3ed13a95b4634692c0a2eb169c8ba56cf840e3f7a99acdd32669580e2d29602ad9b119456f56cba5120a6c92656c98cde19cc54e56c7829e16cc08b56c58e4609ba401c6c5100546a68d486e8ad871c5461b56c18f2e121ab5fc7cf071a11e4ac2819d1ffe066492256bd90324bba6b6c8a91ad95aee1f68b90abe30b641b695f0ad73022c05a56b7a8a246b2b5ac66f0cb230bab59c18b046a0772b58c7610fc159ee1c587ef2cf55abe23c948ca9c31424a7054838342520ab56c2e708bd5aae0c78638ad531fbc42485a52c095a9e3a487bd080559ee2d2967aad4b06440c58abca8c3185c4089460ad4704dc14383e08bb317644cb56a188be108ab4fd6552209134e36a84d2ad3b19649e3558f8cb2563ab4dc7fb29295a6656d823514d55a5e32c867315795a563e48648ad235a4485f569383763a0ab48c41121655a3e2679502ad1b0494505568b83425612b44c2ed08f6108ab43c26728cd5a16133832cad07203c38456818f961f4c420567f8d2e4b02b3ec1f91ea549463b9879124a159ee40691c6acf3063c7fe5677a37249a4218865923a559d6025804d0e2159ce3b4832c851b0a3446fc8df115559c634d92c09ffb169c7fe566f83124ffab2ad655222159b611a818d03b559ae12d83dc9117020407081b5111559a624684a5217d58163629604accf123c0ed5609ab220fdcb048fb303122e2490181332b764c36037930caccb042c0995573871e55cab31c5330c8d59860c89595123a5002877c027005243bab2fc9431205597617782eb0055596e98486daacb3063cb29565788fa440ab2ac48f212d594e23282dd080d59464c08da0ac4f0fb4b13564f88c64e62b26c4cf192d592e46a93fcac93028c75e563f885e119416e963eac8f171cb22c9431315590e3bb842b0fd209b42678a131bae1b6ab20c6c50f1a2612b1fc18f2c4258f648e8406ac7716bc3f056398f1a261a9fec65727f958de30c8186ac6b49a4aca5633902a1d4ab18c151045158be01484d7292958b61c8802aa75f16949d7562b938e23eab14c79d0a661daab13c389281158962158a12ac4702240d75621831e5652b0fc81705420f724e3d2692372271ab0ec8bb03b5586e10a824aac330a3c0d75617ab2a4fe40ef5615aa825652182c30503ba22e44745613a4d218e2b08c1b320a9583eaeb960d922e582e31c8747132d582682a8ac11f65581e0c78b2cac0b20244cb56038c0e172ab00cac11f51575e426895d12c6265c94b8749081556f628a84d8ab2b195cade5131a262575caca55ff8b4e196c7fec5250c713c9e8698f27040e3ff2afec023004e069a28bc4b70a2e136256ccafd085a2b628f2c77d23c957ee32b95aaa7b3201c9ec55f983ea427aafbc8151a0557d66ea91e0abe7240c45c81deabe3028c3bb8304abdf01d40378382abdb163c62555eb9f7e3af40e390b2abd3181c63c55e78eee2612af2c2d107053c867fb82071e41578e78e8fef040e42d2af0c1d303aa42caaefc4b50a7544c6aca85c10b8a44c2aeecf231ff2081c86755dbabb2406c0fa8efcabb307c40f68f44abab552caea55d79f5a16fc7d855d5a1523fb41038f1aaa97552c80881f51df5574e81a90a903fa3fb2ae8cf571f1a081c77155cf9d0a38941038e52a23706f481a5117a23a446c2df9116ab9b169c34d863b8a4a18ea77cc1f51df1572e2228ad8ab930bb421155c7a8fe26c421255c58ed21092ae1c5c51f8d57067d2904b03763a82adfc6c510160a2c30655ab8fe6133cad595bd8b4e56daaddd055214e06d475755b9872a0e3409983f71f514bde4f8893125ed393e0e481cd1c9d56de2918638ab6b022c05955b38392073471f55b1a8ce2a02ad7d11f21fe127c84f55adaa9e06a2554caa901120cc2ad5c8f90db556a607880b6ab4f099c4c85047888a11045a34f9fa0a206fc7d54e999d323e7c0e59046867f049419f54f188ee53c2ad2d49515e61362924c02324914dd69ba84208ddb1fec39293550dd21bb428584b30f061362ad1c07300ee092a823cf9f037e40ca818d1111f4617048874e119c2240c40e581cf1c853e7e7b481b91ef93a6684b8fa50366412a09ad047038606e40df8e99211e04d47cf55a19f6641540dd8eaeab2356445e583e517d5567e5f684691725567602684f10055566e16382a4ab3303cca7253ed81ea092a881c81727d94256881848d091e4252acbcddd1bb62322acad1371f66170c89955938ce2196c6175103a206124c852559187da) (q (ReplayFast.packedGroup 6 0x26d44d7899724d24edab9bc5af0c965cdc9025739878e0cb243ad19710ea4f4c20157378a5a1a22b9ac673087a59eab89c7792e255c4628d85a0938b0b74b88440b938a102ab99cac102660e5421055e7909a0b6caf355cd8a5a5732af3c5212bcd5cc640a84f31aca339c2ff55d7834226c45ae430188e20e2c0c895d685f30be41808984ae5f250c2e5572d8ee2221ab95c99710f21d1c31c57298dfe06bab93c64d26895c960449454ae4709b49ee8dd707515c8697685faa9ab0e2416d826d081253541d4454d8146133c3b889310a995c7e2d79430ae3b1bfc0d3571b8b964a9c31957198ef62192b8bc0b906d15c560fa8f40ae271c8c3d657118f2214844c346fb8e261bea4ccc43b13324c828c2c1910cb2461448d929710f226ec6d2c8570e86563a62bc5a7024a1fa41c4818f086a315c31c874b0e8e36942045709819a08b2b79c68923395b8e3bf832cac871f7cae285370c9558b626b84beaac70a6c94455538efe0cba8e4c71527b9452ea789497054944d690f89b698af0e243f4895d12c621e449f88ff252e172c1d3840910421d244c54af38a5a4a1253bc2c518ad274657996d300f51c063629562867f472453b8701067e5bf43c4805508a650cc94181a113a2121a19fca770e020b9c8e4968b049a5bf4229943317862cc45628ac108820cfa4e8c2e710a249b43cb83790a720cbc079914a8e03302440d962d0c4629dc8e487010fd25bf46378bc30f1201542d28607100a0fb421583892c862e2c1bc8797226a1eb44e887132d4e268c415513598de2144171962906f21e5c3b58c430f5a14dc28d95530b4213d46458dd509ce44d2b16cc0914ee472438087e92c5a2754b7e878900aa5bccb718bc2ade72144171962906f21e5c3d6851b298a1684196837701da1c8c9088362ac5b20648e485af14ee1c043f496fd1786291c52283ed2c5a5b8e5c59643aa160494562562d80aa1e2442882e30f2e0de4b1493cd0f5a14dc29c851b298a1684ae2832d01da1f8467e8362ab8b0e3cb1655b9958a08d4598543581ba0912a05c4cf218929de5b2943513aa29dc22a84290e021fa45628bc318662f8c1c3940b024a028c3388807120223ec48188e7120e22e4af881df03c22e2c0c48231092e08d41de8b31026e11ec114543596ca56e453b8455071a10a48e487010fd22b14a1a96e3186619c45e18c6f171604942d286072be2172c4a188e8a86b2b14adc8a7708521fa4b798c6f014619c42d2860717862cc40928235286956e65b291c914ee117c22a88190b5e5c24380962aa74f06849024999a51e2662933d095225546d62ff850f25c129de5338a7695cf0b641b693a694ef206c53b8ae70c460fdc4ea91230c0e31ba573cae714ee275440d83f72392590c38081a12b8a413c8da95b9158a06ec05a8ea495cf29dc4ea881b07ee590c126909d24ce56e4562823515cd499e53b89d510360fdc8e49643049a4274380926726ea02d45608ea51f52071c56255c583425714479570f8f96218a5a1c671158529deb878a67968629dc21f8a66ae1f2d94380964323920e3493380b52e1e206c3118c33158a31bc05186071d755c3e38091c92c865bf42d788192e1258ae6198c89158a21dc5e14df19be258aab21c70118663024b7e8b65239e3224b218bc2ac575ae475d5577a37222420b9c1732aed2d8e5b18447088a2b0a8e4d62b0e025bcc5228c7d2dfa195c3bd971116ca114ca199283239e062420c8c892e1e4722b88cbc30d022b149a2887719114e861b693a0aa8b1e4caa2570f84ce1dbcad54b6396c6112453356f38e0230caaa2c7232a8a46b2b30c0cd06bd580623e955aa9bb119cb304c07ae022e7c2218c06a34b11242178c0696975bcc5a54701a9ba5bf4b87867b0a5a1e1c427870113aa206c1fb87e917862f8cb758ac5024a502c48088e7234a114c5b29305268a1f1c3e48c890c92557c20b8b8b0f2e1daa8d2d60123495376a6e96eb9786110456254ddadfa1c044ea881b07ee1fa45e18be318fa0e1c403884b0b4e2b14a05865b11f6228cacb86c30d8a371c42d8c8929ba322ab71c1a12b0145fe21787e90b4e063cb754701ae1e5b8c3808a47148a31bc5e196fd158a0494b888c7d2d16068433d917eae23181c2d287e90cb6172c49d92692cfe5c327e3d12b299a3f1ab87d6fd2c565bbe29696eead4f21348cb96a6a897512c645570b902e340ab71c81b0e02188c6378b311786181c1f6824d158a08d409296e2ae131b243fe8b54adff0e3423b926d1ffe4912380c7010a5a5bf4ae6c67b2509479e428879723cd1c06b15838d2dfa20643f4881b148a31f45e183ed158a049432d95cd08c25b6424a84970e02497491b926b058e3754a6683ff070606047be470188c25b645b28bc3158a110463e8a47071a213c59896ff2cda4ffc17688b52a6e23fc38083ab04da3222ae6cc7d158a196c5e18441024a2914523838d0f0e5c2c5c597090cb60634b3688b324d25734b86c58718855c2e427881908ee4ffca788797158233fc7e4926d0dfe216ca18828f097a06a414d925cae132cc423c92372db23754a668b652bca0db47d1562b981231f45e1962b15895c1e598970598fa1a6c6215703845a08a404780d2a4d7012c429877d0f2e4ffc176829b03325afc9355701886210ac5e056ff88da2e2a936c79724d9) (ReplayFast.packedGroup 6 0x212c98785ad2681583675281b71cf157c63be95810fba4a7c936537d85da4df2af0c5ad0d2e4ad2aaec07704a5428648c8931214152960c793d98caa1a34a52505190da2b12509c79705c60de4af849a98f2e0b8c1bc9757065d18be0518ea487cf25cc1f3886d18b50f9e4b98463080257846328bb307ce11545ac91cf13510f9e4b98aaf2bc231943bd8bb31036511c1d683f7109e10bc1f484630716100440380550c5e193433c8c552732063c48b960f11fe242ca2483a51b6e313413382872c1a12045c0955d20a20f9c42d8c610f262054b0c462f92e62abcaf08c6500aa1dec5d9881b288e0eb41fb884f085e0fa4231840110ca4d1462f862f18aa284c2408b81225a542c1f381bf039607546309051213e3a9c3c986ff01de0c4c8f280b294271e5c17183792aaa479c3d685391842167c38980b32d0a284a317c973155e5784632934518be1b0c5d9881b288e0eb41fb842f07d2118c1c5884d0802201c9cc891711fe242c9ec83a51b6e099c143960d090244b4317912eac1b1dec3cb82e306f2165caf8d73906c557864b9881b2afd577e34b93aca3531de4ba2872323511cb61bf872caad721b4b7e51c98ee24722a7fc84b2c7149b6429926ca9831114af844d38a0e134a9eec1c72bc14f363c1962ea4430bc491053c590a258a28f2c85123c9020e06f8082828701840a153b990a24ee29cdc7f327894e4642793cca5071d8cb5f52778fe649da8bfc38f2ad544ce3b893dca203114c94150db84be53026ebc7f129fd284e2158a131bae5d9a850c5230ca215226f1c77127ba09b46f14c278efa1eb24d4d56118bd25ce434830092132ad44848aca92df5c0c075822c921316948c448038ede5a3a3a9c8ff12e60e949c8882a8e1b597cb014709a1b6433c7c681d51d090f9e4038cb907ce2464412870887cf0e2cb5b8cb8860329ec1f3842f06022e9440d8401075a1c343a98bcd08b20fdcaae974f09022b045c491c521fa46bc24147538ce2206c1d68679268a55a426f83bb099e2f1c09296088e1b0f9c1808ba5187619e42178ba72c1a23ec8dc964f03124c4a1f3c301174a206c20083ad153a2b443bd83e908c621b419f8679268a55a44328acb09be133c1fb845522521204241837922024c4c255821521410eee40d83ad07d20fdc899430190d20c046438abd07762d846df891711fe58345dd43bb957a0eec3bd884f174a30bc3388a3d0fd2201c02a8bbb07ce0494b068c27120223ec4818905165a27c48dc8943135232e4b018b8718d21e5c1bc95550f5a1c4c93b882b1902180430597450e660cfc3a997690bed0eee21a8bba86031fa4403838b109a169c8bf830112de195c9cd918915a22b2c53587fd174a1fa4403838b109a0fa42318dbf2d4e245c484880307762b34143870c860345fc2d38ba50fd2201c1c5884d0efe5e2c32b939b23120c045308ad1159629f4427805508c61ff4b5389091b6e0a1c3868acd0d8a0a2c4c88a6d04ce1e5c17183792aaa0d8c37797610126577a8bfc4290b4e2e94403838b109a5cac32b918922fe5e229cdc5a7109a063cb10939b2c2925be2d38ba50fd2201c1c5884d16a22a7416d9593031e25babc5c84d153a315c5d3578995a2473c565572b953a10d45d356e98cde59ea238c47115bd4ede3ae8642927324e448d51898fd246229b0c5190b4146263619647099e1dbc9b047438b4e19649db88570e821d0c4cb895d2311309e23896e8974b165c53d474992ba258c4cb92970e92102253dc86d067d25be4b789172e56246a539ca730ce219bc53d4a7394e619cc5d24ab394fa19c45d34a91956619cc3378a9095672acc3388c26af0f2b4432d8c86af0b1a2c0c793c6af07169c2d28c68ada71e04b69578190fa100abbfc06f0b415df648680b50a720fe2bbdc0cd2379470629091c0add35ba4b065779871611c49c5430188e20c02bbbc2dd08055dd6217843115a15d7640a975caee710ac1d25399885e4e62bb8c42f085629eabb7c71329671dfc3cb94b2aedb1e5c3d64a978ee61db454b53bf8f2a4efaba1d743122d5d2e427974aaed7120411557698092051c668470d8f261c32ac6c2e32b195d9e3f3876f0db135be33c8d6eaec31e74bb0576585c61e5c1bc8360aec71e5c1b15399831e4e62bb0c0cd06c55d7e0c795b78cbe56da9b0c8cb10464d82b05c18f2c155d7627985feacf3196cb3c53138c8a191c3e49312ac1b1fa41c5960caeb70b8c1b157598eaa1d743d65369a6d2246ababc3c706c51ca6afe84f6863354e435f430986120c643b547099302244a275c729102a1e4c2758708ac8f1b0c2679646aeab1f7c1325753902a17e2980c67326015d461738382ae9f0f9c09284351f515d3616e928eae971e749e653b98d964ee2ba0d1b913111c3e40a870e964f063c59356edadda217ab89c6c30ede2612b06c3e7074f049421a83a6a4171e4cb898723102a482c681440b80325d02180c38b10960644180960d08155d26087815aae8f1dfc3d6528f88064a3c42b57458f265c4aba1c8ff0749580e3f49602ae830184098573f824a3f62b9ec4ed097d1c363bc87230e19503ea0789b48e1f46b4a28870ea77316bc9dc55198e2a1dc4b91472d859a546439656b78516245c48583ba98af196c62b562bac562d92386d6b70e195cee01281a6ae6316bcb989198a76f))))) (q (q (q (ReplayFast.packedGroup 6 0x91464888c1118a2294441860502791f16118822d03c6408407e815d00de380c700970307061dfc18d830b0afe3b248b180e1038e1f146804753892e12a4897818522ce1acc0bb902100de1d4c11a81ed03ca3d3483193150b1e2b123a9c49702fa3f2c58f8a610e1f0494577469f872a109a095c8a1025516f61dd8bb28b7702d405b890d2b52508c00f806f02623a622b1ce7903aa3dfa1ddc69f0e2616f42dd856307ce2e8c53e8453168e1fa41d6881b07ee0fa4403886d067e1dec5d28ba70eee028c1dd885b0cf22eec2d386e9178e1c8c5e4870f27fa1304a4a8021004a02d40998e3f0b861adc756470f8d8a212c497892d12fe265c9348913070a56dc5b88189031a560457746e9a4ee133cb2543bb8b7a16ec5d28ab3174e1a7c9a28bc71162133c1dd469f8b7a16ec2b183e71746114c21483ad10360fdc1f4886d067e1a7c2cb8ab28d3f21b419f8a7d168e1a7c89e867d174e028ca9d8eb28d3f1dec436833f14fa2d1c3f488230d3e1ff437491ad268a4d2c13384c10cf22e9c2e68bbb127e169c2e3469f94fa2d1c5e385972a762e9cb6d80a3099e3aa22e6c0a30eee46522dec3870b76158c21487e9075a206c1fb83e907ce201c436833f0b9a16f434f93450e1e2a3456584531bc629aa387c429281223ec38787530b4e196cacb47538852222c6f1875308a6232c5fe488b9902553c638475396be553c5b0470f824a10a4b04867117e230d42298de316a11a7e1c384290c9a216c42e867d0cf21c3c0929409120223ec48188e711721a7c6018c2f08a62d8405194c103c22e1c11a8497165a54ec23d8ea68d3f212c2d3869f11922e249018133158234e46ac806f003e06d40598cae8e1f0e1c5468a9d157a212c2d3888b15961c3c6f295a724751c3e3648a8d0e461cc456686c504862644536826724da2aec37745bd87ce158c2dd85cd10da0cfc1c384290fd20fa440383ad0e26208c2de864d10b6217433e86790ea6228c55a8a9d157a212c2d3888b159648ec3878267159a1b144c848a3824a502448189430b9617442d384c1185e4c6c3e0c4cf19011d4e5468c03024a50242d3870dae5e240a2dec3e70ac616ec436833f10360eb42de8453151a04942cb870d17e116f6436833f10360eb42de8a6b024a165c3868b508b7b16ec9a2886d067e0eb440d85bd159604942cb8c350e1b19c4b0445bd90da0cfc1c385bb0ac610a43f483ad10360fdc1f483e7100e1c54136877128ce240448289f127361b6c2de8597186d16f63bd885f0f864d1438987e91a06165c8fd87c10b7a43822e6c5a50c0e0e1c2dd856308521fa41f483e7100e173441589a3127a23f48909467151a099c229877b14d637ac56587fd268a1bbc32692ba8b9b0e1c2dd856308521fa41d6881b07ee0fa41f385cd0ea6049438694088ea7169430385d310da0cfc1c384290fd20fa44038a8d08a61dec2c78a6b1542228c33e8679153a2af4425967f12121d4c4ae48a3a68a376c6ee92bd1595173638985a510da0cfc1c385bb0ac610a43f483ad10360fdc1f483e7100e19349a285cd151a2b2c229877b0d861c54535885f159a09b43e18d03132247ec6c045cd8c9a169430384290fd20494a048671120624144a185cd0b2e1f069a2871317e230d4229877b0d861c5436a885f0f8230dc6c087c31a8a340a2ddc56308521fa41f485bb11460e1c4348ad1024a502448189432c0619c4ab58597187516ee2dd88a390d22f322ddc8a30b7655aa451c3870ac6116422f82e710361fa41d683f707d2201c42585a710d22b44890869f11f604cc56081091146009421386c30d8a325c64d920b18f11a7e2d3884b024a448467b93948b770e1c40d856308521fa41d683f707d229ec4348ad118f20494890890111f6240c4f88907117216ec6e38cfb19ee228a2ddcad1103631e4aa783ad187619c4b0485af07d2201c2d5869f04621ae45c481db1f62062441185bb0c9649dc7db8fad0a6e325c39884d88d3f1a846e38fb51efe08d424b869f077a35b44b24dc78b5e50bc8e28ac10bf217dcb19864a94f721a464348cbaa9e300a317c5c30a8d158e2b187e9075a206c1fb83e907ce21a46098bcd070e2b4422081252242372c6e38fa911f604cc5608109114610949ba85a70b4a1da464388f318f1158e1f388cb1746158c29e83ad10360fdc1f48a7d14f60e14436833f2b562d1cb1784450c5d29ee465856314fa0f9c5d183ad10360fdc1f48807231211145a38a7b2b570b9c3c4853d1566473ca198865178e062455486790ede099cad58bbaa31314f45598a7d224a372cb06833f0cf2473c5dd8bc70b4e4622b06c81b0d42182c11f9123213a307c03983329197232c53d512188825022465c3870ac614f43f483ad10360fdc1f491cf119611040928dcb1b8e50247d488fb285e2e2490181331582228c891909d00ee01bc00f904f0b7606d427080b31d51232e1c383e7100e35bc55e91cf0fd22a34565888b8d86169c42588cb131627c443c9595031250cc9cd826d14d5158e2b1886d067e468c54e4563875a206c1fb96390ac62e9c8d18a7a8ac71fa41f48441070e04948928dcb1f52371ca04942f1712480c0998ac111f6448c84e806f02ba007c82788a30c1608d444585bb2c1a158c89056398c9a5c62b17c0b5121a0bcc2125629803e58560378130ac1f) (q (ReplayFast.packedGroup 6 0x55449c851e9aad246ecab651c38e4e5a0a2b8d2ab017215c22d5c03b238516a6024804d0bfd0aee0929301137222e40ef809d013e076c4da893f136e27c43f78773099e27049cd93590ba20aec28482690b5216ac0b791e8a46b14cc3a887db2ade192a919d5c71362216c3de4983824a3b8a487c0b3016e1dfc0454105820a4ea243dc7910716118c406828b0dfa25f44c1919710f6243c65c923524654da6642868f1671219e3c48866887310e4051936926fd5a9e33188029d8716bc2998ec32e614dfe21c937ead470a1cb8b568f9baa0feab42d14f1f7e170c8ab487d951e21f4aaf567f8cb61104092966ca6db148c9b6460d870e1fdc1f2860cacbf1fdc890542b8f12114c173942b10cd593e3ba845110ad592e2208f808dbf45fc36f870aac7704947e7563987b2087c1ee56338a4a578497e8572ab57071c75a53b983ce3d3231dc5ad0c754e0e49995aa9c07380c9dc83f90a72590a1bbc3770b4113e628684f8a6c70e243f8928e8dfb202437e47bd90a25ac432547bb8b4e4d8a3dac435031e4e0a31bc69b0c6d1ebe3dd87af0f6a1ef48e3562f936e27c4899560da60a14b433d9694aa57119ca95443b88761dd416d891b137219840c788570f661022b04c76f0fda197442b55ab8d86213416d972cab4f1b0c3b78521110d5546388870b097255429ebc38927ae10dc3f89742ab2f0b3c13f553587260bc421355058a46504aa77c7db0ec2192a9b5d36b274951362958912a86b3d0485681ed202512d63bc949724da4ca425a87cb2929509e2c38680a827197c31b93f923011bf63c686fca7a3028c1368e8ca79314dc25f53c38fee04941d4539582662b04a1353018cea1dcc9a352f990a258ea95dc65b2e7d4a6e6f18c8d0c0631da93cc229011e08b2928d775151a11246094a199a6e28628a6cfbd0b8a45326fdc78d1bf534563618d1491fb199c47e521f8cda2a8a905c41b28fd254e05d96710d36254a8fdc51109ed46f63c786f89bbf1b0c6ef4ddb8ede49dc3318ddaa32b1dfc9e849c5909a27128c4c18b081145ae437809f10e5458e2399300a2c31eb407c85a0999f1f243e18619199d178e40285e2a1f31a44550430198260c045f64fb781d60d3cb7a4fad842653ba765c69518813b0e3cc84f32eba08742c142338466027c0ee4e03aab2488c28789bc8dd3028c3744e01860e038c1814de586e249e26f1c60b067d377e3b8921e9bbb1f243e185f49bb72354b474dcb8cde50142a689b69b0306aca4482e7065d35b6078948894f729ec555867518391796b5185e49ab3133c8e04d399d86196490c4d15899e1dbc33191c099f71a3c8204ba58cc616945d24cf78b4e133c32b85ce995f3b2c8714c918f921f0c2ff4ba58c06171a5a7c9310a8d2ace49888b6953f06248d34a9b8cea494254cc69925f129ee33786731531270633792771a32215a4dfd65112bd268e3cb91e4932f14b432549658f4e1daa4a9c95f126e4f0a49ec4ed0bfd244e3be926c92131df43bf8b4e920f263447c939a91fb1a3c9e448cb811e4c42463c50f09f1231604781a691871de4397921d25aa1b9c94d883c910b146ca26487f8cc25782403c0cd237a162c27c4753aa0604942d389c08c0b0bac9e2434b8e2649da1a3c021004a06ba138c2c504c20d1c151400991522374004425780fe02f2080c7e1051e18f40d7402d8956125c25184a9222644bc8a3825704e203e4118958b03c6201c16887a90f5645ac1a59167104600b40be81770c0a3f2a016c2312b16078c016858d0a2645840808fcb025e4714114410182de34542e1810101fa336c831902112a654d446294351e9900b68b5850902de01ec900803d007600b401b8fcb22c21bac8748ec90b861b544df82bb01c222121a5c7ab22d61ea41688519255e480401e803b005a00dc7e591610dd643a476481670daa141c4df82bb01c2231a138c23104ae562c24b84ab222612a489784a3228e201c16886b322ce061428c80f913ba01ea12bc4970956444c254912f05a2095c11c86b30ea6459c28c80f91e55095e24b84ab2226128c8a384a9225e0b44138875304ad09c6070834b06363b2212bc4970956444c254912f05a20ffc1fa84a3228e095c22f84550ef6380416888130ff22fa442f8a9f1c0638049ff828f0c7a06a404b926c84af12a424b912f0956444c16883f507fe204c2519147100e53347e581671c06380417b831b063a3b2412b84530ff2217c1388f4d06f20f2607595050f2a0352138ce031c0201fc0528ddf118609140f681e72042418c1e081ab0c7a1f8212bc4970956444c2519147062a43a418d8ec906160bdc254912f05a20fd41ff8813100e53347e581670062380c700845906f20e3421395271e9a00fc03f80a5111a377c46888c3048a07b481083c9021a055487c888b04ae0abc8b3827110fe1404368850522c64d4c8b0434b9c06380406c80e101ba0e0c7648f4d06961ea454d48c182b2054c40885ea916355ac64648a58ef6228e3fc885e911720dc2f487e0900f201ca668fca900f06cc0e390631d921f1618d95288c0b40840ae823103c608b43e280cd06aa0d3c1a590f90c0a222c40381c7010e3b22445ce031c02038476481972825201e07e8245192223042e188a522c204f468085d325c6458a302c0fd008200c418d83151d9243a407081c7055e) (ReplayFast.packedGroup 6 0x4b6c958845f238a08d41c094bc919f1e04ba287150d964bacb9888cf25062ce413386cb0d924b6c1368b6b07024ac48e28235297b52f4ba7c1750495233e1338a4d0f025d1438a86cb25d65cc46088431119e052e22d8a750f9e1f741bc837f0636494c0a583d8919f099c36586c91b924b6c8e288ceae8b1c4cb9fc7590ea21eb2b98ca4f0e2a294ab61d6c318711e0638987590ea21e043d654b196d61c545b44781ae620b4452687cf0fb61b2436586cd2e8a5cfc9fc88b10f0232642c78cd10b3a165c27b8c49030a05dc26d8c390bf655fca588c76ae8b5cc436497438d964fe464a573f94a21c5452a573998c21c546315731949a1c4cb5bc7512d6e5cbe02e946ead6f1d843ed8a0d08861fc466e92df0b1e165c30b86b7145a289451d86432bbe28faa37cdcd01f24372526c7130f9e1d6436487510d961f1c64b8a5914ae326c38a8c9d0f5a435441e8dcd01f22932975c7cf0fba1b2c36783db069a51ba8fad1f51aa1052e3e787630fba1d44196972d06f20dfc1ee84852d6e052c11192eaae5b1d8c3a8832d06f20dfc929572b94d609b45655721992e09b45b65717871210dc1d24d8d84da36328fdc6cb0d9a47eab5fc23f1aa15af66268c3d0d2e3152b5bc7cf0fba1b2c36782a507b258e424256b18d921b3c18a96ad859609fab46c6b904995a0eb028916891f0b6c1c484a5091e5e04968559d87121fd416d826d25a234a41d24ce583e607a46728d4f154f043455355739b9e36c42528d62aadb339470283411b4d55ae3cc84f32a7d43961ce839f21c90cfe19f8c8ca9ff08e4a6fc23f14c11c6636486cd1af220e426e8718a8635a344ee5413959e537c5e553f9a7f221a464d53f98e2a21a464b52db97962f1c38a8bc8a5632b3c5658715159949be62a8aaf163e30845ac8c3d031a1a6c2928235282549ae30b93f2a4bb2f34568812518c9487e3ab875f0f5923be3cb92da8df711e437d925d24de0b1c0a8881907fe23bc90f525590da0cfe19f8c5aa43f06140c0921f045a15ec2fb48b1916255ac4358c9c96bb0bcc0ce958491df004c40c838d08f23ffc937925d02a206145ae819d033223ba90fc077030a5be28a5c0f52bc9448628c8cd10c55314e28c92b096bb11e4937817d030a004c92e82c710320e347ff8151084e55b4b6382f311dd2a8e90f8aad1546199c62948ef90320a7cace972091c73f248b285c322bd1ee647188ee8df7004c941847924de0e346f6925d058e20647ff8b5d10a644843dc925518aa31945d996d90ff2351437d96bd28625a0c3bd95730b6216cc0ce914b18be00ac340877105360a7ca878b8118c230f416c955f29fe238292ad25d08f249bc1638013071a37b43dc912116ba4954b6c9203179a321c6478683155a2b44092823f1f923e2c24a83fb01ea3e9292ad2550df7497423c926f058e004c1c68ded0f721bea92ad25524ba11e46a2926f058e004c1c68ded0f724a0c40c8fff16ba214c21f926b2d060624b58914b0c9a1a0c34087f92ae65af46408c891596543c11f8125188a076c9fc9502a4d7495421f86d104da11e4937925d058e49acb58914ba2965ab4a7856b18eae1dec22f9228a29751948a596ad9146117ab41d581084e55b43ab9464a4d7193492a87f724ba11e46a2926f058e004c1c68ded0f724a0c1f188191ffe2d7442992030d061a043fc926b2d7a5614a8781892d0604941d58f911206125c45c81daa4ab497423c8d4524de0b1c009838d1bda1ee4890928310323ffc5ae8853179a2eec5e18b470ff2193c53e96bd286208fc22295850b6216cc3bd957303120674015885f178e0a6c34092552a1e2eaa92ac84b0a4a540c4af89631bbe22ec92a8b70ad072af45358ac5154229b4565884b0a4a5a0ca8155738e5e48eaab6d5812a6a0a92a96d6ad08414fc6014829f09ed448623c926f10aa054440c886b2ada0e3423c8b5d24ba49bc16380131bda1ee463e8bc310323ffcb5e93f12b0a04bc62d845f0d062ab456281251f92125424b8fa51f160e041fd47b982a22064a968617135a1f242d8883b23be16448e64013a24253c4009885513a11e064348a528027497423c926f058e55cc4ee847924de05443c0912129e210a41c691030f72062400a806d24ba0b1c40c8fff16ba004ca9684f70b0a282c52b8a332b262884b6c81252c2e028c4fa49d19b7a117a009c06707f6295c50596d90ff2004c52489f5007200ec1368a33148a08fc0928f7a8f0311e41c68b5d1479004e034806700261e044e847538cce1d4ab41cddf12bd448623c926f24ba0b1c890957380d20ffaab7ca5310d2295aab6c7c9106e17e2a73c77f00b945fe3c2872525e5448623c81510026497493782c7054a019c40c92930e4e5c0c1fd861729ce26b23dcc0670026497423c926f058e0e340a89581054a08a41fd822900ce003c11780d309e61af42fb46fb96ca1bec4368b6a8df71bec4358b6c8df7497423c8d45168e27d4941838d16ba2d8493783e3050e20647ff87f928625af49f88a6b0b465614214823f0caa2d640c4819d0fee049497681db22fe55cc45b88b516d22cf44c0893f11fe1e3c2e591210c021ee437d883aa81f503c42b51abab8a46aaaa8c7390e7601ea9d4c7c30f9216a298cc6791149434e35b88d2a1931fe498c44f989f25dea37bd0d30dee43229bfc79b0542))) (q (ReplayFast.packedGroup 6 0x1b3c364805521aa09fc3608719047e53fc4ee92828e331c647458b588297052c38e878119cb41445674cbb90da2b3a3c0c751010a1f1c42f864d00aa1b249a58679155e29ac55e8a9d15961fcc291877728e9052e38e80850d921d4436586cd0f8e052c9a5885f09be19e43c087ab0b1e167435b8e0d09ee53e470e8e191c26175cb5e8c71099e30a265bcd7d1967071c0da8ce8939b170cb5e47818ea21f1c5df89cc8297052c1448781139b1d643a887ad0e3652ea3c0c14b05121c7404280550f5635e42548497047e08d46f38e05166211f4af2471d8296021402a86c90d965d1417f92b119661e0414489cd047e1c748fa4781810a015454286cb0d924ac436687c726965ce4ad484df0f02133c0518cb699671d4404287c72e8a217c02a8a850d961b2495887cf0fb61b346498c9519664d2c2c7859d0d6e56a43c084f7188a17d40518cbb09ce31c2659c86d13992a1636486cb29622d9a4e6c6c90d96512a3c0c6c90d965b0c61a42ff8d921b3cb56428987f6094c0ba824d00ea534a0a5c0f900e61b2c36480710e7a5cfa042c28919660bfc52c80850f02052c3ac86c90ea21b3c3d682d11a0e27340be8bcd19ca2a12144c28919670bfc52c80850f021d4465980f31aa132ce17f8781179a5324042814b0eb21d446a7943b196637e26a7c78107e60fc4042932b003e353c0798dfe9a9f01cc2ca80b29a57110c2188ba2996733943d642ff85fe32cc04287812e7e3396078831b0f8a57949ff845a9967052c6fc89c18886112453e42ff810a00dc3c082d50e361ce407982ff21ba110c50642ff8f020fcc042803702961b2407990dd1496283451b87f50eda270466e859714490a2638d8780810b021414482fe94eb21a461c49cdaade334445849c98eda270245ec86918210bfe3c0814b0ec61d44a64871b1b5e115c17f94bc851302143c0814b0d921d44a6483f107e60a2445e82f708ae52f42238df91b061ce46a88a4b04da283245ec781010a532414487630ea222f419687ab139a29644e449cd810a1e043a8876329920a2445e96b7065927263a8972e917b1e040a5875113ee115c5b68d5105ff22f46fc428987c61d8c3a8828905fe0cb422b8b6d117a36b425580f71abd0bfe36480f506fa0e0422b8b3d16ce2db45a38b4d08ca0b743b688bd26c64f5c6598d5f039e5caa144c2f708ae52f42238d8319660bec07c8dac810b1e040a582ff14ea02143c082ff0512019c94194c913920e04b4c49c98ec61d441968adb0472167c5b2428994ea1e040a589c905ee57944e6828906da3392144c6c90d960a246e24ce5972633164348b90939b1e0417b95e502961b24a6483f3139a27fc5018b8d16e255446c649cd8f020fcc1f8814b0d920db44e68dc50e72292a4e6c78102961d44903836d141a35446e2408585ee1d8c3ee86c908be10940978085159629b49038a7c93931e043b18751139200ec03489f5065a017493e49c985fe4a0cb4c878105fe29d467283c52506052c3b1875129922734196841105a253fc4e4871b0e720fccaa88f2b046a277a4e4ccc51a5627246a74ce5a5061e040a587cf0ec61f743a88fff084e4cf4a64832d2e5a0b441f0817700f649f439c8e052ada339456f4a7585fe1e043b1875114ea3744941969906f253241964dd19b7a27d253ac2f708be53c24a3cb3b100f21a459c42ff8f02052c3e787610fba1b2436586cd05fe11dc7ff8a751bc247841fd92830df6201c52b8a49149e36f44ee8dd1147228ac3f689f52c9e251c6d04de18f02052c36487510d9635e416a94a91aa30fcc36e4a7586fa03b447742ff8f021b243678a7505ee3784038827f08be03dc6548d5f05fe35426f0c2f72bca117c6f04e8b9952355417d8d509bc31d8c91491e11952357c17e8d5494eb37842148a749bc337843c087630ea229aca6483309bef21a45674de194ea33562248441179929d63c08a751bc2532466a4de183021f3c3b187dd05a24fb492984792b0a08441f04cd58f021d8c3ee8751065a27d422f9283141e109456d83c52922347466a82071bed29d63c0814b0ec61b243a886cf1af2357c16a845f14ea0a041964a7582961eac6bc478194ea1e04a5d4d859a6a34ec2528d2c939f2f3453e86611775248616482a48f0329d449092eb1b0a47144e78a7d179a11243c08d5e9b0b4bac53a892102961f3c3ee845f06365cb41ec8459082211e48e28d8514fa3a2c5774d7d9afa33aa6c2c7ab29a134fe6f084a91ae929d636586cf14ea4bac07a81751b0a0b1415283791a7e116c9ff97218422092a69fca751b0a1b2c36782c5054a0de49758d3f12421d8c50794bd117a37242488de8a97b1b245b68bcd182610b4b908d829b0b29d497581750f9e1f741ec821927d929d653a87cf0fba03dca5e8d85177a0f726c2c7510eb21eb428d87cf0d921b2c3e38d850592060c41f873ca97b29d43e787dd07b60f640ba8d858eb21b243a886cb0f5a146c07b82c90dba1cf26bdcda91afe0bec6584cff9b0a373c1cf8cfe949b4c045bd49218eb21d4449089c30f5918de29286368f0312a46e4414b8f9e1f1c3898781107a052a467cd7b0daa36620a5c6c92e861b24365814b27f232620a5d7451242233c3658a4d0d92052c6c1844325b5052e3c097450d965cc40a587812e8a1c5436592eb2e624a0c59c86cb0d92) (q (ReplayFast.packedGroup 6 0x357a674cce90476372404287cf0d921b2c36787c7076a364c15382c91bf220f496d4ce984760f946e4499b8092012c4cd4cb19962113c21a8c1299632b4421b8a8c949f293c02a8cada08e29f421f8a6a949f27045e6844115a127266998d0f076a34ea33fc9f9107d12b636586cf010a0cd415584ad0902365c145823b1b9e0f945e444ad84761d8c3ee86c90d96272433f8425085212b41458c93159a293c02a831b19362f243f6876d070e0f9469d8cb1038606eca074a4f8cfe27243ee8763084a5ac4256828b0d961b24649823b16d22f24467c3e504da35fa256c6cb0d9e021419a82ab047636441f28a7d0d961b3c0428335055619fc699823b1b221f743b1842513921f3c3e384ad063632b4ac881bb19e250bc41f44ad93921f743b1867f084a5ac436586cf010a0cd4155823b1b220f943648bc70d961b3c04282ab0476364425684a91aa512b604286cb0d9e0aac07a838300f20b4c6d384ad119d19fe36586cf010a0cd4155823b0cfe36446cb8487082208546c9849b1aa519fe4e4833504760214365867f0516293c26d8487166e2b346e78235076a358c68f8cd782ea4fb24e4c3350476021436589c90cfe0a2c5278ce909b6121cab98db129220ce466b4ce9810a0cd411d87630fba109c2438ce91b520ed468b8219297533a63ee8763084e1b2c145823b06722f241f28cd318ff086ca5d49c98d961b3c04283350556363c36586cf010a0cd4155823b094e36424cdcd1d076a364a180c30118c90ff603b807907f91c7638e8aaf15a21994562471d8e3a316c3398c8e8e3b19b43338c648c27136cac0423b847602143ac87510f5a0b44309471b97ee1b065ec83e718c519fe50b8a510516280a309c7cf0f8e45041fb44db83320674922436f8fe6272211dc7ab0475090e0c083f484771c6c39c82430d4220e440d86cb010a1b3c16a82a70d921b342cb858f0b3e136c8fd867f0d82480411d86130e3a0a2c5f28a1517b20dbc5e8471d8d921b3438d87390486165c26d82d50b3e1b2c04286cf054e20e42c791fb0cfe1b046498a4f18c20dbc61b46138d921b3438d87390486165c26d82d50b3e1b2c04286cf054e20e42c791fb0cfe1b045c689ff16f62e041b7d551099e06046da84ab1acd08ee11d8d9f1b1e36646cd8cf10a0a01140b585c31702184c1b78de512a91b0604286cb0092285c5288a0313ae0a2c51d8d9f1a2617746cd467f85aa02141fa86c90d9a1c6c39c82430eb2165c26d87db05aa167c3b192d924021b2c04286cf054e0d841b1858f23f620e43e787dd0f8e01a4913899b138619fc360871d09060884063943e8e3b1d8c3ee847b262a1092360c7630eb20d843a887c708aa117c23d885f0cf253d49378c7f1c2d19fe3a88a1284871b2c04286cf05aa0a9c38987590ec61b243a882430cfe32245f186c113862f0c6f58b6500aa0de4195832d06c60f1c22c858701cd1c663ac876306fa03b41b146c184861b2c04286cf05aa0a9c33f8be30d923224389976516ca37ac5e1467f84861b2c04286cf05aa0a9c3ac87630cfe1eac1b0467f84861c6c41c86cb010a1b3c16a82a70f9e1d643ed87630fba1f1c39c87ab06c603b4674867f2ec2088c110884519e519fe38d873910720b543b187590d96021436782a704861eac1b180ed0e32275c24192d919d21c743a887c70d82104498a88610b0e017491a867f0cd212846f9471982ee37fca7146c18e361ce416a87630eb2090c3d592d90d96021436782a706c603b4900883919d21b0438e87130fb61f744b381171a0e032c922803b006e36f425587189a0f1f3c3ed87dd0f8e33ce3de8a191aea1acc70b4ce9843647624e6c0f507f51f565bb846b15bd1c766aa86b31b75137604287630fba1b3c36689ff16ee280c2318b792482109a121c71d0486280c5c08b8b13fe1b2c5c786c9171a1b3426e871b10721f54a348b850c06382470784cf09ce2dec2c38b7c8e3b1b3436484dd0e3620e404286cb17ca2f8c50b8a1517ce2f643ea946917ba180c7048e0f099e139c5e8858717a9090e364871b10721b2c04286cf05aa0a9c38982430e3a0a2c5288c93149e31843ea8c750c0621ac64d80552b2e2da45e4826d1b151f5641c89d702ee55442c994f88e3b367c3548da2848702143658bc319162e2c1218be285132f446108c3912e62fc20a5c8eb060d02160a587c70f9e0a24042827f8f5620f2042c2890d9e1b24042805502961f1c86a827f0ea2217c3e787610faa0fcc38e89cd25be373407c86b7149613446ff8383241a33a467996ff1416277413696be99e70fcc04287511b9a1b243e390d501f2292c38e83e306d621842148cf328de286cace8a0a99e72834ace8a1c99d302143a887c710be4b7c35b8a45148e51ba4e6c7ab05111e0626880b08e3b021402a89f513ee51ba144c08502961d443ac87ad0e7212b436786c900aa1f1c86a827f10be1f3c144934b0b3e19e42c786b7177e02dc41f94f907e6480c38e8e8b095636d46e08dbb139a33ca38ec9f513ee5542144c08502961d443ac87ad0e261b2402a87c710c20a2407980f701da52ec22a88ef0f02533438e478196ca32245e1920717150a260a580850ea21d643d687390f8e43544308055051252ec1f9845509a237fc058932b0e3a291452395508e3b02143a887590f5a52ec41c87c70e26) (ReplayFast.packedGroup 6 0x29644a80a49393012402685fa934b011c9d9499b93f62caa467c17b2a41226e4ec80b08f8f157ca9d47598cd619b461647518bf217fc28c84f68e33157c34046e9858a0d3c92945bd8102038c05244dd81ee5d3a17fc76f11e909fe1a88d0c84870604b0d423b81d24782062c2d1048502160c093ec80230214062801108c21d643b180850dd20bfc3ea836909ba09fc11d87dd08d619fc4f68aef084e0f945538d1b076e364226ec7590ec6011c025836885ff004413f85bd0dd2004423084dd05fe1d8c3ee841f13a2020a374c27f08d20042062ca4f018a5cfa33fc46b08c62bfa17fc27f00220bfc2dec4630cfd0bfe02a827f00221b24367828308d616f417f8a0b01062bba33fc011092209fc0088461047602143ac876308d611a424b849515fe2de46ad8da9018a0da46c88217076e346a2dec27f002211a444d42ff8ec61f740088461084e09fc11d846b05fe233c4fb8adb13ea136a17fc6c91492020c59a427f8b7a021413f8b7706f60bfa309c9a508b50bfe04282ff17da16f400884610eb21d8c062827f16ee0da40758a15142e08ec3e787c710d621a45f1867f17d50bfe04285bd0d922f9411d805516920bfc3098d7f04da2e72309c491002116f60088461010a1d643b1875104fe2ddc1b08a4f0f5909fe0428a15142e004423087630fba1394236842709b62bd2008c23b0f9e1f1c13f94bb0b7a184c0089515107d00462de80850022184c5f1886d17d516f6042801117da0214008823b04fe52ec3e787c710d621a45f189c917d509fe00880850ea21f1c13f8bed10be1eac2de46138ea21f1c42f85bd0e260214364801117ca01545a487710cf24d2c5f08bd117b21ba454045bd810a00443658be70d922f9411d87cf0f8e20f45f587151396379c43684a917c61ae46bc427f810a004411d87cf0f8e09fc41e84ad90d22faa13fc0850022285450b823b0f9e1f1c169886b10d22f8c5f5883f01f227e2008c01104761f3c3e3827f0e3200444cd96b1095a08ec36486131486297c5c8837916d6233c2de4a5f84761b2436593f907d2379a521cc97138721a464a46138f560042062c6cb0d9e0b1415340838c26012c3ac876308f64acc3094011847602143ac876301065d14669801109060314521401193360214041974519a6104400889c293931af441f49c3847653bc3b1875925b2282c3098a7d15de2eec0c68d3b094e34d22dec5bd1795184e3ee861286cb53fcadc415381d20d9a062c085149e5cfa008c6cb010a1b3c3b18759010600441b182a700ea01c44cd8719018a054c12583e5047652dc6ad4011ae8a1c644cd8083018a117c0a9823b0d9200445658b3507ca08d41b2824d1ab5004638c899b01060044062845f02a60e1c214823b0fea270c12683e51ab6297ca7f876d19d22b124e1c23b07ca0d963b187511bce270c19683c70b0a51c2062c01103121c644cd87630fba109c22c40118ec61d6404192d90e32266c11d80850d9600440a9836106ca350c8eb80c519fd054e23d845880231d8c3ac808325b208ec04286cb0d9e00448e2815306c60a9c03a91dd07ca34ea0a9c0c51a860d6c4e440c580721b3c366808f020e00aa008c0830e32266c36486cf018a004403a82811a0d031611d80850eb21d8c365836506c6475c67c40118ec61d6404192d90e32266c11d808502a6031400841538d96054c687803b23ae491404789c89a1f33fc698841111890046a3887590ec61b2436586cf0022007c0688071054e0a048c783611a62104422e40c581061c644cd80850eb21d8c36580c51a0e475c1b0823b08b2092c2088d849a0f1c644cd823b19fe33e66988cf38822116266bd6a52c0e2982669c7590ec60d845278e0498ff0b6c9474083895a020c44dcb3d0d922e3411d86cf0506233c5b8408398fe12b438c8b930d922e343b687ed0d961b3c04282ab133610a411d82f714da2dc41c383e51b9e36a46c8848708220ac469d8cd71a3633a46ad821b19a6037c041889b06e533a60dc81b3281d335e10c91c51ab606cc67c4c7f810a08ec2408dcf094e36c2542c3e71891290e63f83628e330154256823b010a1d643b186c90d9e0a0c6748dcf1afe1c645218cd719e62a1452783630ea21f1ca5d821b177e0932679c7ab150b015411d87cf1bce4b2c5424cd78d92015411d86cf050633a46bf84ad0e32290c6e7899b0f9e233c679973f06a2334c66b847b181a0f9c9658c9499e71b243678055050608ec04287590ec6293c6798d7b010e0d8a679c6c900aa08ec36782831afe0d446698cd708f6115266bc055047602143648483166a1044b958d3b046a07e46ad8cd71a35290e5c6826d16791c662568b711416283411d80850f9e1f1c2de8bcb26764b2c41f8a4f0e761c6403d8183148533a611d8ce907ca0fa45e587cf0ea21f1c42f883f094e12a46d88d6319e3060c86b4ce98ea21f1c42f84ad19d20f941f4823b010a1f3c3e38a0d16e2282c53e8bcb08f64b2c41f8aef149e08d4b4687cf0f8e20fca5d8d5306fa55441da81791a2133a64cd805508a9293e36586cf139f0b24153499b8f8e1d442568a4f1bd2218411d8dc919d20f9411d87dd0ec610946e4899b0f9e1d643b087510f8e2dc4505847b251a0fa45778a7d139e2f2c11a8df31abe093435c883e99d333a468e823b1b92021424182190952)))) (q (q (ReplayFast.packedGroup 6 0x3c0d2875d0a665b2a529c1e71e05292640a9674948b013402485af2a2d28f60f981ef1e0928e697a850d254923e64c688f924ed28ce98792fd136528ae1bc80869443475c39394b31a8909466ea82509437286c6f18c8d0c062c8a50dcb17162a182458d4a0b8efa35ec4f986cb003625d42ca827123ee49d24acc72b12b1248e97380d501a2168404887972a1922162b497070d1a2cb2274c00f110902fe221844714c5001e44c8923017e001c27449ff81fa34024fac57b01a12776a9d80b3063e022a450c00f0fa220eca7e82d526dd1516018802f1c710d9e07b836682530cec19c90f681ff3ccc79883371e95002e62f826d0fea1dc41c482db0866002c899972312e225e48dc88eb08120c1c0dd8aae801710cc16d8c5f04da1dc4389800b10fa2e0407f890111ce0c0c1b5877b2ed903fe1c48c5f0fea58941d2946718c60f8c5ec87f91409002e21982db0712317c13687f50ee228d463289f5274a04a4b8b83a901fe0b040b48409123227c447391911c020c1c28381d5001504a63b88a3513ea4e94326871308660b6c136890113e2239c8c883070982026c2a28c2113ba161c2cb85950eba166c65540ff8ee2319451a89f5274a10cc16d838904da1fd4518971707520b040b480ff037e04a445089ff123227c447391911c02532a4ffc491112127d621982db071209b43fa8771136e26d44d789f111ce23fc8dc91910606380418397170752102428382bd037605a452f49dd88660b6c1368771120223fc4f888e7136a46441818307274a0dac2a28c2718412546150954d26fd1ec60118027035d049e0768126815b1e2c17480ad0659174604495ad2911032e0b2813c81330bbc06580988b9317443d885c886531e24194832f04ba0a0248fd2692372474a3a6c00f0e991f9e00780f90e9b31cc957883c84a71de439792f280db4e6448e95b680d70f6c1a683dc80d3003c0248ce080cf1fbc32c92192b1d01767738f9906823e8a01ece5103da388a01dc7f1086e5d32007ca0b001e55bc0078a57001e28cc01d806b00d2019c036803d108e292c0078d6729ce27d201dc05d1441002e00589508073071c0d98e66806f217c3c48454802b42ac255910880271fd49e5400f801e2914009886d14a5004e519891f1492004c51e80370e9a003c522806900ce00e401e89dd04a650c46ba40138026288400a858714550056425800f148a247c524803b13fe540c292895f12c6377c94b89f52806282c5478a1a8027003c522864f123e29243f9876f099e148c009871311e9004e0078a450c9e148c48f8a490ff2004c4c98a391022133c3b785a70fe620ec300934e8027133c2d3864f0fe6257c4ae89f1127e49dc5d285c70e2628e430093da801f213c01d800f002a004ca8087e70d861dec451864d0cf200444ff8a210e9a28f43b7884b1afe163c515853b0f22470416b82d924ea35f26bfc7e700265404510877b114619e451e8a330fe61c4c93b8977128650c467b4a1585161bf23f3c91f00d601a4033806d1495004e48f806900ce01ac0368a4b002600ec4ff401394a61f9c5198a150026286a3f3c7e71466282ca1896e69afb36244fa474d9442133c5194543899e58ea2a0c7f910c114fe31f81ae889b15448b0414b889a1dcc361826d0a8646440a593a5136e239c2a08984829714fc2a2814b0e99150e226877312e225e4493898711d626d41838543274915062a083069af71e4c8e14d798cb21fbc3b992191319359e267866f1acd01763be805c9aeb08fc7c24d67a74a34648c84d638eee49ea2b3c80f0e4e20ea01bc787006e00f4296867b0acd35561cc85ce9aa7010498f4d5185da4ffc1c692650542205caa6917c99eb1b0c67a4d4f84da3a226a4cf891d0206ec81e4d43840207e47fd4d3b9e4a07f477a4d35a0ee0e8484e4d33a07250447f84d318d2642e268fd4a70c6934467c59693207d18a6339967a807718a46888dd1146650c44ee891f1492282c0348067007200ec1368877144254045228253047e3dea68ec44b031e5352688c6291466295c3f78d111492374402e876d088e1df4510866f10ae26dc2a689dc8c53347421486291436294c50583ed2ade247c5248dd12ac21254ace4d1d8c52286c505842b1416294c5198069007201ac1ff83ed28623ea268dce411f0206d47b64d1782da3ec263fc691227127b627392248c5331fc009ca53146601a401c806b00da282c1ff943107da27b40098a390c525bc24f6c9dd00d2019c01c89ed0496344e11a8f7e98ff28cc50aca150776294a12bc77518fd029603f80db014a095a688c03d108d21c63f988709a1f13dc2ff4d0d903205442fc96f90fbe595a684c4cf2321341eb3b9185135e4f4a48fc7fd2da5235e3bc86ee91a3012c02487df0fa20f82269c04b008e1da43ae83688153038c17d953111ae234448f888d09a6001c0544cff83320e54ac04cdf81da14342bd8cdf09ed29de1a7857f14ee1c1c6524a41805e00fc5204cf988ce2de2674c84f2571334e1c88116989f0c349b84c2d8ede51d24cbc689132e1a0a551caa3155b2ab46274b2b8636117a4d2c0370d9e1b344d244af895e13a209dc28d02752a9e2af83c684ff03ac13f4a5f81fe2542527cd4903663422521c06104a527ee07b824a93b316942e749d181de0d9a4e5c0ef0306092a44ac17527d5) (q (ReplayFast.packedGroup 6 0x6e40d98fd8a5fb2d843458b5e97ff11bc5e84b27837606d47c14af981d601ea55bc28f25f92a2693c81ae94bb2a2452e8b2715f12a2655b8a89031a2ffa55bc18b03222ada96fd2df166231bc34c8c7c9d1f3934758839f1d1d4d7e9af8ed91c9a06fc739535fa6be41bc0ea8f76a6bf06ec0e18fd8a6bb01240258050841f062c34a820ea6b319e435f534f8cb6271a9a4c04b059201ea8c4c23711fa0634b0e8962959308dc0c58ac92311271e1c485a7031e271c449489fa85e227a98fc5a52c8a276298ec25f05054c2e14787e125fb4d740d752f3a5f61a0246ad6a7099e23522c8c1d3039a3e322c5c5910b1601ea977cbc317761a2c5db52ed8fe61fdc5e3527b85ba0e8a925d24b1cfa42b40e98f82a49749ec0e4924aa5d73afc7e081c72169289e2ed8a2680172ecc5ac800b17ed4b7e96f86930d1e31a296fcb2d0d162c9296dc8112df620ea95ccbcf08e711bc2398af49983330415152b387c64b2a957c6ad0d5242f28cbc6950d2630fa69bcb1316621a4459248f59a6e465a201c7f507121dbc93b84cf12e223d48dc874b08054a7e46488929f0b133c7c2529989a237fc0d7528f9fd207b4789528d80f201d43125197943231f2761c9771286172268ec35925ce1daa663c1251a39256e8cb895b031e3b0c31a874b198d4a268c288428ea71fdc3a950e3a1c6447c1cf8fb8a50718fc0d4527bab563ee2937c2630ed536963f78da4a4cb0e2421584028adb15b44af525980de0fd2929c1070351493605d8c48a1cf3f041cf90e6a4973e0c0e68e42a48b074c73c48db91b64e6a920c9330a8d48d6267930b273548ce3e593ee9aa3028c09286711c950a863cd82ed08ee0a849ff8d512512023c1b4521998fa482e4358c86a40f0e2467a4c5d8e46527a5e2d45d178a1fdc62e431181e60c44900c08b297147de020943d0a024c72513c1650c22289c06551f5884a156c3ee839522113b0e32a95469b3f16bc8cc8d9f1d85295e3aa875d0aaa022ca2a48f985da4ffc23b84d314ad0ac636487fb0fc104eeb2f81252ccd002647c935f22e900163c292f280070ac40048897017a000c002813a997310bc65c51eb8a46197c31951e9901e1c943fd883ca3bf14342bd9510a3b31fe439389752cea4b2c41d8519030a1f9a8a0c80f0e4e25d447882d32281224e49d88fb0fee04941d388930b953ff6b1e8ffca3a7196429280671ffa1d14aa051c3909e1e4c3bd876a9a0721ac625472ba4f242e214cc2990e565c2a169c2d3058a340a8e0c7b10451428640b87992cea55ac27993df053e367c3eb8df90a6a160c04884d49b3f4f7cab582c9053e13cc40b87992cea17d4bae814f02f2375c00785829afb1ddc051818f21421022247c7f504da123c6cf8d7d092655dc47d51bb90da31da3c1c86b18f10bce3c188530ed648fc17993cd005546ce408861725a946ae04481a698a71db46298db48b9b24fc2e6518f848e092403d46f98e261be22e8c06f0ba134a64088d6a9a3300cc01a87f50db5235646a9190998f1efc2044c7b875234a41834c539a3200cc01a87ed0db516f607182b1198e16f24cdc99b0eb231ea007c00f18a5020e007808289b7003c26d5121801e44828c2c00f2aa1460e00791aaa2fb003cac3517b801e48ca701c00f1c05458e00791e8a273003c90548c3801e230a88cc00f2be1442600793bea1ef003cbb450dd801e4d2286bc00f2b8d42e600795c4a0ef003c8dd5051801e575a7d1c00f2c853e66007965c9e67003cb574f31801e4a0a773c00f22313a2e007948c9d13003caba4e23801e522a668c00f19a136ae0078daa8347003c0d14e1d801e4aba70cc00f2901385e007947e98e7003c6394e13801e530a707c00f298d26c600789b09c1b003c8d94e09801e4eea702c00f288937e600792ec9bd7003c9464de9801e4bba25ec00f0979379e00790dc93f3003c4fc4d5d801e35724cac00f132935a60078d689bcb003c94f4de1801e460a6ebc00f24b13746007924c8a5f003c2974dcf801e45ea6e6c00f23d5372600791de8057003c015407b801e01ea6e2c85310a206aa6e0c7d3107d36f619782e905ce069a6ddc0970a7536d63f6924a8fb3003c3ec839507260b9c9df42a985524e4c16488429b632b1c4304daf801e146494c4a77889e4daa445c81111151d0e42487428f77212c3dd4a219442223a128c18104a11ba63748a769a3b1fd468e414b9092052a01dc3890075123e216848e9b5b1a5cb194a198d42286269cc7ef1a7136a6b4b978694271dfc50949a98efe26a26d3c7ef22c5297e3338a5e9b47214c9be4d9f886656723acc6550eb1366e3f493ae99ef1fcc67b43a78fee0e9a670c43319c127d63b795fa89ff03b44fa44af89fe12ba04cc5350131354623b8d509b330abca5f4d978d9a51326c9c5b12e7924263bc89089b230e44b634d8f842652420bec17d02fe210a6c6c7f32c8d362e4248dd69b131faca8c4d858fde46126c1c65f2c2d35fe40b957c9afb0e24bb94d758cb65e121d3c389074d34063fb940899c31fd4a6a4c579096315a655c7792a892e9621796b2962f59a4b2a4ad98ce64d6228ec46327310166007851d05a63572003c20702be03f42f0800700b12b5656c8431088e2b5258ac4970922427205fc449017d253649b894c87b30f841ec81112af5297e3fb942494af) (ReplayFast.packedGroup 6 0x1a5c5504529a8e2253c1e380870a525d2a7b3d543090d37d66fa8f670372073c7394f67a082070c7424d2d958a34b455a4e379c6e3d9c82081d120dd3d9e0db81c5219d38de85a905f0372456a3b1d4a70ec638dc7c581b71ee938dea2581c51ecd1d8ea538e3703921d8aa53d4a71f02512c7df54a79c6e42cc0d9905ca6c7529c9b19041037e3e329b1d36303963ddaa53d06f1fb206cc8674df59db241bc0da90ce9a8335040db81d11a9535066fa81b91a815206a948fda9f2f3efc7d9839b1f2d399672381cf1fa10d061a089a7290239940ea8f66a903070c0df8e38800b09ec002543f9dde38c40dd8f109cd706fc735533da67a52040f581f11fcd4cf681f8ff903fa433a87ece651ca607f474250d181da4cf201ec1cf0079143e28790d09e4f522411344a1894243f2783cf071e4d3ebe68e91b0806f00dc22c4ef9838e3eba714cef91c510376a1f80dc9fd7148c0334ef99fd63be4803536f8e124dbcaee81f128b94dbe9b781f503e2072c76f536fab9e0754ae84b038cea19cc58150fda6de43f2654cca9036a06cc71f46e3a79a1b8c3b5549f872600aaa48c055051d523603883f49c6f075ca2581bf206d36e63c583130ed500e601c8db88e871fbc3a149a7934e0d040dc81cf1c6d50fe072943e9cd707540eb8e6a967f1e2c172832c94cb29942228b3ea8bf1fe49f1536f8946127484751118ff2218a7bcc3512479393e7d2945f21653446078874c822f1f4c08b47598eb20d0265bc0b3064e022a529c0eb0e990d0665b8d108253393c9b78a531ef103fe09480ff06824442a45d6a108b543fe24b84a921fd520683781e5205551d60f781f31df9512e0e581d103723db2817c1a7022a466a7becff9040a3c8a7aacf55289638f40e68fa09eab424473b81d31ef93c1e8178f551e0d51beab49248a897071c0e48e9a9f4b3e94a3a8ebd036a4172877c1c503b239927d2c1b703a251ba743d2dd0c9532ce8778fa5039e072c71e4ca7994e3a1a01cccb3007206d471e50eda8963bba7d2cea1038e3e92615c48d2121266eaec8fe086830d0487647598eb2266c33a8661185551fe1729162a56f0b946e74763837a40fa120c7dd04821d8a7e1c06500c218927b4c51515753d560f88f549d8301140208ff49c9f4dbc7f34d578c7a1a0a249c4932259346e18e8d56996f269c7ba81b51c95267e4cf8d1b256e5b5c7b34cb380723da2654ce69038e3daa653ce4f1d82071c7e14ca3996e32a46598ca30366329aa3ac1cf037239aaa37c1cd1ce1517e74181c1207d517672f81c71ec504a609480fea8ab071c0e58ecea1df425c8778f7ca89b0a3c2089728a7bb0c3418f876a9fb751347ed93dd1c7207647c5544da89a07340e481d11c955136af581cb039e39029eec1d727ba3a0a7edce7b27ba3e02743d0b71f1e074c743450fa0e206cc7ed43238a1e13ea187c30f06452f4e1f28bd2a897071c0e58e30a1df075473b43a385b60e8a816c6c30d8a324a12ec25d0505408e33f8af4864b0c94a6b50018eaa59ca69acd351ef63dfc1cd8f809e5f0114021803f1e5d00d60188035005e391278cd023205a1b548004d339e3234ca366c6cd21dd3bde0208ef6a82307d477950038082400a699cd3328223c241028fdca84b07940f781f120c5423680881eb1fbd351e20687e084b7515c014825b1a8d1b3e98e82830d9e1f82801c0450086400a77bc043007e3bda162c04b058a01ea69acd35073a0e7c83c4d17a796345a15ac2b521192be60238af89e335044a1281f303de3bca238c47116ed0fbe1da83ee81bb037478c80db1ced3fae0f681f11e6938a678c8feb040e426206ec0e101ba38a2250c4a121f946b60b391aca88b057c806450b809a142c03d543f81be038c712502f83ea07b4817541d83ea07b47b251ad82d6057c7fb4f6182c205bc7b04ee5821a055a765c33706763b9223fc35b08fd357e10f925e9ab71e143fd91ac9a5b1a2c55e4255933a507412a4ceb8fae1f340ba81830bf129c63478eca8ec734b46ad8ceb0ec6357c212839d037a29c421680552ee93a0674081c1207942ae7429041038242d2841c043007e3c5a15ac2b50582420a846d08d056642aa86fc39d0742437aa1dc2c50545267e68d81cd133d50c6014949494c73c7481b81f91fdd10b65328a71085a298a95bc1bd038238e268dd2b71a3550967f1903903da3c3aa08d41103fe07a40fd8ef4a82334cc0f381e51dfd350e69d8d4303ca07ac7824d3ba822350c69d54119e123f741039040a813332c60f400386760edc00140078a02001a9fdc21b283d145e28b87e0800f15ac003422582ae08929e4c1af279200aa8a0d14128c94cb62d6932d2bc1230e3fd88c2a7f31fdc9fd51d9901e476291fc52f247d4fae22991a2a7b71afc9ebc18101ee13a29e9c5ad0d3218d28dad1b51c09003e023800e800f036c00353cd84ba09f29e5c16b02de05c47bf53bf86160c742bf53bb821a55ea878c5eb21e1350e0f38d42a7670e24092870d2785097e36486ef2d36009412f945ea75f009400f82f4a75731c443b8c28a733169443852258ce221c27b7c679262525262d2880d27551d6e36288090c061694273875b12924892736cf6f2072071c73653938e2659429bfc12504da3e5a9bed0bf1f9206cc830536f826e3de40f281ed1e214dae66b8afea6c7))) (q (ReplayFast.packedGroup 6 0x292e61d9175243a325a497c4290ad224bc6478c09166231f4b838d3908ce1d146c2492f8cca482c346950324d225a44358b3b04721ad2009c92f10a6004c2d781a111e629144d895408e1b1fc45d6460d870e1eea009c92f0df6187440884290c1a28dc62d8c5517b2212c4358c650ef622942298681251e2ecc5ac8587184e317c1c383e5187a1e5c00985251702377c480460d925e1bec40884290e1a18343bd88a508a61a044ba928f0b0e4bb48168c4518822f545a98bab1d86311a306c70d125e1bec9678a4b18fa310c5f185a7252648e46458b8b0d8a202c234828b0c1a2f0a525c70d0c3a186c214845f0efe340c2c387950b26292c3d6470d925e1bec30e881108521804386877b114a114c3408975251e40b49768d1518fa2f8c5e18b6519163224761c84b0b4e202c95e4d158ef625d468a8ec3147e2f845b08bbb19022af461383e52a1a1e5c4808b8711ce557a761d2ed114a193442585a72a0614944af895d127e172c761812527462a02761ca0d178e2d1c6138ddf0f2e2dc2386c92f0df618045518ec3191e31f45628be30fde169c3868bc29d8724bc37d88111d86117c3bf928f2ad53b0e551892f0df6204421486010efa3b0c947c72f25ad3b0e97695451d86321c5dd8c81157a04941c383e50eda503a761c5a72a06257449f85cb1c0721ac92e4d15959a320c3a98bc8938b08b42088226925f204422c87f925664be41c2861b109e5734947861d148a550c3bd8975114a10a44978bf718c2308461e8c5f0a421dbc22a95750e7601f470183f92aaa06243808b80925f186c22c92b32b9a20443fc92f9251e18745229543114a19343008d15125e2b146198c89099e1154aba89c517853456452864d1542305462284cf08aa55d45d589c58e2604947619276925f186c22c92b32b9a20443fc92f9251e1dec4ba861d148a550c452864d285e10a430085c9125e1e3422a95750e2646144e2846108ca030c5bd8ddb1719030e3cb80c3279d27161c2864d138a345411f9572aaeb1dec965921f21b653141965573870a1934389873b1bb601f45e38125080a06241fc8e038a7251ec8004d15909a2b2c6ed8d150e260b74a598a6c938b29142d789751022186c54e8ba7047e0494202818907f226f470197590bfe2f4441c873b1b560f947bf492fa05a30dc64996a70ede376c4968713138a45843cb8b8e8b932a345f88c0d2d4e133c497893f0b92545e0928ba2a5671164452864d085218049598bf718b631543408aaf12b625ae2c38c3c92b708fc346895b12d61ad2959c45925663024a8b8c7caadb52ec6215517914a19343fc881108522b144e38bc2a5671164452864d10221fe430e84290c024acc3408587154231045f989c717554ace45287f9102210a4340956d08aa55dcab98a3f17762af45c39517024a1fdc959950aaae7540caba8963252e55caabbc7970aa24e42abacb71269e29b2ab9d653151e063c53e556f8a3a2ddaab6cc03151a1d4c5d1556ba416540c4af886b1262325cb538c3aa953164c8c246658cca52a2aa8c4652eed292e5258a592309551e619877310ae26d449f85c70982133c4238c88aa8b21ac5f655438ef652ee3ca8593230a1eb2947c81104a6211c94794baaa8317b4bac5051948a4142386c1250e1a470aa98c773007554660929188984f309ca8bc59b230952f633994051b6a2d9a6b3ca6b14fa2a746b38acaa6cf006c3fd877926ce32f4a5e551580425cea525c72f0e761c4c8c28a4b06de2892a88ca45147d54361c38d00a9df0dbc5b3487190e22f1aa73c66f0cca30ca9b3c2530ff6211c9ad9366a963230c606530b8f36586296ed2dd1a09343e116822b2b1617a40a894b12615294e0238a528e171c2c687529d83064a721a4c34906a61daa364c8110c3a1b22a71d51d04592306aee88c1205607b47a954d78ff218aaa08c2011e3d4a3e0a681511bf9462e8c58454a1ff0e4c22a4fa3895643fa6a1c5391f4534ee6a18d3b251e07c4a084cc999c635340fa8cc899c7079c0f58ce2a9ab5cdc34154d19b8a0a3c0d481a7082a4be2a51c08d07f150669358a60a81b0434a0c526b958a1a3c55e4885910a2c4a3ecc7dd0fb10f663ef83d89ac719c46b14d17abb6578a4d3c231134d059e0b38d169a8706246a1453f812e14fa8ecc77b23b1470e220940c9ec320e4a514a5782ce3d823b2c76514ad364e36591c28a5714acb164d298c2e34a2629c2cd04f91cde408926a800b1cdc00249518a62364a317c5c10c5d0aee62982ba8a9b19c42a647e7902e2542364c5190fcd12d636484b49dcf11dc773540f8fe2503a86ec81521b9532e80f906103fa45a270dce1b1ae607ac6a548c183e207d4781488ba78206aa1e0c8370c3a222c1e088c0a99307ac0fa8f1094e329c4b8354c797d2230267cc46d19f12c260458b08a98708b4ac5810d005552fe1b080faa97b1fec39b883ca0cf0b3c1324fd19fa2419c0dd8ecea9774d94a2885fea9735d2c22a5491909e114ca4881aea783214c9e054b79ca607547ab54b190a6105426d87e0a953193c64354a79c4a07547715005970e1a345be4e93958a2a843468abc875f0ec41d790049b730ce47494b1dacc64b743234b099b7202c2581cb03161219c458e52fda5fa2d92a2ad0b5219e075c7c64e65a8aa3992a25d0a9093242d24a7cab5157a) (q (ReplayFast.packedGroup 6 0x41840dd8ec692d330cc32f8c7c924730cc0518b648e1f1c3c7c68e8503764102479c8f3066e0cec71348f39b7238ba395cecb1f3a0ce4776470f8e1e3ddc0da8e4c8e1f071c0d98e7288272c5c20990a68d932abc54689731501199623e805089a303b44914493830a49f222bd02b2cfa41ba209cb1709265a7a180c30103de07b47a54301a03e07cc78140e58f2a160a070c0e1212e038c74140e181ca0384750420f87d20fb45ca41b1860232720afc7611c260fe2007c0110c3a204430d800f041e06c442885af02be1fe497c877b114a19945298cf108ae43fc22a971f278210341ca841326624664828883d1b661e84699876b13d614e48da4457948a03620afc1b1041e003c30e861b02be115c94e845f06fe0de493080d915f227f4a1789d313d628bc5038a29017608d44c144578c361874007820f08b6291c06c415f8362003c30e861b02be06848cc88f28363083c268942f0362229434085871b0a316a016c02d218106c600784d1036251f440887f90c3a186c529845689a3083c62d820f148e003c30d861d01b2180410784d108522cc463e8c8f175a2d942d386590fde310c99089b5127e171c26088471912133c2c38c3289a3083c62d820f148e186c30e800f01b2083c0d88c7d0b4e1bec10784290c02323c5f18b650cb21fbc99089b5127e23fc2e384c1108e32245e1826d28cd06c6107800f0c3a186c268929d0362036422a44d1801e187430d947d08aa0dfc1c080d915f237fc2688049199906c60248047002e00644f581b11a75083e007861d1022083c429870f0ff21dec364971f25f24cc41c98395082620f43d0876b0a7214dc522802a8d93083c387800f0c3a204430d87f914a651f422b872b1e2a1b22395c811041e1c3c3fc88a50d02161c007947d0c3a186c52984570e5634ec3008b1f1a062cb222bc853138a115c2f48d468e1f003c30e861b0e1e2914497c0d908bd23ce2d788530c364e9c4798a4513621d543ae85ed08991c3e007870f15461a0c30e861b253a25a422f837f01b22be449749698c3a186c22f837f07023caa497c049118123562d3971a8e57214c30e85e9298d1c867a981e720dd1c3e107800f0c3a186ca3e845f06fe036457c80491389199630e881105a61e4c5248dae88af214c68743cd831e3ff2107c20f114a19343fc800f0c3a204430d842908aa03644ef8a0d143a28dc4e3951087830dec1be807a82bf29140af420f801e187430d886b14b2057e22b80d986fe0e0403d404f8e560f6a009d1a1220e12a484c400f809e316c009815f0cca09343bd88110ff24be4982804f0c3a186c06c8453081a4d9c98e800f163e2e045d98b5918be0d94236826d20f5036640880130cca057c3bd87f907824be4027861d085203640078bf7163e30f45578b8106ca083a0afc04f1a0e316a027c6651022186c49787f9260a057c027845326ce58aa027c8110c3a24bc3bd86650ff24be400980d9001e057c1e08b3106ca33e4027400f92ea1e5c3d6873b001e4aac8c5835e82bf20440098665125e1dec3fc88a50782093497c93050b5e214430e861b02be114c9e094c7081a4d9c1e68d33008e45ea2e4c46d0fa90f365858b1315de2b6c46a8b34878321443ca91990dfe53420afc0130cca24bc06c861b0c3a1deca1787f9260a2294326870f06ca1804027846719f22fcc3cb921d0b91036640887f925f24c142418485079a43543cb8455243a01f4509404f8026199412688110ff24be49828851285e186c40d9093009e3e0c2538031213e20e41e090c31fe211549b082bf0082057caba80d90da21c82387c365049a27bc530870f0f2e1eb4a5489688e1f2bfc56f84650e1d25a65898b0b22c248743898ddb16691c3e242870f1f0524be33289692de6341c2148c8f188630cc3f794e70ee6215c4db89311a2a16bc4974d1598663da44238803191125a62c386650a5a341c0098b31188611644898bc3049a50bc1b28ac5171604944b44d078026256c11c8d070e3a1a24126942f1c063e2a683c0130cca11644ad82390a5a161c126891310d650bc625925d172625a605d92ff1dc524be34486428ccb004c30e892f0cca2c7c51b8c5b18aa08e4347886b18ca22942298681049a2d64613879721320db45c04665885219943bd88a5285e1a04126864d0b0e36144b48b2d157a34545dd82390d2a341a6c2c24d16622b145e1970506ca341e0928f8c92d318046818969154254645d549698d1e1804a819269047225a2681ca6115de1d4c5894665a43218042d38665191e2cc43f78659175a310c2c39546975b19643f785a70d364ad469c895d0eda24fc64485c71497130442346658c02256c34782390cca21ac62587950b0e292a332c6652a0649a44b4c9690d69256e4358b3a925f004c2148601125e2fdc62d8c5510d63194452864d03561a04557895b1a0524be009861d125e1dec5d68d151a0e291cab64d15947e52ec6204d07975a22940d586811a07161c5898bf3049a53fc66b8cfa975b22940d584290ad22eb46048b3118fa5c1c23381910b4e14948ed906305b61214340957716c92eb60d5877b049a53fc5d68c03165a335c34a9040975b1a3484c91a1092a20e486087ad0f2e1212497c013085218044978bad191e30245988c7d0fde19642338d06975b482c435860118962cec3ca85870d1e) (ReplayFast.packedGroup 6 0x23d254ac2632812180428c862502f20614114822718463014452960d25961934389872f17f22ac45528a9527322afa5fcd40904c614643128179044e08a4602960d184605fc0c28bf8980b2b1428c862502fe332c602840298471f4441697590c95100e9438402980b1464312817f030a05e44cb86890fb616d42c39209180a1c3c04391e701f530162508c0500724b1c97884a718de17848514c0581ce116224dc49b1a051f763ed87cf0fb92fe699d862502f2089c1e38bef80724b1c25385ed9efe39e40dd903488070d046c2864684c750241318403114a146434086250b0e06148864403958a524c66585190c4a061420185872219100e5518683291232cc25584a7214d098e5628011033e066c0d0885103123f0ca04860122ba1fe492788a50ef65bbc28c84290c9a18f431f862502f245843ca921d0f5a1dacb6d8713105a17b416b8263070a4f248ef822d08c2316c20185a517f230149128bee97f310248dc88931785100e6118bf9176a100c635516199964d828aed40903421464312818508b212828a7c1a108b14536044949129c916462c892eaa21f129c964510d91ea004a883c3bf045943fe2c383c6a1eb157c38745918b223a140e48e4ca1db00ec5e14e13810e267a479c5190c490e4e178839304c9013eac5804e8e571cac0e388f28fbb1f7470987bca1d300a49045095a12a44bc2539112a1870e349f04fa7a09a3a8c0dd8fa6a12b12542489106a0f71f4c41e50638f921f4441e506189ce4cb275ad0591f7206ec75a5037971611946044cb79d4a3ea40dd904e8acb159465b80b68acb15945844d8590a21d543ae852d2b6920d681b81fd1fdd12966c288352181126e24d9127094a44327f6c5db0bae3fd2782cc2b207208247ee4c259e3a080481b4c1794ae46b47c44af19a361ea41a4838295c70fb41f28af08c13182460b860b1849177e2ef843108862b8a399cfed1e9a07ec782425fa862097a398c7330e6201ea828c51326c940862898abaa01b01240bb8de702b130763598c1c9fdb07fc7a64d85906a36127a6cf4d20c607e48104fbba0de40ac0fd94ca92431c9c49046e389c21b8c1294f9d902620fc3e583dc9f2705940b581711eb13df623a92b89d97499c84a90bd094a443a24fc4ff004652b224dc49f0936441a0f4cecb03d24ee2765d06303e63c4a41acecb284a3fa40fb8fe2905f20d441787e0985707f41018ff0983b1aa482046098c12180c60e410f821e0f3c0ad4489891242b4615909c9d9707a40f290209d87079c0f28efc9c5f214429992b71451389ea0e8ef083db3d3481081ed218137fe2eb85010c2131666ff9684986331bc598869d18850c061808f7d2db9306e73d81c3206d2d0e60d8c3116863162701c39d07363e4a6ffd14d0b7e17047dd4de1ab8645724eec0f913b9376e0b28dda9b7303cc6dc953a9bb705c47f6416182da058480649dd93ba4f746dcd371032d361682081fb1ff5359e6a293cd2a99357ea2a81c91fb1351e5368a8108ea2982639cc73108534f607994889a672ecc3018bb688e311c45bc4d1598ca180c63c4d0f82c63fda5d7c7ef0fda1fc45d74c07996229f25d6cd67155d123e008848e96c71fe45f44b4b8342378258bc84d240d2bf62338bce95db2eb458b4ac385f641e2247d719091d2a7e94d8c4d0c12180c63145df95fa10ac576448f8bbe12642478de1153e2d8c0d0871d1a1d2a7e2ef848f1bc2068424c9261180e1ac6b728ac308822f02247c49918121c7424c86b1169622c485985df18de2d9454f8c431a664b8c4238c89091e2f0a54fcac52cc6164c2c394e512463af2358c4991812177c3588d150e3a1264b8088b1191e31bc6218d3325c6453c4238c891b6a26bc8dc8c5b099e30cc8f3850d17164a9454f96529a67454c6bd8d3c84f309e41294d1590a214cca3f8a288d631c7424c86b11696343e1b290b285d70bac4d14b8382e6345a358c6b10932177c3bf8b83180f31bc1b28c4316621a7485a46b1980e126635884989a0f461441d4d03a896426265fc59b0b2a01ea636c0772efd126668386a90d5a432a245c2e50055122624c848b0912423a24cd5af0932424a358c6a50d612f6e42892729707214429996630f2a190c08a971c8bbf2a8c2ef8d03197e343c8ab88b1170630cc8ad92fd2a7659246964b83a2b61dfc173885325be23d4ac192290fb247d49bb8d5f1552406444785db21ea27cc5ed8c6d05162e0a687ccbf16c6340c55185df1162345447a8d0e9a2b0b9c429877f0b1a164c3ca890f065e03643d5817d1fb634b4687c4a3219d32fe5518b17154632fc683d1730d66433a65fccbf1a5a113c9774d039546161c47a90cf0946456a678c26704a52e562c388f48d631abc35890cc8bbf177c5ca9251162d32fe65f8c78999b204c96a4b95972a304c2ef8bad172a5dc265fc68b190d2eb635786b121612e5643585de962f455c35990b28bbf2ab46048c0722ae42cc25584a9092e442c892914505a2263c80c8c8f18fa31bc5e185ad0bbe0e243f891c695f319845624aab9f9644bc1cf90e894933c941028ffa945f2c4c8db8ada92e72ce457f8af512e62c7a514c77f24b51b263648ace940f2e4c9618c1293fb35cc0da8cbe93df51747fc49eb862653142a9876a93a743b479143e798120f9c5f149c79556193c55c49839f92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21fa12dc80f0ff64d5439286ed23d21b1c97182cd04b51d0e2348ca8897312e46dd470d86f24aacbb29555078e475c800462987121d22306c5db0bae40922f2c2db2c81159e2f286fc89af20341458469252a1bf213cc46f0c51098e1bc921c83bf0ba47174199958a1c340cc81df18de098c5e182792c1a31f419f8c5b0ff2161c32d856711ea310caf08c8b184e257436288090c1a2f8a13cc70d03322f0c22081df18de06240d08c7d0b5a0cfc62d8ac1249e196c0928411172a18d44b188bb1f96125c0ed419983322d940ef8c6f0e1a2f0c13c8aad18fa323c5b28775268e26bc93495e12e1909e65e18c8f08a2068462d9405024a26d413c838d08f254b213cc8ff18b6169419f87f110922f8c40683872d520ea467a8c8b04ce1bb464441999786077c38682e7191e00446378853089e135c63e8aad033256145f1880d070e543c47a874318b506666378c7d0b5a323c22782e70022291c429818903320674a8788f50c6a21e44dc8db5116209e495f44f98fe2113c42b8d8b135e1d1cb0944d7991e1fc422782e710925a2c62d871d17c61694092880d23860f941c388fb281e1d0446441df9cda1c3463784f916862d944918bc303be1dec0088a4710a6135c64683ed11d20bb467f847b27fe54d4a9d83f7221223d475848e9986631f4291896916ca1ddc4918b8b298223a4499854889af39b426b84f89cdb098c38684f916860cfc62d88d12c5638566fa88470e5e00a426c84c51085077e2228c330312068463e89690b5a56dc4b188bb2956077a5a1c70d09f2500c19f44f98e1a2d0c7368685191e2d942288c3308be13e470a4e6d9866068470acb65191e2f0c22f93012d1226dc5c588e729812d0e637870d1866098c7368c7d0b5a1a1464784490efe0b9c3b98b43148e2f0c3f89301275a26d44d788f5121649a43ec95b703125614a968be308c220341f283871b160ef42ed8e149cdb323c1738d972d162e2c5f18bc3101a11a498089b5121636dc143828b191627cc45844d3810611ec48984d32231309e45287f910a611e41c68f312b0a204c6f6948f0ebe157cb328c27241a1c3a26bc681114909e613c884709ae00aa721c525245a578271bc47b1a0537d6397825318a6210a6b8c08319fe11ec6b8926c9b5f020c67f847b1226525c269852e9b2f0684429808319fe11ecaaa8d71aa6a34fa09bc137286d0f86acd83e09a7f14e429b8d3e91a311e47988b6311a2386269fc4d30055340e0d0948f1d151c363868c08995353043dc8ae68e1b1c341318c6f067e316c3fc85a5114a19342b38c8b0d8a20245e1884d07121fdc654929e99e31fcc6164ca9885e2134400881317c6118c4b74893ae82224a061c47d06f24aac06180cd2e2252ca635c3890fd61d2642687488c77063c31d4c238b5a5d7a602ca2120012fe601b91108e1b1c34647496f87161fdc8e191cb11f51c3660491a52dfa32343868c6f18b61c744b7470d9092098c8d288130e1a4b5422c92bf0d861db45fc960111e231bc62d8bc319161694a5e838910124e7a5fcd03717161c7487643778e720dda593c2870df91c363f7870c932f265c3224b1587062bc625380388bdb32a42f649eb8efe27aa552ce65218d098e131862295371ebc54d4a4f85da5d42502c79701f5266623291da92df2f8c231967a91e70f941c384692b7d1f7643c89b91b691b762c987950efe1f7455286dd2e8d226e5278d708eb350bc22c87628b73114ca16413b871204eca0044f99686248c4868ebc861b0dfc94c4263958a0c34131940909f23f0c665928d0b72493c45286810eb20e0c8d781791b5d1d66427805506360c2ca17870f2a1e23d22dcc4f9061a229434085870a32332c7e182631c3a13e4a04830d113623d469f862502f24a3466583830f2e2294340877b249e213c2dc882d089a2bc450245b98f2e1dec3fc884f0eb20a3cb0c8d970b71226e4528681249e1dec3fc884f06f2500c02a830b2a1e14649468ccb1f86189470e81791332226c4b7875d1026513244dc96f082212023acd24f0ff24f0422a44f9861a098ca0484f919964a34341889b11ea23cc2c394b50eb123ce94688f302f205fc11482270ec60c6ca1c489b9bea38dc9b1831b02fe226a552c7dd01b2161cad447dd8b0e04b227cc30d04c650240c486831546524c27c8c5b11ea323c224858718661dcc7f58c7c89f31c248678fd90f8a07248ad4403a1ce449a186cac5251a332c7e1885104c650241868403154a1fe492787dd162a1e54a35853323b2346c2da84f907052c56a0482631f86332c1868403154a58349b04abf9cda2c9c73e81b31c85100ea178402954b1a244cb87db285e1e8c5524ab18456263c1134aa58a5a21448f28e17154a116c9b8899e954b0c2c9ee899e861b2144131940900220c3492788a50ef65bbc31f91610f2a163468d86252bde05e41a49708940b3414116499987065c0c68d84810f422812186d4930022332c4288263281226648a78fdb29020c346c292749333068432691a5156206140c48263281218048a78b15191e30246378c5b0b4a1fbc4cc8b6506f22f0c5528cf127652ac69468fc31b5e098a552cc8f18124afc5c58bc3152b1db4232803a84c750241318a950a3218940bc8185044e2a946968012954b1464312817f154a1a042c388f521e92a969b1834121fe) (q (ReplayFast.packedGroup 6 0x21e48ea843b0a3a1b1c1318b4883632f540d8851c8747052c0c7843d0a9a30fc29288e914761e5c478881318ea230c5db84590d8a1e34b008b5b07120e8c5af454d88fa1984008843d0a9a149443f869712be21e449b89b9087636d42f2886916d632542b896c50f1a32622f2c7970036204c22c85e50ef21fec39788470dce4354a5985970dc51796b008b668a9b0a7c5168661087a1e5c4788813188e230c5d58809188a1fc41c487251b69052e01d8c691882052c5f0871118a9052e22d847d147e1e5c47888131906230c5dd84590f1a3204aad8b6105b6052c2cb8c2e84f309e46098279033200ec5c98c791896321c3a38963252e4944b2c4279833200ec13c854d18062ff45f98c1124a20cf63f295df067915362a688e9031e198421e829f0d2e475443496591721153601d845b90d2321213cc199007609e45bc8c0317fa2fcc3c886610d2e149443f895f10f224dc4dc92511b6a303442392e31af61b0213cc03b087a09e45c28c3f18d20b74330818f08ca3ff46264279887a116c2a682790cc2063c34b91d52cb255ba2a6c43d10261534330818f0d2e1d1c8ea8879137210ec6da965914062cf45c680051ad24b522a6c43d147e2e1c232944918aa19cc3d781451906202412b8bba84f310f413c8be088b710f46208b7d2cb206c60c78661087a246c94b88791376369461e403b8076304c01d81b117da31e4406884d085e31942d2846312de2f32191c4cf0bc906c60d88597007630ec6258c7900221e5c428847d24a2319443a8c9d0fda181c5b6845b0146153464b87792d8a5ae464d8ebb09ce0c8c75c454d8ce2133c2a689411b3521d6338852114b21e5c47888131936230c3c68c970fe6133c2f28b6d2706358a371d0210dc51796a59871305fd06c601d8c130bca00ec5c98c79189606c45038bed05ba1e442cb887b197230ec64d891911ce4854a6086410efe2db22f2c03b0bca304a360d179181d179601d8b9324a231e423285e50d82327237cc4cf2b4e250c6cd46c198ca1fa45e6925d2dcd17962cb881318ca30ec2d28bcd0ce2262444989170ff624fc64b84cf27f1095e42683890fee516a0a2c2990e4e33446b483f3028a091c0be8186807700ec12b859717fa2fcc5fb88bd17e21dcc33992510fde215c4da88ff0b4a148436085e5179d1b0650e8797102628e4a5842578b2e095c01d8bcf17ee49445f887ef0ce61dcc42b89b511fe17968e18ba28adf1fbc3b98857136e24c4401425780762ff45bc8bf317ee095c19ec59717e1095e33987ef24a221243b98857136e22f44c08937126214843c8881304ae303c27396410dfa0cf42b74257943a1e4c4618803181900ee21e859704ae30a462687730cea1fbc42b89b511fe00ec5ee91c3176d00ee12b803b0b2e30a43b98675087a31343f78857136e30fc23e85e50df231d43f686c50f1a579c5af45e594761e5c478881318ea230c362878d18e2579c1b7976f16bd095e01d859710a2095c2f286c10e2212b22f2c8510076165c12b843d109211f4abf87ef0ce629d43b98857136e1be43f6829f0a4221a45b585e519311fb63cb877f06f21164ac646f984de5b14389836f1385095e21e892312661dcc33a82570fde215c4db86f90fda1c444c08be70d8a1e346d095e70e2652cc5a447ed8f2e1c9c40796752966230c3888b491b962f9237cc71117a9095e3b980110f2e212461e8bd90a4255e4406838b0f5e25a45428c610f1a139c12b87ed18be1de4423921d20420d2212bc25710ea2d644be86f929652a1651b87970e4e203ca5988c316b2317c3f6825692d32f6461e801112d21c346308b590f1a0b6c9158dbe92d355e451b87971af627cc393880f25c62884a5988c308b632bc62f493398421c445e849238f2e10f4478881308fa248c3b9867512661fbc2d28857136e26d44b4852114722a1442392d511860074ade4a85930240b4649878d0dfa579c143976516cd28e63b986750fde215c4db8931099e0dbc6b18ad90e2652cc5a349698b4a204c5168c47118620246228b17175524ce3cb8c3d146e318446186c50f1a317c6da89b71302579c6d0976f16b1248e409843d1842289461b86730b4a230c4048c351b6a26d458b8ba691d321a463b403b80762e142cb803b189a30fc4918c28807700ec662803b17021c445bb88e90b2e2dea474c5a50ce61fbc21e877310ae26d44748b8f2d520e245b848e98ee6204c501879311862e345b8846f899e2b6201dc03b08de0a7a3d9c59714e911be2cb8a7508de1f94474446f9246318a14fc869189100ee14f803b0b2e11bc3b985210f66248e3f788e88f670b7421e884912d231843d9964112325542237c43d184230dc3f786730b4a202423291c707122e9a01dc597182a11943b9867500762eaa14fc7931af627cc40796751472230c491829f08de1fbc4748932853f0a7c8b18baf0c9a23a461a8a95174d25a661088e988ca23a2491c793101e59d46bd8a3913e6248c14f91630c9a30545d584652a6124ce5ff973517a111be5ec8c2118be11bc3f688e8924710f45ea8c15187a11bcb7448f5950a2f52474c43d0cea2a6a3eed15522a2176c80a471188c65cd214ec79b053a1c423a3c6970c751c964d79269136a21242d686612c151bb62d6818f0d2e31ac31d427998aa09e45c346c797c22f545f286610fba) (ReplayFast.packedGroup 6 0x26e46da8bc710d22f2c129874704ce2d1c3ba836d05b20c0a3a3cbab141a1fec3978005108e167c971814b1af6204c3a347b38cc2113c3f887c110fe577c43c89b9274a36d448487b30fc651943f547b3889e1fc4aef87b28fc7198443f887913721fc422795df1b6a257447f85970fc51fae330887f10f226e49a3873f089e36d44ae893f12be24dc2d687eb18c2324c52593f88fd71a5c29291788fc7289461a82530ff61cbc00282670b3e519c0a5881317a11f06227866116fa1c945a98775274a0db416c89b711ce0c0caaf8267188a094c14f47258cc21c943e093468e4b0b9c2cb89af24d2113c2d68c152b6e0624ac287248f831dcc2cb8c148f5f57fc8e181892b0a2f723a3c7af173915be4dc87f1268e1d044c5425b807606642b78c872906340c23d847918f22f346258c6518762e4c5f6925d070e0f943fb83bb238619c426b8c9d1206326c4a1825b2c9a27622b9c78d0ae51cf65c28c2929822d7a388cb4916ee53045e8457389ce24dc4c085732d461bf22b7c03b033215bc6348869190a165c5dd8c2f0cea4c044da893f18aa51249fc84c1099e211c640456fa906340c230847b08f2112438887250e7a2dc45d38bb3173a19d43b983bb0fde15bc42b473d8e4a21a43e087470e7a26d452647c1ab222fac61c8a7b28260e1c3e0473d8e7a0e1c1f284d70e8e26d49808c21186e19cc12d8db518691d1e49f88ff12161d1a39ecbd10e7a4d5c98047c18ee6503a388cbb7189a30a43888bdc8adf26dc5e589810ade2f1c12d87af942a2f223a3c73d101a470c6db8b81050e0a2c4f98c608e7b1fc45e88bd90cea04944ec84c1099e211c5f24725975630f460a8bd50e2319cc0928773070e0f94a07413b87da04ea320c64123d51be60d089b11c451bb65e687eb24ba31946d486e38c0e2352112c0b5016e021c00f8b5d00de0892363c7e517961fc464e46c1870e56fa320d6d1298100ee0cc858f007518ee22a91a28bcb19e428ec5330ef65bb221dc7b114210e8e43b8c80853b1fdc092950b08ca0f94449881317c104ee5dc83e517bd00ee09d803b03322fcc5fe8bf70b4a0a7460186970cb64b044ae893f07463044a8b9602874754045f8843b181a211c26083a28877133c1d1d3f917450a765fb86792ad25bbc989934509be2fc40cd8c0d0ce204cc2a18ba284af1ff48e793e511ad093e4f394c0827700ec0cc8257053a10eca23813b187e313463b8c69176e5e0c62b865b2cf204944ae893f11fe172c41083a68277511ca2483a30bca10bc31d818f0cb659e434b895d12c623fc4a588bb252e04ec5e5851d0bc62e7427184e7049e2f2231dc84d177632141c4812507da2014b2f88fb120623244a186c32c065c9c640462992c64a5c45d895d11fe10d409d443b8ff254041e6864d087630fc6268c690c522eda21dc43b17662eac5dd8797249e4764b3c84551792257c9c994b28877512421787f9109a0e2431d843b024a1fdc21e8c2f0f2e493c8ec845519060de43628809243a1f0498f463ba89210bcb5e8c55187a18ec0c785250f2e493c8ec895f1a3e1154630893708c21e342b84629886a169c21e429d84ae19e41e695690ef61e5c2cb97192dda217c989934508aa1da43e1837929664b6428d8d3d22c613d4196829d04ea1cf21d1cbb318c6315461e8435074510f63fb8389031e10f4b3c443b98822eac60a818f269e0e243fb843b184510f69a7843b90021d221e6c7f917f1095e12b83cd16fa2e1c5c09679031e196c4ae896311fe22ec94b842f02762dc21e6c25705ba10f4bc1843b0f0e54048d184290bca1e4423283cd0c8231a22f2cc3f0c52310221dc43d0bca10bc21d963f0f225e0c634877b0c832eec23282dd109a0e2409287f7151e542c48c891707da4854b028c850c82320a2f2c5e5182918a66248bab100a315a21ecc3d189a3154a24818f0e8e258c43c9297087a3084a80934b2346318c3f18bb308522014314443d98aa063c61e879105ba2134ad38c5f239e10a4b2943cd8cb60f3212bd6ef0cf2213412b8b8516f62e0445285a50ce24d145c88b8d100a181c5b883891b19095e21e82dd0cf2213498c9313268a062436386e30f221b0423296531232245c49f82570a421bb4b898c708ddb19c437c9603024a2f1a12bd345186a30a436188050b4a095c5d346c18f220b744268c390d823252371cc3f1892305462296530ce2133c48b893f1b351b1e16e884d187a308462f87910d8314843b786c32456594a2f2cc412c7e30f22a6cb5329823052256c6c31ab110f62148d6e88770b7460a8c2f1852063c2d685250d2e26621d1c8050dd901b60c7806c8717089c8e28762867b163c0cc4279845a3b941154263a0ee373a036c46300d900ee0cc858f0075052e4fc883a8077066401d8279029631e46258c13190e1a5c31d8963252e098c28e8bec84c7304c34b863b12ba063c2d6925104c632744028c6b179904de12781372205098e52c879711e2204c64d88c3179a202458b8c968363139c36285ad256a36b4721895f01720b5c4c08b2706d1052e01d814b18062ff45f9866110fe257c43c8931137249446da833d181a30444238597098254245f8414b807610f40a5818f074606c461f8bdd0716474c62641b1831e198421e81b111ea1a5c8ea851d095906c60c78661087a1e5c0d8887f0d2e))) (q (ReplayFast.packedGroup 6 0x24ec8dc892b151e23a45c74867984231845c089b312722a3a410c389109a2df461e8c47151e1fdc39ac5a52d050a763508923053a2edc5d18bbb25de10bc2d68655031e18d44b1886d252e2f2cb29924f16e210f64a58454853b248c220829d237631a45fe87f9189a161cbc1843d187d0a76491829d0a9b21b439a8c10853b11043fc88a5249e21fc32684552892161c50c894b10421fdc301854d0ea6219c14e8b869043318462a88211879252e3cb89032721248e33d88a51246250e4368bca924719ec4528923126721b463149238d42199c092929b0c4621ec7ea4909982211945c846098a662c343ca8d0301ca1f6c89c876a8bc706846b843d18c12028c1e843778f2e1dec927887f08aa52cc2f180c306ed240e2a888a491e3018c03083ff26b923a640489ec91af19543338c548acf1f7c2d184e71012252c4bf856691ab2474a5248938caa199c628487f8f26476243dcac1026616dc8d348758312309a415c8051b422684415482189ce1e34410486797ee300c30187528a9b2fcc6208c47101215323f5c4e70fd521066818a18904314942b695e08fdb0bb423d8d972d411fae52f93b5237d153632a854c8fc7112c6148bfd18d20e2416d8d7c8a9b16b41c4818f0a991f0663194130cce3f523d9c4791a051d2623c96d88e6b32146318d75254e297a320c6670cd630822f1c0550f2a213c2c9890f019a5d2c1bc80c3180a5d6a112c90d2846089225ac4b516c117362eb85e1202d15363a484b08a2b1fec39a8d5b0a2a21022a5c1b31ddd0cbe3c5855f065d0396023804d01c9095e49f8a5f17ee317c6308809162d093e3368655190d020e0cc803b00ce0cf42148083114a4d142b78317049e165c09bc1b104ae152cac99783026e1eca2a5cc210cbe152a12bcb5f16b22dac5a88b670d2e4d32127c597074506c66228bab182a2d4c43b8c3c8107019c01d8429033215bc19e83170c9a19f442e885b036254ec2a6825710961494041854b2f0604dc63b8bb718521ecc1dd812501462f746c1847903124ffca9a8b852b4a1e4412780270266328209bd5e10d2e257449f88ff1296173440283bb2c06178c09284e7174e2e745e4864108f20e3409b8b708b9b2f2ca098c392386028c3208beb1b0659bc5c8454bad7a308462680a30eee51248e840838a4a511c5af8b5916d62d1c34b808284af511c5b08c85177631a46178c550746181c09283ed2892148405187770b9625044a28931120a152c26082568a9b31246208bab187e30545a98c3d077604940518bd52c06360c1c6894103125604473854d16f906c6033885b10ba066433e864d007610a42b7833d062e45040d8425f908e2d9a0d8c8530f82212c3f185250fd61fb4bc185cd1852097c61b95e10d2e30d43c6895f0ee2377c0d88b7a8b9b149442587770b9a2edc5e486970f1a14ec0d88b708b9b028c09288771b06062441085cd18e1208643b877701461494af0869712be2574320893111fe152c8e184c1108e2f949ff8b8c8fdb149442596bd1842313463087770f1a14ec5c081b188f61e5c0d847eb8a4a2d7c5b495e10d2e139c3c6856c8fc7212c0088bab182a2d4c61e8c4710ee148c29d8c4516fa211c810926c8f832d845dd8c69185e31541d194490b9b211c12984c104ce17349fc425faf0630a45d395e112ba24fc47f93f9238613045e8881304bd1ece9d58bb68f5f1ebc3d981cf0372399a3d9d04b036a3a823d7d033212e070c73b4725ab761c940e781b91cd11c9639290348e8f1d1c3d781cb03723daa3d7d6111f651d1e81a90a7037e3dfa2b1c5631f66429c0e38eae8ac7158c0e581cf1c7d1c960e18e78862f114c173878924524e546b791cf28064404a1993eb042a0624554826707ee1c9418b84a08e83219c3e596d487472d845dd8c2f0746315239fc4972131093e3bb82d9049d1c961fb95910dda1c0c2208ba7176627d45e347039d4a552484e46ed990a2f841dd8c548dc72b047ed457186821044708456f8cf20684989453b8eee1b1416c878f049d13e62c3953a896b028c6174343993a2fb41dd8c64827704ec5cc83e91771019e19e80668517169456c425b851611a41c383e50685052e3629134818f165c2c0406780ce096c316819918f2031c2cb8c4b2bc2257447f893f0d2e14945e6862d18763194376925d0fee470c46a8c9d19ee2fb43008ccd192d031e6d48c648107049437140678076052c23d8cff05da096c04196a108be02fc0c4819d018e30fc5af85250eea019a063d329070a525ca788661109616b4063887f10f226e46da84f9141a2f1c25a802a89f326e42b793a5101a2d22063c5ad0cc22eac5a98bd50eea203427c4083833200ec12d814b018e23a423d808310a6165cbb294b306f24aacaaa872f078e484480040c788f6020c330862d10a61c94292869710fe257c43c893713721e5c2cb85712eca52cc1bc92ab2aaa1cfc3c680c7078e14ec9a38bc9200200a4391870329311c963928baa80cf019c626473d88d21e3c573414b84b6198401d81990e8e2edc61f814b16be4e944db88e70b2e1cf20a5c8e905ce1fc42248a3b0cc2212c31687af268e36d43a08c7104a61fec397800504ce167c0a58c4d1002204cbc1899117b91ebe4da89af11fe49a43d78c4c8e8f198401d81990f662dc45d5887f0892257c43c88e71302) (q (ReplayFast.packedGroup 6 0x5862054d08520f202a473d496d94ae25b2157d1ef21020abc83a47618ec236124e1d1c51582089a49ec02b1bf224f208bc5f7009a3812064c4ed019215fc1728116937717e42d987df0dfe5ca4a488e05082e0a1413249b18f861f242fc43a39d7a0e8c82e49a1a24a3ecc0de905493330fdcac891308c67008c27b450ba6a600142854317862e18cc5d84991ab22262ead0898b038606fc71f498b9cd207547b5497fab221d1a4bec151028e0fd24b7ce4f1f4a43bc60d45d5a07206fc7c1420f8baa083c5e940af868e4a64057827c806700c40198f7a809f054440c804e928b562c0a88819128925b68d68c1702ca3d5a4b4c82929c125364a68e49036a3dca4a6c1c7036639ba0b4ce2b1dd2071c78d416782ce4f2c0b440ad8d0e02b459f8df8822f37e470681170055251693c893682df05bc6ed47eba1621fac82d47ed8fda3fba43ac81910e905a60b490a482db13146e6416982d205b47c446e9862a1ba413241af811206bc00c893692730afca704937868e38140a681ae8f6f2dcc5bf83870f6d24ce36590a0925711f4b8449238c3a186c03d49178d964c2a47ac481045d23c607d976a91af0544433822890eb0544a20923690e302fc5a2486782a211f4b7b4841a66225ec6e14821a48a3dfa3f6cf5b038e39623f5c1b51d751f8e73d8ac321211f067b581b71efd0e6e86f8f9107363eaa3dbc1252be63402061c44101851e0e892909d03963ea23a4cd5f22b514fe85481c71d61040636586ff051e040486e853f24dd0116022803f1e751d0e8528fb1038e3ab2388d04f1f5206cc84e47019dd606cc78646b5a40604cca1781428c8310bc532463387d22e5a039c0732ab9189e892904f037e3ea22ecd1590bba406a2eac20f175116360788c4f0ac1138e65b833d091a3ad21d1c1bb1f7d0d160389258867b3e8474d81bb20910cbe8498f1f210e47b41a24039957e125401c431787ca0fb45eb429d8baa1762127cc6d2a4104de1fd8181291900ee01d8067026e21ac5e641378076019c3c1803b00ce04dc4358c87049e30ec14e930e849f04dc01d806710d6321c12785871896578414ec95d127e297c63241378076019c3c1803b00ce21ac01d8067026e1a446258a5910a21104008823f0d42319438e925d1a2a297c4a288bb120a076c8e1818917da51ac3e487d12cca3ccc22c8f8128123ef212bc1a10fd904de01d8067047e1a84632871d1a2a297c49f896d0d69030e21784491741020e1718379065d00ee061819900760c5c82380c30332020c8d1803b0ade0cf418b91cf0746493c09b40c384ae250c12b80c31776195435088a50d022edc43f8bc910121a849778bbb0b0e2eac69990608187095c06189430ef6178c5b8884f0c122eac3c888a510fe500c468867b17922d1c5ce8743174d095e12b91bb04ae030c11f86a1053a31a4452864d08821a046268587172a049461f92c112ba258c47f88bb2386076c43a8bdc853b500c5af887f18ea1dec2f188d1170a2f741b682d904b7202c12d425784ae138c14e86a10d022a7c4368c8518c61d4c2c38c4884af138c14e823f0d42235c54f862304ad138e14e844101861dec11f86a1109e068430484e30cf62a7c31186330b1a216ca9d86272b220fdc75690a520a606ec5c48fb08c4f004423c88f1108238645aa8801102e21b46248c630fd632622c6c6270b1918ce22987490b1b56441fb912289c7030c0d0829d047e50ac49184e28a9b017c52144e38d42190454f862320d6432ca118b891da6135e0dd8fd4874f21b4642434b90da504a14ec0c30d4222941a5829d0d01096e3c7825a86ef57bc906429d81860d2c452864d10fe1fe4220823f0d422e542c3944906ee0a740928a5f1276251493488bb120a076c8e18189184e2f8495a8bd4853b51240088c55187a318414e85250c6611e44098be90ace25721bbc0c30022240c489434ba80621fc452877b109e19ec2f1860911a20a7452f8941128a239c48291c30e210a765c08c3d17b231840efc38707ca135a061c6a1053a030c0ef8bb717462eec5d3842f1846063c4b1929710da594c5e5837716e1077e0ef91bb03be0a7406187e316be2ff4634818f1852148c1c484410d42493c43f837718ea2e14547870112361dbc43c8c7127b2098c3ca8c3e83bf0a7406181de84c7094c18a921c83bf1a8434088a50a99030e061829d174e19ac4a18bb7109e493c43f845517922ecc69985a503be2eac34889b3129a23a20efc0110a661e545ed830f1a36487c129871310e1030e0ef91bb03be030c131893314be24ec4a291b9120a2a3cb5d83a681871e5c0ef8441053a1dec11f86a1109e2a7c31180c308aa37c48588b891f7a049461080a316b1030e061826390da3042061c797272214cc35080c32b220fdc63f88f484af432c5c4886d0f81077e220829d0d42213c3fc88a5249e21fc1bb845503be2ff46148b85189a0e2454787f7024a246448b950b13e223fc1f183e527862f74133881304a620f41a58c7083bf19342208011047e095c5fb8bf1143a303c0928a5f1282251449b88bb1366076c5f9818903be2f6a12bc44104ae2084348886684af0e2400885330f2a03942c68bdb1a36487427082d705ca0ba490f8dcf04c61c4c0c4863d097e10242718919122e260449f825714be1edc63091bd1701219e4338a5f0c06) (ReplayFast.packedGroup 6 0xec06982c3042211640ce91c502a21aecac883ae8587067401d80d3028e012409a82c305eb185c63942c3807604d4069814d238a067422c81510586208407896232a9e5222161c03b01a6471422c80c302a25644388419d81a600ec0a38049026a06744588811001e26ac2fa88430a2224ba0cec1350076034c0a3920d238a012416186f911622f4c341819d1fb50b0e06991c50076051c0a88049026a22c45e9819d0e060b0c1bd837d17bd0676078952906fe2f7a069c135033a117c1bf803b01a60bd4123951d172a17da0cec0d32a3a06721d7c9a10c4e07140eb8f6a833b0ebc0ce813501a603d417a824700762e3c2fb804d0f5616742cb858f01b20b14a11945110e257dc62c8b432df2206418b43af81a61aec17a4327904e18420cecb8901a70bd409a8327082606741d7845f138a0de41c0858f01a50ebe1938413034200ec37d82f5026a2ee45c783af0b2e160458843af864e104c0d083ae882700ec19386fb05ea04d45dc8b8f145628e2193c03b026a0bd45dc8459064e2ffc09a82f5064e116401d8bb9075e16bcaa78d6d0d6e1c0c0c385f7135a167402683c105850ebe61182f4861b0e04186432788b200ec5dc8c1b0eb10bd601d8135116229945c292c528fa187430d8bd305ea1bec0d0868315463f6ca408ae701e2036416283af093a12a4b4842f597a60bd47ed948101e252241bf8af325310bd600d88110d061a242d7819f148a18fc0af877d0bfe03641e094650b0e13dc01482f524e90b0e2408491249504d601d84e30826091c12481350c2e2f5c39d8842826b104c01d89a908b21bec59e8135058647141088990858704d44d4845900762cf49d3845f05ce1bec27184130efe165c1968b890b0254743bf85970492091c35085d30bee167402694510b56463c01a899929662564161831719be3bdc7578fb3220a44dc89e80e317f2208c49c413580760c9c8e28b3d082608444d4845904321becac88633026a12547cf4633a25a125488243278076138c20989a908be0c9ca8e858f049217dc2ce8597009a463c05989590c652fe67c994449353104c01d89a902a24714108821917ca2cf4ac88626968b3ee482c81bf22892cf627186bb082522261739370883f222410a819d292e107c3e98116911317dc0268888935326a459e84e3082600ec5fc821529421aec5a186bd0b2e17dc43a945116892fe64d48b3d08262e2460b8cb69353138c209803b17f226a435e859728da04b444449a98076138c4d4841297f3165cb9249a9848e09244d48bf9045e120440c86bd0b3a165c2c7812d28461dfcb7c8959231d26a62cb9423135252cc2ce9348984f0684611c5970d0d104e2508c2319e611640d084e30b2e1a1c2c08412984700ec27184a108b2308c61386170d7e2e845f74c278076128422c8c230df625fc5d08a3898472b045ccc6b50fa656045cc4c1b9742267a602c73b21ed1d663ac86be97ff165c69e8fda97f3165c1e344e3807622c44088c0509c6003c22c8b85107e084410c8bfe89c7301401d88b109c62fe440892c5107e084410c87cb08412fe601d88b1180a153427186f915461a0c5328297167a2fe45a144e38186301403994d90a9a00ec4588a651836051c1088219193e138a60dc8b100763014a8e92c4982f129c19e4c05980a128422c8cf303421a0c5518412980b00ec4588a6529aa5cdc3a38aa3221d2ffe3e5952c97f3129c8854a05878e161c502819697cb030ca16887097bf248c5ebd4fb1b92210a3a1c82510461d0a5dccac117711ab6356870e97a753543b14bcfa9aa0d024f6c7b12b1649e411685f7126e15ec28689ec977347148d78b99a38a270ca1786b5173217da431d2fb10c2218c340875507f125364a68d4897631f1c24c48f791ba23da5d4c1bf1e112e862af947b29461a1a5ccc81519bd245e3e487d70fa21f6cb3247ad8f5a1e542d041018ef6213c40a8793122e04025cbc1c71da92e560268cd0971f185c9624b85801e4b125b9c7b109ed0ebe02483af142d0a8e5b982a296ff126419f4b7d9ebe06cc7f246ad8d5a1aa46a44b7392b20aaa5b6c1b51da5276640c89b12ab217e43eb87db13b12da66ab85f894f7011c2fb85f92df21f5c3ed80c88b1b213c02a858c9113222453d4b5d844e17dc9df8ca48b1b03c42c64a2b844e43fc5154b5b86f201546524a2b945603ea5aacb55039a06dc7284b559ca607047ee458d8b1a56d25a9c3f713212d266ec89b08dc71b8c4b74b4598b20c5a5a1cfa91d4a07548924b3d818621c4593c2e72aa52c461fb959115cf3ecc85381c92249223e1a294e505ce522426280891c0e36bc420888f028e27cc4224ac39fb2074c76c4aada00a2e2a54dc1cf0396387a395c72b1e2d2a560799200950b00ec4b78763238a1ad411387d32666021a53dc5f913621f7c7044a6590221ad252fc6cb0f2627624eac9d51919295e018802f1c7d29361fb8821ab221c0e38195b31041292e2d785f70bf220544de47cda38a50bc11382290bee14448fd86b506b31f3440a92e109ee1dac011802706b2585406947c18f82072488d453f8a7e3ed2410c8212139290e1fb849a947356442f64a25ab2232da50ec64109c528661fc815f1b0902a685780a9216d2846588977c941b3a447cd81c72109281e2fb85f913db205427b49e790a65b824ecc8190df6)))) (q (q (ReplayFast.packedGroup 6 0x56027803b00aa53e406986bf0cfa2b04308951f149a21742cf80350822022c87b82ad10b6105442785f3043a051cac593ef0d42174c06e80131d96564452b804502d2020c00a8731020306c42b58eab1df2428a041c1670105022e2fb9703097249b201ac04f0b3a1afc069803b00aa2b04308951f149a216c42e867d29f2059c350884f0ba61ec41a3845502020ca426c8dbb0bee00d4aaa8049029a051c10f821d21ee0aacb9480d9055a3cbc3cf80dd1d96564400a80838e86538202ac03b01a6013c3088055285e1adc4bf4055809e034c35f867d007653e4308859f00aa471451c87cd016d0156027859f01a61dec35f867d007653e43088229044e26c41e3886100aa2e6451c40558bee120422a835b29660d6450981870b55013e069803b033a00ec02a815101a6213c3bd804f0f2a022c0418dd91362509c42f408b903205442d791990a66488c2d4819b033e13b40af893d21721dac1308d94810700ec02a8151009e24ac069877b01161e5440c86b50df6213c19f8083273a534c85081352c320d1c3e58758826b509c1a0408382a22764356404f8106376404180d3009e5bbc6f79360809f00ec02a86fb02a20cfc09a91c1009d04d601d80550df611f416140838076015437d88752ab211f4107405581a600ec0ce824f010604d402a824f010600ec2c380d300e61dec10882410a9a213c4d885f710be13b434085af161a14cc0af907708aa0b94514424f8076034c0ce805515820f9a041c0d30076067402a80830422034c01d877b049e2d2442f424f81063764069808306665bbc127433380760154041821501a60844a50833f0bee01cc3bd824110b61534340832908a6136c1998377212a564492a86a928263ec2199c55124d90ca60808b728483219443083331361020e069803b010606763bd84e281070154041949307cd020e041803b01a601544278b7f29f209040d0863f08aa555424095910339090619f884f0d0215441208453082e244c93a83de8483213c22a80e7aaaa0b0a041c05515822084069877b00aa547c432405581a600ec04180552332104c3bd808b119e039c5a941358b26307a073d199284d015604180d30076039c09a805510221fe421140558076034c04180e7026a09046ec80548483216c5c4899080ab020c03994d91b5600ec069808301ce04d402a84550ef6217c2a68073109e292c12096f90bf21b2c3c987df1bd21a042a8876a848300ec0418073149617dc06980e7026a015422a877b0fa62054ac0921309ee00a4a4a8cdf045e1184ac8925528b22f143768beb19322e445e58c630b4e1b0202ac08300e653646d580d3286600ec04180730ef6217c2fb8a4b00aa5be43c986810aa20cfc7cc82c280ab0154427881525c25554107c2c3067d04d6069803b026a1fe4431413581a6473c04194d900761dec43087c30f921f2c5c48dd90bf2051c10c920d08420ca450e40e78a9a01cca6c8297193e051c4d8877b10c2217c03987c7109e0154a19831313d628143cb88f48107034c427803b01064664209877b0116039c51c91c50d6a50bc11482270f9e17dca31840f0afd039e069803b133e21843e186b481171e5442784f900aa164c2c395b48107034c01d80e7238a020c1a085ed133e217427195908107039c8e2803b026a020c007858d007604d4073814701a6022c28c94d68117034c3bd885f00aa1f32041c0e7007604d48e281470092034c427824101062844209877b10c21f2ca6b8def01624dc404584252a661904521820f0e21020e3b187892866138c6f78a190d02020c478413581ce4714069803b026a2844209858d8f8e25fa09ac58d01ce4714069803b0f12138c09a885b0e8e12644ea41358076034c3c4858d2866015443880e7109e217c38c85f10d9a04d238cc03b10e235ac38c458d81ce4714069803b10c61fe42c68bb113aa1f063e087108b1b034c07391cf0b1a088caad80fa8b1b034ca19803b01ce4714431876310b208ac250858d06a61202438c0e7238a034c01d87cf102221c44bf87c70f9b1dec427943311e21e5c045947a81cf034c01d80e70f9a1ad42f6899f170a56423e6c03b01a6039c3e1881510e250bc3e685f690e3204451c47cd8ef6218411382290f9a115423d8cde8f9b1dec1138229286612041ae87cd2965039e1138229109e039c478808705c601545024759854a3652383c81902a217dc2fc850d09ee1f7c3838d948c6715bc313c4551add187620884548c23204430b93d486b34714a17920313861ad42fb807706ba0d62271c8110ff21504211c00f107d083e09d89d50d1a083a209c8110ff220fc00792f322210b0e436890917961104161419d833a21b411f8beb1822118c84f43e7a4aa323411f959128263dfa17ac47b05e90f7e19f886d047e56445c88b6b06da423a17ac2ed25510b0e4368c4917222f2c6088c8511aa26220cec3e7191904d628689eb01e31e4c27b40d3807604d40698049028e067417a803b033a034c8e28151026a03c410882c316560ebe35d899085870b0c06980f10432084409a80f5007647140a88be50846222451240f1807606740698147009204d4078859d125d03c601d819d01a647140a88135075e20840789522875f00ec16180d3238a306c54242c3833a00ec0698147009204d416180f5075e185c1ef8bde875f) (q (ReplayFast.packedGroup 6 0x20c558822d025e02b442780c9102220ec2fc87db0b5e013c30e831d138a1e84b0c40c985a225f42fb804d13620fdc6e98dd524fa206437d9559019211f40a185f9068e0254af2877f14be1f6c88496f8815b005405482d1007625f409a88b08153005401d81010152059c02380ed015a1cdc16a84e912fa43cc2bd918d0f4a25d2056c16701521afc01d81011022020c0a38221011e087408b81ad28c2275c4f69497015a117a0a3c16701521afc01d801502022994041899f194633a422c845f0df60b9c0568147044652bc21387cb141102b60238811136217dca3085f914121a1c2d880ad0aa2153c1874167815200ec00a81011022059c3fc93590e6e0b544be8ab10bee17e44eb85b10af205a44e2924e82d3213c3bd961882cf02a435f803b02022994041816702d2087c613816d88b2492c24a8f5482d31afc40889b10bee06b4a3085f9045a275c50486870b6215e42ae855125a658620b3c0a90d7e00ec00a810114ca020c4cf822b1562116422f82cd081e400419683f90aba1a1a054c03b002a04045328811010602a402381670ff220ec16a897d0bee17e43ed85af0b62013c0b48221011e032408b8937068a0bc4452854f109e2174340857f0a060d84b8141698076005408088110106299405481670ff220ec16a897d0bee17e42d8854f0b5e013c3ed87df25b6011c1a0885d0d0205a422a897514f505a63fc884f102237a4481876a82cf2f3c110821d0116384424a8cb2824f0b544be40a98076040453288110106005409380a9109e1fe441d82d512fa17dc2fc822d0fb616bc2d8804f082218743c485792c3102a6080803b026a054401d8101026a051c5328083002a0d1426294af01521a247ed845f0efe1eb2054c1010076005409a8147024e087c1a2816d06be2994041853d015206843418aa30e1203fc2c38aac8153040401d8015028e52bc408883b0f9217d43fd9353068a05b44bd821f14ca020c22c80c324963d5424b80a8826b049c01d8a650106022c1168cf31fb5049e01d8a651022020c00a8ab105aa20ec3fc8bce8203020c00a803b07ee374c0a888190df617dc2fc8917020215ec68696f9024e023c0488093133e364c22c410181ce1afc01d801507ee05442fb89b12ab2020c11385970d0e514494080c9012a556437d8347103205442fc85b10bee26c422a885d065a2764166857928ad039e19f8101007600541fb881902a217e4aac89b10df6245c04188b1009e00dc34084550fb61f5c2fb85510af6039a080c03b002a0fdc40c81510bf255644d886fb122e020c458804f006e1a04116847d067e161c16140f1a43e5b8a069cfcb038e4302041c0150076020c04480c907ee0d14a7294890f1603c4069855f0d7d03c64088089043a08844d885f70bf2045c41d87d70fb616bc2d8834705e2525c2a7857f0f8a140ca5f40d38076020c00a808901920fdc1a280d3291220440c4809b07c6547c24c8af30d622a8c0d780f119e61f144e2814702da0d7c07f87b716dd03c604180150076022406483452912154ca7283f71022547c57981af05ce214c0698aa309321ac46f992750b0e223a069d48929ca20443fc93e32b9a4532064c15110321becaac80d28107020c00a803b01920fdc40880f10202021c55882d510761fe422f8bd281e31afc2af83c715620b540784101802a00ec04180c9068a0fdc0808047078e286455390c90ec62a8c1898ce911362812080c03b002a020c06483f71022206c26283450ba608ac1138ab10092051c16a82c705a20b3450c883b0f921fe4a6a838b154617d424c93630a1e3a6422c850b08f6514c36e8aad09560dc486590831f1605ac49c40c982a2206446b8d91044e17dc2fc89a5008e021c1e387d70f160322078c7371741034e1a38116811720445b44083a99a0052027d2f31fb500d68bf92128007037c00140158076034c02780150df600d422a80830116085443a92370d725c3a045c03b002a1bec069804f006a18ec041890d08aa20640a886b51fb61dec43086b71361020e01d80150df600d422a881902a21ad40418e13044d020e01d80d3009e00540a886fb006a11543bd8082806b013c2c780d3002a013c01d808b10321ad437d8611006a040410a80f082030544b1b8100806b35bc33c803482031e2408086150df605443d8859f21a64a64648829909ed040637d815126b227643d8870681e321d491b86b90f96234a045c03b009e005440c86b50116547400a803b01a6013c40c81510d6a022c3c489b1177d022e0a88229044e219c23e85ed2c6e011c045861501b22bc2045c0470bee334414c8cde802b013c2c7803b01a6013c30880150ade35bc33c8633006b00dc9d48f6f0cf255a483b8ccf250a00d410882150426538c4d840359ede5bbc9ac86151a7a448406c82752001005602780d30076005401a82110d761af44d888d28107219443086b9136101565ec846917010116758905703763ed201ac03b01a6013c00a8247240618441d7803b01a6013c00a8249109e1af4a7c85970166508ca368023011a1e243b58bbf0f861f242fa850d01e10056027803b002a034c02a8ac10c22549435b95910ac5005601d804f29f21afc069805515821844a8f8a4d10b600d420a884f0cfa21742cf8411011617cc87b821d27de005416587ab29b6564429f810102d1) (ReplayFast.packedGroup 6 0x42e008810a8eb300448f9473380221daa395c0110fc1056698a815885330a6466847198eea1dcc5a84711999234ba383ca6b274a29f219ec33d245e3682380c14f022d1bb623e89452c611ba648f8bf68a8b1a642a246c78fca1fbc6314545831a5a749e98c4c841f0634577415989ae07a4107815b02b2007c03780d0865f00446ee971e85172c2c59d8b25163e2bbc3b9828a82972c2c59d8adb16261b1c56f8b370a421dcc0a5964e8107008c01485371b9d016e2af8e291e0e142415f82350a8a0cbc041805a8dcb08243f642d185a2492a36ec1332406009c36e44e989d21ef236ec07709b11b3692193b08d9726fcaf040b5921a02d2360cdf715a11ac66da88570fe229e205ac3c7016a02dc69d801f00de0552356c4492b9519065b58b9118c6312464e9321242e4e8231dcb830b2118ce11a818d2a0918261b78c711b42324a237c773187a30fc6228bab0b4a11ba084c01108be006c30493750212136c4cf8345121d186e60a8c29186e2f4461a8c21067a4d0c6da46098ebe5b04b5045fd875a04e492f8ffa8be706349b54109a6ea042499584da8be31a8403345bd9c4e57422d5cab50d322af22d4d23d002203ac96e458d88d6467a2bfd3ff15bd15e68e2920302662b04037801f0b6e51ac0688d3a8abf157c79081f503e23c022afd3872199153e1dd8a8085a30b442c844f9802213e22a6c4d70e1d143e41a81eb03e23f82211c4a508463c14a128fe2841f1294782942503ee083a285cfe91cc206d47fd450398225de45f542d183ee082c1688f1c89f307b42f380d289db07dc78241e989da07a410181f704163c220f4c4ed03d241040ff8f2489db13b427c9411207113e60f581f51e1d13b60f490c089d73274af48c6489af0f1c26b8d3a89d3350c32540d381a63b22271c0110c7a4f0226dc7cb1b8112e658584b9163d135e0ac930d02b512e659a836f16750a8ea1d82a28927062439944898d422a7a1d7c893138d0dc623e83ae84e31f441b8424f84e2093a226c8530c1110b630884e2884707ac615442183c63df2209c64108590d660b18358881f1dfc3ec43d98fa20f621fcc6bd0dc90fc601785bc87df1d5422642bb8cea0aea1f3d4c304550f860b291f687bf1f2445043af85c61f9a1c5d17b0c890dc62db8ee686c31a5c996435985660fba19ec69d12910cee32a918886671fcc91a432981f2146470e431d842e092a007c617001d0c36007862485cb005412542d5821a46aa0e2cd411ae634bc0e28d6085a33b8c0e98e24858701ec27582a6855b2dac0518c3885571e844b2427585820acc15c90d884c306d474a424f8eae098415142498aae1a22120ced309ae41aa111cae315c20fa4575420f9fe2396c0da8fe2836321742fe41af87c20f6a0d6c05129360a920cfc19d1c2207cc10294b7060106764e98a9b294d066e0108017003e0ba48844185831e2bea0b7c23f091105b624284951c2105a633d887a82cf5a5442f41618e023c720afc0d72c5203520a3cb6d2195050e91d931b04fa00a426c41359cd639040e18f6c82032a947328f8703aa39fa079c16f02c2343c85240e78d962144299941a815f01c403a89da807700ec57d408b8fd63a040e681b71cdd013e40c83dc8077063c5944015807600540278181011602bc07386170e6e09240568151295d02be01d808b14ca00540278181015e039c30b8249015a054410c8211266252bc50487cb2a5a030c22c8eb5092a0cf2073c015009e032607b83fa815f00ec00a808b14ca2044027818101de0fec30b80ad02a2086410894af14121f243e587fb0bea54b49a980c308b21aec62c9579168902b640885f7136217e402692db1141022e00a804f030200ecb478e0b07ee374c6ea815110323734afb86bd0b1e5be2027c03b009e022c05780ad0c2e003c88840ad815e013c05680151ec2061401d849307ee0ffc37d942f059a3f6c0788454815b022c00a804f007602b430b83f71baa05442cb80a8815f013c35b804f011600ec0578015266a013a057c00f249d02b699a800f106e218c9f192fb121902a61e38f268117005402781850076022c408861714ca003c41b88390c362f4c0548fdb011202b49988d11293a1bec522830c815b0224bac921f01e6566469e92851082381c39686fb015d02a601d804f0116186c00a88370c2e20440c2868310a216bc522815f01520b44529933112fa441a054c03b009e022c30b800f002a20e45328bd30d0606840548a4502be1a240c2921f197e268c1f8848102d902a601d808b14ca013c30b800f2a3e2f4a045c01500760fdc37d8459011602a47ed87632a4a22c2054c03b002a0fdc40c86b48117013c35b88b081070cec19b872a809f005401d80a905a225f44d8804f0106213c168897d0bee143407c83f71032022c2bd96f91a1a1dec3c98b5b2bc9022e168897d15620324116404f8076005405482d112fa26c4027808390221eac41d404f802a00ec02786bf07ee5564611404f8076005405482d112fa17dc02689b1009e03ac041884f01ce204496d883b0bf2379c3d387db0b5e16c42a0854f0116023ca48928f1f6e26ea045c229235e2d74a1c4083809e00ec00a80a905a225f42fb804d010622c44088a650bf22f3c3eb87df0b5e023c0458117126e3f6c178845f063a1ba2027c03b002a02a4168897d1362))) (q (ReplayFast.packedGroup 6 0x8d40368c55180610bc66b846717760bfe1c48125080901b611a87f90356213c32685f3207a0bfc9f18429065e169caca896311764a5cb3f966d1746170c233806d20764e2c5ce83851026145c41d432f846a2fdc5d984672a5640e448d848310f2204cbaf883f0b460efa17fc23505fe095eaca89631176460412b42ff846a2fdc5ac846708710aa653e8a6b157a2984ab291cf15960a0c136907913ea07ac483427b88a609ea14cc1252c950a2e0c493f4851311042228b4084f755943c482e728662aa46d880710596360212bd67f168d076e58f863316b106160c68184833707347394159831a063c57b414b886259ea084c94d02121c3a0a4c7dd0b9a1762084c5db0bae2df47f6405b80b62b4400a805b15a2016c0cd8b3b190e042464e814b0b5e08d41a188191b8e2f3492e85f907da3e247bf81491046382c7c7414b8212016c59d8c7909d608d4866869d2bd9042602d819b190e19dc61d8c65167608d42c78c4b021246cca3096db192e471492e8f8482132cec63c869d0af249747c6405b8b1e165c02d81090c9a052a084c0150c9a016c08485970b1e052e5508a9d155e1b048d98acb14fa200c22186cc8213016c2cb864d02124944343814b02b205cc0c3d5fd0105056638d897305124ec44d791b910d2140a0a5c05b0b2e167c08486870b5e2044a3086b508b20564afe81730906052a0acc64b0ec2267a0a5d51f2672492c24887028213016c2cb858f0b3a167c424864d0d0e16bc084815910321f3c19781731b8e112449285f90ffe008c29b84f102921de4a3d8cd10e621f5c37582cd04f6117c0a58ca70e8619020acc6871b8e56441fb88691672504c68941098b2e167c2c7805b0d0e16748d98d2928c211240848de702924a22084c8110d6a1a1c0ac917d137a0424243872729650566a8f933910861c4c3d2879f02b212e20b9c5af0b1e167440c8d6b0bf213dc0a4829880b71a8402d817300ce37da0b9c05b1bee061c02d85970b1e16740b981db128e020c27a8869075a312412b828b046a4ffc97f92631721076e02d8807030e016c2c795890312165c32686c705524eec2af844914ea1dcc42b89b7137224c445c886918c6312429082350c5e076a154d5890c7e547c428886905510ab6527878a8553095c2248235002618ec74287a311260ab2145cc7718c630e46248c110ee6062c6d3906909ce53ca0b9c05b0b2e163c0b98947051608d443494cd18ee2fac2fe854c82e7251c0b9828b90d2095a0b9c0130f5644fc63b8b3917d608d409c85fd02e5095e63b869d1891061e02d819b08b505063888ce31aed016e2ce859f1846050402d8de71e66210c22c87ab0941016e0a0805b1846165c2c7859d0c9a061c12b8a81180e2a34231894484af095c0d086f914da020c214845f09ea13646ad8d7b152e1ac44db8981156a2a045508a151599061e32687130e5e0bfa0a0c05b0b2e163c2ce859f0c9a05044098de725aa210c38982fe8283016c2c7859d0b3e0504421900d10922ad45578a81154229f4530869d0fde1694406813927d20e1c69393bc8283016c2c787270e260cf202dcc230036165c2c7859d0b3e1a84033805b1026379c96a84db10861c4c3d2879f230a1f9c0c380c308b205044cf85790971061e00d88430f3e1f9c3d287ab10264b54145857917de056631f9589126e37ac1684141958223d40a0818680b71a840338c230b2e163c2ce859f08de210ca66900d08921824145805b08b2120c0ac8d1680b7006c02d84d7133e34ec8be81b101bb4bfc1ae886680b725b4a8f863f2b12345c679845f036224dc17b94b30f261e8c15484fb01ba400c02d428b927a0a2a304c843299a25b496a884704a61f44260945115761364510864b051600a4801951f2b12314c68b82f7062a33cc06e805a88df1934389872f0e4e2ebc22484b90c361dcc2378857136e26d44c0890b0c1231345ec93e917650bfe5578aa115962a743f784cf0a420bfa4a2cab5155e2a04b3d8a8c867b2ad45578a811542298419e8acc927b2cd458584cf163d1b969738d3a830f0f740c393488a17492c372859082e7135c2a681730a15066e3168c22802300440cd42ab80220aaa49cc011152924de00889e68ab300442ac456580221592386c0110e1924ae0088e2e905f004441743d580220f52302c0110c090bae00882ea922f00444ee4913802236e2487c01117b524260088a28920700445b148f580225c721a4c011069123c60088b089117004444548d780224f0246ac011298d233e008921a91430044ada489b80223eba449c0111a35223e00896b8864b0044192430f80220c3a43dc0112c3121d6008932490e3004491f45178022145a433c0111a39218e00890f090b3004455b484180225ca2188c01106211d96008876485e7004417948358022368a3f5c01112250c26008830889a3004426843cb80220f2a3f3c011121d1f9600895068fc300448c147db80224be21e4c01107911f6600891088faf004493647cf80225c7a37fc0110dfd166600885988f9b00449e247c7802247923e2c0112aa91ef600892608f6f004465247ad8022543a3d3c01118311e860088d04851f004414743bf80220efa3c5c01124e917ae00885ea8bcf00442f3435780220d5a3bac01117d1135600884d48ac300442b041978022065a3b5c0112361) (q (ReplayFast.packedGroup 6 0x493c3bd872f25aa1b9c965800f07e61892272c7731fd5000e1028002894704349c2444795262a0c0c88a5a877b298455e869b15410e666f7800f19950c36186862a870b247454742b1902220fc8c394fa853b146c9a4412b8efe0042060c0fd01820e7c095428b94e22212106c2e72d1504e63bd87d680db19bc9d8400580b6165c1588659000a0a7409c8813003a2e9c5db8aef178e148c34c8a9900da35e44af877f085234ac17392f682730a7400282b100b6165c32c8ba7176e2bbc5ce8699153211ac0a5880d027235e44ae8963174610a4223849d0946242c45f8b47041a0ef4173828a853b0014112c01514f900161588597070a0a74423800500ca546a002c2b1070a0a7400e88131002165c42394511af6163c00a865900b6001470a86010449001614e801d10261cbc002859f13f2210c262918f09ed00763bc88470ff6165c96a928f2b7a435400e8d68853b00542cb8a9d002a19643f7884900b6110c6bc93b1136e26d44f88acb127e169c36184cf273633dc2e38399053a2ad21c2c2b10cb2016c2cb84e518522c2c1c284430a8a211c397858f28a230546bd8d39186e1c6427394b312a62dea2a2c4431852196461a8db5135e49a42a28a9c89cb0ac4221805b1af2163ca7a438598521a6458542b18fde212402d8597003631a4b5a9783185e2eec3b9844310ae26dc4da89f1127e139464193a32c0a2f841c282b11902133c6aa939a89cb30bc3b98a3f17761e4c40788c31902133c56c8abc81ff31543748b1e80b7016c30b881109ca28243e4853b1086060439b8597002a26b44d885f5098a501c99882190422085c4f9835f137a1aec536858101fd016e30b84e5108614ec0c0881114121f244e4859d0b1e167c6f38dcd13e6016a2a6c4872d820d8a2a4c773175e215a272c4e50e721cec30b8549136236ac27b454989ca204430b883f27ae14ee272861709ed031e32688a5018d139630b84e48a2f1c3c9c485908a072eac5dd8d39176511962328a8c89f317ac6d944f780121afa278c10b113d13b691388ce89d7114c8d1827a89cb012496644b790221f6a25acd671a8a0b2cb3042b19026211c15892d5096e56f205fc4e5017d12967d184a50922125484744a59f4651e2245cac50ca22af2239c4a90e4911c655a8805159d11be0ec81d12b9d118e174848a88733dc421c8ef103ce3dda21cc1f503d63b820b2c16501fa26742e08cb48847335c54685f3180510862f08b0e838f13e47f88f5d03ea071c77f83c71cb5101e91788e88297118c0a5436188e211cc2108afe86872a342318a8086671adc004432f96f62e9c61a955f16a10a2625284ed084509163078252847b2dd43ea4225957a2a845668ab509ce0d820f0d3f71115050e3bf8758817f2ddc2318b7881431f1497392aa80db02fc6bc405ba5221434a7b92a32df10026004805b0cf2078455e40098c9a016c33c867d00da0784050858f10962a3454e8aaf154200243648acf028626b40a886ed0f9216c42fb8a6d20a253dc16e879118ba2b2c361876f1ab1050e3f48aa1156a253c402934d0c0e2b2c95683610ffa13042738c5d159900262c787f90872253c0048a7c81430784036805b080e1bec23c91010cfa08941d686790c9a2a745578a7d156a5e0c535843f065e2b3c303834310b60284565826d0665028653e8acf07da2abc30387f714d62a743bd81e30d42028411e8dd3197a050c3898723159a20ac144423d892e4292050d12b1f8e3b1485e8dd31baa32f4091811d014201a4122823d20390d0e8a1849721610cbe33e8a9d0ff20d0c409832e880f016c0f08406887321fc39b859d0b1e30144224407909619f454e8aaf150229f420385a70fee1fe4a01924f10fe0d0c1978a6b085240b456588012579101e567854f155d0cbe291883b0e26193455792ed185a2b2a0f0c01500d9076e8e1941727d101b602d867903c201b455e805b03c201b433e8a61151a2a7455794dd14f901b633c806d165a01b433c864d1806315466b8407177501b633e867900da193457f85f3163e2c2c197959480db063433e864d00da076c5f88ba7080f10d41c48125046a119c20241db80da063433c81ab0c9a56544b188bb2cfe0634aca8963252e22ec4af89310a462e8c11a842f080e59b43a2862f207901b60c6867903561dec33e864d18422fdc0ed8bb3086a1ba411a846700da22cc47d903918c62e94242962501365b7a0f0c1e100b50d0e39782531bea4b544218277102613140a142a9926215220f0c6790cfa09ec3bd864d03c22a745308abd155e29f4535852310961ddc21f82a910b60d0c4c6895f10f227c44738009159e0eec5408d09159610e49ff8a6d05b211bc8d48acc88df1b143c7888688734924a9b95a4801321fc0048acc86871a6c144c58f154100263fb85a7109626344ae93a31502204c96a80091595078613d877b109e07845968b1f16162bbc56d884b0a46049422080a310ee360c59a81890ffa0a2459c83bb15ea15fc29d8b37102e32aa144c87f0b1e46cc4238b3716262c94a7a94510dba139c7e941e1846a0d0c6178c5517762d8425a8289024a078445b88b511ce23fca6091c3170e2f843cb93ff111e2b0471c434383b6095c5d3967f116649a4b38858f1829095e0c6823504ad076e61081db0d360cf62c78c3c865f18a4577406d8c9a) (ReplayFast.packedGroup 6 0x1a3c34c8c5b00b6313219ecaaf18aa005458f87c70d1e1a6c19e8c5a8f8f2ecc63183ed155e005458f823508821f1c8938dd523c242d23e3caaf002a2c7c0c6823508a62d64a828c210b2e495463147c1abde4fb23dfc015155d1e7e561915a8f3350bc5c480088e231c4496f478f831a4db20d2c77b0e31068e0d281a28f0315c43bcc19d04161c223bbc1bd216917ee8e2942f240604cc2fd8077266d1d860eb8d168ea709343a94759880233e4b66475388020a2c0d58cd720811d3624293e68e8724cc96f47418f8653b22ead37d24fe175239cc389159114d63f9965b0b8d0ba617485350e650b3e03e90db059e4a34b40473180ca5d2a391c72318b632244fa8c328e471a3c58f8b0b13ea2cd214ac2952eb509469c78251226d1c66076889a8e230054696460b8df2487a279c2831a9d09be389826f14d90b2627982c88b731d7c3ab80ed0ed50d5e17384531ece16e2030c06106ad042e085932a802f005c3054011802e004228dc0170a3513de00b84f688c7005c2314187802e061a0b9c01702e5002600b80088667005c19944e9802e13a2041c01701050ca600b83288df3005c9eb42c3802e0b0a376c0171245051600b81448dd7005c8c746e3802e1cc2366c01716951b1e00b8d06891f005c24743c1802e0f0206cc01701b11ac600b892e8d1b005c438466d802e230a320c01727b50bce00b82f287bf005c1ef440f802e103a02cc01700b118ee00b874c8c67005c890462f802e4612315c0170fc118a600b917c8717005c1c54625802e458a2c1c0172271155600b87d88a5f005c86b44bd802e42e2138c01704e111d600b8e888817005c66841a3802e068a1ffc017193d0e0e00b8e1686bf005c707423f802e12f20e3c0171bcd067e00b89f88263005c6ae40e5802e265203dc0171ad1019e00b8de480cb005c6eb4063802e3742030c0170a5d017e00b8dce8057005c015405d802e01ea026c52d0e65012e1a08fdb0822067a01cce6103f238ca00bc05f002e277c03083830d4200e442a813100b6019c1254049840a3fa2023c7950a66160a00bc04b148e277c030806300be019402e8f2b06be3c5400b80390cda011c02488c10c7e039200bc04b148e0d7c01c89df00c2017c023804900c601942c38a2d002e013494c8a3f0d1a2714224823f216901362c38a2d13be00e40258a470cda0d7c296804d250a28ec348823f219d013652389df081628dc0268a3b1f861a44301951f003343345cb8fd6802f161c51689df0096291c1af806100be006400b804700c601940d38f151e5614b411b86950fd6498c501404b8b2e01744ef803906be018402f804b0032005c023806300ca069c795858f145a071c3128d9d071a294450180bb07fe104422482351e390ffe7ff88190c7628ea0e3c04713be0d7c2c78a2d00c2018c02f80651e56006400b81a71b8a02cc0248a1707fe102c16884170c5e280c23a80bb01a6071c228c1f11e3d0ffe030806300be019479589df06be006400b81a70072011c02483ff082227dc2288d1687ff1904243438399ba00e21afc0470092089c35841318c6600e2096c199166100e652c80190072005c02e81a70d8d0136030804d00920194522862b0bed017600a89de8073277c00a806100be018c03283ff00723c5402e812d0f0219ec229874080bb277c01c8f1507fe018400c813100be092c023804900ca44041c1805d0c52067a02ec04700960d7c030801913be04c44f289e113d2278c092836d00b900e61ff80610032277c098805f0496005c2dc80b1070600e21ffc06100be092c023804907fe493c20885548d8f017c030824b0d63011c02485559a76018402f806300ca3caa1ffc061003204c43bd804b008e012403183ff0aaa36741c683dd0f861ac420888608d63017c4ef80610496018c35885ed28662c52358c06100be018c0328781111219f622984248aab018c03083ff0032277c098805f04961dec427804700925b0433e8d3b044617b43e08747025a1554478467d8ef6213c4ef805f002e3c5420d84110f8e1ccc059863f0dc519de83186428ca340a40fc8f508c830b8c1bc879725b10d261a484868bb31dbc2ec463b809a011c7a7438380be018c527862f070518ce42a8a5510d22962317c04b008e1e5c1b446298c7e19e433d80e581ca1682312c04d00961e4ca9f43c5878a120a30dc68d2569182e089949f034d17a634d8c868b17574c84681f103ca415a164c8150f32495c9ef9675059217a430c858a8bd317a4bae817927be4a4ca9e45e9a7be17a4393953c8bd317a487987c927be367c2c387a5260e22c21f4c3e907ca2f2a304ca89045117f60fa8eea80231dfc4288011125517be1df883e8bd71de494745d98b4e148c9a845d7a09e07f480445cd88ce2fc22d8c36d222505a65988adb15de2cd41368a610896199c43b8125161605a459b85b116722294126867b06ca2cb42c38b1305161d4c7c6907f0c02533446688428b631fd43058d8923921efc984416995de298456d8b3510ee2c2c598866710fe1e4c59c860b0b0e2c4c3a98b2d0cf605a43e3825d26fd15fe8e288750bf1157e0478d168a9f24dc47a4545a036079485a44399a76471421c41c9a082417c0e481cd1eee39cc8e285e71a7513e627c85ef272d146e3fc8811085a003c2d785f5137a13a426243f39026))))) (q (q (q (ReplayFast.packedGroup 6 0x4f1c4b188bb12be0054425862d046e0cec82081dd024a54dc5d58b4717920a0c292878d05f241fa07fc18d0c5a0054145824d067e08dc8208ac106963e3204ec00d0cb60054429800b0c5a0b9c3d6809d06f203fc145824d014e114c1ab93950b22547c3a440a7802a0934316828b001a196c05340ff8b2e002a04ec00b0b2e214c00582e70f5a003432d80150c5a0a2c126809d248e029e3418365219d027600a824d10a6002c17387ad0c5a0a2c368809d05020094ab2922102660c8428b409d802a0934429800b05ce1eb4316828b09860b3404e84530935027600a862d0516003432d8683013a10a43a4409d801a196c3168fd9257649743b685028103169c4258ac515022b3485d9502801b002c0068bf7155e005458f862d046a165c2c38752801b02045d9800b0c5a08fc6328aaf0eda19849a3818d135e49a431b896a8017002c00680818f7e2c7a006c00b184218b40068bf7047e319410784432c1226bc934809d0e262a6462680810d3630f49ef8c610e2a1a6463140818f1e2aba005c0810cae133c2d3800d041e18b40058a8d002a4fe421196351275002e0408657099e148c2d3800b041e1fd417380a712be257443c89f1127e26e49cd80ff0b9e0e84b04811b15a1029e00582e70102195c29185a7013a083c4c695950312029c08e80152b0a2a0413583bb15a2500c567411d85ce133c3b78a6127f22b644a08b3b0237114c3c492f6814f1c4c368862d03c6063493583bd0b564f7c02d92b08103169c006800b041e2fc442982e701022a7400a8b0b031a029cb388639182a147c48440a792c622ecb3f40818cb62a72006c09d041e003436a80811276029c6108a9d01ff169c32d93f8814f0204496809d001a1b543698523014e195c2a340a78a462abc32f85468103029c10780ff0101029e107809d0802003436986d5010249a4b1080a70cae148c6588ad100da2d3c4db40a7841e0e243fa86c31096169c464809d001a020493496212b2a263432b85230da61c4c3168cd7014e261c3798acd02362ad49ef8e930e6e2b3c40e85d882371bcc566862d0ba620346968471028a2a02053c20f001a020493483890fea1b0c42585a71192588416b82dd14da002c3c486570b4e027436a820f0da6099c3fa80a70b8e250449893fd01360de419640a790021c4c300881d27e62b3a040d1b924d2308454e87b50e96046a006c0810e96029c934800d18422a7408dc5a70cb65aaa006c0a701021d2c3a2820f001a03fe200862d155e005432f843501fd029e04082df05c21d141078389013a1fd44b888b311f6029c36d8d19273613342638aaf146a005432f818f086a2c7c1d483a5023e046c160886f046621ca040c20f071202743fa86d1023a169c2d68c21189a148c04088fb135e048c5578c65002a197c0c784350f6a2c7c1d2891b07c621e49b687230c220644b9c411d8102083c4b880a72736047455741238cba10dc2a4411daebe24743da40a791f60e246108a9d086a4f0a040c20f23721ed454e820f23721ed4291876f155e0036267865711b5002e04e820f0fea1b44361884b04d2002c2d382571446287c5a88bf10ee209b41c4843305b6331c13d819525a2380418382bf023a02040538123111a0ea467088dd120223ec0c989f12372232436d88910992003444083b9066e10120cac433071209b43b885a70e261fd447288e7124e23fc58b89b70db60ea41d288010b8a0f8c40f93a518724b2c61d411d998e0b6c219838904da1dc42d387f5110621cc44688d9059204741d5830711ca238449388ff162e46e41d28409112206541d9887d080a1b6c12c84c910dd101637a82908757331c04080a685930b6c219838904da1dc43fa8ce118f60654053427b8b4e1c7c28485070e2e30e429a8c370cb221fc61d40818866020429387c684af1b44134800b041e095c68489770ede148c32b84cf2481095e134820f0da2002c12b8a6a84d7195c267876f0fea110c42b89b712625422134c20f0fea09a45578a9d14d609b468489f512f206244758905087e557ca338a6d27fe2a02134c015013a1c4c107862d04d2197c12b8b59047e2c7c0518c65031a08d453b42578cbe005443b825715b509a63fa8c2116a22c2c2d3865b024a112c136967f116a24fc47f85cb075618041f183ed108630e20c8c69b032230f431c85a30592359204ec20f0fea09ec610876f013a319432e844310ae26bc9348aaf002a2c7c3c786992afd027613d8c21041e18b411f8aaf002a2c7c5fb8435031e197c1c4876f146228d43fa86e9046a119c4b888b3080a1b5c36c81dd023e046c26684c704d209ac04e916a84f7083c31687d50fba2a7432d801516161f8461d967f088222dc459891f13e22fc4899827b16a11f86316800514e91f763ea820f0fba378c61c8c330c5a1a0454e88a5002a049461d8b0b089e0cea3eec7d51866193c2d3820f0fea2a7400a81251616172c95388fc8fb358bc9d247d5841e1fd429186571859083e5d38bb30faa257caca8a7d002a083a3eacbb30ede195c2678523169d1f1e2d382db071233842048919123627c443c91910b8a18e21f4c3e914fe0fa41f68a6e867b165c3848d3d26c508fe62a8aaf002a2c7c11a818d067a493ca018b590d3254146108597049a41049c49537005a11b42358b8117b204e411f89028d33) (q (ReplayFast.packedGroup 6 0xf6c18b8e2b1d4e395c1028b1e813701543388b5880ab0aec04d80a30582015400a95a3268a2d9c29e88a501ee57d41258b8909c2060c4c58fcd0482209c5ab405585824d1415d80a316ce14f400a94a100aa2b5c56984cf024a3f3cad184e080ab0b0415d82c901465c6420b8415082214f49a280152b461384a678285049a2d9c42788a511a603dcafa87c302d20f6c2c78fad00aa457c2678b5880ab01548b682091e31015638984d50f56147c9548cf100a90b2616080150356189c12642c18576028c1608ac11f162d640928b4685830aec04d853d06821b7400a82bb0146026c0008341238a04a49a28b6728162b5a15dc53d2a763a0c00a94cf268a229407b8b891c9600541428e8d049606040c18eaf1da6209c1cf8bca8573188c24c42b3849a1262148c2130499035606a87950ed50a363e5907a831f07f40c741638e860a2a060c163018109860b88326843b15c47ed42179b8a23d20ffc001287d06d607c82c88347018c0d1418583c60d820a3c7670b7104fe10e88ca823f1adc08f41358f962162096c75d07dd046622782ba81fb214c46a40e18622244a02cc4db0f961f4c02c883c81b70d84068911f229220945e540d18736438a020c135074500ee01d818503163002018c00120ba07fc7a140238062352a000c001004600542f3803190a6214421140238002352c00a85e6800300540188153006200048e2942f267a41bc81f906b0d561afc59840018062533408c8217000200c48e2933d004647142fb850d0af627f400a84d080471264096400182321c9400a858f023201047bc87af057a038401891c501b6058c08180ed25fe034419a835b004603f41da8261028e00040da849f29ee174c378813f11be0a42000c3e1287a00041464261806203b4068801f19b106d686381b51d9d085ea178030827b15f443385b90f4d0466020803101d205ec10d824a808300c40208ec7036a42fc074817b05c903f61309088808301040188491299a1c9206dce5f036a3fe203fc811001e20fa020c015008101c630b80ac8083054c018c01526be0d04074824b0306090412686a123c2262c0ae8031017a010408181fd0bb604f44578957064e14042828fd1165e127ca2882b113624d2c4a340419ec606ec72f4031868203a41728341060e05741a081751fce3dd4738803101fa036c09f88af12ae060c12081811316074c1d1807f00e2010206dc341030609040ba82df1fcd01c603a82bd05660ae4160904b208a410c8388cfd00e101fe3508053064d01060ae834102ea3f9c7ba8e71006203f409f88ab048e1a840208183048206044c581d3074600bc6a98969173614048388b2f1fa24cfc973857b09fe484c9a99451006e4bfc010801f0f360bca038c31526b657bc46986128063046404d834103760eb416d803101d201fc4c180710482036c7f380fd07620edc4c5904503020fec6e686a109fa0ff49af881b144d036e08c809b00620d0405ec0e9042e5d3a038c34101d2060c038831d1fcd01c603f898300e20ec44c5407f8682086c17c4071868203a403f40318232026c1a080312a3a0902018c1bb0232026c1a0803105f601c47f380bd0376046404d834100620bec0388fe703020eb44bd9043287e036c16d899d115633bc37c907080e3086403840bd83760b7a03fc01523c100c600a81bb013604644c5834105f60cb45de8fe7287e01fc06d82db075a092c0c182410062225c05e8335090d00c60dd83b5208a036c01f82db075a026c08c803111524dec4ce89ff05c10cb604d811901ee0d02170c2e120e10c1e00a824c85f70bec04d811913060d040c082e501360d0407a84952b810bee04d811913060d044c582fb01ea1234ae042fb8232026c1a081bb13160ec47f3817505c90b6e16d81e30232026c0dd82f9868203a41d694cf049647840ba898b1fce0ed41d8904513060d6c66042db8232026c0dd943f03c60be416d8fe685f3046404d84dd06810b867e885d323fd0b7e2ed906e85b7081c83742c98f461f9c2a9891680e3263c03891e08087010c17d83f0857f084425142839f963ddc0fd8f6484f7451c80982071e8109ae1a7952684d344bc1038f3884b33d3412bc257040207f477f42579e1e081c7f14233a38a50bc2fc420f8346191a0eed4df1661065634e8ab483271bec681894e83230c6caf287971225063e0818a2682d305d4b9041459596003455e412385ba29b208fc6bb001104765478a8c814f0de417196e2813b0de4171847d2dc64844bb2408195de09b456d400d8016165c316800b0102003400a85f3049a18b40d583652082161c145400d801a002c0538597158a193c04e8081151a29f4215811d135e047c6da8ad0823f165c562864f151a29f492784550b0e252c5508a6d070a4b0208ec00d0016165c562864f0b4e49a430d811b8b0e2a8204ec00b0b0e18b42cb8e92810302740408ad10016165c07fc86b1589020604e8a7d0da20034976800b0c5a03fc2cb940314d609b40409419049a0d9483f92e528e6004a040c87f159a165c562862d0b0e2a8474980812a06240c40984790df625742b38ab481ff0274053cacf0016165c92a409d8016165c005809d0b0e029a04ec09d0016161c00a800d0da205a40c6824d0cb61b0c316828b278e258c45d80ff249e21fc214811b2cfe2f0a08dc18d0cb6) (ReplayFast.packedGroup 6 0x10e40d9877681bf30a434e8c14808729d461d400b801630d2010c2692015000e2c784f70d76167c45284f70302006c2cb805b0c5e092ca7485f10006010c3f380b30eba1e5c3c980210c9229b4acd894f0b2e0f1c063801b21f63d4c0da83392239010e00184f70302092c452805b0be218bca7494cd018e0614321859d0816253c0728dcd059a3f648b9911d22ee3b6483790fb21d605ac2848042800713dc0c0824b114a016c2f8862f29d253340638215112a3eb40c286430b3a253c0728dcd1fb240ac8b98f5322d2447487d816b0005031e32688a5018e037c63241018b3a1eac1e086211085037e063859702b22aba063c0c701be0404063861f0c421934452859702da5d6490f859f00f616040a486250c863734166975482db193408080c70d7a163c30f8621114a006c2cb805b01b20f042cf83290f521e8c162828d20c61edc0b688132c7219142c0416d8c9a09e4240858108be1b320b3c929287643a46bd4149aeb219da080c64d114a165c063810102e1031e063881302da1934452859700b61afc2c7859f0b3a5b6c0e383df1086136c41f87270e760f5c3178dab02f616045488a730e820f74898864519e648440a440c782da1934452859700b6059c3cb86bf0b1e167c2ce96db07be031cab486430c8a13d43b488951f5a52846bd8185108644c439d87ab265e0d8c5488cf323ae29cc0a4ce03029106462539116830b167435f864101ca5d620b8d6c915a1059e32686bf02da165cb6d859d0b3e1934452816710861cec3d5862f0dd605ec243818502e1059e2cf859d07be193445285970c820394bac864302cd06166a3867315b905c63269131094e40c20b3c1672d6a30ea0b6c597108e193445281212ad216020b3c6570cde321a090c51309b1040635b861f0c42165c090816727da0364ad48101285e0d020b3c1210d6e188402d81670b3e163c31794f52eb2191a0b3c1210d7a04020acc6750ce63082080c6b728de016c6859493114a165c2c795891a7a48249b78101033a2c0c2b5842113dd048635b812129261af419e41218d6e50bc09086b7285e0cf206fc62101bd04864e5935e81bf167c31740c183d208ac53040ab892a1cfa04dc01f004a2064380408da9ea163c96f40559022493c00792d5114a1fe43bd884f0b0e1e5434096db0a6646644a88733126e0a3c2318454807f00cc61096ef006630843c38865047e11540198c212192315401f86550b2e0cfa01fc015047e31540ac81ab006630843c388652192213c02a803f095212ac82a904b299a37540c8834080ab005411f81ab18aa05640198c210f0e2194864824d2bea2e2482a8f7500aa209c35e906a80ab2f2c1cf84a720860c548254033802a4d14427853d00aa1e2443288a308a6073c05585e706360c84019809b2e4a03bcad195f51396092c05984e102ea02340b38c550cbe0564788904b208641947ba905520d63f9c06f8505018100fe0d5803f18a9026e01980550f12219405583130136114c29e8015109e34f449c875d02ce315432f803f82b240fa019c0550f12219405583210636213c00a85e7039e026c17b853d268a19c40b68f8b1e46425c019907d0242049401f80df056e05c4b6d90c482e3133c265827282db19c402a878910ca02ac18d81cf114614f400a93452b4657d44e584e12262129c88a40ab839e01543c4885f0f92219422988a30a7a00549a28171035657f4a8a84df046205b433880ab299e568cafa8ac704824fb4098817506f244c424287410446061447142418f124004b7640ab80aa1e24451885f0f920054432845302e206ac1189515039e02aa118c53d002a09345bf86430a3237bc29985a082db005402a878910ca114c0b89515039e217c11880ab848232cc055816c848301543c4885f10ca114c00a81712a2a073c07c830b01561e8c2ce8485042e384435f810d017e0d7c3a0423180aa1e2442f801510ca114c0b8951511460054afa95a3299e36ac05584850e821c6a0b8d34500aa1e2445181cf046200541a095f5131614f4ad184e1049a219422982bb02e209045974171a68a01543c488a310ca114c0e7801506820934ad195f5131608c415d81710483197c9898c5482e34d1402a87891146219422981cf002a0d0412695a32bea262c11882bb0d4207fc142824102e2209c2828bcb19b62fd41f589550316290473842bb8a7a13843388fcd165e0a1412085c3104e3dd40c58c0a850b1af41a04231802a0d04afa898b0a7a568c27082311f9a2b941f68b1a84632ccc1f68ae8839f01543c488a3171250bc0b4c6bf16fd026e29e8231013653345609203026601bc00f80b308e5026e02a878910be219422980150136269ca8a80ab0462121424b8e10815752cc05580a6813701543c48865063608c429e8d3d09563a6202ac53d00aa026c25585ba8137015411881690a7a026c00a93450952158ca3981cf050a5b6c15d8b670a862b4a15dc0150146354476684cf15d10a1600a8ad715ca4f4458c41cf802a19c40e581cf15ae2b9458c826d1c7505a6560805504625334239409b846a015201ec231025206e401e405580aa19c4335853d002a026c0b48c5b2e321154a9d858f0d7e50bc1a095890f022c7a0b4c0a30cbe19c462a93132e32187422a84150a7a508c4528015049a19c4afa88d301ee163c3e181691f5a))) (q (ReplayFast.packedGroup 6 0x1adc0384293823e4d12138c27111f2190a147c86d075d099640983c509da26ac1ea425983c61a8411c840108ce493c4528259090a10f434042598d4209340d584232071087eabf8c6481b72cec2f48c4a80bf009400f828f00bd02fe40985ee812f025c08f92850eba18949d392052a9e016c06d8211027e087c87b84f705263da4a4980bf002a0fdc12c8aaf1f5644a42e2912c81b716742cf92850eba1da43aa9569233a16bc17d861908160a7413287d312b21d4204bc11f2a9e481417c8d3d28c20bec1fc9493012e11842419379043a35bc3604097a40a0be417d949307f2186430a94612ad24a1404b8017233a16bc2cf840b053a018c16287ab065203641e0860f0826115406d42c58eaa5d644ac86e31b0e129214ec75d0ed20994bac829d20cd09963d582c505961c2c3e9826485ff03a47d68e8685f755a48ce85af2ea653dc2fb42f9857e339c27b42f390321f6a177c52509ce1a5c2b6947684b300541f44049892609640248f1285cb07d481a42e185c23c6c0f58f3e85c3079c10090a885bf07f41008f0285b73cfc0fc901085a3497c8e2810d2542174410e4197832e34f2164cd3b05910b3ea17879917121afa164c22714c10b061e1847e842f085c20d86ff25061cca15dc7c90ffa4c0c0a242b783e2394214bcb890af10a1611b8cfa850320349a084b08133181404c805e84f3049400a8ce103162c1a130cf3f1de20e7c796425583160bfa0eec23503b903b635f848e81ab214c97380ed0fae0352117c08f09fe17da101c0f91601063e536846915010606092833a82bb1ab4530412d85de1cca081c60100e1032e0c0821880ef16944d984e70c0624d2038c0031085014e02986bb049a00540bd80710306392402986bb158a1aa472640718206014c35d8077040606240c0818302ba04b475d8ebf0bb601c42e180cb1d6d04b60de812c82bb3ab475885db00e2170c0658ea8820701dc0ba818102f638d472b8e59020604b61ce8a7c820738d40de8e5880ef014c35d810300a6080c0ba817b02ba01dc72a8e3d049a062475185db00e2170c74e80cb8aae1624041868080ef05740ba8181030601dc3d58e631086208c0658c8c80ef05740c081830f56210c03b8eb3104e32343548edc80ef1c4c0ae812d104601da096c18303021c4c421812d050e09340ae817506ee19940c78829076a005453f412d8e2605740c481810306095441480771086323411786a91d2d01de0298175030205ec0c18077062a0c2c42182610f1604b429985750bee2f2c3888e8e84c3213c458425582ba063e0c087130306210c411818f191908be126817500de25847db822e82cb0054562415d8306060475681031d3e1eac76b824d104a210c64680151975040e0c081830206014c35d815d094e0594126418f8d523ac20b2c17b030238fc0298203031201dc0b280710b863aa42ab8c6d0d024d94a3541658302176c758415d830205d42538e568207129c75640cb8d523982038c01504a9014e029824700e2032c0818ac50d523b62081c01500a5032e02982470312032c0cc92051546229419f40cb8d5e01c6029824702f6060c7698e49037e2b143528ed480a7080c0c4817b00a64d7c5304053840605ec0c1828504f2080c038805300af1aa4598405382ca38c40c08eaf02f6392c10181030bb6032c457895711562264456891102ba1a84530882704c237fc02b80530a0a142476781251a423b3476d83590ad212cc8e68e9480e3080c13c81030bb6032c453889d031205d40c0817b030601bc31886a3289e2cc471f818f050255c459c8071164109e6101817502f609e20b2c20302ea05ec0b2827984f229820b2c20302f6060c0b282859da639240df8a6082cb01dc0c1817b0312080c05c8175030205942fb8ceb0af613445c78a61167207fc0df828082cb080c0c1817b031205942ed92e70c8e02e4590863103fe29820b2ced926be3b5472681650ba6177424f8ed08503209c71f420382ea0a140f18175030201d414b8e571c4239841018e5b051a0a0214bc1fd03f60a5a146cd23051a50e214bc1e3030201d47588e331d920adca1c8296856f330c1468297894e3a8a146c3510efe0f22142c1f904023982140c4a71ca9063e7248827031e14142808e4528a2391a13cce5f037e38d205dc0bb10d249345c840bb972602ec625427388b6321a12bc2570412082c1018ef284d3082c1048f0284833c441038fe68463016ca10422b9f4e129c02242238f3e3f040ea8ebe843300544fd41e199f21d6457f41cf801e20dc0f041c9a2d2081c7a541b58cf20f320ceceeb1c5a07547a1411783563eb4047902e81c3439487083a1224901ce1e98a0e80cf547403982e7084a1f2c9f182e701c2019c10c841f00e6005421287d30f962c9c0778117048e1b1c360411785ce01cc212838d0fa622c4ab385eb059d038603994cf0ab60384140956681c30b9c0398425164e214c1c680670f0a0cacb6080e080e72c9cb928067042a165c1264067964e03bc1738853292e50b49bb9557057e0224b928e07072a019c346802b0b2e24243c987df0fa60a5c03994d9022e13ec295807c830b449c80482071e6d05c6460846f1a2d05b6ae8941d1dbe07c42de416b85161c3a0a4c6ff2506153a0a0c1e30eae1d7c0a08583082e0b420a0d3af042d03960f181410392) (q (ReplayFast.packedGroup 6 0x216c19f824d09320e649b0402b8eaa118401580990c5100ae05b801980be1184023884f00321f243e880f1005602fc0f0402b80160934230805f003203c42d783d90b6a16dc42781090c8e21740f0829b0f2e04b401541098b5e002c19f86230c7a1262078c5af00160cfc31187d10f9218a427182b28033017c2308047001603c40f0862908a6105412680e7067e04e40848643158219ec42d890d05e632ec8cb862300320f447424109801603c423081e100be0cfc07380470c524c9c1268453109e1d543ae852d0c7e223c0848dc70f0232ea084c63f00be042209cc00b06c9042600582b881e3017c137823281cf002c598808390da2ce202fc461008e213c3fc808303c202dc40980bf00be039c07880b703c2118402387df0b5e0f646bf82870212119c5f941098016119c5fb8c0f18122ff427388090dfa465c91791be81cf002c59887f9109e118404180b71026011c0f080bf00be2c7c07380f18c86192c42e87970291039e58987df0b5e0f646bf8b25050e2cdc3488603080e1bf205fc7690eba14e429b9563097a34fc2db872a816f19fc57e9022810711843fc862901061d5404cc63f10bd020e2308629010618f445240838ff211843148415096e011c005864311ae240c33d8801101e020c2358bd517c62f445ec8be717ba1a5403b4083827208f2023c5330a3a06bc42e8083008e1e5449b40478a6603c40d78047013252e40f0404781e2020c28e95fd034606bc42e8533109e003c05b880f105a231c3ca80470fca39d205bc1af01e21474041885b10ba14cc427805f04b90266299851d01e206bc42e885b0346020c31e82950016093405f818700162f0a041c1a30a3a06bc42d800b01e2093405f884f233251ac3e884ed0132020c14486291662093c0c34083835e03c429982710a3a06bca3581a3013253f4a6694e901e2213c8cc885b0fa213b4041885d0016093433d80bf0706114c53e80b701ce02d4a34894d0e1e04243548bb4813303c4427851d035e2174005853307320a8404c848507060a4a05bc0f1017e2bba04cc51d035e217433d85332e9602dc04c42a18a3a51aca17800b035e0e640d180f1109e466442d87d109da093433d80bf051218a4530824f157e004405b4295852a121c41a8482852b1dd4138c27108a90a4e3ca8732813314cc04c4271ae96121212ec7950a9d06be92781a3801602fc4a1833e830f4abc86086b322cd03c611280bf8a661dec42787950e6609c40058365049a161c05f81390f7a0bc42c1838303462b0449b841d0b6a493c4278733239e2184b6d825d0f86254425f8d3509de0fdc9dd81ae817f14cc3bd884f0f2a1ccc1388187017e5bb432680f10ff2493c409845500be118a078c5330ef6213c3ca873305ae09c400580c101e2323213cc7c5090903c65678b391822504c2208738817f09c4005848306ca0934078924f017e08cc8568441197503c6299877b2dda09c40058483030e213c3ca8733049a115418788930626004409580f1094a18f400b882f07ed09c600a827114da002c562877b19762abc02a887f159a11343fb8a8d109a0e245478735156909c60058015158a14ccba58e3708aa09469278cba849f2bbc2338ba28467030459c8467182100a600d89f31af61c9c12782a323fa210c2ba8029001e48220edc6910eb5037e06f86ce824f493c3bd87f91022003c2168127107506d6214945f082506460058ce4827708fc5fb40c18016495205fc00b067d02760058251214d020611b90b4806f020459a403380160e9c63e400b806e18b4149811f028a00cc2cb800a807f0e2468f4037823e0a4c01b803f0b2e163c62a96db114a5c6404e86bd059e234c3e587c30b3e16743bd884f299e57d46d59131136204eca7a83db07ba484405f84eb12c2064205fc455090a029c3cb88a0813b5c6446987c90f86165c01f8037013a02fc119953b0ef6115406a8abd00661e0458240bf8d7e027430c840b0b3a163c2cb877b007e00dc42784eb01b202fc05087970906037414a40bf8356121497f81e9018200cc582409d8d7e22942c7803f006e53d418c817f067a2af2026c0bf090500fe33c803705260274019803f25da01343c488a310ca10a422996ef174e2c2c2e68bf12c4e30e2026c679006e0274149803f00665bbc5d38b0b16a230d402685cd17e206d4ab08278809b0a4c33c8037013a00ccb778c35007e013458586790526025c991827103b63052026c679006e027401996ef0bca013461440dfa8e62334831404d8cf200cc58580df182a169433c803316160a4c0ed804d186e4c6461c86071bf5076e5a88b7b065e1ee49d0404d85da0a843cd804d16162f440ed8ba6809b213c3c3804c813b29841498acb0cf229f498c97190b1e2abc5678aa107762a0404e8a8d08a629ac2cb8a9d1a1225c447693a114da09be47c8138813b19e498c8acf155e0eec540858f15425c645308293159629f4200846708aa09bc04e8597153909be3bd884f05ae0b7453680a106f252cc3cb81a50b3a24e4b71928b23f10276290876f109a1b0c932891913e22614b2092770f2209bc56640378526213c18596ef0ade19e46b783cd0852115401b8f6f002a089416286c90f120aec0c48a9d15960e24b768aa10ede1b0c28f875d0b3e228404e8a6d0f2249ea185c01515790b1600a8a8c853b) (ReplayFast.packedGroup 6 0x66454e8a8d159a4c3c1c486c5101225743dd8aae80cb002c00f80191a5a0d0c09b804f95020f94897403b866a002c00f8ab5003234b4126819903c60bdc230821b08fa04dc55e85ad153a2a34540930f09160f944b18f3f252e0294932874523a100d60058035158a00ec013801f0032500ca2f83cd156a2a3455e838910fe2b340278a9d0aae211c0a2404f90121b14b078a330fea2a84565879504c500ee00f8019001629f438880150272410401d8047a8be009a01dc0150032114c2114035804e007c00c800b28061c4400a8139010500ce00c800b0d0250aa013c01f0032002c0c8802708a600541268139035600d40198c1d002a0064060803a806b00640138453032200540d581390016093400f8a5d0e224102019c0190066005401a868f0d16030459140358016188c86640278322002c18380c1003e002c3118191004e2f2c00a8441027242c2013c191002a002c19f801f003200d450d8027010100d62208bca804f1a4c3478c66803f002c0138015158a32ec00f87df0fa61f2c03f801f0f9600d40329442806b009c00a804f008e007c3e58789029a05446fe8099006a1bba04cc019028901fe2fa8065801e4f8a027c00b00aa009c005801519c9009e00f87cb27de002c0138019283203045308139009e2ae40328a8a809f009c530800b009e04e400c9419151a019600c81ab00160934918404f80162b1400c8259150d011e919801e804f007c3e58019004e00ae9f781aa804f007c3e593e3003e1f2c3e987df00ca114c013800b049a00ac0278abf016e011c0f04065909e15fa027c4850906011eba5838f07220192015c019001605aa013c453001609343ef87cb0032213c18d8313004e0a2c0158013077e120a013c12b0f5a164c059401f8016011c2d98027003e3392013c84f00fd007e00a81390016093402385b3003e009401387890032213c19f80991032026c0a7862b0d6a4e7499a8cd3158e1d0402781ab248e106c9c4823f069a2aa4198866702c61e4c2b090ce8133002c00a833f0272093400c884f07ee5644854809905164da42299377047e378c2438667013a1664340409987ee120c119909e808f011c0608015159e01de408805f8032051400583f30bd5011e09987890032002c023807700be1a0404c88a3001600643408139049a08cc81c90bf0baa02d204cc00b0032017c340804700ee04e412681330906121404c828b2082433c9b180b58916111a04cc84f0f2e0de417187890e620a6c09e836280bf011c03b81390016093400c884f00be12142cc828b0107108c820405f808e01dc09c800b049a006404182e300bd020e03b80828057002c1268019051602ac0154083909e02843d681e1005501fe3fc88110e5501de173867c80bf0784211874c808f1e2400c81ab2a6e52140d48453011236f419882cb1b6100ae00c800b049a0a2c1b290c08033002c0158165003100ae0158019008e2a8455796ef153a017c03f8a810d92493c43f8acd101601dc55a85af1022003c09385f880ef43e403b407f8056017c546884d008e5bbc54e8aaf0cc62a84290800b14fa03043fb8acf249e21fc1f98455159a2b2c3c6876f095a0c8c091405f8056006402f8a8111a2064202fc02b155e017c535940307762b3a02fc02b00321dec2f18a6d05b20db40158aaf14fa0eec12d8acf10fe2b32015c0150033020c0058365049a00ac00c804700be02643fc84b714ca01fc34a8aa1175630f422086670532049412a8f83081a2fca03fc05f0132299440887f9096e16bc0058365049a006442790c11f1a02d4089841900fe54541cb8a7d079e0efc2fc90a9001e0e7485a40b58ff213a41c5848280ff29943fc800b049a213c08984192a2a46ac1cb8591077e01fa04cc08310da002c04c824d00560d942bc94131f190266041802b008e1a54624886d0105017e005824d06ca020c04c802b008e017a04cd24f008e00ac0788019001609341b280bf0ff2213c04c960d0af24c4c05a885d0e1e04b416484ed02121f4463680fc825b213c06e41098ff2213c1328482816b1fe4005824d109e14a405a84d71a76114c1324099808e0064015800b049a0d9405f8411013103c6005804c817f002c02690c0813311541e6863f00160d94126802b0032011c42787c5009a1214860408380160d94126802b0032011c427833f0ff22294927887f010618fc04c804d218218742088278813312dc408800f1ad6105441d85110e51020e005833f18b6229433d887f249e1dec5628365049a00ac023851b0af201343878f8d208202d4092818b08a62e7a02fc623232e1224866404da32e30c2015c00b1662020c927802b08a610a4005836514c22cc40238aef15b6030459c88a5163e193433d8125161650a45598a2e8057002c1b28a61049a2cc400c8047109e2bfc4268b1301ce1fe443f8b1f166e2bbc1c487f7024a076c59285af001e20442fd804d1f05006623080190ef600ac297949700c61f5c02f8a6108da29b202fc019005614bc23094971f2a017cb6c890d141e5ccc023877b00c61f5c993800b049a493c0a080e680bf0064230802b2e6614bca4b877b00c61f5c005824d249e0cfc7ca83f71a8e05bc6b688208057006492782328033006405b805f001600ac00c8461109e18a420b824d07ee1e2c252402b80be011c005852d0056)))) (q (q (ReplayFast.packedGroup 6 0x151482f400b8016036a021c00b00850576005815c8317002c9284181801612e20bbc00b19a905ce00586c082df002c12440c38016030a0b5c00b29a905960058cec82c7002cacf41518016265a0a7c00b0bbd053600586b08283002ca45413d801654b209dc00b15a904e60058cf2826f002c92e413580161c72099c00b154504b60059736824f002cb504123801619a208ec00b0b01046e0058bfa8227002c534410980161a0a07ec00b18c903c60058bc081cf002c59d40e180162b4206fc00b17d903760058b92819b002c60940c18016312a05fc00b187502ee0058c86816b002c22f40b380161172055c00b0d1102960058684813b002c3ff409b868a13142d04099a1fa02640f582b6813339840f28e728107002c22c40818102020c8af85c11f89020e2e185bf1f9102066f0916480ff157c0d34077832a2a82035c00b0d0d017e00580c7043d0166a4b951480ab03847cb404f8016251a023cf2302523c448e2854a80473714011403f9e12070c7124035806a072c5d4403b801602ea01bc00b04e500d677181b91dc100ce005821e804f55a40b9401f80b2006600588b08027002c4ad8b30801b41b47eb81bb1da9002e060800d004e005409c800b049a007c42780190ff2493c02380330026204400792d501bd004e0058027002a093409c8047003e00cc6a2908b10fe2cdc009872f108e483c37b4013803e4c74a3980128067094c01b907e8027009c00a8aef0ff2002c09c824d109e42a400983e515ea204c27884ed00d659ac8394019804e0054073800d804e005400c800b001a32349b4800b004e00541268033001a11146468081003e006422a8401179600d4642400d804e22940068047007e06240c6800b004e0054126877b0032213c340803b0b0e01942d481e8808f009c005801500321c4402a828a807f0034013801f0016493c22a8401002a04e41268019208218748608491215204bc7c6812502750036927802700160054126801f00322eec5e1818d0d1e0a1430e953700ca0914006403b804e005409c800b049a0064427868118aa161c0928f8d0872057c1ae81a48067007c00c803316c2009c00a801f15b6009c00c801f0016493c22a840108522d945a38035830204ea019c01f16d5009e0138ab500ee0642006c00d178d009e0058ac51976009c0058033031e0fcc04c4033806600643cb866d028900ce00c802708c22af42d6884b10fe2b3436285d3001634b4452864d0ef62b1400f87d31026063c1a18a810f2e29f43eb82ed084e11ac1c3851f0312298414089930fea257c565857304a612d4550402780322af40c88027080200ca013ca8d00162b1401388a51975009e53e800b158a1a2c013801f006a00ec20b802d14d60a44a50803f14da0ddc2d8403f8016093400f879705ea0da44e68d45155500ee01a885b14fa002c562868b004e54d401d842705da007c005802d06ee182c84a403b803e002c42787d3071a00b4a6c81370ab209f4555403580160944562402b827a0372013c019157a0644005802700560624562868b0ff2002c00f8a6b14da0db416c85d3109e1dec43f8acd006629f412d8a8108f2204c126836509da42641e482c88067493c00f84548057007c0138a6b00162b14345801901822b3c0158a8d084611f45408dbf123621e49878a9d079a1934af0811a8057002c56285d308f611dc1268a6106ca2a046988a7d12ce0f948544027804e002c562864f0056193400c83cd051d00ae00c823e804f16b40058ac50d16007c31a8963252e009c53593811519009e0058ac50d1616b431a8963117e009c536895f242a007c535802b08f22a0439e8acd10fe32ea015c00b158a006412694ff10da41049c4924f159d009e23d847714c22a0411c858c803f00ac0198189004e007c00c800b280606d41e68711035619341128015156a29b455e84650b5a00fc546402b8066009c01d8035005611f41a2804712965222023c0a7006a00ac23e8047009e00cc00c847b0f620d1c01d80270ff2213c16683cd00be0454417858928ad017e01a802b0066006423d8789109e1e5c420402b8066009c3fc8019005500d601d83350066007c17b8019001600d412681ab24924b7c9dd84532daa04e409780171ff6430404780891e4a3a142c88205014900d600f80190016011c2298711006a017c032c0ab0059017e4278789008e114c01a803300320d1c3d88065004e017c11686090f424ba42a883cc80bf0dd4229803b0066009c3fc801f0032213c0bb83f508760f2a01dc789004e150419a8033003e1e2417b80190016213c22987110356078c112801500be0c6c18a803b04420d4c4208107010500ee229805f062a0c6c00c80330356005411281e30016007c388803b066a0bdc03f8355045a4714041ce8f014a098203fc033004e1fe43c48019109e21ec4208813020e0d0c55540658f3a033417483e680bf002c00f80190e2200ec009404f88a600cc00c884f0fa604d201dc04708a600d6005824d002a0894027803a8067002c01a824d002a002c01a824d044a017c01a804f0065017ea018026809f009c4a5800b14da119400f80191a5a017c09b8481009d017e013881300bd00ce00f8019001600d4126819900662ad401d8a6d153a2af49878963252e047201dc019157a00ec005824d00ca007c1b8800b156a) (q (ReplayFast.packedGroup 6 0xf1c0c580bb022a01020a7c115031602eca38804181060d9c02040bf822a093408a814f017e05020a7c01309ba06e20a0c597023902fe05d81150026214432292052ae21f243e88863017e06e209dc0c70371046e1fc87a51085039642880bb022a004c05180830186267c2f380e502c207d408d41278bce020c4cf411b81760454009850f184a47142f3899e823300545364117871a5d22079d007209a07e479a40ed8426045a073c6bd0321037e10481a2809f1e341774013809e004a068cbad01c1033607c82ac816f1c1c07040b38ca62be2051c1e3052d01ee051807b1e8a07cc8a340a3a15a3c7410590b480f707dcb8a4059873e3ca200dc0d114f9001600280310032004c00d846708da11ac02c80a100f6033404580de80f7006400d801308da0164050846b08ce21ac604808b17c501665c5886b01b900c6002804f08ce11b4235803100f6016405980dd10a6028a059c85310d22e44051c0a1011702d4a78405997d621a406f4031800a013c24a849708da119c063859700620624045801d00b203745368a0116f62e345b881191701016600d80a1121a02d4a78805901762fc45a68ba309e63032045c01b08d6172454080df17a202843b981db0146460418288b70e960aa2018c01b006202dc2e495c905da02840a04031806203cc0f04031803a119c236846b0116006c06380a127fe02cc0ed80bb174630343ec80310e260a72045c0cd01ba4ffc06f40058116026400a85970176038454e8d03000a039c6bc8aae81cf340c02d80150349022e076808b022a0bb400a8061024d022e076808b01ce03ce1c6813c81db015c0c4801501da06d456240ed8b2e00140708a9d09ca2aba073c0e710d640da04cc01502e5022e0b1886b171611a45f1405783420452004c5e701b600244cf402f8aba00aa004c1530852179c004896f011e041c0d492e7250a50bc076400982a600bc04792530c7e524c0048107034e434417684d5003205f48ee402f82a610a48e285e7066650bc045802f038206dc04c80571d0900be0a98333005e10a42f380f3033642aa079c429285e04240b5808b0a5e176c08d402f82a610a48e285e716aa053c0478107034e00bc72981d11cbe524c0048e5d0d562cc40fb8e5b04fe0562017c5e7238a2d54097802e813f09fc593402f839a47142f38b5503b23fe4a498ff70012023c08381a90c7e00bc0d3814f01e64344ac484ff02de08bc17687cd0ad23b047fa8fed1fe615742808c29095e135404f8915027621ca0accb2714cd053e73081cd1ff504ee2f38b550852053c135813b056a09d40e68e56829f426c0e68e55057a395a09dc08f0352069c98b827f2a4e0b2c299805906aa079413e4115802a02ea060c29f018103f61768cff10a615543d49238809b013469b40bf82b202fc33880fc8227045497a410b83060862064c6bd0191039e0b280cc80f722f4066406d9382044a032cc590065013e027806d00ca020a036c06d00f6039c038862127d9039e3d5806c80f701b403d87ab00e101ee0368065018e188435b861f01b20f0409d90b3092e12148a2406d80ca031c03684a100061adc30f859f038e053c05b8483228901b603686bd00e101b603280c70436053c35d807a80cb01b43d5806d04360194250806700da1cbc389859702ba060203dd10b094e4492036c0650b2e006c03886b700da01ec1fc81c3094220c441b810b14c254ec7ed406d81ce2704036406581ce0194214859700da01c4389872f030101b62cb8b0b0ee6016c592836b018e1804310861f163e03641e087ef00da16940ed8adf136e26d416c88e7127e0c0c2e38267099e094c59a406580ca1cbc38984290b2e0602032c0c700b6006c03897590d6e187c35e859f0b1e01ec0f582c7038e0b341c9821f00ca53d4ab4820e843f121c3e280b4843720e400141eba21e429c255910483d31d743b488190bfe17e430a92e127e21b7a013c009004d079e5318ec3133507260e4901e815b03a405641e586120c94593401d902600720edc9c110d6076c5b2805b0b2e2d7c5a88b5900da26d449f81e500e2180469284c1099e097a0f2c7130e5e53ba0edc86916d5072e4358bc283870dfc39684a08373115c16f8240835f06bc81f8f230402433a0d7d4c90e4102ee070817310d62b1454681af00b6204c05d8ab4836b21ac07041af81c203fc2c78597153a03845508a8d0862031c00e8acb1b6a26dc4988803155d06962c7894e8333000c0b941938156191a0a5d0ad03c63d04a1a81e72542416209acd3b082205c201bc0370b3a13ea094c199264e109a053c7970efe0b8c49c80a680c30b9c429877f06f21f140948061150104a642988ef27fe11dc3d392e71f5a064c03240618efe0de4030897502e501861d6885300c204d40949764826b0de43cb877f05ce214c8eb89392dc504a61bc87970efe1c64bad406186f21e5c173885308f633fc386927100c2134c8eb8197167d02ee5408aaf01c2052c0638134800300040948340806f00dc813860d205500de01b91730bc245ba01bc60d22e100160d28c7d006e02ec0028c5482071c4c08141a590d602ea0d1c20708a10666176937281a75034069400b806e078c005869b053d034e06991c503d904a68e28128832b12645624191907e1be441d411b889210bc08d418d89061fac24340db8a1e) (ReplayFast.packedGroup 6 0x31c8b9400d801600bc011805f00920d9c006817280bf0fe40114049a99e568c00983ff0bce05d4328400b8016008c004811f0d7a0d9c837906d1eee170402f400b8016024400480130092024c06380988127008c11880088093008ca6795a31b56008ca678091271a002c00995910091002e004811f001501ae2cb806a8017024c01180e9163a092c0c180bd002617dc056857b0015024e01180e9163a0232048c0232b46533c6d580070026020c04880010012024c04cc11f0371024e0638008812302d4656814f1e19020e003838d27fe008c01780e9283e033c0488425025602d203fd46b05fd0126b678f0a805f214c003402380260024011859710a204740358e1a8047002427b80090026008c01781af009248140a040498026008c69d8009005e06bc0bc80c72a7100be08f80088047008ca1784f70011008e0048023023e179c1a086bf0c2e05ca011c0070bce4b9c024802300561d3c0178425028602d2017c0070092008c009838d021e103406d848706a22c9c656402380fe045c2134009849a002400980230212020a011c02f0126093401191c5024e02ea049c02f0046471404980b9001204cc2f3810903fe2b141268499005e008c04980af013204f2057c7cb071a13e204cc179005614643ab830d0849024e0048109049a004c0048083826606ba011c8530012008c14584231a99008e0048587014a048c011402f8012004c126810902664cf2004c0930c9616dc2d7800902aa001c32587d10f9214bc05a92270001002612680131a7600bc12680131a76214405d80830011024e12680930dca004a049c093000e14e4057853327fe035c04c40af825a056a04cc52d002631b43708d3b025a0554049c11102a100be314885125ce064c017864680930bb40a3404781ca037c77f81f51fe100fe12b8048807b004c96f802181da07b2000c09905ce000401e959107ee00fc06a80130042011c04995f91e71024e10581f71e35011e15f869f27090086010820b04123bea01fc00107ee564401f91c50132004c0238153013e162a023c099002600fc8e2800107ee5644aea817b043205ca022c0930aee544a01fc17300020fdcac8803d05ce214c00a8013007e09340228139013e1c0caea940d24be16bc0ac4045802617b42f382e105ca3c2a01fc11f002a004c230800107ee564401e8047008a081c01f80bf05a21d1a023c01500020fdcac888530bce027c4c540459e7a3ba40df81d71e1604e479b403fa01e3d640df81d71fbe04e4804403d815e05cc00a80130002214cac883f7007a08640bd81751f6a40440228f3f040a00fc897912703ae074c89d8eb10eca0c7c1a44045a99e179c1468047008902be0b9801500260004429959107ee00f410c817b02ea019c808803f1e7e179c0228139008f02846c7403f83f2081482b8139225d00f600083f72b2205cc00a801310a642a401e81f303de3cfc80885e7238a14fa01ec173000256441fb803d215200fc00a8013225e027c17c954a807b42a400a803d002500fe1fb9591002a0d94854403d8b16415c8e281b31f6900060008172806b118410e91c5026900c63b088c0800303c401884770132004c01d800127f608640ba817b02ee041c7758ef11dbe04e40fe8ee08003006408f80190b2e05a4018847701e20264009803b0032118400094931a7a0872000c013000203ec023803502fe02bc20540018026087400091c502be00f401f409f8822214c2f3809e806303740b982e7141e10a41c68427013200640788031066a004c01d838d0252030440c86b51dda041ea098869026d030600980c100760e3409481071e3e57d4ad194cf0216225479c81ad1e920144a4d93f1104e3d1c64c84e718ed041e11a801281e3163c00c40dd81e2331406e40f18132214c05040d58efe0352076ca3d1491030ea7881188153072c07840958f7a0b9c3bf83fb0152029400a835f032901fe144822900250106a1a94750129001e08a807f049a041c08a8485008201fc08f80ed0176042c08394a101960454afe81ab1b8a020c06195a3043205d40039725022646aa003c2230026001c0b7919b02c905be3e487df0fa216bc25d961f0905001e003816f040e3d6c0ea8e5882df3bac0ea8e2c800f455c75e91531f7e3d0c003901882cb281c27a413f839209a47a982052055041e03f8115049a163c08a80bb008201fc04180c3043205d40098fad01c7001413d4095a3e23fba03fc07f0106045402080bb01863714009807b118a04fc2f381070a1501fe04181150082371405d8013018601fc16a85e71a2d01fe0b2808301760454020807f0b22030ca8a8013012a1fb468b81f102de09fc06190911cf6038c62982c10fc641e450682af090a120c19a83ad06e623dc6cc416f808202ec0618083022a004c04a8d1704fe128204ac041022a01fc09f9311012a05bc242848307a65d8a0b7c0bb0106010404a811503563f6c31f8dc50f1505ae0558fda82cb04540419195090901fe05d80c3010604540208013238a041c03f41638f1612820b0d4b713dd05763bc8e1082b3065ca8f93b681cb037c0fb820b1de901060ae804101ca020c084815882bb020c08f81598082062c05d8115002625bc3b181c5238a179c0f3414f8402081c7f040bf82ea0862020c041022a047c1264041822a093405f814f0b0a))) (q (q (ReplayFast.packedGroup 6 0x163c01d802080670054009811f006602fc2c785971f5a008a019c015001e004c2c795992b1205748e2800a805b003c0458028804332b40ce400f802a00cc0168033001e00540129557006e533cad1801100ce55940428131017e008201bc015005600cc01282e7001e555c008809f272a0ccc0098035281a00c40b64033800e0b9c0079395002a00acaab824d0026027c0bb80330152316c0928fc10bfa3e02019c00f002a001c009824d05ce4e540bb82371f0221ac09b400f801e0004003402d80020092015c0150011003e015800f085200540048007082200b438880d5002a00241268013007a0014069402d802a003c015800700121044173824d0852243c0268005005900ae015800f002a00240128411112a032c861402b801e204c00a80290012004420884f71a16073c8614029802a0092007c007001e10a400a805b049a00245328411000a061c62d80a9024a07747c14027800a0202012c0270011007638481f70412058200dc0e114fa006c009802501fe05cc035805b0b2e02dc55a89b512164fa4540801d01a1009605d80010036004c53e87f1138203fc02d8597018e2ad454e877310ae26d449f890b27d22a0400e8aaf1596133c1b781031a49006e05d80250002006c02d80fe804b02d453e87f1138229ac07f817300d602dc4da802511fe2b2c00e82532d0e2a02012c9b511fe26dc47380bb2abe09b406195b0803702ec000806114da2ad43bf8a7d0fe2212401291e310d62a04562801b159a25d44f987270b1e059c03840258176000455a82e70efe29f43f88849004a2a041c6820d2b0a204c23c8abd031237b40148acd0056036401987130c5e164c55086cb018e02ca019ce75009e2a82015c6e7028900a66bd89750a1a0532012c0bb000201845368ab50efe29f41d6801b159a35ec4ba8a0b101e00a428682d307020ca40018069012a026a00dc0bb03be23cc55085ad089a2af200bc01710a6007c00c801b04fe00ac00996c1090e0df41bc837b2a52009468b8035005e04343be8216805f004c0558034804b004c13f801f158a009423a8d1719ce02ac5764025958a007c084802515d900ae00c8853003e0054112847b03422b14015838106fe009457680a50aa20332015cac5003e57bc08491dd0406100c02a86a71a69006e00f949726524ddc30795ef23ba00ac00a818f003500ae00995272542010200bc853003e106420e802f002600640158ce70082023c0759527262a005c29882ab06f6464a017c1a10fa61f2c00c802b01f2009403c80750c7500963768711021204cc8ad401f804a001c017838d018a007c0128007005e0e3415f83950066004c0718011282900ce0038025005e0e3420e87d3292e528407a82130342091c01982cb0c1e01f402e8515000100ce1238225002a001ca4b80f50036100c0c7879701fa0dec1b482c3129d00be0039497294203d499493772dea452c3e0860f002a084400d8051031d00ae26d8018804f00440d54025800e085400980f5177a090c13f8185004a0004ac894f10f81009610a824d01ea090c01281010f81009610a824d002254dc9f6818301ea2ef4121802186f201c44908f9d090d004608f80110042005402b86450f921f440738172804355a4008858f00260024a6795a31f5a528407b86bd0b2e34f46d5812105f613d401080c700e235ec1ef8037027e1eac32187690272554c6568c591899008600380010041008e09f8173008619c40194021816a32b40324011802214ec00885af0042047c32140218022001c04b87cf013a009c30c87b3001200042d7858f0ed2018c0f48021072609dc3194021800e02d403940118022008400a8057017638dc08f80450c8d0086008858f2b120022008c0110046004c010800a8047004402b82268043004408f88c11a76165c69e802102e201aa010c1391a750046008811f0c4a1afc012817902ae1ecc08a40118012342c27b400d8efe0b8c0538379014200acbb1848314420002005c04700410026009800b001a07f410080230012001c017805b007214bc05180b5002201dc08580bf019653f406a86450c963b7c3b281bb1c4100be0038013001600340fe8201004657d4000802f016a32b405e80832b22175a01cc05b011900be00394cf2bea000405a8cad1dfa156c79b91c5017e09f4775805914f900360048023001a05d42cf824a801b00bc009800d001200e40358fba807300bc0068013009200fa017c01300160034017803f0bce00e401181bb02a60a0a01cce6103f63b22006c00b005e008c00494cf00be10a400685e701d20a341258053038200e417e806d164e001a01cc11f00d64472006c05f0016008c009800d037a070401c400d80be0034300800b0012004c0cc849d05b5017e004805f00fe047c0048013037201ae0638172807300e44e8806a80ff017c01194cf2b46002c017801300fe00e407789d107fe478403582db037e06e43b280932036159404884a701e5024e3b280ef03f23d142b284a71e6a02461a9831b2bdd01fe02f80230016004c0dd806b02f60862035cef103f23d9202fc023299e00bc2f3815304760a341158023005e08ec015811b02e5012600686010012008c11d817329fa01fc035400d801a008ca67802f0012004c02486b90192067c30b80e92a5e20b44198863027501260068009023e) (ReplayFast.packedGroup 4 0x1f2c0158009244e4a82002c02b1b8a004c0048cad000a492c04485e7016201bc0a5400f8002004c00c802b1b8a003c00585e715820074708400f805600240828ce72672497c158849918b65bac0134001866600ac000949309ed00060158009000e214c00080150b2e031c02d801324be003c0258301121a00860068486801f00ac00a800900b6497c00988530bce003a000c007000200241fb9591016a32b43c1400f803a0872004c02b005a0084012800729e2214c0078cad002a00241268013005202acacc90d10b0e15442cd85950b2201ec0e3828b0b06058a014c021005a001c015800f195a0054004824d002600a47ed890d010e2bcc68b8d0b091d00b600780b4804b002400c4021958200aa004c011001e02d401580152a6e0084a678009102600941c694f10216032c05f83dd054a35ec40983dd0e0a01c2010c3330056005401680210b1e4c9a010c015005600940078013004200cc018948729c900ce00a802b004a00440144021a38a00540158025001e004cacc8032801300540108008806304d40054029802a004c0148033281a002c0b68411006100ce3c08fda8053003c00a8013011e021c0d4821d021a0072010c11f005200cc23b800f002a004c010959921a200d2010c029006611dc6c7800f29d6104400a801306ce)) (q (ReplayFast.packedGroup 3 0x85400484870822007c1bc8cac800b002401582bf060e047c2cb858f1f5a001400a80230025001600a80c7027e004a001c0c900120934a67800327190006003802b1b8a00240028021000200640158005082232b400484870016106c0098001001e005c2a68d1719ce4a84421806f0e4e273ca72953705d600ba007c02b000a1044656800b0026002499c8d1680170004015800508224b9c004818d1b8a179c0b5802b04fe104409784a0800b00ac560800f0002004c00c802b1b8a00240028417016a06c406a800b19ce043499c814910861d7426a40058002004c00c802b1b8a0024002800d26ee103c993800b0fa6) (ReplayFast.packedGroup 2 0x36000c00a80008007000c003802b000a0854004848710a60032001ccad0016003c001400b8056001410a80110499000e0158005042a001c009824d0016106c004854d0006533c20882bf2aca0a9c0c295910e4e54ba007c02b000a0854126858f1f59002e003802b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41608 : (runProg 6 (evenMask 217) (s41608,get4 s41608 0) p41608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h63 h64 h78 h90 h96 h104 h106 h111 h120 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41608 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2999,Z7211,(R u1 Z6 1)⟩,⟨Z720,(R (R Z4251 u63 63) u127 127),Z720,Z720⟩,⟨Z1447,Z5563,Z1447,Z1447⟩,⟨Z2242,(R Z6590 u111 111),Z2242,Z2242⟩⟩,⟨⟨(R u1 Z180 1),Z3352,Z7411,(R u1 Z180 1)⟩,⟨(R Z914 u90 90),(R (R (R Z4812 u63 63) u78 78) u127 127),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5827 u63 63) u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6788,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩⟩,⟨⟨(R u1 Z396 1),Z3568,Z7635,(R u1 Z396 1)⟩,⟨Z1095,Z4991,Z1095,Z1095⟩,⟨(R u4 Z1827 4),Z6138,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2646,Z6912,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z589 68),Z3789,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u120 Z1224 120),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2022,Z6359,Z2022,Z2022⟩,⟨(R u117 Z2784 117),Z7072,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3062,(R Z7262 u111 111),(R u65 Z29 65)⟩,⟨Z745,(R (R Z4510 u63 63) u127 127),Z745,Z745⟩,⟨Z1496,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1496,Z1496⟩,⟨Z2287,Z6714,Z2287,Z2287⟩⟩,⟨⟨Z244,Z3417,Z7436,Z244⟩,⟨Z961,(R (R (R Z4858 u63 63) u78 78) u127 127),Z961,Z961⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5957,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2454,Z6825,Z2454,Z2454⟩⟩,⟨⟨Z453,Z3614,Z7689,Z453⟩,⟨Z1119,Z5021,Z1119,Z1119⟩,⟨(R u53 Z1874 53),Z6202,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2692 u56 56),Z6941,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z641,Z3858,Z641,Z641⟩,⟨Z1305,(R Z5338 u90 90),Z1305,Z1305⟩,⟨(R u104 Z2078 104),Z6436,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u120 Z2892 120),Z7108,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3102,(R Z7304 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z777 32),Z4649,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1512 32),(R (R Z5731 u63 63) u127 127),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2339,Z6738,Z2339,Z2339⟩⟩,⟨⟨Z304,Z3469,(R Z7458 u111 111),Z304⟩,⟨(R u4 Z990 4),(R Z4884 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1712,(R Z6018 u111 111),Z1712,Z1712⟩,⟨Z2507,Z6846,Z2507,Z2507⟩⟩,⟨⟨Z522,Z3712,Z7733,Z522⟩,⟨Z1146,(R Z5080 u90 90),Z1146,Z1146⟩,⟨Z1931,Z6256,Z1931,Z1931⟩,⟨(R u53 Z2722 53),Z6992,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z660,(R Z3982 u78 78),Z660,Z660⟩,⟨Z1370,(R Z5401 u90 90),Z1370,Z1370⟩,⟨Z2149,(R Z6482 u111 111),Z2149,Z2149⟩,⟨(R u57 Z2929 57),(R Z7134 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3206 u128 128),Z7366,(R u68 Z161 68)⟩,⟨(R u65 Z849 65),(R (R (R Z4750 u63 63) u78 78) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1553,(R (R (R Z5782 u63 63) u106 106) u127 127),Z1553,Z1553⟩,⟨Z2358,(R Z6761 u111 111),Z2358,Z2358⟩⟩,⟨⟨(R u4 Z345 4),Z3527,Z7518,(R u4 Z345 4)⟩,⟨(R u53 Z1043 53),(R Z4937 u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1764 u106 106),Z6088,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2602,Z6885,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z551 4),Z3739,(R Z7773 u111 111),(R u4 Z551 4)⟩,⟨Z1177,(R (R Z5171 u63 63) u127 127),Z1177,Z1177⟩,⟨(R u104 Z1966 104),Z6312,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2747 117),Z7048,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z678,Z4052,Z678,Z678⟩,⟨Z1393,(R (R Z5487 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2207,(R Z6522 u111 111),Z2207,Z2207⟩,⟨(R u121 Z2945 121),Z7178,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3013 57),Z7238,(R u1 Z15 1)⟩,⟨Z724,(R Z4308 u90 90),Z724,Z724⟩,⟨Z1472,(R (R Z5571 u63 63) u127 127),Z1472,Z1472⟩,⟨Z2248,Z6610,Z2248,Z2248⟩⟩,⟨⟨(R u65 Z206 65),Z3372,Z7419,(R u65 Z206 65)⟩,⟨Z930,(R Z4819 u78 78),Z930,Z930⟩,⟨(R u32 Z1607 32),(R (R Z5842 u63 63) u127 127),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6796,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩⟩,⟨⟨(R u65 Z421 65),Z3574,Z7641,(R u65 Z421 65)⟩,⟨Z1103,Z5000,Z1103,Z1103⟩,⟨(R u4 Z1838 4),Z6154,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2660,Z6917,Z2660,Z2660⟩⟩,⟨⟨Z599,Z3806,Z599,Z599⟩,⟨(R u57 Z1242 57),Z5292,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2060 104),Z6372,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u117 Z2788 117),Z7077,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3072,(R Z7284 u111 111),(R u65 Z33 65)⟩,⟨(R Z754 u111 111),Z4528,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1500,(R (R Z5679 u63 63) u127 127),Z1500,Z1500⟩,⟨(R Z2292 u106 106),Z6719,(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩,⟨⟨Z251,Z3425,(R Z7441 u111 111),Z251⟩,⟨Z968,(R (R Z4863 u78 78) u106 106),Z968,Z968⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5970,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u64 Z2460 64),Z6831,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z462,Z3642,Z7697,Z462⟩,⟨Z1123,Z5033,Z1123,Z1123⟩,⟨(R u117 Z1900 117),(R Z6224 u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2698 120),Z6949,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R Z647 u78 78),Z3864,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1313,(R Z5370 u90 90),Z1313,Z1313⟩,⟨(R u57 Z2091 57),Z6450,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z7118,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u57 (R u53 Z3110 53) 57),Z7333,(R u68 (R u65 Z116 65) 68)⟩,⟨Z793,(R (R Z4690 u63 63) u127 127),Z793,Z793⟩,⟨(R u32 Z1516 32),(R (R Z5751 u63 63) u127 127),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2346,Z6743,Z2346,Z2346⟩⟩,⟨⟨Z322,Z3477,(R Z7471 u111 111),Z322⟩,⟨(R u68 Z1006 68),(R Z4891 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1720,Z6040,Z1720,Z1720⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6853 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z529,Z3718,Z7739,Z529⟩,⟨Z1157,(R (R Z5101 u63 63) u127 127),Z1157,Z1157⟩,⟨(R Z1948 u40 40),Z6278,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2732 53),Z7004,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z664,(R Z3994 u78 78),Z664,Z664⟩,⟨Z1375,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1375,Z1375⟩,⟨Z2158,Z6494,Z2158,Z2158⟩,⟨(R u121 Z2933 121),Z7141,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u64 (R u32 Z3277 32) 64),(R Z7380 u111 111),(R u68 Z165 68)⟩,⟨Z873,(R Z4766 u78 78),Z873,Z873⟩,⟨(R u32 Z1558 32),(R (R Z5795 u63 63) u127 127),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2362,Z6768,Z2362,Z2362⟩⟩,⟨⟨(R u68 Z365 68),Z3533,(R Z7536 u111 111),(R u68 Z365 68)⟩,⟨(R u117 Z1059 117),(R Z4946 u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1787,Z6106,Z1787,Z1787⟩,⟨Z2608,Z6890,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z560 4),Z3758,(R Z7791 u111 111),(R u4 Z560 4)⟩,⟨Z1181,(R (R Z5186 u63 63) u127 127),Z1181,Z1181⟩,⟨Z1977,Z6320,Z1977,Z1977⟩,⟨(R u117 Z2751 117),Z7056,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z708,(R Z4084 u106 106),Z708,Z708⟩,⟨(R u32 Z1401 32),Z5506,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2219,Z6534,Z2219,Z2219⟩,⟨(R u57 Z2949 57),(R Z7185 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3028 121),(R Z7245 u111 111),(R u65 Z21 65)⟩,⟨Z732,Z4344,Z732,Z732⟩,⟨Z1476,(R (R Z5585 u63 63) u127 127),Z1476,Z1476⟩,⟨Z2267,(R Z6642 u111 111),Z2267,Z2267⟩⟩,⟨⟨(R u65 Z213 65),Z3378,Z7424,(R u65 Z213 65)⟩,⟨Z942,(R Z4840 u78 78),Z942,Z942⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5854,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2406,Z6808,Z2406,Z2406⟩⟩,⟨⟨(R u65 Z428 65),Z3586,Z7656,(R u65 Z428 65)⟩,⟨Z1108,Z5004,Z1108,Z1108⟩,⟨(R u68 Z1854 68),Z6174,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2665,Z6928,Z2665,Z2665⟩⟩,⟨⟨Z615,Z3830,Z615,Z615⟩,⟨(R u121 Z1277 121),(R (R Z5311 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2065 104),Z6406,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u53 Z2822 53),Z7086,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3088,Z7293,(R u4 (R u1 Z37 1) 4)⟩,⟨Z758,(R (R (R Z4585 u63 63) u106 106) u127 127),Z758,Z758⟩,⟨(R u32 Z1504 32),Z5691,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2299,Z6727,Z2299,Z2299⟩⟩,⟨⟨(R Z275 u78 78),Z3445,Z7448,(R Z275 u78 78)⟩,⟨(R u4 Z976 4),(R Z4869 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u1 Z1677 1),Z5986,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u64 Z2470 64),(R Z6836 u111 111),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3675,Z7707,(R (R Z490 u90 90) u106 106)⟩,⟨Z1127,(R (R Z5041 u63 63) u127 127),Z1127,Z1127⟩,⟨(R u117 Z1909 117),Z6238,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2704 120),Z6967,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z651,Z3874,Z651,Z651⟩,⟨Z1347,(R (R Z5379 u90 90) u106 106),Z1347,Z1347⟩,⟨(R u121 Z2123 121),Z6458,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2917 57),Z7123,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R u121 (R u117 Z3148 117) 121),Z7344,(R u4 Z151 4)⟩,⟨(R Z809 u96 96),(R (R Z4708 u63 63) u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1520,(R Z5765 u106 106),Z1520,Z1520⟩,⟨Z2350,Z6748,Z2350,Z2350⟩⟩,⟨⟨Z329,Z3491,Z7484,Z329⟩,⟨(R u68 Z1013 68),(R (R (R Z4903 u63 63) u78 78) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1734,Z6056,Z1734,Z1734⟩,⟨Z2560,(R Z6866 u111 111),Z2560,Z2560⟩⟩,⟨⟨Z538,Z3726,Z7749,Z538⟩,⟨Z1163,(R (R Z5137 u63 63) u127 127),Z1163,Z1163⟩,⟨(R u104 Z1952 104),Z6294,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2738 117),(R Z7028 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z668,(R (R Z4012 u78 78) u106 106),Z668,Z668⟩,⟨Z1381,(R (R Z5453 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2162,Z6500,Z2162,Z2162⟩,⟨(R u121 Z2937 121),Z7154,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3319,Z7393,(R u68 Z169 68)⟩,⟨Z887,(R (R Z4785 u78 78) u90 90),Z887,Z887⟩,⟨Z1565,(R (R Z5806 u63 63) u127 127),Z1565,Z1565⟩,⟨Z2366,Z6775,Z2366,Z2366⟩⟩,⟨⟨(R u68 Z372 68),Z3540,Z7586,(R u68 Z372 68)⟩,⟨(R u117 Z1067 117),Z4963,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1805,Z6118,Z1805,Z1805⟩,⟨Z2613,(R Z6898 u111 111),Z2613,Z2613⟩⟩,⟨⟨(R u4 Z566 4),Z3775,(R Z7827 u111 111),(R u4 Z566 4)⟩,⟨(R u32 Z1190 32),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2001 u40 40),Z6334,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u53 Z2760 53),Z7060,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z712,(R Z4126 u90 90),Z712,Z712⟩,⟨Z1429,(R (R Z5531 u63 63) u127 127),Z1429,Z1429⟩,⟨Z2230,Z6550,Z2230,Z2230⟩,⟨(R u57 Z2953 57),Z7193,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3041 121),Z7253,(R u65 Z25 65)⟩,⟨Z737,Z4416,Z737,Z737⟩,⟨Z1485,(R Z5664 u106 106),Z1485,Z1485⟩,⟨Z2275,Z6682,Z2275,Z2275⟩⟩,⟨⟨Z225,Z3386,(R Z7431 u111 111),Z225⟩,⟨Z952,(R Z4846 u78 78),Z952,Z952⟩,⟨(R u32 Z1617 32),(R (R Z5867 u63 63) u127 127),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2414,Z6818,Z2414,Z2414⟩⟩,⟨⟨Z440,Z3594,Z7678,Z440⟩,⟨Z1115,(R Z5015 u106 106),Z1115,Z1115⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6188,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2670,Z6934,Z2670,Z2670⟩⟩,⟨⟨Z637,Z3839,Z637,Z637⟩,⟨Z1296,(R Z5319 u90 90),Z1296,Z1296⟩,⟨(R u104 Z2071 104),Z6418,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u117 Z2844 117),Z7095,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3098,Z7298,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u32 Z768 32),(R (R Z4618 u63 63) u127 127),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1508,(R (R Z5706 u63 63) u127 127),Z1508,Z1508⟩,⟨Z2320,Z6733,Z2320,Z2320⟩⟩,⟨⟨Z281,Z3456,Z7453,Z281⟩,⟨(R u4 Z984 4),(R Z4880 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1698 65),Z6000,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,Z6841,Z2493,Z2493⟩⟩,⟨⟨Z512,Z3686,(R Z7724 u111 111),Z512⟩,⟨Z1135,(R (R Z5055 u63 63) u127 127),Z1135,Z1135⟩,⟨(R u117 Z1917 117),Z6249,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2709 120),Z6983,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z656,Z3878,Z656,Z656⟩,⟨Z1359,(R Z5394 u90 90),Z1359,Z1359⟩,⟨(R Z2131 u106 106),Z6468,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2922 57),Z7128,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3201,Z7353,(R u4 Z157 4)⟩,⟨Z833,(R (R Z4732 u63 63) u127 127),Z833,Z833⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5772 u106 106),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2354,Z6754,Z2354,Z2354⟩⟩,⟨⟨Z334,Z3498,Z7499,Z334⟩,⟨(R u53 Z1027 53),Z4919,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1760 u106 106),Z6070,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2582,(R Z6878 u111 111),Z2582,Z2582⟩⟩,⟨⟨Z544,Z3733,(R Z7760 u111 111),Z544⟩,⟨Z1169,(R (R (R Z5156 u63 63) u106 106) u127 127),Z1169,Z1169⟩,⟨(R u104 Z1962 104),Z6305,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2742 117),Z7042,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z672,(R Z4030 u78 78),Z672,Z672⟩,⟨Z1389,(R (R (R Z5472 u63 63) u106 106) u127 127),Z1389,Z1389⟩,⟨Z2195,Z6514,Z2195,Z2195⟩,⟨(R u121 Z2941 121),(R Z7167 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3337,Z7401,(R u68 Z173 68)⟩,⟨Z897,(R (R Z4793 u78 78) u90 90),Z897,Z897⟩,⟨Z1591,(R (R Z5816 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2377,Z6782,Z2377,Z2377⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3550,(R Z7602 u111 111),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1082,Z4972,Z1082,Z1082⟩,⟨Z1815,Z6126,Z1815,Z1815⟩,⟨Z2634,Z6905,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z581 68),Z3783,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u120 Z1212 120),(R (R Z5234 u63 63) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u104 Z2009 104),Z6342,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7066,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z716,Z4196,Z716,Z716⟩,⟨(R (R Z1443 u90 90) u96 96),Z5552,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R Z2238 u111 111),Z6562,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2973 121),Z7198,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u57 Z3001 57),Z7220,(R u1 Z12 1)⟩,⟨Z721,(R (R Z4252 u63 63) u127 127),Z721,Z721⟩,⟨Z1469,(R (R Z5565 u63 63) u127 127),Z1469,Z1469⟩,⟨Z2243,(R Z6592 u111 111),Z2243,Z2243⟩⟩,⟨⟨(R u1 Z186 1),Z3353,Z7412,(R u1 Z186 1)⟩,⟨(R Z915 u90 90),(R Z4814 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5831 u63 63) u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6789,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩⟩,⟨⟨(R u1 Z398 1),Z3569,Z7638,(R u1 Z398 1)⟩,⟨Z1098,(R Z4992 u106 106),Z1098,Z1098⟩,⟨(R u4 Z1828 4),Z6140,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2648,Z6913,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z590 68),Z3792,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1229 u96 96),Z5278,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2029 u111 111),Z6362,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2785 117),Z7073,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3069 64),Z7268,(R u65 Z30 65)⟩,⟨Z748,(R (R Z4511 u63 63) u127 127),Z748,Z748⟩,⟨Z1497,Z5673,Z1497,Z1497⟩,⟨(R Z2289 u106 106),Z6715,(R Z2289 u106 106),(R Z2289 u106 106)⟩⟩,⟨⟨Z248,Z3418,Z7437,Z248⟩,⟨Z964,(R (R Z4860 u78 78) u106 106),Z964,Z964⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5958,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2455,(R Z6826 u111 111),Z2455,Z2455⟩⟩,⟨⟨Z456,Z3620,Z7692,Z456⟩,⟨Z1120,Z5026,Z1120,Z1120⟩,⟨(R u53 Z1879 53),Z6208,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2693 120),Z6942,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z644,Z3859,Z644,Z644⟩,⟨Z1308,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1308,Z1308⟩,⟨Z2083,(R Z6438 u111 111),Z2083,Z2083⟩,⟨(R u120 (R u104 Z2895 104) 120),Z7109,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3103 u128 128),Z7316,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z778 32),Z4651,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1513 32),(R (R Z5737 u63 63) u127 127),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2342 u111 111),Z6739,(R Z2342 u111 111),(R Z2342 u111 111)⟩⟩,⟨⟨Z315,Z3470,Z7459,Z315⟩,⟨(R u68 Z999 68),(R Z4887 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1713,(R Z6020 u111 111),Z1713,Z1713⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6848,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z523,Z3713,Z7736,Z523⟩,⟨Z1151,(R Z5081 u90 90),Z1151,Z1151⟩,⟨Z1933,Z6258,Z1933,Z1933⟩,⟨(R u53 Z2724 53),Z6997,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z661,(R Z3984 u78 78),Z661,Z661⟩,⟨Z1372,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1372,Z1372⟩,⟨Z2151,(R Z6484 u111 111),Z2151,Z2151⟩,⟨(R u121 Z2930 121),Z7135,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3207 u128 128),(R Z7367 u111 111),(R u68 Z162 68)⟩,⟨(R u65 Z854 65),(R (R Z4752 u78 78) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1554 32),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2359,Z6762,Z2359,Z2359⟩⟩,⟨⟨(R u4 Z346 4),Z3528,Z7522,(R u4 Z346 4)⟩,⟨(R u117 Z1053 117),(R Z4938 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1765,(R Z6092 u111 111),Z1765,Z1765⟩,⟨Z2605,Z6886,Z2605,Z2605⟩⟩,⟨⟨(R u4 Z554 4),Z3741,(R Z7779 u111 111),(R u4 Z554 4)⟩,⟨Z1178,Z5176,Z1178,Z1178⟩,⟨Z1968,Z6314,Z1968,Z1968⟩,⟨(R u117 Z2748 117),Z7049,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z705,Z4056,Z705,Z705⟩,⟨Z1394,(R (R Z5493 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2210,(R Z6524 u111 111),Z2210,Z2210⟩,⟨Z2946,Z7179,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3014 57),Z7239,(R u1 Z16 1)⟩,⟨Z725,(R (R (R Z4310 u63 63) u90 90) u127 127),Z725,Z725⟩,⟨Z1473,Z5574,Z1473,Z1473⟩,⟨Z2254,(R Z6618 u111 111),Z2254,Z2254⟩⟩,⟨⟨(R u65 Z207 65),Z3373,(R Z7420 u111 111),(R u65 Z207 65)⟩,⟨Z935,(R Z4823 u78 78),Z935,Z935⟩,⟨(R u32 Z1608 32),(R (R Z5846 u63 63) u127 127),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2402,Z6797,Z2402,Z2402⟩⟩,⟨⟨(R u65 Z422 65),Z3575,Z7648,(R u65 Z422 65)⟩,⟨Z1104,(R (R Z5001 u63 63) u127 127),Z1104,Z1104⟩,⟨(R u68 Z1848 68),(R Z6158 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2661,Z6921,Z2661,Z2661⟩⟩,⟨⟨Z602,Z3808,Z602,Z602⟩,⟨(R u57 Z1248 57),(R (R Z5297 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2061 104),Z6382,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u117 Z2789 117),Z7078,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3076,(R Z7287 u111 111),(R u65 Z34 65)⟩,⟨(R Z755 u111 111),(R (R Z4550 u63 63) u127 127),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u32 Z1501 32),Z5680,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2294 u106 106),Z6720,(R Z2294 u106 106),(R Z2294 u106 106)⟩⟩,⟨⟨Z254,Z3427,Z7442,Z254⟩,⟨Z969,(R (R Z4865 u78 78) u106 106),Z969,Z969⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5974,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2461,Z6832,Z2461,Z2461⟩⟩,⟨⟨Z464,Z3647,Z7700,Z464⟩,⟨Z1124,Z5034,Z1124,Z1124⟩,⟨(R u117 Z1903 117),Z6226,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2699 120),Z6950,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z648 u78 78),Z3866,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1314,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1314,Z1314⟩,⟨(R u57 Z2093 57),Z6452,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z7119,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u57 (R u53 Z3122 53) 57),Z7339,(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4692 u63 63) u127 127),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1517,(R (R Z5752 u63 63) u127 127),Z1517,Z1517⟩,⟨(R Z2347 u111 111),Z6744,(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨Z323,Z3481,Z7479,Z323⟩,⟨(R u68 Z1008 68),(R (R (R Z4893 u63 63) u78 78) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1723,Z6042,Z1723,Z1723⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6854,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z531,Z3719,Z7741,Z531⟩,⟨Z1158,Z5108,Z1158,Z1158⟩,⟨Z1949,Z6280,Z1949,Z1949⟩,⟨(R u53 Z2735 53),Z7005,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z665,(R Z3996 u78 78),Z665,Z665⟩,⟨Z1377,(R (R (R Z5416 u63 63) u90 90) u127 127),Z1377,Z1377⟩,⟨Z2159,Z6495,Z2159,Z2159⟩,⟨(R u121 Z2934 121),(R Z7142 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R u64 (R u32 Z3280 32) 64),Z7388,(R u68 Z166 68)⟩,⟨Z879,(R (R (R Z4767 u63 63) u78 78) u127 127),Z879,Z879⟩,⟨(R u32 Z1559 32),Z5796,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2363,Z6769,Z2363,Z2363⟩⟩,⟨⟨(R u68 Z366 68),Z3534,(R Z7561 u111 111),(R u68 Z366 68)⟩,⟨(R u117 Z1062 117),(R Z4949 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1799,Z6110,Z1799,Z1799⟩,⟨Z2609,Z6891,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z561 4),Z3759,(R Z7794 u111 111),(R u4 Z561 4)⟩,⟨Z1182,(R (R Z5191 u63 63) u127 127),Z1182,Z1182⟩,⟨Z1995,Z6324,Z1995,Z1995⟩,⟨(R u117 Z2752 117),Z7057,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z709,Z4096,Z709,Z709⟩,⟨(R u32 Z1405 32),(R (R Z5507 u63 63) u127 127),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2223,Z6536,Z2223,Z2223⟩,⟨(R u57 Z2950 57),Z7190,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3029 121),Z7248,(R u65 Z22 65)⟩,⟨Z733,Z4364,Z733,Z733⟩,⟨Z1478,(R (R Z5586 u63 63) u127 127),Z1478,Z1478⟩,⟨Z2268,Z6646,Z2268,Z2268⟩⟩,⟨⟨(R u65 Z214 65),Z3380,Z7425,(R u65 Z214 65)⟩,⟨Z944,(R Z4841 u78 78),Z944,Z944⟩,⟨(R u32 Z1614 32),(R (R Z5856 u63 63) u127 127),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2408,Z6809,Z2408,Z2408⟩⟩,⟨⟨(R u65 Z430 65),Z3589,(R Z7657 u111 111),(R u65 Z430 65)⟩,⟨Z1110,(R (R Z5011 u63 63) u127 127),Z1110,Z1110⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6182,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2666,(R Z6929 u111 111),Z2666,Z2666⟩⟩,⟨⟨Z618,Z3833,Z618,Z618⟩,⟨(R u121 Z1279 121),(R (R Z5312 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 (R u104 Z2066 104) 120),Z6410,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7087,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3092,Z7295,(R u4 (R u1 Z38 1) 4)⟩,⟨Z760,(R (R (R Z4586 u63 63) u106 106) u127 127),Z760,Z760⟩,⟨Z1505,(R (R Z5692 u63 63) u127 127),Z1505,Z1505⟩,⟨Z2316,(R Z6728 u111 111),Z2316,Z2316⟩⟩,⟨⟨(R Z276 u78 78),Z3451,Z7449,(R Z276 u78 78)⟩,⟨(R u4 Z978 4),(R Z4874 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1689 65),Z5990,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2473 64),Z6837,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z3677,Z7708,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1128,Z5044,Z1128,Z1128⟩,⟨(R u117 Z1911 117),Z6242,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2705 120),Z6978,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z653,Z3875,Z653,Z653⟩,⟨Z1348,(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),Z1348,Z1348⟩,⟨(R u121 Z2125 121),Z6460,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2918 57),Z7124,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u121 (R u117 Z3149 117) 121),Z7348,(R u4 Z154 4)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z4726 u63 63) u127 127),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1535,(R Z5766 u106 106),Z1535,Z1535⟩,⟨Z2351,Z6749,Z2351,Z2351⟩⟩,⟨⟨Z330,Z3493,(R Z7486 u111 111),Z330⟩,⟨(R u68 Z1015 68),(R Z4905 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1735,Z6058,Z1735,Z1735⟩,⟨Z2573,Z6874,Z2573,Z2573⟩⟩,⟨⟨Z540,Z3727,Z7750,Z540⟩,⟨Z1164,(R (R Z5147 u63 63) u127 127),Z1164,Z1164⟩,⟨(R u104 Z1954 104),Z6298,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2739 117),(R Z7031 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z669,(R Z4024 u78 78),Z669,Z669⟩,⟨Z1384,Z5461,Z1384,Z1384⟩,⟨Z2189,Z6502,Z2189,Z2189⟩,⟨(R u121 Z2938 121),(R Z7155 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3321,Z7398,(R u68 Z170 68)⟩,⟨Z890,(R (R Z4787 u78 78) u90 90),Z890,Z890⟩,⟨Z1567,Z5808,Z1567,Z1567⟩,⟨Z2367,(R Z6776 u111 111),Z2367,Z2367⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3543,Z7589,(R u104 (R u68 Z373 68) 104)⟩,⟨(R u117 Z1069 117),Z4964,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1808,Z6122,Z1808,Z1808⟩,⟨Z2618,Z6901,Z2618,Z2618⟩⟩,⟨⟨(R u68 Z574 68),Z3778,(R Z7843 u111 111),(R u68 Z574 68)⟩,⟨(R Z1205 u56 56),Z5215,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2003,Z6336,Z2003,Z2003⟩,⟨(R u53 Z2761 53),Z7063,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z713,(R Z4150 u106 106),Z713,Z713⟩,⟨Z1430,(R (R Z5541 u63 63) u127 127),Z1430,Z1430⟩,⟨Z2235,Z6554,Z2235,Z2235⟩,⟨(R u57 Z2954 57),Z7194,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3052,(R Z7254 u111 111),(R u65 Z26 65)⟩,⟨Z739,(R (R Z4418 u63 63) u127 127),Z739,Z739⟩,⟨Z1487,(R Z5665 u106 106),Z1487,Z1487⟩,⟨Z2276,(R Z6692 u111 111),Z2276,Z2276⟩⟩,⟨⟨Z228,Z3388,Z7432,Z228⟩,⟨Z954,(R Z4847 u78 78),Z954,Z954⟩,⟨(R u32 Z1618 32),(R (R Z5868 u63 63) u127 127),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2416,Z6819,Z2416,Z2416⟩⟩,⟨⟨Z446,Z3595,(R Z7679 u111 111),Z446⟩,⟨Z1116,(R Z5018 u106 106),Z1116,Z1116⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6190,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2674,Z6935,Z2674,Z2674⟩⟩,⟨⟨Z638,Z3840,Z638,Z638⟩,⟨Z1299,(R Z5320 u90 90),Z1299,Z1299⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6422,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u117 Z2845 117),Z7097,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3099 u128 128),Z7299,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z770 32),(R (R Z4620 u63 63) u127 127),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1509,(R (R Z5707 u63 63) u127 127),Z1509,Z1509⟩,⟨Z2321,Z6734,Z2321,Z2321⟩⟩,⟨⟨Z301,Z3458,Z7454,Z301⟩,⟨(R u4 Z986 4),(R Z4881 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1700 65),Z6002,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2495 104),Z6843,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z514,Z3707,(R Z7727 u111 111),Z514⟩,⟨Z1137,(R (R Z5056 u63 63) u127 127),Z1137,Z1137⟩,⟨Z1919,Z6250,Z1919,Z1919⟩,⟨(R u120 Z2710 120),Z6985,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z657,Z3879,Z657,Z657⟩,⟨Z1363,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1363,Z1363⟩,⟨Z2138,Z6474,Z2138,Z2138⟩,⟨(R u57 Z2926 57),Z7129,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3203,Z7357,(R u4 Z158 4)⟩,⟨(R u65 Z840 65),(R Z4739 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5773 u63 63) u106 106) u127 127),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2355,Z6755,Z2355,Z2355⟩⟩,⟨⟨(R u4 Z335 4),Z3500,Z7502,(R u4 Z335 4)⟩,⟨(R u53 Z1032 53),(R (R Z4920 u63 63) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1761,Z6072,Z1761,Z1761⟩,⟨Z2585,Z6879,Z2585,Z2585⟩⟩,⟨⟨Z545,Z3735,(R Z7763 u111 111),Z545⟩,⟨Z1172,Z5159,Z1172,Z1172⟩,⟨(R u104 Z1963 104),Z6306,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2743 117),Z7043,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z675,(R Z4032 u78 78),Z675,Z675⟩,⟨Z1390,Z5474,Z1390,Z1390⟩,⟨Z2196,Z6517,Z2196,Z2196⟩,⟨(R u121 Z2942 121),Z7168,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3339,Z7402,(R u68 Z174 68)⟩,⟨Z903,(R (R Z4797 u78 78) u90 90),Z903,Z903⟩,⟨Z1593,Z5821,Z1593,Z1593⟩,⟨Z2382,Z6783,Z2382,Z2382⟩⟩,⟨⟨Z387,Z3563,(R Z7627 u111 111),Z387⟩,⟨Z1088,Z4976,Z1088,Z1088⟩,⟨Z1816,Z6127,Z1816,Z1816⟩,⟨Z2635,Z6906,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z583 68),Z3784,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u120 Z1215 120),(R (R Z5257 u63 63) u127 127),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u104 Z2010 104),Z6350,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7068,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z717,Z4212,Z717,Z717⟩,⟨(R Z1444 u90 90),Z5557,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2239,Z6564,Z2239,Z2239⟩,⟨(R u121 Z2974 121),(R Z7199 u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z3002 57),Z7223,(R u1 Z13 1)⟩,⟨Z722,(R Z4260 u90 90),Z722,Z722⟩,⟨Z1470,Z5566,Z1470,Z1470⟩,⟨Z2244,Z6594,Z2244,Z2244⟩⟩,⟨⟨(R u1 Z188 1),Z3355,Z7413,(R u1 Z188 1)⟩,⟨(R Z916 u90 90),(R (R Z4816 u78 78) u106 106),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5836 u63 63) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2398 u78 78),(R Z6790 u111 111),(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨(R u65 Z415 65),Z3570,Z7639,(R u65 Z415 65)⟩,⟨Z1100,Z4994,Z1100,Z1100⟩,⟨(R u4 Z1833 4),Z6142,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,(R Z6914 u111 111),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z592 68),Z3799,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1235,(R (R Z5284 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u104 Z2058 104),Z6366,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u117 Z2786 117),Z7074,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3070 64),Z7274,(R u65 Z31 65)⟩,⟨Z752,(R (R Z4512 u63 63) u127 127),Z752,Z752⟩,⟨Z1498,Z5677,Z1498,Z1498⟩,⟨(R Z2290 u106 106),Z6716,(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨Z249,Z3422,Z7439,Z249⟩,⟨Z966,(R (R Z4861 u78 78) u106 106),Z966,Z966⟩,⟨(R u32 Z1623 32),Z5962,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u64 Z2457 64),Z6829,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨Z459,Z3633,Z7693,Z459⟩,⟨Z1121,(R (R Z5028 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u53 Z1885 53),Z6214,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2694,(R Z6943 u111 111),Z2694,Z2694⟩⟩,⟨⟨Z645,Z3860,Z645,Z645⟩,⟨Z1310,(R Z5361 u90 90),Z1310,Z1310⟩,⟨(R u57 Z2086 57),(R Z6440 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7114,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3104 u128 128),Z7328,(R u4 (R u1 Z92 1) 4)⟩,⟨Z780,(R (R Z4670 u63 63) u127 127),Z780,Z780⟩,⟨(R u32 Z1514 32),(R (R Z5742 u63 63) u127 127),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2344 u111 111),Z6740,(R Z2344 u111 111),(R Z2344 u111 111)⟩⟩,⟨⟨Z317,Z3471,Z7464,Z317⟩,⟨(R u68 Z1002 68),(R (R (R Z4888 u63 63) u78 78) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1715,Z6022,Z1715,Z1715⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6851,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z525,Z3715,Z7737,Z525⟩,⟨Z1153,(R Z5086 u90 90),Z1153,Z1153⟩,⟨Z1942,Z6262,Z1942,Z1942⟩,⟨(R u53 Z2725 53),(R Z6998 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z662,(R (R Z3986 u78 78) u90 90),Z662,Z662⟩,⟨Z1373,(R Z5405 u90 90),Z1373,Z1373⟩,⟨Z2154,Z6486,Z2154,Z2154⟩,⟨(R u121 Z2931 121),Z7137,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3208 u128 128),Z7373,(R u68 Z163 68)⟩,⟨Z859,(R Z4754 u78 78),Z859,Z859⟩,⟨(R u32 Z1555 32),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2360,Z6764,Z2360,Z2360⟩⟩,⟨⟨(R u4 Z351 4),Z3530,Z7527,(R u4 Z351 4)⟩,⟨(R u117 Z1056 117),(R (R Z4942 u90 90) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1770,Z6094,Z1770,Z1770⟩,⟨Z2606,Z6888,Z2606,Z2606⟩⟩,⟨⟨(R u4 Z555 4),Z3753,Z7787,(R u4 Z555 4)⟩,⟨Z1179,(R (R Z5177 u63 63) u127 127),Z1179,Z1179⟩,⟨Z1970,Z6316,Z1970,Z1970⟩,⟨(R u117 Z2749 117),(R Z7050 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z706,(R Z4060 u90 90),Z706,Z706⟩,⟨(R u32 Z1395 32),(R (R Z5498 u63 63) u127 127),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2215,Z6525,Z2215,Z2215⟩,⟨(R u57 Z2947 57),Z7181,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z3015 57),Z7243,(R u1 Z18 1)⟩,⟨Z728,(R (R (R Z4312 u63 63) u90 90) u127 127),Z728,Z728⟩,⟨Z1474,(R (R Z5576 u63 63) u127 127),Z1474,Z1474⟩,⟨Z2263,Z6622,Z2263,Z2263⟩⟩,⟨⟨(R u65 Z208 65),Z3375,Z7421,(R u65 Z208 65)⟩,⟨Z938,(R (R (R Z4825 u63 63) u78 78) u127 127),Z938,Z938⟩,⟨(R u32 Z1611 32),(R (R Z5851 u63 63) u127 127),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2403,Z6802,Z2403,Z2403⟩⟩,⟨⟨(R u65 Z424 65),Z3577,(R Z7649 u111 111),(R u65 Z424 65)⟩,⟨Z1105,(R Z5002 u106 106),Z1105,Z1105⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6162,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2662,Z6922,Z2662,Z2662⟩⟩,⟨⟨Z603,Z3809,Z603,Z603⟩,⟨(R u121 Z1274 121),(R (R Z5302 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6394,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u53 Z2818 53),(R Z7079 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨Z35,Z3086,Z7288,Z35⟩,⟨(R Z756 u111 111),(R (R Z4552 u63 63) u127 127),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u32 Z1502 32),Z5685,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2295,Z6721,Z2295,Z2295⟩⟩,⟨⟨Z264,Z3428,Z7444,Z264⟩,⟨Z970,(R (R Z4866 u78 78) u106 106),Z970,Z970⟩,⟨(R u32 Z1627 32),Z5978,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u64 Z2464 64),Z6834,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z466,Z3671,Z7701,Z466⟩,⟨Z1125,(R (R Z5035 u63 63) u127 127),Z1125,Z1125⟩,⟨(R u117 Z1905 117),Z6234,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2700,(R Z6956 u111 111),Z2700,Z2700⟩⟩,⟨⟨(R Z649 u78 78),Z3868,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1341,(R (R Z5375 u90 90) u106 106),Z1341,Z1341⟩,⟨(R u57 Z2095 57),Z6454,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u120 Z2907 120) u128 128),Z7120,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u57 (R u53 Z3123 53) 57),(R Z7340 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z807 u78 78) u96 96),Z4704,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1518,(R (R (R Z5760 u63 63) u106 106) u127 127),Z1518,Z1518⟩,⟨Z2348,(R Z6745 u111 111),Z2348,Z2348⟩⟩,⟨⟨Z327,Z3488,(R Z7480 u111 111),Z327⟩,⟨(R u68 Z1010 68),(R (R (R Z4897 u63 63) u78 78) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1724,Z6044,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6859,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z532,Z3721,Z7743,Z532⟩,⟨Z1160,(R (R Z5114 u63 63) u127 127),Z1160,Z1160⟩,⟨(R Z1950 u40 40),(R Z6284 u111 111),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u53 Z2736 53),(R Z7006 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z666,(R (R Z4010 u78 78) u106 106),Z666,Z666⟩,⟨Z1378,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1378,Z1378⟩,⟨Z2160,Z6496,Z2160,Z2160⟩,⟨(R u121 Z2935 121),Z7143,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R u64 (R u32 Z3283 32) 64),(R Z7389 u111 111),(R u68 Z167 68)⟩,⟨Z882,(R (R (R Z4783 u63 63) u78 78) u127 127),Z882,Z882⟩,⟨(R u32 Z1561 32),Z5797,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2364,Z6770,Z2364,Z2364⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3536,Z7574,(R u104 (R u68 Z367 68) 104)⟩,⟨(R u117 Z1064 117),(R Z4950 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1802,Z6112,Z1802,Z1802⟩,⟨Z2610,Z6892,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z563 4),Z3760,(R Z7812 u111 111),(R u4 Z563 4)⟩,⟨(R u32 Z1184 32),(R (R Z5192 u63 63) u127 127),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z1998 u40 40),Z6330,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2758 53),Z7058,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z710,(R (R Z4118 u63 63) u127 127),Z710,Z710⟩,⟨(R u32 Z1407 32),(R (R Z5508 u63 63) u127 127),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2224,Z6538,Z2224,Z2224⟩,⟨(R u57 Z2951 57),Z7191,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3039 121),Z7250,(R u65 Z23 65)⟩,⟨Z734,(R (R Z4366 u63 63) u127 127),Z734,Z734⟩,⟨Z1479,(R (R Z5662 u63 63) u127 127),Z1479,Z1479⟩,⟨Z2273,Z6673,Z2273,Z2273⟩⟩,⟨⟨(R u65 Z218 65),Z3384,Z7429,(R u65 Z218 65)⟩,⟨Z948,(R Z4842 u78 78),Z948,Z948⟩,⟨(R u64 (R u32 Z1615 32) 64),(R (R Z5861 u63 63) u127 127),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2410,Z6814,Z2410,Z2410⟩⟩,⟨⟨(R u65 Z431 65),Z3591,Z7663,(R u65 Z431 65)⟩,⟨Z1113,(R Z5012 u106 106),Z1113,Z1113⟩,⟨(R u68 Z1859 68),Z6184,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2668,Z6932,Z2668,Z2668⟩⟩,⟨⟨Z619,Z3835,Z619,Z619⟩,⟨(R u121 Z1280 121),(R Z5316 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6412,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7090,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3093,Z7296,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z761 32),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1506,(R (R Z5697 u63 63) u127 127),Z1506,Z1506⟩,⟨Z2318,Z6731,Z2318,Z2318⟩⟩,⟨⟨(R Z279 u78 78),Z3454,(R Z7450 u111 111),(R Z279 u78 78)⟩,⟨(R u4 Z980 4),(R (R (R Z4875 u63 63) u78 78) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1692 65),Z5994,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2476 u40 40),Z6839,(R Z2476 u40 40),(R Z2476 u40 40)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z3683,Z7713,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1129,(R (R Z5046 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u117 Z1913 117),Z6246,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2706,(R Z6979 u111 111),Z2706,Z2706⟩⟩,⟨⟨Z654,Z3876,Z654,Z654⟩,⟨Z1349,(R Z5383 u90 90),Z1349,Z1349⟩,⟨(R u121 Z2126 121),Z6462,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),(R Z7125 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3158,Z7349,(R u4 Z155 4)⟩,⟨Z811,(R (R Z4728 u63 63) u127 127),Z811,Z811⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z5767 u63 63) u106 106) u127 127),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2352,Z6752,Z2352,Z2352⟩⟩,⟨⟨Z332,Z3495,Z7489,Z332⟩,⟨(R u68 Z1016 68),Z4907,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1736,Z6062,Z1736,Z1736⟩,⟨Z2576,(R Z6875 u111 111),Z2576,Z2576⟩⟩,⟨⟨Z541,Z3729,(R Z7751 u111 111),Z541⟩,⟨Z1165,(R Z5148 u106 106),Z1165,Z1165⟩,⟨Z1959,Z6302,Z1959,Z1959⟩,⟨(R u117 Z2740 117),(R Z7034 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z670,(R Z4026 u78 78),Z670,Z670⟩,⟨Z1386,(R (R Z5463 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2190,Z6506,Z2190,Z2190⟩,⟨(R u121 Z2939 121),Z7163,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3331,Z7399,(R u68 Z171 68)⟩,⟨Z891,(R (R (R Z4789 u78 78) u90 90) u106 106),Z891,Z891⟩,⟨Z1570,(R (R Z5810 u63 63) u127 127),Z1570,Z1570⟩,⟨Z2368,Z6779,Z2368,Z2368⟩⟩,⟨⟨(R u68 Z377 68),Z3546,Z7593,(R u68 Z377 68)⟩,⟨Z1070,(R (R Z4965 u63 63) u127 127),Z1070,Z1070⟩,⟨Z1813,Z6124,Z1813,Z1813⟩,⟨Z2622,Z6902,Z2622,Z2622⟩⟩,⟨⟨(R u68 Z577 68),Z3780,(R Z7846 u111 111),(R u68 Z577 68)⟩,⟨Z1209,Z5220,Z1209,Z1209⟩,⟨(R u104 Z2004 104),(R Z6338 u111 111),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2762 53),Z7064,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z714,(R (R Z4186 u63 63) u127 127),Z714,Z714⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5548 u106 106),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R Z2236 u111 111),Z6556,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2955 57),Z7195,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3060,Z7260,(R u65 Z27 65)⟩,⟨Z742,(R (R Z4420 u63 63) u127 127),Z742,Z742⟩,⟨Z1490,(R Z5669 u106 106),Z1490,Z1490⟩,⟨Z2278,(R Z6702 u111 111),Z2278,Z2278⟩⟩,⟨⟨Z237,Z3413,Z7434,Z237⟩,⟨Z956,(R (R (R Z4848 u63 63) u78 78) u127 127),Z956,Z956⟩,⟨(R u64 (R u32 Z1619 32) 64),(R (R Z5872 u63 63) u127 127),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2419,Z6821,Z2419,Z2419⟩⟩,⟨⟨Z450,Z3596,(R Z7682 u111 111),Z450⟩,⟨Z1117,(R Z5019 u106 106),Z1117,Z1117⟩,⟨(R u68 Z1864 68),Z6194,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2675,Z6936,Z2675,Z2675⟩⟩,⟨⟨Z639,Z3841,Z639,Z639⟩,⟨Z1300,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1300,Z1300⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6424,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u117 Z2848 117),Z7098,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3100 u128 128),Z7302,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z772 32),(R (R Z4646 u63 63) u127 127),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1510,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1510,Z1510⟩,⟨Z2328,Z6736,Z2328,Z2328⟩⟩,⟨⟨Z302,Z3462,Z7456,Z302⟩,⟨(R u4 Z987 4),(R (R (R Z4882 u63 63) u78 78) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1703 65),Z6010,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2498 104),Z6844,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z515,Z3708,Z7728,Z515⟩,⟨Z1141,(R (R Z5072 u63 63) u127 127),Z1141,Z1141⟩,⟨Z1924,Z6252,Z1924,Z1924⟩,⟨Z2716,Z6988,Z2716,Z2716⟩⟩,⟨⟨Z658,Z3881,Z658,Z658⟩,⟨Z1364,(R Z5397 u90 90),Z1364,Z1364⟩,⟨Z2141,Z6476,Z2141,Z2141⟩,⟨(R u57 Z2927 57),Z7132,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3204,Z7358,(R u68 Z159 68)⟩,⟨(R u65 Z843 65),(R Z4744 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5776 u106 106),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2356,Z6759,Z2356,Z2356⟩⟩,⟨⟨(R u4 Z339 4),Z3501,Z7505,(R u4 Z339 4)⟩,⟨(R u53 Z1038 53),Z4935,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1762 u106 106),Z6076,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2600,(R Z6881 u111 111),Z2600,Z2600⟩⟩,⟨⟨Z546,Z3737,Z7771,Z546⟩,⟨Z1175,Z5162,Z1175,Z1175⟩,⟨(R u104 Z1964 104),Z6308,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u117 Z2744 117),Z7044,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z676,(R (R (R Z4046 u63 63) u78 78) u127 127),Z676,Z676⟩,⟨Z1391,(R (R Z5480 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2198,Z6519,Z2198,Z2198⟩,⟨(R u121 Z2943 121),Z7173,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨Z175,Z3341,Z7407,Z175⟩,⟨(R Z911 u90 90),(R (R (R (R Z4798 u63 63) u78 78) u90 90) u127 127),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1596,(R (R Z5822 u63 63) u127 127),Z1596,Z1596⟩,⟨Z2388,Z6784,Z2388,Z2388⟩⟩,⟨⟨(R u1 Z389 1),Z3564,Z7633,(R u1 Z389 1)⟩,⟨Z1090,Z4977,Z1090,Z1090⟩,⟨Z1818,Z6130,Z1818,Z1818⟩,⟨Z2639,Z6907,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z586 68),Z3786,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u120 Z1218 120),(R (R Z5267 u63 63) u127 127),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u104 Z2013 104),Z6354,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7070,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z718,Z4228,Z718,Z718⟩,⟨(R Z1445 u96 96),(R (R Z5558 u63 63) u127 127),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2240 u111 111),Z6570,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2977 121),Z7200,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R u57 Z3003 57),(R Z7235 u111 111),(R u1 Z14 1)⟩,⟨Z723,(R Z4288 u90 90),Z723,Z723⟩,⟨Z1471,Z5570,Z1471,Z1471⟩,⟨Z2245,Z6602,Z2245,Z2245⟩⟩,⟨⟨(R u65 Z202 65),Z3357,Z7414,(R u65 Z202 65)⟩,⟨Z917,(R Z4818 u78 78),Z917,Z917⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5837 u63 63) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6791,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩⟩,⟨⟨(R u65 Z418 65),Z3572,(R Z7640 u111 111),(R u65 Z418 65)⟩,⟨Z1101,Z4999,Z1101,Z1101⟩,⟨(R u4 Z1834 4),Z6150,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,Z6915,Z2658,Z2658⟩⟩,⟨⟨Z595,Z3801,Z595,Z595⟩,⟨(R u57 Z1239 57),(R (R Z5291 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6370,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u117 Z2787 117),Z7075,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3071 64),Z7283,(R u65 Z32 65)⟩,⟨(R Z753 u111 111),Z4520,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1499,Z5678,Z1499,Z1499⟩,⟨(R Z2291 u106 106),Z6718,(R Z2291 u106 106),(R Z2291 u106 106)⟩⟩,⟨⟨Z250,Z3424,Z7440,Z250⟩,⟨Z967,(R (R Z4862 u78 78) u106 106),Z967,Z967⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5966,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2458,Z6830,Z2458,Z2458⟩⟩,⟨⟨Z461,Z3641,(R Z7694 u111 111),Z461⟩,⟨Z1122,Z5029,Z1122,Z1122⟩,⟨(R u53 Z1891 53),(R Z6221 u111 111),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 Z2697 120),Z6944,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R Z646 u78 78),Z3861,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1311,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1311,Z1311⟩,⟨(R u57 Z2089 57),Z6442,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 Z2898 120),(R Z7115 u111 111),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3105,Z7332,(R u68 (R u65 Z115 65) 68)⟩,⟨Z791,(R (R Z4672 u63 63) u127 127),Z791,Z791⟩,⟨(R u32 Z1515 32),(R (R Z5746 u63 63) u127 127),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2345 u111 111),Z6741,(R Z2345 u111 111),(R Z2345 u111 111)⟩⟩,⟨⟨Z321,Z3472,Z7470,Z321⟩,⟨(R u68 Z1004 68),(R Z4889 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1718,Z6036,Z1718,Z1718⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6852,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z526,Z3716,(R Z7738 u111 111),Z526⟩,⟨Z1156,(R (R (R Z5087 u63 63) u90 90) u127 127),Z1156,Z1156⟩,⟨(R Z1945 u40 40),Z6274,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2731 53),Z7002,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z663,(R (R Z3988 u78 78) u90 90),Z663,Z663⟩,⟨Z1374,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1374,Z1374⟩,⟨Z2157,Z6493,Z2157,Z2157⟩,⟨(R u121 Z2932 121),Z7140,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3209,Z7379,(R u68 Z164 68)⟩,⟨Z864,(R Z4761 u78 78),Z864,Z864⟩,⟨(R u32 Z1556 32),Z5793,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2361,Z6767,Z2361,Z2361⟩⟩,⟨⟨(R u68 Z361 68),Z3531,(R Z7528 u111 111),(R u68 Z361 68)⟩,⟨(R u117 Z1058 117),(R Z4945 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1782,Z6102,Z1782,Z1782⟩,⟨Z2607,Z6889,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z557 4),Z3756,(R Z7788 u111 111),(R u4 Z557 4)⟩,⟨Z1180,(R (R Z5182 u63 63) u127 127),Z1180,Z1180⟩,⟨Z1975,Z6318,Z1975,Z1975⟩,⟨(R u117 Z2750 117),Z7053,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z707,Z4080,Z707,Z707⟩,⟨Z1398,(R (R Z5502 u63 63) u127 127),Z1398,Z1398⟩,⟨Z2217,Z6526,Z2217,Z2217⟩,⟨(R u57 Z2948 57),Z7184,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z3027 121),Z7244,(R u65 Z20 65)⟩,⟨Z729,(R Z4332 u106 106),Z729,Z729⟩,⟨Z1475,(R (R Z5580 u63 63) u127 127),Z1475,Z1475⟩,⟨Z2265,Z6634,Z2265,Z2265⟩⟩,⟨⟨(R u65 Z212 65),Z3376,Z7423,(R u65 Z212 65)⟩,⟨Z940,(R (R Z4839 u78 78) u106 106),Z940,Z940⟩,⟨(R u32 Z1612 32),(R (R Z5852 u63 63) u127 127),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2405,(R Z6803 u111 111),Z2405,Z2405⟩⟩,⟨⟨(R u65 Z427 65),Z3579,Z7655,(R u65 Z427 65)⟩,⟨Z1107,Z5003,Z1107,Z1107⟩,⟨(R u68 Z1853 68),Z6170,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2663,Z6923,Z2663,Z2663⟩⟩,⟨⟨Z609,Z3823,Z609,Z609⟩,⟨(R u121 Z1276 121),(R (R Z5306 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6402,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u53 Z2819 53),Z7080,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3087,(R Z7290 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z757 u111 111),(R Z4564 u106 106),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u32 Z1503 32),(R (R Z5686 u63 63) u127 127),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2296,Z6722,Z2296,Z2296⟩⟩,⟨⟨Z270,Z3430,Z7445,Z270⟩,⟨(R u4 Z973 4),(R (R (R (R Z4867 u63 63) u78 78) u106 106) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u1 Z1663 1),Z5985,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2466 64),Z6835,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z3674,(R Z7702 u111 111),(R (R Z487 u78 78) u90 90)⟩,⟨Z1126,Z5040,Z1126,Z1126⟩,⟨(R u117 Z1907 117),Z6236,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2703 120),Z6964,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R Z650 u78 78),Z3873,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1346,(R (R Z5376 u90 90) u106 106),Z1346,Z1346⟩,⟨(R u121 Z2121 121),Z6456,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2916 57),Z7121,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R u121 (R u117 Z3136 117) 121),Z7343,(R u4 Z147 4)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z4706 u63 63) u127 127),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1519,(R Z5761 u106 106),Z1519,Z1519⟩,⟨Z2349,Z6746,Z2349,Z2349⟩⟩,⟨⟨Z328,Z3489,(R Z7483 u111 111),Z328⟩,⟨(R u68 Z1012 68),(R (R (R Z4902 u63 63) u78 78) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1729,Z6052,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6865,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z535,Z3725,Z7744,Z535⟩,⟨Z1161,Z5132,Z1161,Z1161⟩,⟨(R u104 Z1951 104),Z6286,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2737 117),(R Z7019 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z667,(R (R Z4011 u78 78) u106 106),Z667,Z667⟩,⟨Z1379,(R (R Z5430 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2161,Z6498,Z2161,Z2161⟩,⟨(R u121 Z2936 121),Z7148,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3317,(R Z7392 u111 111),(R u68 Z168 68)⟩,⟨Z885,(R (R Z4784 u78 78) u90 90),Z885,Z885⟩,⟨Z1564,(R (R Z5801 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2365,Z6774,Z2365,Z2365⟩⟩,⟨⟨(R u68 Z371 68),Z3538,Z7580,(R u68 Z371 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1803,Z6114,Z1803,Z1803⟩,⟨Z2611,Z6897,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z564 4),Z3763,Z7823,(R u4 Z564 4)⟩,⟨(R u32 Z1187 32),(R Z5201 u90 90),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2000 u40 40),Z6332,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u53 Z2759 53),Z7059,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z711,(R (R Z4120 u63 63) u127 127),Z711,Z711⟩,⟨Z1418,Z5525,Z1418,Z1418⟩,⟨Z2225,Z6544,Z2225,Z2225⟩,⟨(R u57 Z2952 57),Z7192,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 Z3040 121),Z7252,(R u65 Z24 65)⟩,⟨Z736,(R (R Z4368 u63 63) u127 127),Z736,Z736⟩,⟨Z1481,(R Z5663 u106 106),Z1481,Z1481⟩,⟨Z2274,(R Z6678 u111 111),Z2274,Z2274⟩⟩,⟨⟨(R u65 Z219 65),Z3385,Z7430,(R u65 Z219 65)⟩,⟨Z950,(R Z4843 u78 78),Z950,Z950⟩,⟨(R u64 (R u32 Z1616 32) 64),(R (R Z5862 u63 63) u127 127),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2412,(R Z6815 u111 111),Z2412,Z2412⟩⟩,⟨⟨Z436,Z3593,(R Z7664 u111 111),Z436⟩,⟨Z1114,(R Z5014 u106 106),Z1114,Z1114⟩,⟨(R u68 Z1860 68),Z6186,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2669,Z6933,Z2669,Z2669⟩⟩,⟨⟨Z621,Z3837,Z621,Z621⟩,⟨(R Z1282 u90 90),(R (R Z5317 u90 90) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6414,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7091,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3094,Z7297,(R u68 (R u65 Z62 65) 68)⟩,⟨Z762,(R (R (R Z4588 u63 63) u106 106) u127 127),Z762,Z762⟩,⟨Z1507,(R (R Z5701 u63 63) u127 127),Z1507,Z1507⟩,⟨Z2319,Z6732,Z2319,Z2319⟩⟩,⟨⟨(R Z280 u78 78),Z3455,Z7451,(R Z280 u78 78)⟩,⟨(R u4 Z982 4),(R Z4876 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1694 65),Z5998,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2491 104),Z6840,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨Z493,Z3684,Z7723,Z493⟩,⟨Z1134,(R (R Z5050 u63 63) u127 127),Z1134,Z1134⟩,⟨(R u117 Z1914 117),Z6248,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2707,Z6982,Z2707,Z2707⟩⟩,⟨⟨Z655,Z3877,Z655,Z655⟩,⟨Z1358,(R (R (R Z5389 u63 63) u90 90) u127 127),Z1358,Z1358⟩,⟨(R u121 Z2128 121),Z6464,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2921 57),Z7126,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3183,(R Z7350 u111 111),(R u4 Z156 4)⟩,⟨(R u1 Z814 1),(R (R Z4730 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5768 u106 106),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2353,Z6753,Z2353,Z2353⟩⟩,⟨⟨Z333,Z3496,Z7490,Z333⟩,⟨Z1023,(R Z4911 u106 106),Z1023,Z1023⟩,⟨Z1744,Z6066,Z1744,Z1744⟩,⟨Z2581,Z6876,Z2581,Z2581⟩⟩,⟨⟨Z543,Z3732,Z7759,Z543⟩,⟨Z1167,(R Z5154 u106 106),Z1167,Z1167⟩,⟨(R u104 Z1961 104),Z6304,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2741 117),Z7038,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z671,(R Z4028 u78 78),Z671,Z671⟩,⟨Z1388,(R Z5470 u106 106),Z1388,Z1388⟩,⟨Z2194,Z6508,Z2194,Z2194⟩,⟨(R u121 Z2940 121),(R Z7164 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3333,Z7400,(R u68 Z172 68)⟩,⟨Z894,(R (R Z4792 u78 78) u90 90),Z894,Z894⟩,⟨Z1590,(R (R Z5815 u63 63) u127 127),Z1590,Z1590⟩,⟨Z2376,Z6781,Z2376,Z2376⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3547,Z7601,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1076,(R Z4969 u106 106),Z1076,Z1076⟩,⟨Z1814,Z6125,Z1814,Z1814⟩,⟨Z2623,Z6904,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z580 68),Z3782,(R Z7849 u111 111),(R u68 Z580 68)⟩,⟨Z1211,(R (R Z5221 u63 63) u127 127),Z1211,Z1211⟩,⟨(R u104 Z2007 104),(R Z6340 u111 111),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2763 53),(R Z7065 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z715,(R (R Z4188 u63 63) u127 127),Z715,Z715⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R (R Z5550 u63 63) u106 106) u127 127),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2237 u111 111),(R Z6558 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2956 57),Z7197,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3061,Z7261,(R u65 Z28 65)⟩,⟨Z743,(R (R Z4509 u63 63) u127 127),Z743,Z743⟩,⟨Z1495,(R Z5670 u106 106),Z1495,Z1495⟩,⟨Z2285,Z6713,Z2285,Z2285⟩⟩,⟨⟨Z243,Z3415,Z7435,Z243⟩,⟨Z958,(R Z4851 u78 78),Z958,Z958⟩,⟨(R u32 Z1620 32),Z5956,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2424 u63 63),Z6824,(R Z2424 u63 63),(R Z2424 u63 63)⟩⟩,⟨⟨Z452,Z3613,Z7688,Z452⟩,⟨Z1118,(R (R (R Z5020 u63 63) u106 106) u127 127),Z1118,Z1118⟩,⟨Z1871,Z6198,Z1871,Z1871⟩,⟨Z2680,Z6937,Z2680,Z2680⟩⟩,⟨⟨Z640,Z3854,Z640,Z640⟩,⟨Z1302,(R Z5333 u90 90),Z1302,Z1302⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6430,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7107,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3101 u128 128),Z7303,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z774 32),(R (R Z4648 u63 63) u127 127),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1511 32),(R (R Z5724 u63 63) u127 127),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2330,Z6737,Z2330,Z2330⟩⟩,⟨⟨Z303,Z3467,Z7457,Z303⟩,⟨(R u4 Z989 4),(R Z4883 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1706,Z6016,Z1706,Z1706⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z6845 u111 111),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨Z517,Z3710,(R Z7730 u111 111),Z517⟩,⟨Z1143,(R Z5074 u90 90),Z1143,Z1143⟩,⟨Z1929,Z6254,Z1929,Z1929⟩,⟨(R u53 Z2721 53),(R Z6989 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z659,Z3951,Z659,Z659⟩,⟨Z1368,(R Z5398 u90 90),Z1368,Z1368⟩,⟨Z2147,Z6480,Z2147,Z2147⟩,⟨(R u57 Z2928 57),Z7133,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3205 u128 128),(R Z7359 u111 111),(R u68 Z160 68)⟩,⟨(R u65 Z845 65),(R Z4749 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z5778 u63 63) u106 106) u127 127),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2357,Z6760,Z2357,Z2357⟩⟩,⟨⟨(R u4 Z340 4),Z3503,Z7513,(R u4 Z340 4)⟩,⟨(R u53 Z1041 53),(R (R Z4936 u63 63) u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1763 u106 106),Z6082,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2601,Z6884,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z548 4),Z3738,Z7772,(R u4 Z548 4)⟩,⟨Z1176,(R (R Z5164 u63 63) u127 127),Z1176,Z1176⟩,⟨(R u104 Z1965 104),Z6310,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2745 117),Z7046,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z677,(R (R (R Z4048 u63 63) u78 78) u127 127),Z677,Z677⟩,⟨Z1392,Z5485,Z1392,Z1392⟩,⟨Z2199,Z6520,Z2199,Z2199⟩,⟨(R u121 Z2944 121),Z7177,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3351,(R Z7408 u111 111),(R u1 Z176 1)⟩,⟨Z913,(R Z4810 u78 78),Z913,Z913⟩,⟨(R Z1600 u96 96),Z5825,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2395 u106 106),Z6786,(R Z2395 u106 106),(R Z2395 u106 106)⟩⟩,⟨⟨(R u1 Z392 1),Z3566,Z7634,(R u1 Z392 1)⟩,⟨Z1093,(R (R Z4978 u63 63) u127 127),Z1093,Z1093⟩,⟨(R u4 Z1822 4),Z6134,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,Z6908,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z587 68),Z3787,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u120 Z1221 120),(R Z5270 u106 106),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2016,Z6358,Z2016,Z2016⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7071,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z719,(R (R Z4250 u63 63) u127 127),Z719,Z719⟩,⟨(R (R Z1446 u90 90) u96 96),Z5559,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z2241 u111 111),Z6582,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z2998 u90 90) u106 106),Z7204,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41608 ok41608)
