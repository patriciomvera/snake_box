import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s36095 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227913) (lf 1153049061109858372) (lf 90117)) (node (lf 55528357404707) (lf 1008918473160097797) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114325179) (lf 8265069185507607035956) (lf 17114325179) (lf 17114325179)) (node (lf 6510338129) (lf 1044959920468590648) (lf 6510338129) (lf 6510338129))) (node (node (lf 1812045835) (lf 3350935) (lf 1812045835) (lf 1812045835)) (node (lf 12550791339) (lf 1135033558861054054) (lf 12550791339) (lf 12550791339)) (node (lf 5973286981) (lf 8265123241897275113548) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738601) (lf 1153009474932572172) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (node (lf 3288702993) (lf 1135019264605519900) (lf 3288702993) (lf 3288702993)) (node (lf 1071971074416656582) (lf 1144034160576233562) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114718439) (lf 7231916391796985692180) (lf 17114718439) (lf 17114718439))) (node (node (lf 50031738707987) (lf 783720902088310828) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 8265123224305089069100) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068054) (lf 1022425977131155478) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523817079) (lf 1153029267752779812) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1204363) (lf 3293461) (lf 1204363) (lf 1204363)) (node (lf 8412490009117514285188) (lf 1008919575289135182) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441185969645944864) (lf 9371972909123995729972) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 140752589619360) (lf 140752723623998) (lf 140752589619360) (lf 140752589619360))) (node (node (lf 81000834017446539126980612) (lf 3211601) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 963864884028997660) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302231115) (lf 1144026463994839116) (lf 5302231115) (lf 5302231115)) (node (lf 909387) (lf 7305793435686459179020) (lf 909387) (lf 909387))) (node (node (lf 3556974613) (lf 3441023) (lf 3556974613) (lf 3556974613)) (node (lf 12148170915) (lf 1144031961552699420) (lf 12148170915) (lf 12148170915)) (node (lf 14027448525) (lf 9372081021903331885156) (lf 14027448525) (lf 14027448525)) (node (lf 17248886961) (lf 1153029266679037972) (lf 17248886961) (lf 17248886961))) (node (node (lf 15944730714125) (lf 810743599364210734) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124557991190806554) (lf 1144008871808794668) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1008925627905540248) (lf 1022425977399590938) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543862660726840) (lf 7674692308155511570480) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 188423) (lf 3359011) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 117656670634070) (lf 15503581351) (lf 15503581351)) (node (lf 125907840344261) (lf 8043744288718243676218) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 140752723771472) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9961593105863866925062) (lf 3473755) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8707709974640019669132) (lf 1035923578652311580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 9371972923417646891086) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056395) (lf 1153018271159943182) (lf 2056395) (lf 2056395))) (node (node (lf 1253527) (lf 112159112134684) (lf 1253527) (lf 1253527)) (node (lf 93091568025198314593222676) (lf 126451891093532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6107619411) (lf 1044959917515800588) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 1153018271965249562) (lf 679987) (lf 679987))) (node (node (lf 10805797015) (lf 1135002771930857479) (lf 10805797015) (lf 10805797015)) (node (lf 33539064504349) (lf 8043708253324154880046) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389402715) (lf 124805307940896) (lf 8389402715) (lf 8389402715)) (node (lf 9445872513900345131196) (lf 7010609525898806263864) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1253511) (lf 3457327) (lf 1253511) (lf 1253511)) (node (lf 15637749927) (lf 1026943869403299936) (lf 15637749927) (lf 15637749927)) (node (lf 127008023060679) (lf 9298194943326812946490) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 7231790286609372577804) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436088337) (lf 3408231) (lf 5436088337) (lf 5436088337)) (node (lf 105015240155279) (lf 927843783054671900) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062963875027697804) (lf 9298185951520720978006) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906676941) (lf 5903651739295679725588) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972959257) (lf 123154362794012) (lf 5972959257) (lf 5972959257)) (node (lf 12819308723) (lf 8264979109117012951084) (lf 12819308723) (lf 12819308723)) (node (lf 48934106488855) (lf 1022405086275698708) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056518695862450) (lf 1153024869437767712) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6509830169) (lf 927843786745823290) (lf 6509830169) (lf 6509830169)) (node (lf 103916332548268) (lf 9298194936729743179822) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389238813) (lf 1022431475763118118) (lf 8389238813) (lf 8389238813)) (node (lf 17249067261) (lf 7969885255928744820796) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 286731) (lf 3178765) (lf 972891875030270032) (lf 286731)) (node (lf 88255274414891845003001860) (lf 1035940073407561804) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 9298122882434240004148) (lf 17114325167) (lf 17114325167)) (node (lf 53332689952801) (lf 1022424880169648188) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11476770955) (lf 3473729) (lf 11476770955) (lf 11476770955)) (node (lf 6862972516324592599178) (lf 1144040758115811430) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047159881) (lf 9371927886321861476428) (lf 7047159881) (lf 7047159881)) (node (lf 128108608659625) (lf 7010555458514021908492) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (node (lf 11879702673) (lf 1008919572671741980) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074416623758) (lf 9298185957018279116896) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17114718383) (lf 7969822183543728963604) (lf 17114718383) (lf 17114718383))) (node (node (lf 10404369013426366930954) (lf 963864887183458348) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8120639513) (lf 9298140892434703007788) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 140752723296278) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 792724800190939174) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597587) (lf 3277079) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 113258624122958) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 7600977394952135344186) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 124807723860036) (lf 1859683) (lf 1859683))) (node (node (lf 112711552868493) (lf 3375445) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 1035922479140667420) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107553867) (lf 9298122896727891165262) (lf 6107553867) (lf 6107553867)) (node (lf 109412288176133264657432618) (lf 1153035863212032012) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 810731505810817156) (lf 94560953008133) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466515) (lf 119854821228572) (lf 1466515) (lf 1466515)) (node (lf 123709085573265) (lf 124805308178464) (lf 123709085573265) (lf 123709085573265)) (node (lf 1153052362330144944) (lf 140747421237268) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1946378253) (lf 963865986829303854) (lf 1946378253) (lf 1946378253)) (node (lf 105015911211163) (lf 8264952088618760306734) (lf 105015911211163) (lf 105015911211163)) (node (lf 123159866572952) (lf 1022407286104293408) (lf 123159866572952) (lf 123159866572952)) (node (lf 1007707) (lf 1153024870511509552) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1237127) (lf 3260709) (lf 1237127) (lf 1237127)) (node (lf 3288670247) (lf 1144031962157006934) (lf 3288670247) (lf 3288670247)) (node (lf 1026932878448541828) (lf 8412697184591615311930) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134705812644037) (lf 140752723837016) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 13892706443) (lf 3244383) (lf 13892706443) (lf 13892706443)) (node (lf 26941189316623) (lf 837768490630152220) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448781) (lf 9372081009808703979598) (lf 5436448781) (lf 5436448781)) (node (lf 1941613) (lf 855762000834707470) (lf 1941613) (lf 1941613))) (node (node (lf 14429642899) (lf 113258757996572) (lf 14429642899) (lf 14429642899)) (node (lf 134702859493557) (lf 139646433427484) (lf 134702859493557) (lf 134702859493557)) (node (lf 14698569923) (lf 1022407284896333838) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 846761398649716762) (lf 2007267) (lf 2007267))) (node (node (lf 12819112087) (lf 918833288956182580) (lf 12819112087) (lf 12819112087)) (node (lf 4094074925) (lf 8043744282121173909550) (lf 4094074925) (lf 4094074925)) (node (lf 745501) (lf 1022408385884373028) (lf 745501) (lf 745501)) (node (lf 2089087) (lf 7969876246530466807864) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1253509) (lf 3391797) (lf 1253509) (lf 1253509)) (node (lf 12416589993) (lf 1144037459580928096) (lf 12416589993) (lf 12416589993)) (node (lf 127008023109831) (lf 8043708269816829296716) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608413863) (lf 1153002877862707212) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456911) (lf 3342697) (lf 11879456911) (lf 11879456911)) (node (lf 131403384938639) (lf 1026922976333217820) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232238784583) (lf 1144031961552978006) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906480301) (lf 6789122476433113088020) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416393367) (lf 8053293061) (lf 12416393367) (lf 12416393367)) (node (lf 12416508055) (lf 8265060173910305767468) (lf 12416508055) (lf 12416508055)) (node (lf 103367511405016791359471638) (lf 1022420479438716948) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 991349) (lf 1153035864554209312) (lf 991349) (lf 991349))) (node (node (lf 15100813457) (lf 1008908580038639674) (lf 15100813457) (lf 15100813457)) (node (lf 1135011022429913260) (lf 7527109350565335220276) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825498701915) (lf 1022418282294476848) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304291885280) (lf 1153040264479834172) (lf 141304291885280) (lf 141304291885280))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 1135019264605519879) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228325409) (lf 981883682867068980) (lf 4228325409) (lf 4228325409)) (node (lf 53332287299617) (lf 124807186989116) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 13624270987) (lf 3162439) (lf 13624270987) (lf 13624270987)) (node (lf 33538124849165) (lf 139646903238776) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 9298167931624653324364) (lf 15638012103) (lf 15638012103)) (node (lf 15638241449) (lf 1153022669072302092) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1135020364117164060) (lf 1466419) (lf 1466419)) (node (lf 53331750412305) (lf 9371981940512506298464) (lf 53331750412305) (lf 53331750412305)) (node (lf 17248936145) (lf 7674692292762348781588) (lf 17248936145) (lf 17248936145))) (node (node (lf 14698111115) (lf 1026915281966759980) (lf 14698111115) (lf 14698111115)) (node (lf 101716906541208) (lf 9298167914032467279916) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526426882121) (lf 1022407285701640218) (lf 66526426882121) (lf 66526426882121)) (node (lf 2089207) (lf 1153025969352065062) (lf 2089207) (lf 2089207)))) (node (node (node (lf 172037) (lf 3195163) (lf 172037) (lf 172037)) (node (lf 10847144907794660253702) (lf 1144027564110495822) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13624729795) (lf 8412634134196832010298) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 1022431477910601798) (lf 1876195) (lf 1876195))) (node (node (lf 918828891447050372) (lf 3359063) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460010125) (lf 810743593928343580) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 981897976518230094) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 1153003977508569102) (lf 1941707) (lf 1941707))) (node (node (lf 98966248267908) (lf 95666437472284) (lf 98966248267908) (lf 98966248267908)) (node (lf 33538661834773) (lf 1035951066443415580) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085556881) (lf 1022405085738827788) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153051262549885104) (lf 1153018271696814102) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 2214830101) (lf 981880385338818606) (lf 2214830101) (lf 2214830101)) (node (lf 9224218816401005428890) (lf 9297996778346138517550) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825607806998102042) (lf 1022420480244023328) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056411) (lf 7969885249331675054128) (lf 2056411) (lf 2056411)))) (node (node (node (lf 204817) (lf 3227943) (lf 204817) (lf 204817)) (node (lf 3825541157) (lf 1035947769988956250) (lf 3825541157) (lf 3825541157)) (node (lf 47834057990211) (lf 9371927876426256826426) (lf 47834057990211) (lf 47834057990211)) (node (lf 9003074085041039229124) (lf 5903597691702104670220) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1140973581) (lf 3490145) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943850287122169870) (lf 981883680853491740) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082829) (lf 9298140915524447191126) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 1153035863346249742) (lf 8389501005) (lf 8389501005))) (node (node (lf 1677910037) (lf 117656804573212) (lf 1677910037) (lf 1677910037)) (node (lf 103915996881045) (lf 8264925065921484406828) (lf 103915996881045) (lf 103915996881045)) (node (lf 729157) (lf 1022425976594284558) (lf 729157) (lf 729157)) (node (lf 2023651) (lf 140747823890458) (lf 2023651) (lf 2023651))) (node (node (lf 12819062927) (lf 1008905281637974068) (lf 12819062927) (lf 12819062927)) (node (lf 8389107757) (lf 8486484154289517969454) (lf 8389107757) (lf 8389107757)) (node (lf 794701) (lf 1022424878559035428) (lf 794701) (lf 794701)) (node (lf 14093884496544902398014) (lf 7231979464182001549372) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1384593) (lf 3277113) (lf 1384593) (lf 1384593)) (node (lf 3154485291) (lf 125352379449351) (lf 3154485291) (lf 3154485291)) (node (lf 8486466157489772093574) (lf 9298086866831360507980) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870067985174806694) (lf 6936669403027247153164) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940557) (lf 3285391) (lf 14026940557) (lf 14026940557)) (node (lf 8781442908838841073806) (lf 1144016568389681180) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465414) (lf 1008926171352268890) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927727) (lf 8560009907512451268628) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877013) (lf 138546786828293) (lf 14563877013) (lf 14563877013)) (node (lf 12819161239) (lf 8043708252224643252268) (lf 12819161239) (lf 12819161239)) (node (lf 119311441748119) (lf 1022435872601735188) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 6936768495413189017636) (lf 8389566517) (lf 8389566517))) (node (node (lf 3422904355) (lf 1135009369000722437) (lf 3422904355) (lf 3422904355)) (node (lf 8523341883) (lf 9371783757939645825076) (lf 8523341883) (lf 8523341883)) (node (lf 52232909938767) (lf 1022431476434206768) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227907) (lf 972881979425620030) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 963883579015348302) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094042145) (lf 8486511179185817124916) (lf 4094042145) (lf 4094042145)) (node (lf 141302345441441) (lf 1022424880303865918) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1155085) (lf 3408207) (lf 1155085) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 783720896249823260) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564335817) (lf 9371972922318135263308) (lf 14564335817) (lf 14564335817)) (node (lf 1007725) (lf 846753702068322316) (lf 1007725) (lf 1007725))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 1026938369496236060) (lf 3959840787) (lf 3959840787)) (node (lf 12396644407632502292496) (lf 9298194966416557129828) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17248919761) (lf 7969849205141493235732) (lf 17248919761) (lf 17248919761))) (node (node (lf 18143888236565) (lf 94566926450732) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124558541550665770) (lf 9371972904725949218860) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048137830297584074776) (lf 1022420479841370138) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66527500640313) (lf 1153022671488221232) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1220741) (lf 3211553) (lf 1220741) (lf 1220741)) (node (lf 15503532199) (lf 1008923973335646294) (lf 15503532199) (lf 15503532199)) (node (lf 6778593349) (lf 9371864826031473524794) (lf 6778593349) (lf 6778593349)) (node (lf 1876069) (lf 140752723689542) (lf 1876069) (lf 1876069))) (node (node (lf 43433863536651) (lf 3277145) (lf 43433863536651) (lf 43433863536651)) (node (lf 6936768500368374268044) (lf 963865983540641820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698504387) (lf 1008919574282502222) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 1153012773601722382) (lf 1958091) (lf 1958091))) (node (node (lf 1252047977019793414) (lf 98965106622492) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 33538661720085) (lf 1035953265466703900) (lf 33538661720085) (lf 33538661720085)) (node (lf 8265082710607389065360) (lf 1022418279878557708) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974947) (lf 1153009475872096282) (lf 974947) (lf 974947))) (node (node (lf 33537050976269) (lf 1035923580733145134) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094124077) (lf 918829989548884014) (lf 4094124077) (lf 4094124077)) (node (lf 1126020317460381850) (lf 1022431475360464928) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224719037) (lf 972874282844225584) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 598041) (lf 3391789) (lf 598041) (lf 598041)) (node (lf 7046897705) (lf 1135026961187028999) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 9298167921729048674362) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 3424613) (lf 2214731789) (lf 2214731789)) (node (lf 97318524510351) (lf 98964099989532) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 1008923972329013334) (lf 130305886822541) (lf 130305886822541)) (node (lf 2072813) (lf 5903633724897170210836) (lf 2072813) (lf 2072813))) (node (node (lf 2214797333) (lf 119855827861532) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759956) (lf 8043591158634331406380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308436063285182484) (lf 140752723230734) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2056403) (lf 1153018272367902752) (lf 2056403) (lf 2056403))) (node (node (lf 104464343285902) (lf 98964099989511) (lf 104464343285902) (lf 104464343285902)) (node (lf 103916399665325) (lf 9298167915131978907694) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389402653) (lf 1044959919126413348) (lf 8389402653) (lf 8389402653)) (node (lf 9445881521099734106302) (lf 8560145037491505184828) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1646761) (lf 3440955) (lf 1646761) (lf 1646761)) (node (lf 11611234467) (lf 1144039658134208519) (lf 11611234467) (lf 11611234467)) (node (lf 5436416071) (lf 8486466156383682871372) (lf 5436416071) (lf 5436416071)) (node (lf 57731273498665) (lf 6789122472035066576908) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7674638256168252850316) (lf 3424627) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1450033) (lf 1008918473160097820) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 9371972930014716657754) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958119) (lf 1153011674492731412) (lf 1958119) (lf 1958119))) (node (node (lf 1269787) (lf 139646432673797) (lf 1269787) (lf 1269787)) (node (lf 1107989974287270038) (lf 8412679162496524402732) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 118211661586583) (lf 1022405086409916438) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 1153022670682914852) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013838499) (lf 1144016568860000314) (lf 12013838499) (lf 12013838499)) (node (lf 1564859) (lf 8412634130898297126964) (lf 1564859) (lf 1564859)) (node (lf 12913153249393756520526) (lf 1022420481854636088) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3547567) (lf 1153035866970128452) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3260681) (lf 1153035867104346182) (lf 90119)) (node (lf 55528894308389) (lf 1008918475643289676) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564847) (lf 9298086853637220974644) (lf 1564847) (lf 1564847)) (node (lf 6510338081) (lf 140752723574840) (lf 6510338081) (lf 6510338081))) (node (node (lf 1812062219) (lf 3375425) (lf 1812062219) (lf 1812062219)) (node (lf 11745452171) (lf 1135033558256893959) (lf 11745452171) (lf 11745452171)) (node (lf 7047028805) (lf 8486484170782192386124) (lf 7047028805) (lf 7047028805)) (node (lf 13282128667113555558440) (lf 1153011673955860492) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3422740499) (lf 3424633) (lf 3422740499) (lf 3422740499)) (node (lf 11215841098488869093392) (lf 1144026463994478620) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 936862535504150670) (lf 9372081016405773746266) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040911055) (lf 1153018271562596372) (lf 16040911055) (lf 16040911055))) (node (node (lf 50031738707979) (lf 810742499852582956) (lf 50031738707979) (lf 50031738707979)) (node (lf 3825639449) (lf 8412697176895033917484) (lf 3825639449) (lf 3825639449)) (node (lf 9076770979996205891734) (lf 1022435872735952918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 1153040262869221412) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335435) (lf 3162391) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 1026933973664432206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441185969377509408) (lf 9371981916323250487348) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 140752589553824) (lf 1022425980218163268) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 81000834017453136398098436) (lf 3244369) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 95119232770189) (lf 981879282806915100) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996995) (lf 9372081008709192351820) (lf 5167996995) (lf 5167996995)) (node (lf 909355) (lf 882782499087351820) (lf 909355) (lf 909355))) (node (node (lf 3557007381) (lf 3473791) (lf 3557007381) (lf 3557007381)) (node (lf 12148170899) (lf 1008926169741606940) (lf 12148170899) (lf 12148170899)) (node (lf 114912858316945) (lf 1144040757646000230) (lf 114912858316945) (lf 114912858316945)) (node (lf 15638077617) (lf 1153035863748902932) (lf 15638077617) (lf 15638077617))) (node (node (lf 33537051025429) (lf 837765197128482862) (lf 33537051025429) (lf 33537051025429)) (node (lf 105016045559979) (lf 9372080991117006307372) (lf 105016045559979) (lf 105016045559979)) (node (lf 123159866687640) (lf 1022435873004388378) (lf 123159866687640) (lf 123159866687640)) (node (lf 13872496542763149099064) (lf 7969840213335401267248) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 319495) (lf 3424547) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 1135024762163740677) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 918844288368394372) (lf 8265105217603160948794) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678058756990325784612) (lf 124809066037336) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 96216999387275) (lf 3490139) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488437388) (lf 95665565057052) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5167996941) (lf 9298194954321929224270) (lf 5167996941) (lf 5167996941)) (node (lf 2056363) (lf 1153022669206519822) (lf 2056363) (lf 2056363))) (node (node (lf 14429659287) (lf 112155286536199) (lf 14429659287) (lf 14429659287)) (node (lf 101716973740197) (lf 1135033558256893980) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698602707) (lf 1022398488803180558) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 6936804518712649908250) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805797007) (lf 1135002772669693998) (lf 10805797007) (lf 10805797007)) (node (lf 68723570860085) (lf 8265069182209072152622) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510305309) (lf 1044959918857977888) (lf 6510305309) (lf 6510305309)) (node (lf 1153060609606975676) (lf 7969840217733447778360) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1384583) (lf 3309873) (lf 1384583) (lf 1384583)) (node (lf 11879653541) (lf 1035951068523839584) (lf 11879653541) (lf 11879653541)) (node (lf 118211393151171) (lf 1135009369001230394) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563297027211302) (lf 7674512144379207122956) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5436219409) (lf 3424615) (lf 5436219409) (lf 5436219409)) (node (lf 131403519221903) (lf 963872580610506780) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062962225558880396) (lf 9371972927815693402198) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676909) (lf 6936669407425293664276) (lf 15906676909) (lf 15906676909))) (node (node (lf 5973155865) (lf 125353251864604) (lf 5973155865) (lf 5973155865)) (node (lf 12819308711) (lf 8412553061706957799468) (lf 12819308711) (lf 12819308711)) (node (lf 52232641372183) (lf 1022407285298987028) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 7969849211738563002400) (lf 2007157) (lf 2007157))) (node (node (lf 6509830161) (lf 927843786880041018) (lf 6509830161) (lf 6509830161)) (node (lf 1135011022429913260) (lf 9371981913024715604014) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12839492374438240419868) (lf 1022435873809694758) (lf 12839492374438240419868) (lf 12839492374438240419868)) (node (lf 141304359002337) (lf 1153030368875036732) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 548875) (lf 3195149) (lf 140751447769168) (lf 548875)) (node (lf 88255274414894044227608580) (lf 112159112495180) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228358193) (lf 8265123228703135580212) (lf 4228358193) (lf 4228358193)) (node (lf 6510288977) (lf 1022431477239513148) (lf 6510288977) (lf 6510288977))) (node (node (lf 13624254603) (lf 3522881) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 1144040757645852679) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 8412724216084984234060) (lf 13490512069) (lf 13490512069)) (node (lf 15638257865) (lf 7231916387398939181068) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 11879686313) (lf 1026933971449659420) (lf 11879686313) (lf 11879686313)) (node (lf 1071970524325265550) (lf 9371972933313251541088) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040714415) (lf 1153022669609173012) (lf 16040714415) (lf 16040714415))) (node (node (lf 12550627475) (lf 981879285692973100) (lf 12550627475) (lf 12550627475)) (node (lf 11511308765289616048152) (lf 9371927868729675431980) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510288983) (lf 140754333909014) (lf 6510288983) (lf 6510288983)) (node (lf 7986798679) (lf 1153018272770555942) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597603) (lf 3293463) (lf 1597603) (lf 1597603)) (node (lf 10846892702916925472774) (lf 1135020364721520718) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13356277955) (lf 7896125300132025040954) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 1044959921273897028) (lf 827491) (lf 827491))) (node (node (lf 774698310208405636) (lf 3391829) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511117) (lf 94566053412892) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893214411) (lf 9371909873022863589454) (lf 13893214411) (lf 13893214411)) (node (lf 1958125) (lf 140746884366348) (lf 1958125) (lf 1958125))) (node (node (lf 83572884127876) (lf 94566925828124) (lf 83572884127876) (lf 83572884127876)) (node (lf 12550824099) (lf 1135026961187029020) (lf 12550824099) (lf 12550824099)) (node (lf 14027448465) (lf 1022398488668962828) (lf 14027448465) (lf 14027448465)) (node (lf 1071986469257216176) (lf 6936669408524805292054) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 4093878299) (lf 981880382318559237) (lf 4093878299) (lf 4093878299)) (node (lf 9224227824150620029098) (lf 7600896323561772761134) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 1022408385615937568) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 855780692532379696) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1368199) (lf 3309861) (lf 1368199) (lf 1368199)) (node (lf 3825541159) (lf 1008926172224684122) (lf 3825541159) (lf 3825541159)) (node (lf 1026932878649892996) (lf 8486484160886587736122) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 134705812644005) (lf 17181925470) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13892968591) (lf 3277151) (lf 13892968591) (lf 13892968591)) (node (lf 34637904994319) (lf 918833285130780700) (lf 34637904994319) (lf 34637904994319)) (node (lf 5167947789) (lf 8265123247394833252438) (lf 5167947789) (lf 5167947789)) (node (lf 8389501029) (lf 1153025967741452302) (lf 8389501029) (lf 8389501029))) (node (node (lf 14429642899) (lf 117653515763717) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 1144052852273938460) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569875) (lf 1022408384407977998) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 1153024869035114522) (lf 2007251) (lf 2007251))) (node (node (lf 12819112079) (lf 927840488210939956) (lf 12819112079) (lf 12819112079)) (node (lf 4094074909) (lf 8265105211006091182126) (lf 4094074909) (lf 4094074909)) (node (lf 8389353549) (lf 1022413883442593828) (lf 8389353549) (lf 8389353549)) (node (lf 69826975227999) (lf 1153029269094957112) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1384581) (lf 3424565) (lf 1384581) (lf 1384581)) (node (lf 15637815465) (lf 1144037459715145824) (lf 15637815465) (lf 15637815465)) (node (lf 7896134315035445444742) (lf 8265069198701746569292) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143297191) (lf 5903633720499123699724) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940559) (lf 3359083) (lf 14026940559) (lf 14026940559)) (node (lf 131404458745999) (lf 1035930175722176540) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523106831) (lf 9372081014206750490710) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 6936696429023057936404) (lf 1957999) (lf 1957999))) (node (node (lf 14563877015) (lf 8926461980) (lf 14563877015) (lf 14563877015)) (node (lf 16577405095) (lf 8412634126500250615852) (lf 16577405095) (lf 16577405095)) (node (lf 103367511432038939215052822) (lf 1022424877485293588) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121131061) (lf 972865486751203360) (lf 8121131061) (lf 8121131061))) (node (node (lf 123156108083344) (lf 1008908580172857402) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150149804) (lf 8043618184630142189620) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332690001999) (lf 1022420481317765168) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162371) (lf 140750105591868) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 1135019265344110668) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228259873) (lf 9298140896832749518900) (lf 4228259873) (lf 4228259873)) (node (lf 12986944728738332016672) (lf 1044959920737026108) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 11476885643) (lf 3211591) (lf 11476885643) (lf 11476885643)) (node (lf 90671650296583557193433100) (lf 139646433427463) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027399365) (lf 9371954907919625748556) (lf 14027399365) (lf 14027399365)) (node (lf 1049465172316979368) (lf 7010609501709550452748) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 1144027563506122780) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632502292552) (lf 1135030259722158176) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 17248936113) (lf 7969840197942238478356) (lf 17248936113) (lf 17248936113))) (node (node (lf 14698373275) (lf 1026915279751708679) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 9371954890327439704108) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 1022408385213284378) (lf 8120967257) (lf 8120967257)) (node (lf 16577781975) (lf 140748629196838) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 303109) (lf 3244315) (lf 303109) (lf 303109)) (node (lf 11342766243) (lf 981902375437156438) (lf 11342766243) (lf 11342766243)) (node (lf 14161600707) (lf 8486421110491804434490) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 1022435875957178438) (lf 1892579) (lf 1892579))) (node (node (lf 918828891648401540) (lf 3424599) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304812884133) (lf 837765192095219740) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893198019) (lf 9298140911126400680014) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 6936669404126758780942) (lf 1941675) (lf 1941675))) (node (node (lf 1237015) (lf 95660598853639) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 123153356161052) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027432081) (lf 1022407284762116108) (lf 14027432081) (lf 14027432081)) (node (lf 974965) (lf 1153022669743390742) (lf 974965) (lf 974965))) (node (node (lf 33537319477261) (lf 1008901982968873006) (lf 33537319477261) (lf 33537319477261)) (node (lf 9224227823600260169882) (lf 7600977388355065577518) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 137453652033738) (lf 1130506871300915232) (lf 137453652033738) (lf 137453652033738)) (node (lf 2056379) (lf 1153030368069730352) (lf 2056379) (lf 2056379)))) (node (node (node (lf 335889) (lf 3260711) (lf 335889) (lf 335889)) (node (lf 7046766629) (lf 119855693889626) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 8412724206189379584058) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229092) (lf 6936615359831718608908) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2214731791) (lf 3514795) (lf 2214731791) (lf 2214731791)) (node (lf 91277957943850287122137102) (lf 1008905279020367900) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 112713566560397) (lf 9371927891819419615318) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389500973) (lf 1153040261392826382) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214797335) (lf 119852807454725) (lf 2214797335) (lf 2214797335)) (node (lf 134702322458773) (lf 8412499018511429255212) (lf 134702322458773) (lf 134702322458773)) (node (lf 729109) (lf 1022431474152505358) (lf 729109) (lf 729109)) (node (lf 2023635) (lf 1153011675298037792) (lf 2023635) (lf 2023635))) (node (node (lf 12819030159) (lf 1026919680013271092) (lf 12819030159) (lf 12819030159)) (node (lf 8389107741) (lf 9298140893534214635566) (lf 8389107741) (lf 8389107741)) (node (lf 1024097) (lf 1022425978070679588) (lf 1024097) (lf 1024097)) (node (lf 14093884496544365527102) (lf 7674701321951836094524) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1646737) (lf 3309881) (lf 1646737) (lf 1646737)) (node (lf 3959791659) (lf 1135032459349426276) (lf 3959791659) (lf 3959791659)) (node (lf 8486466157489704943750) (lf 9371873843126332932172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 1153006176397639692) (lf 1908841) (lf 1908841))) (node (node (lf 11879587985) (lf 3482023) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651726) (lf 927853678659469340) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465358) (lf 9298167939321234718810) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 1153009475469443092) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416458905) (lf 138547391594524) (lf 12416458905) (lf 12416458905)) (node (lf 16577257623) (lf 8412643133699505373228) (lf 16577257623) (lf 16577257623)) (node (lf 135804250415303) (lf 1044959918052671508) (lf 135804250415303) (lf 135804250415303)) (node (lf 958565) (lf 7010555471708161441828) (lf 958565) (lf 958565))) (node (node (lf 87650737709102135901454371) (lf 1135009369605242938) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8523341871) (lf 7896125296833490157620) (lf 8523341871) (lf 8523341871)) (node (lf 69825364451415) (lf 1044959919931719728) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260675) (lf 1153040264614051902) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 1138823) (lf 1138823)) (node (lf 125906229469349) (lf 981897977390645326) (lf 125906229469349) (lf 125906229469349)) (node (lf 3825606689) (lf 1008905280631341108) (lf 3825606689) (lf 3825606689)) (node (lf 141302345375905) (lf 1022435875420307518) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 42334217805837) (lf 3440975) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307602444) (lf 810742494416699420) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638077641) (lf 9298194953222417596492) (lf 15638077641) (lf 15638077641)) (node (lf 893003) (lf 1153024868095590412) (lf 893003) (lf 893003))) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 11289668610479358230546) (lf 1035945568885194780) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 12396644407632502259728) (lf 9371981942711529554020) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17248919729) (lf 855765299369590804) (lf 17248919729) (lf 17248919729))) (node (node (lf 18143888236557) (lf 1135001673023848492) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550665754) (lf 9298194935630231552044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622509769) (lf 1130506870898262042) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543863466164312) (lf 7010609521500759752752) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1351813) (lf 3244321) (lf 1351813) (lf 1351813)) (node (lf 11745419427) (lf 1026938371710943318) (lf 11745419427) (lf 11745419427)) (node (lf 6778626117) (lf 8043708259921224646714) (lf 6778626117) (lf 6778626117)) (node (lf 57731139018789) (lf 1022435876628267088) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9961448974183116652550) (lf 3359067) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709976289488486564) (lf 981880382318559260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504331) (lf 9371954909019137376334) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 6936768483318561112078) (lf 1958059) (lf 1958059))) (node (node (lf 1252047976952643590) (lf 102263507337244) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 93091568025198314593337380) (lf 125352379449372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 1022420478901846028) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 6936723453919357091866) (lf 974931) (lf 974931))) (node (node (lf 1946329101) (lf 95666438078510) (lf 1946329101) (lf 1946329101)) (node (lf 4094124061) (lf 9298077843139431333934) (lf 4094124061) (lf 4094124061)) (node (lf 1126020317460381850) (lf 972865487086747680) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224653501) (lf 1153040263674527792) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 598057) (lf 3440941) (lf 598057) (lf 598057)) (node (lf 11342766245) (lf 1135026961925505114) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768226848774) (lf 9371954898024021098554) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65427989127207) (lf 6493920523659648335884) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 3288473613) (lf 3457381) (lf 3288473613) (lf 3288473613)) (node (lf 105015240155303) (lf 1135006070465789980) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062963875027697860) (lf 9298167937122211463254) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941709) (lf 6789077440436839301140) (lf 1941709) (lf 1941709))) (node (node (lf 3825410069) (lf 123151744991237) (lf 3825410069) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 8264952087519248678956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 140754333843470) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 1153022670414479392) (lf 1859795) (lf 1859795))) (node (node (lf 104463940632718) (lf 1135006071070359604) (lf 104463940632718) (lf 104463940632718)) (node (lf 139100906021045) (lf 9371954891426951331886) (lf 139100906021045) (lf 139100906021045)) (node (lf 1024077) (lf 140752723410980) (lf 1024077) (lf 1024077)) (node (lf 1153061709118619838) (lf 1153025970828460092) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 7379454317793767374980) (lf 3473723) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 1144039658738401380) (lf 12550774955) (lf 12550774955)) (node (lf 5973286983) (lf 963882478497087564) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755017) (lf 6936696424625011425292) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1204243) (lf 3539315) (lf 1204243) (lf 1204243)) (node (lf 3288719405) (lf 1026932871938015260) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967695) (lf 9298194960918998990938) (lf 131405666967695) (lf 131405666967695)) (node (lf 2089199) (lf 6936723450620822208532) (lf 2089199) (lf 2089199))) (node (node (lf 32437539397651) (lf 139646903238684) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107986675349635222) (lf 963864886311043116) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804116066455) (lf 1022407285433204758) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 7969840206738331500580) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476983971) (lf 927853682350473292) (lf 11476983971) (lf 11476983971)) (node (lf 17114325179) (lf 8486421107193269551156) (lf 17114325179) (lf 17114325179)) (node (lf 12913288357932669026382) (lf 1022424879901212728) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3383707) (lf 972885277960503364) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155655) (lf 3293449) (lf 8560262136579375169606) (lf 155655)) (node (lf 55528894341157) (lf 1008918473160097799) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 8043744285419708792884) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018385) (lf 140754334187576) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9597722763) (lf 3408193) (lf 9597722763) (lf 9597722763)) (node (lf 12550758563) (lf 1135033558995271782) (lf 12550758563) (lf 12550758563)) (node (lf 5973352521) (lf 981896877006602316) (lf 5973352521) (lf 5973352521)) (node (lf 13282196222757233557544) (lf 6789194529629104635916) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 3422773267) (lf 3449251) (lf 3422773267) (lf 3422773267)) (node (lf 11879702701) (lf 963883575726948380) (lf 11879702701) (lf 11879702701)) (node (lf 8781587041621250719886) (lf 8486529217773582450784) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040911023) (lf 6936804515414115024916) (lf 16040911023) (lf 16040911023))) (node (node (lf 10404368996933625331722) (lf 837764097616855084) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 8120639541) (lf 8486484153190006341676) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270018969750) (lf 124804636852246) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121147479) (lf 140748494979108) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597579) (lf 3211543) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1035941172919189582) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441184869865881632) (lf 1144013269855305780) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1153045214162190496) (lf 1022431477776384068) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 95117487743115) (lf 3260753) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460059277) (lf 1008900880973791260) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107537483) (lf 8043744299713359953998) (lf 6107537483) (lf 6107537483)) (node (lf 811051) (lf 1153029266142167052) (lf 811051) (lf 811051))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1532083) (lf 1026940568519524380) (lf 1532083) (lf 1532083)) (node (lf 14027448521) (lf 9372081023002843512934) (lf 14027448521) (lf 14027448521)) (node (lf 17248690353) (lf 972858889681436692) (lf 17248690353) (lf 17248690353))) (node (node (lf 1946378261) (lf 918829990421299246) (lf 1946378261) (lf 1946378261)) (node (lf 105016045559963) (lf 7527082325669036064814) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311374549144) (lf 124804905287706) (lf 119311374549144) (lf 119311374549144)) (node (lf 1024123) (lf 846773493277622320) (lf 1024123) (lf 1024123)))) (node (node (node (lf 581639) (lf 3178789) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 1135024762768031830) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 9298122885732774887482) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076771388835266596) (lf 1044959922616074328) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13892722831) (lf 3539291) (lf 13892722831) (lf 13892722831)) (node (lf 1433647) (lf 1135002771930857500) (lf 1433647) (lf 1433647)) (node (lf 5436448837) (lf 1135020364117508174) (lf 5436448837) (lf 5436448837)) (node (lf 1663147) (lf 7674692289463813898254) (lf 1663147) (lf 1663147))) (node (node (lf 14429659287) (lf 112159246352412) (lf 14429659287) (lf 14429659287)) (node (lf 103916265447589) (lf 1144040757645852700) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134467) (lf 1022399588314824718) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 1153022670011826202) (lf 2023669) (lf 2023669))) (node (node (lf 12819112091) (lf 1144009971790233646) (lf 12819112091) (lf 12819112091)) (node (lf 33539064438813) (lf 8486430111093989425198) (lf 33539064438813) (lf 33539064438813)) (node (lf 745549) (lf 140752723378208) (lf 745549) (lf 745549)) (node (lf 1153060609606910140) (lf 1153024871048380472) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1646727) (lf 3309875) (lf 1646727) (lf 1646727)) (node (lf 12416524453) (lf 123154228772960) (lf 12416524453) (lf 12416524453)) (node (lf 127007486173379) (lf 1144016568390189114) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288199) (lf 666609716973174796) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9731956877) (lf 3457383) (lf 9731956877) (lf 9731956877)) (node (lf 96218744414351) (lf 981886979388424220) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062963875027648652) (lf 9298194958719975735382) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980484301) (lf 1153006176934510612) (lf 16980484301) (lf 16980484301))) (node (node (lf 10268893333) (lf 125353386082332) (lf 10268893333) (lf 10268893333)) (node (lf 12819308695) (lf 9297996777246626889772) (lf 12819308695) (lf 12819308695)) (node (lf 103367511432038939215151174) (lf 1022413882368851988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389599349) (lf 7969930276531855818784) (lf 8389599349) (lf 8389599349))) (node (node (lf 10625756950164750401552) (lf 963872583764852794) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 138551150198964) (lf 1135002771931463726) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332690034775) (lf 1044959919260631078) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249067233) (lf 1153035866433257532) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 140751984640088) (lf 286739)) (node (lf 95119098552483) (lf 1135019264605519877) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228358177) (lf 8412697181293080428596) (lf 4228358177) (lf 4228358177)) (node (lf 6510288929) (lf 972880880249536572) (lf 6510288929) (lf 6510288929))) (node (node (lf 10403045515) (lf 3547567) (lf 10403045515) (lf 10403045515)) (node (lf 26941055131661) (lf 138547391594616) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399367) (lf 8486511192379956658252) (lf 14027399367) (lf 14027399367)) (node (lf 15638257833) (lf 1153018271025725452) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 1035941170838618140) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 1035951067651424352) (lf 1712209) (lf 1712209)) (node (lf 17248936169) (lf 7010609506107596963860) (lf 17248936169) (lf 17248936169))) (node (node (lf 14698111123) (lf 1008900883457245228) (lf 14698111123) (lf 14698111123)) (node (lf 12416622761) (lf 8412724198492798189612) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 1022405086678351898) (lf 8120901719) (lf 8120901719)) (node (lf 17114783975) (lf 1153024869840420902) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 1135020364855738446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713411) (lf 8043699252721969889338) (lf 13624713411) (lf 13624713411)) (node (lf 843875) (lf 140752723673156) (lf 843875) (lf 843875))) (node (node (lf 918813498284261508) (lf 3424597) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304812916909) (lf 1135001672419213340) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980291) (lf 8265123242996786741326) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 6936642382528994508814) (lf 1941731) (lf 1941731))) (node (node (lf 810731505810817156) (lf 94567060045852) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824083) (lf 1144034160575987740) (lf 12550824083) (lf 12550824083)) (node (lf 14027432137) (lf 1022399588180606988) (lf 14027432137) (lf 14027432137)) (node (lf 1153052362329948336) (lf 6789122477532624715798) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 18143888187405) (lf 981880385204600878) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029082) (lf 8043618181331607306286) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087579) (lf 1022413883174158368) (lf 6376087579) (lf 6376087579)) (node (lf 2072827) (lf 1153025970023153712) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1630343) (lf 3162407) (lf 1630343) (lf 1630343)) (node (lf 7046766631) (lf 1008926172358901850) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 981886981401952314) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 140753059471464) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7600842263877932630150) (lf 3318163) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637770711055) (lf 927840484519739420) (lf 34637770711055) (lf 34637770711055)) (node (lf 7315496973) (lf 8486484176279750525014) (lf 7315496973) (lf 7315496973)) (node (lf 7315693645) (lf 1153029266276384782) (lf 7315693645) (lf 7315693645))) (node (node (lf 1761431) (lf 117656670355484) (lf 1761431) (lf 1761431)) (node (lf 134702591025317) (lf 7600842279266732589100) (lf 134702591025317) (lf 134702591025317)) (node (lf 981902380672499858) (lf 1022420479036063758) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007219) (lf 1153025968546758682) (lf 2007219) (lf 2007219))) (node (node (lf 10403111055) (lf 981883683739484212) (lf 10403111055) (lf 10403111055)) (node (lf 8389107765) (lf 9298122879135705120814) (lf 8389107765) (lf 8389107765)) (node (lf 6107537437) (lf 1022418281489170468) (lf 6107537437) (lf 6107537437)) (node (lf 14093884496544902529118) (lf 972878680890736696) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1646725) (lf 3473717) (lf 1646725) (lf 1646725)) (node (lf 15637881001) (lf 1035953267547095140) (lf 15637881001) (lf 15637881001)) (node (lf 8486430125394151096454) (lf 8486430127586663841868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 6936651388628737638412) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715085) (lf 3391851) (lf 10805715085) (lf 10805715085)) (node (lf 7010555477762724118670) (lf 102262634922012) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784527) (lf 8412724223781565628506) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735143) (lf 7674566191972782178324) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780629) (lf 8053293063) (lf 10805780629) (lf 10805780629)) (node (lf 16577405079) (lf 8486421102795223040044) (lf 16577405079) (lf 16577405079)) (node (lf 103367511432038389123694614) (lf 1022425976996937748) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566565) (lf 1153040262600785952) (lf 8389566565) (lf 8389566565))) (node (node (lf 1335331) (lf 1026922978548154426) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 8264979113515059462196) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 1130506872374657072) (lf 69825498701911) (lf 69825498701911)) (node (lf 3187075) (lf 1153049060572987452) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 1144026464464650316) (lf 125906229436579) (lf 125906229436579)) (node (lf 4094107697) (lf 9371927873127721943092) (lf 4094107697) (lf 4094107697)) (node (lf 141302345441489) (lf 140752723607612) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13624369291) (lf 3260743) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238059478307651620) (lf 1144052852743716988) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270277) (lf 1026932873280389196) (lf 14564270277) (lf 14564270277)) (node (lf 909421) (lf 7674692288364302270476) (lf 909421) (lf 909421))) (node (node (lf 12013756563) (lf 3441021) (lf 12013756563) (lf 12013756563)) (node (lf 3557187603) (lf 981902372551442460) (lf 3557187603) (lf 3557187603)) (node (lf 101553310987325458780586000) (lf 1144037459111116896) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040730801) (lf 846758100114833428) (lf 16040730801) (lf 16040730801))) (node (node (lf 120409073868939) (lf 1026915282100977708) (lf 120409073868939) (lf 120409073868939)) (node (lf 33539064487963) (lf 1026915281094344748) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901705) (lf 1022413882771505178) (lf 8120901705) (lf 8120901705)) (node (lf 2023655) (lf 6936804530807277813808) (lf 2023655) (lf 2023655)))) (node (node (node (lf 565253) (lf 3277083) (lf 565253) (lf 565253)) (node (lf 11745435815) (lf 981902375571374166) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 918836586618650682) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 124807858077766) (lf 1859779) (lf 1859779))) (node (node (lf 1171471) (lf 3473751) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 918829986595848220) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698537163) (lf 9371927887421373104206) (lf 14698537163) (lf 14698537163)) (node (lf 1958115) (lf 1153011674090078222) (lf 1958115) (lf 1958115))) (node (node (lf 1252013892092182534) (lf 95666571690012) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 33538930286613) (lf 1135030259721961500) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101206729) (lf 792710506875322380) (lf 15101206729) (lf 15101206729)) (node (lf 958547) (lf 1153024868766679062) (lf 958547) (lf 958547))) (node (node (lf 2214830093) (lf 1008901983103090734) (lf 2214830093) (lf 2214830093)) (node (lf 1548349) (lf 8043699246124900122670) (lf 1548349) (lf 1548349)) (node (lf 137453652033690) (lf 1022424878290599968) (lf 137453652033690) (lf 137453652033690)) (node (lf 2072701) (lf 7969930285327948841008) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598033) (lf 3309863) (lf 598033) (lf 598033)) (node (lf 3825606697) (lf 1135026961187028997) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 8486511182484352008250) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8707908163813707907236) (lf 5682263784414951669772) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3288473615) (lf 3375461) (lf 3288473615) (lf 3288473615)) (node (lf 91277957943849737030778894) (lf 1026919677798285340) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912724033677) (lf 8412724221582542372950) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 140747018584078) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825410071) (lf 119855693643804) (lf 3825410071) (lf 3825410071)) (node (lf 6936804533563976614036) (lf 8486285994806401679404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973254165) (lf 1022435872199081998) (lf 5973254165) (lf 5973254165)) (node (lf 2023603) (lf 6936768493214165762080) (lf 2023603) (lf 2023603))) (node (node (lf 87971266216078) (lf 1035926879268028468) (lf 87971266216078) (lf 87971266216078)) (node (lf 33538661785629) (lf 9371927869829187059758) (lf 33538661785629) (lf 33538661785629)) (node (lf 794653) (lf 1022431475628900388) (lf 794653) (lf 794653)) (node (lf 115457101795695841518534718) (lf 7969849227131725791292) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1384601) (lf 3359035) (lf 1384601) (lf 1384601)) (node (lf 3959808043) (lf 1144039658134208517) (lf 3959808043) (lf 3959808043)) (node (lf 1646665) (lf 8043744298613848326220) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 6125039685380314759180) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14027071633) (lf 3359091) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715618958) (lf 963882476215304220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644899552838074382) (lf 9371954915616207143002) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735087) (lf 6789140490831622602772) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563942553) (lf 138546786828295) (lf 14563942553) (lf 14563942553)) (node (lf 855785096216887446) (lf 8043744281021662281772) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 119311441649815) (lf 140752723279892) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 7231952429390097743908) (lf 7852564533) (lf 7852564533))) (node (node (lf 11208532131) (lf 1135009369000722439) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705583) (lf 8043699249423435006004) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451407) (lf 140752723509296) (lf 69825364451407) (lf 69825364451407)) (node (lf 3416479) (lf 140750239809598) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 981897977524863054) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441185969646010416) (lf 9298167918430513791028) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 140752589619408) (lf 104460249186366) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 80999653353768227677749252) (lf 3457359) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511147) (lf 837764092583575580) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638143177) (lf 9371981929517390020684) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 855760901323079692) (lf 892971) (lf 892971))) (node (node (lf 29139004465171) (lf 3383707) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482931) (lf 117655797940252) (lf 1482931) (lf 1482931)) (node (lf 12396644407632368042000) (lf 1135032458745413732) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906513073) (lf 7969876226739257507860) (lf 15906513073) (lf 15906513073))) (node (node (lf 33537319477275) (lf 1135001673158066220) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550600218) (lf 9371981911925203976236) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622509721) (lf 1022421579353014298) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872496543863466164280) (lf 7231970450385677025328) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1613957) (lf 3277089) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 1035945570965700694) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681079912863791333380) (lf 8265069188806141919290) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162274341) (lf 124808529166416) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 9961593089371192508422) (lf 3391835) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8707655931444491223180) (lf 1008901980485435420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8043708269824413548682) (lf 1026933972792016974) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859787) (lf 7969786151448175050766) (lf 1859787) (lf 1859787))) (node (node (lf 10268893331) (lf 102263641554972) (lf 10268893331) (lf 10268893331)) (node (lf 93091568025198314593337364) (lf 1135032458745249820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 712787) (lf 1022424876948422668) (lf 712787) (lf 712787)) (node (lf 974899) (lf 6936768489915630878746) (lf 974899) (lf 974899))) (node (node (lf 4093878293) (lf 95665565057031) (lf 4093878293) (lf 4093878293)) (node (lf 8389107771) (lf 9371864819434403758126) (lf 8389107771) (lf 8389107771)) (node (lf 794715) (lf 1022435873407041568) (lf 794715) (lf 794715)) (node (lf 139104664527037) (lf 140749300285488) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 79791760605869320014184452) (lf 3457325) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879653543) (lf 1144034161046044762) (lf 11879653543) (lf 11879653543)) (node (lf 118211393167559) (lf 9298185936127558189114) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273252903) (lf 6789068428839538032652) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957261) (lf 3506533) (lf 5435957261) (lf 5435957261)) (node (lf 97318524477583) (lf 1144013269854748700) (lf 97318524477583) (lf 97318524477583)) (node (lf 936861435992506508) (lf 9371954913417183887446) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1941677) (lf 6936651393026784149524) (lf 1941677) (lf 1941677))) (node (node (lf 5972893717) (lf 123154228576284) (lf 5972893717) (lf 5972893717)) (node (lf 9002857884217955877012) (lf 8412526040109193527340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775721031) (lf 1022399588717477908) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 7969840204539308245024) (lf 1859763) (lf 1859763))) (node (node (lf 1318945) (lf 1144013270325116980) (lf 1318945) (lf 1318945)) (node (lf 139100906021037) (lf 9298185929530488422446) (lf 139100906021037) (lf 139100906021037)) (node (lf 630813) (lf 140754334023716) (lf 630813) (lf 630813)) (node (lf 1153061709118554302) (lf 7969876248729490063420) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1138699) (lf 3506491) (lf 1138699) (lf 1138699)) (node (lf 11611234443) (lf 126452763656294) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 9298122895628379537484) (lf 7047028807) (lf 7047028807)) (node (lf 66527500754985) (lf 7674566187574735667212) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 3288719377) (lf 1035940071326973980) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 9371981937213971415130) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958095) (lf 6789194534027151147028) (lf 1958095) (lf 1958095))) (node (node (lf 32437539397643) (lf 139646432673799) (lf 32437539397643) (lf 32437539397643)) (node (lf 1107989974287171734) (lf 9298122878036193493036) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1108004270019068102) (lf 1022413882503069718) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16443547829) (lf 1153024869706203172) (lf 16443547829) (lf 16443547829))) (node (node (lf 8338730055520019054755) (lf 963882479369502796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325103) (lf 9371864822732938641460) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 1022431476971077688) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 8560262135479863541828) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155659) (lf 3326217) (lf 140750776680518) (lf 155659)) (node (lf 88253503491431971867082756) (lf 1026932874152804428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 2089151) (lf 8265105214304626065460) (lf 2089151) (lf 2089151)) (node (lf 53332690018337) (lf 1022421581634715708) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 10403029131) (lf 3440961) (lf 10403029131) (lf 10403029131)) (node (lf 12550758539) (lf 1144040757645852677) (lf 12550758539) (lf 12550758539)) (node (lf 7047094345) (lf 9298140910026889052236) (lf 7047094345) (lf 7047094345)) (node (lf 15638257893) (lf 6936768482219049484300) (lf 15638257893) (lf 15638257893))) (node (node (lf 10134659219) (lf 3473785) (lf 10134659219) (lf 10134659219)) (node (lf 11879702697) (lf 981897974504865820) (lf 11879702697) (lf 11879702697)) (node (lf 1071971074416656526) (lf 1026943868396666976) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17114718415) (lf 7231952420594004721684) (lf 17114718415) (lf 17114718415))) (node (node (lf 10404369013426366930962) (lf 918828890909671468) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639529) (lf 981879284820557868) (lf 8120639529) (lf 8120639529)) (node (lf 1108003719927611542) (lf 1044959918186889238) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523800679) (lf 6936768496512700645414) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335443) (lf 3227927) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 1035941173053407310) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1597507) (lf 9372080995515052818484) (lf 1597507) (lf 1597507)) (node (lf 1153045214162190496) (lf 1022435875822960708) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 112711552835723) (lf 3342673) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511141) (lf 1026915279751708700) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167996939) (lf 8265105228598277226574) (lf 5167996939) (lf 5167996939)) (node (lf 614443) (lf 936825694615896076) (lf 614443) (lf 614443))) (node (node (lf 99516071190675) (lf 3539327) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466531) (lf 1035947767908483100) (lf 1466531) (lf 1466531)) (node (lf 15101206735) (lf 1144052852273938552) (lf 15101206735) (lf 15101206735)) (node (lf 1153052362330144976) (lf 1153040261795479572) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 33537051025421) (lf 927837189676056622) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399583387) (lf 8043591159733843034158) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008925627905540248) (lf 1044959918455324698) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040507) (lf 8560136023695180660784) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1171591) (lf 3195173) (lf 1171591) (lf 1171591)) (node (lf 2751782949) (lf 1144031962022789206) (lf 2751782949) (lf 2751782949)) (node (lf 1026930679425286276) (lf 8265123232001670463546) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132901) (lf 140751984681048) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11745222795) (lf 3195229) (lf 11745222795) (lf 11745222795)) (node (lf 34637904994343) (lf 1144009971319816220) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388872717) (lf 1144027563506466894) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023323630321834) (lf 1153024868229808142) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1237139) (lf 113258623778844) (lf 1237139) (lf 1237139)) (node (lf 103916265447573) (lf 138546787581980) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 1022405085873045518) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 7674692296060883664922) (lf 2056437) (lf 2056437))) (node (node (lf 10805764239) (lf 837768495663366196) (lf 10805764239) (lf 10805764239)) (node (lf 68723570860077) (lf 9298086850338686091310) (lf 68723570860077) (lf 68723570860077)) (node (lf 1024091) (lf 140754333990944) (lf 1024091) (lf 1024091)) (node (lf 1139548161054703804) (lf 1153025970560024632) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1187973) (lf 3375413) (lf 1187973) (lf 1187973)) (node (lf 15637749925) (lf 123154362990688) (lf 15637749925) (lf 15637749925)) (node (lf 127008023044291) (lf 9372080998813587701818) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288167) (lf 8559955859918876213260) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10805715087) (lf 3309929) (lf 10805715087) (lf 10805715087)) (node (lf 105015105904783) (lf 1008908577555300380) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 1135024762164019286) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 6493974571253223391252) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805780631) (lf 126452897726492) (lf 10805780631) (lf 10805780631)) (node (lf 16577454265) (lf 9371783753541599313964) (lf 16577454265) (lf 16577454265)) (node (lf 103367511432038939215151126) (lf 1022418280415428628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131109) (lf 936836689732173856) (lf 8121131109) (lf 8121131109))) (node (node (lf 15100813465) (lf 963872583899070522) (lf 15100813465) (lf 15100813465)) (node (lf 138551150198956) (lf 9372080992216517935150) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332690034767) (lf 140752723427366) (lf 53332690034767) (lf 53332690034767)) (node (lf 17249050849) (lf 972880879913992252) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 548899) (lf 3260685) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 1135019265209892940) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228325425) (lf 8486484157588052852788) (lf 4228325425) (lf 4228325425)) (node (lf 6510223393) (lf 1022435875286089788) (lf 6510223393) (lf 6510223393))) (node (node (lf 11476787339) (lf 3195205) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 138547525812344) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270279) (lf 1008918474770874444) (lf 14564270279) (lf 14564270279)) (node (lf 15638241481) (lf 6936804511016068513804) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (node (lf 797232803100295312) (lf 113257751363612) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53331750412365) (lf 9298194964217533874272) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040927409) (lf 7231970434992514236436) (lf 16040927409) (lf 16040927409))) (node (node (lf 12550627467) (lf 1026915279751708677) (lf 12550627467) (lf 12550627467)) (node (lf 12416622745) (lf 1008900882584829996) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769431) (lf 1130491477735243802) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783959) (lf 855775194974240806) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 106501) (lf 3162395) (lf 106501) (lf 106501)) (node (lf 10847144904496058220550) (lf 1144027563976278094) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14161584323) (lf 8265060181606887161914) (lf 14161584323) (lf 14161584323)) (node (lf 811043) (lf 140754334285892) (lf 811043) (lf 811043))) (node (node (lf 7527046280383705464964) (lf 3490133) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 1144008871808172060) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698520779) (lf 8412697195586731589710) (lf 14698520779) (lf 14698520779)) (node (lf 2056429) (lf 1153002877996924942) (lf 2056429) (lf 2056429))) (node (node (lf 98966046916740) (lf 95660598853637) (lf 98966046916740) (lf 98966046916740)) (node (lf 1482805) (lf 1026943867054456860) (lf 1482805) (lf 1482805)) (node (lf 15101206733) (lf 1022401787203895308) (lf 15101206733) (lf 15101206733)) (node (lf 1153052362061512880) (lf 6936768487716607623190) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 33537319477269) (lf 981880382318559239) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227824150619963546) (lf 8264979110216524578862) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6107586587) (lf 1022418281220735008) (lf 6107586587) (lf 6107586587)) (node (lf 2089211) (lf 1153029268558086192) (lf 2089211) (lf 2089211)))) (node (node (node (lf 139269) (lf 3211559) (lf 139269) (lf 139269)) (node (lf 3288670245) (lf 1026940570734198874) (lf 3288670245) (lf 3288670245)) (node (lf 56630151028807) (lf 9298140900131284402234) (lf 56630151028807) (lf 56630151028807)) (node (lf 134705543946405) (lf 140754334580840) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1187857) (lf 3342687) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 963869282075574300) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082885) (lf 981902374564741206) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693613) (lf 1153030365788028942) (lf 7315693613) (lf 7315693613))) (node (node (lf 1253401) (lf 117653515763719) (lf 1253401) (lf 1253401)) (node (lf 134702591025301) (lf 8043564137036567134252) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973368853) (lf 1022424877082640398) (lf 5973368853) (lf 5973368853)) (node (lf 2056439) (lf 1153035864151556122) (lf 2056439) (lf 2056439))) (node (node (lf 12819062935) (lf 1008905281503756340) (lf 12819062935) (lf 12819062935)) (node (lf 4094009373) (lf 8265123225404600696878) (lf 4094009373) (lf 4094009373)) (node (lf 8389353501) (lf 1022420480512458788) (lf 8389353501) (lf 8389353501)) (node (lf 14093884496544902529086) (lf 140749837156408) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1253521) (lf 3522869) (lf 1253521) (lf 1253521)) (node (lf 1400875) (lf 125353252028516) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 927853681478058060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 5903651734897633214476) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456909) (lf 3457387) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 1135009369000722460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104501263) (lf 8486511200076538052698) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927759) (lf 7969714097152671875092) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393365) (lf 9060679708) (lf 12416393365) (lf 12416393365)) (node (lf 12013854871) (lf 9371864818334892130348) (lf 12013854871) (lf 12013854871)) (node (lf 119311441748167) (lf 1022431474555158548) (lf 119311441748167) (lf 119311441748167)) (node (lf 1024117) (lf 140748226543648) (lf 1024117) (lf 1024117))) (node (node (lf 2617548835) (lf 102263507845178) (lf 2617548835) (lf 2617548835)) (node (lf 4228341807) (lf 9297996781644673400884) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701903) (lf 1022424879364341808) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195139) (lf 882809986878046270) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 963883578881130574) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094107681) (lf 8412724202890844700724) (lf 4094107681) (lf 4094107681)) (node (lf 123709622460577) (lf 140754334220348) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307651596) (lf 1144052852877934716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012101) (lf 9298185946023162839116) (lf 15638012101) (lf 15638012101)) (node (lf 893027) (lf 7969840193544191967244) (lf 893027) (lf 893027))) (node (node (lf 14161240211) (lf 3473789) (lf 14161240211) (lf 14161240211)) (node (lf 3959840803) (lf 1008923970718318620) (lf 3959840803) (lf 3959840803)) (node (lf 12396576851988690042896) (lf 9372081019704308629600) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906709681) (lf 1153024868632461332) (lf 15906709681) (lf 15906709681))) (node (node (lf 981886983751221386) (lf 1035922481221517356) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638576115755) (lf 9298185928430976794668) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 1022418280818081818) (lf 8120901657) (lf 8120901657)) (node (lf 2023639) (lf 7231952435987167510576) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1155205) (lf 3178785) (lf 1155205) (lf 1155205)) (node (lf 127005338443943) (lf 1008923973201428566) (lf 127005338443943) (lf 127005338443943)) (node (lf 6778560579) (lf 9298077849736501100602) (lf 6778560579) (lf 6778560579)) (node (lf 1859747) (lf 1044959921408114758) (lf 1859747) (lf 1859747))) (node (node (lf 43433863553039) (lf 3178841) (lf 43433863553039) (lf 43433863553039)) (node (lf 130304812884109) (lf 927837185984806940) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893197963) (lf 8412724217184495861838) (lf 13893197963) (lf 13893197963)) (node (lf 2056431) (lf 747675609777618958) (lf 2056431) (lf 2056431))) (node (node (lf 10256777027746147745798) (lf 98964972404764) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339638464533) (lf 1144037459110920220) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206673) (lf 1022413881831981068) (lf 15101206673) (lf 15101206673)) (node (lf 958515) (lf 6936696432321592819738) (lf 958515) (lf 958515))) (node (node (lf 4093911069) (lf 1026916381478387758) (lf 4093911069) (lf 4093911069)) (node (lf 4094124085) (lf 8265060175009817395246) (lf 4094124085) (lf 4094124085)) (node (lf 137453651968154) (lf 1022425977802244128) (lf 137453651968154) (lf 137453651968154)) (node (lf 14020088513050675347516) (lf 1153035865627951152) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 335897) (lf 3375405) (lf 335897) (lf 335897)) (node (lf 7046832169) (lf 1135026961791287386) (lf 7046832169) (lf 7046832169)) (node (lf 98531217785703672605851654) (lf 1008908579166224442) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074083391570215076) (lf 5903624713299868942348) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5435957263) (lf 3391845) (lf 5435957263) (lf 5435957263)) (node (lf 97318524510375) (lf 1035926877187244060) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323533) (lf 8486511197877514797142) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941733) (lf 1153049057485979662) (lf 1941733) (lf 1941733))) (node (node (lf 5972893719) (lf 119852807454727) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759972) (lf 6862999537914772619308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 565269) (lf 1044959917650018318) (lf 565269) (lf 565269)) (node (lf 2056419) (lf 7010555469509138186272) (lf 2056419) (lf 2056419))) (node (node (lf 104464343318678) (lf 98964972961844) (lf 104464343318678) (lf 104464343318678)) (node (lf 68723570810925) (lf 1008901982096457774) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510190621) (lf 1022435873675477028) (lf 6510190621) (lf 6510190621)) (node (lf 1153061709118619886) (lf 855787289602146364) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1646745) (lf 3391803) (lf 1646745) (lf 1646745)) (node (lf 11745468587) (lf 1144039658604183652) (lf 11745468587) (lf 11745468587)) (node (lf 4899528773) (lf 8265105227498765598796) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498697) (lf 6493974566855176880140) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14027202705) (lf 3391859) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959233624260750) (lf 981896874993221660) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858300559) (lf 9298185953719744233562) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 7231862348601457147924) (lf 7449731119) (lf 7449731119))) (node (node (lf 14564139161) (lf 138547525812252) (lf 14564139161) (lf 14564139161)) (node (lf 1107989974287270054) (lf 8265105209906579554348) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804250415255) (lf 140754333892628) (lf 135804250415255) (lf 135804250415255)) (node (lf 958517) (lf 8560118002699601379364) (lf 958517) (lf 958517))) (node (node (lf 11476967587) (lf 1135009369739460666) (lf 11476967587) (lf 11476967587)) (node (lf 12819325103) (lf 8265060178308352278580) (lf 12819325103) (lf 12819325103)) (node (lf 69825364418639) (lf 140754334122032) (lf 69825364418639) (lf 69825364418639)) (node (lf 3514795) (lf 936856480941473860) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 1008919575154917454) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441185969646010400) (lf 9371954894725486215220) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 123709555343520) (lf 1044959920871243838) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 81000833945388945089052676) (lf 3178833) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 918828887084204060) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 1135019264605880396) (lf 1663051) (lf 1663051)) (node (lf 909411) (lf 1153025967607234572) (lf 909411) (lf 909411))) (node (node (lf 3556941843) (lf 3408255) (lf 3556941843) (lf 3556941843)) (node (lf 12550840499) (lf 1135024762163740700) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573325) (lf 1144039658134372452) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248886993) (lf 882786897133862932) (lf 17248886993) (lf 17248886993))) (node (node (lf 2214830107) (lf 1144008872278605868) (lf 2214830107) (lf 2214830107)) (node (lf 94905178115550791936065562) (lf 1135001672419835948) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123159866687688) (lf 1022424877887946778) (lf 123159866687688) (lf 123159866687688)) (node (lf 13872496543863466033208) (lf 7305757426680649449520) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 122887) (lf 3326241) (lf 122887) (lf 122887)) (node (lf 15503515811) (lf 1035945571099918422) (lf 15503515811) (lf 15503515811)) (node (lf 125907840311491) (lf 9298086856935755857978) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280644) (lf 1044959922079203408) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9961593105863934074886) (lf 3440987) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8707709976289488486540) (lf 1026916379263352860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 9298185947122674466894) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 792711606051405838) (lf 1859755) (lf 1859755))) (node (node (lf 118207768879251) (lf 112155286536197) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025196665124454420) (lf 1144039658134208540) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 745555) (lf 1022435872064864268) (lf 745555) (lf 745555)) (node (lf 811059) (lf 7010555466210603302938) (lf 811059) (lf 811059))) (node (node (lf 4093878285) (lf 1135002772535476270) (lf 4093878285) (lf 4093878285)) (node (lf 33539064504365) (lf 7896134300734210031662) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510305357) (lf 972865488697360416) (lf 6510305357) (lf 6510305357)) (node (lf 1153060609606975724) (lf 1153049059767681072) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1187975) (lf 3359023) (lf 1187975) (lf 1187975)) (node (lf 12416524455) (lf 1144034161180262490) (lf 12416524455) (lf 12416524455)) (node (lf 127007486189767) (lf 9371972912422530613306) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798918) (lf 6936642381429482881036) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288604689) (lf 3359079) (lf 3288604689) (lf 3288604689)) (node (lf 131403519221927) (lf 918836583665713180) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 1026938370838528086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 1153003977911222292) (lf 16980484325) (lf 16980484325))) (node (node (lf 3825475609) (lf 123151744991239) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424645268) (lf 8043618180232095678508) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775720983) (lf 1022401787740766228) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 846764697184600096) (lf 1728691) (lf 1728691))) (node (node (lf 6509830173) (lf 918836587491065914) (lf 6509830173) (lf 6509830173)) (node (lf 139100905971885) (lf 9371972905825460846638) (lf 139100905971885) (lf 139100905971885)) (node (lf 1024029) (lf 1022424878693253158) (lf 1024029) (lf 1024029)) (node (lf 1148555360443678910) (lf 1153029269363392572) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1006739467) (lf 3522875) (lf 1006739467) (lf 1006739467)) (node (lf 11745452195) (lf 1135033558256893957) (lf 11745452195) (lf 11745452195)) (node (lf 5436416069) (lf 9371909871923351961676) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738633) (lf 8560009903114404757516) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812111379) (lf 3375481) (lf 1812111379) (lf 1812111379)) (node (lf 3288703017) (lf 112158239719452) (lf 3288703017) (lf 3288703017)) (node (lf 131405532684431) (lf 1135026961187274842) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958063) (lf 6936768486617095995412) (lf 1958063) (lf 1958063))) (node (node (lf 50031738724379) (lf 139647037456412) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989973884518550) (lf 9371909854331165917228) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 972895731106496662) (lf 1022424877619511318) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023543) (lf 855774095462613028) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 981896877879017548) (lf 1351717) (lf 1351717)) (node (lf 140200551866543) (lf 8043708256622689763380) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338137) (lf 1022435875017654328) (lf 6510338137) (lf 6510338137)) (node (lf 3211529) (lf 140750642462788) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p36095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20fa8b1c51b22c601728b4c05d22d2081a8c9c8d9120a24528c8c16900f50b6e16d8242916f22dc411c90b104545c60b9917091ef244c47b8742a2f307948bc8826903b243440e518fa2ee1ffa8c6c5db190132ee07e8136995732ec2f285e70bd232aa65dd18d197617c466e518d8be617d46534cad995a17dc665518b99a617ac65a51898bda17bc6525185a30a461e2de85c51921461667985d1190d42763018dc69017427440551838a6e01ea8c0c3f107de2f9a8bfc04900960dfa8bec77511f3241447c874290d3244c434517b906e20464858810a2f323f441d5155a2f2455466851798be617dc65950b98f16159485c865e914322848bbc90d101545d60a6837aa2e705d48b8c0f300f545be1f68376a2db0124025837aa2d703d403d516980061ffa8b3c5df22cb171c5925163900223f44515161861a01ea8afc04705ed457653b8a7b00f5456e075807aa2b3407420e515782ee01ea8aac5f51951454e15583e6a2a30c148a7c6ff05e545360aa81630acd451e1ce91470b61452e1278206a2931ec438384b50fbe1d4c2d9514790fe223446248b3920a22ca859c88d10fd239647988e48d531aa4859887aa28b0bec168491b923621d43e7c7a70f9e1cf41cc5143a0c2243a8a0c6af0d56101c808513f8f661f043a683aaa17718b485d513d8f0e1bb43e6513b8d7a1d6c2dc513988a6197a89bc269072144d648e8882a2670f44898c2fb084144be25584daa1bf125c03d50178f6644ac1d8901706560cb486f50558f661f0c3e2874d20a944b641b882f921620ba401c80300b944ae3d986c5050a0a1c80a4873919a21ca894c5410acd449e33486928ff71fec42b48ef91de1aa2892c6fb0fad448e3e1874b0b6543763c787d68b771ecc3af832b065a43742dd49118f6616d43af83b28feb1fd44885121864a430a88fc19f084144760bc9108a2371b7429784e0a2330a043635117a1b21b1a88ac0cb0a0d43de87b88b29177247445d47d38f4e1f4a0cac7b3050e06541d8511388d2404a888c6f30fa5443e48889131109234637e90848fef1fdc46850358f6640d2886c287031e434e1fc90d2a217162c2b351098f660c941fc83ac8b471aec880459f8b3e01dc2d15107829a075a882c0c5061d440e135830ea2031ecc1fd9010a1ff1ecc1fd87dea1fb1ecc0c9902aa1f71e5c0a6837e8b0b05342bfc5850ea615fa87cc6fd0d8d43de4828920a1eb12dc259802ca1e74304878c7a70f0e1bb43e746638c5a198a877c6330e0611a43c98670a1db12ac86650eb8fc21f62874c4050fb1439e130825b0ca5439631986370485438e81387cc91d71fec47586a891871fdc46150e1922622f286fc4bb21bb12e401650db84f642c63d983252161436625884ad0059435e4718920a1ab18d431b802ca1a71ecc19283b2a1a31e242fb87cca19f1b943e247ed8fda204405e50cd8dd24212865c7a70f9d432631887790dbe194a863c0cb218b0a041fe82f2a1871e5c0a68378a18342a448d50bf8ebe161a85bc7a7216d238e48288e2a17b09d416748ed91da1aa285dc4530cc542e647288f3116942de13883f305f642d63ea90a5059d42ce47988eea1630fe41d55057a0ae1f52857c53d0ac942b62a18797029a161a3e6c7a70f9942ae0bb8390a1532474487486191e62182853c7a704ea0fd416a87d5214b21844798922900723c440150a386521d840898378a14310ac236435f8076096c0fa822286ab0d543a6835ea13f03cc0f540ab806e0aac055509d921a20e20c4c5430b69061e0c48007030d426e086810b0ec1426618f83aaa12f1bfc05980ab0db6022c14186c6a12b0c741bc50138f2a404a849c03902de01ea848c6330cd61b1a847c1f5044142360268431095611aa845c6310c6a1112844c25d04b60aea843c48b091a136a842c7b304f61b1a15ac037056a135c05750838096097c03d4129821204a2840c10902de04a283fc2770dd241f625786c6a0f70134248807aa0f30ac44235077908e02b437482ba908f00dc0554003921a211a000c00b0006000402e84550ffa22464858890a0eb1eb436f87790f8141ce24d807aa0e3243c3fd887511ea0e643528742a0df1a5c34e8743073241b647c890510f141ae083812ea0831ec4820506980de1682833c53d0b161592832c70b0a15418e0c68191005940b62a187b1205a16ec25c846ca0c3247443a505f829a076a82ec46300593f4e7e88e93098e3f4a80cc2fb2031416e10e82bca0b31e9c1fa86f504ea1f4c82bd039073940ce31587750d9e40ca82ac6b30755414e0a68580a0a30c7c1ae504f83ae0b840ea46518c621942826c7970ec1412e3d884af0b7141263d686e5095e1f1c3a585b89117249c21087f98ff2222a823c3250ec1411621f802ca0871ec42a19041896a16ca81fc7b1205940f63b886d307ae1eda81dc7b3064a0eaa818c39b0e6e40c281cc91f10ef244c43b503786260e6281ac32505020eaa819c2050c8940c61ce869d0f6d40be408890b113d40b625a902b8a8616ea814c7a70dea09c43e790278d52247c476c91311d940963b286d10f6d408e2c7878520431dac1c2879ea03f0bec37a83f3083a1f3c80ec8832037247448d501983be0f3c21050178b721d7c1d850158b7215242a5802ca02718cc38282410ce140463c887dea01f17ac250845309e1) (ReplayFast.packedGroup 6 0x1eda90cc42b08d5450e3db91430735485e24e866c81870a0c06182f2a42b230c492913ca42716342b252118dbe1de43df520f8ece18fa906c79b116322c447f520b8dc21104328520987020d5a8cac6df2329481e2948624a40b05dc2d452038ece19d43ce52018ffe215411551ff82de04b28fec67521731b3485c51fb8a3e188a8f1c21d06ad46b609b88230fe546563bc8650a2e31ac43df514b8dca1efa47ac50f11e9451e37287c0a273098c11351238ed2164c3cd50eb81ce01ea874c5430b6542e621d863ea16f163c3cd43a184ea0e8244dc89b216b22cc2b250a784e2233a281c6b90a05425e215846ea0ef19d43cd506f8b1a1e6a81bc02f235940c63d59146a05b1e9c85a501f8c62478a80ac62d2171403e01b909699771ec480a491d806e41da34cc69920dd244e3d29030921b1e9c80f490b8f1644e2482c7b12245240e37a90b691fb1bd485348fb809a40b247ac6ef201d1986316866091e71e5c82948f18f5e43a2477c7ab206d23a60208cba91cf18b48ca42db80960b6a46fc26922e12366019914a91af1ebc875439d8f560e7231fc62b0c7d049601881248cbf18b432f420980660822103c033040d10f601a843c814300bc050409d805e027204fc02f013d028e01780a2826f010409b413b808204ea09cc041027104d60208134817700fc05d40bd807e02f2060c03f018102fe01f80be845b010c116422f808608ba115c0430455082e019820a8463010c1184457808a115a22cc04508b11156022845488b7011422d47d18f4e1f4242cc91310b122ae48988aa91a7244c46b4807923a201a402c91d100922c648e88de914b2474458401191e20042429c8f110a521264788848901f23c4407481791e2205a44ac8f11149223647888948fe323f43f8485191fa2142413c8fd104d21be446886e915f234c45748cf91e623ba0f9c90503e52336482890290d7241443548ad920a22b2463c90511b1220644088ce914f220447448979102229a447c881112d0c6e466831a90cb23344734863919a218a42ac8cd10a9212e466884a8fdf24343f7484d921a231a421c90d111d20c648688308fd7242c3f54841921621323a1c8fb0e85201e47a87428637219418d41f3908607ca402c84103e50176403805c8fff201402e47fd8ffe01723f9c7fd00b900463f980108fe31fc400847ef8fde004282bc3f50dea1e9c0bf827520ad21fe43f888d124e1f5245ec91f122622f42d851118f4e44421ccc7ab07310e863d583a087371eac1cd439f8f560e7a812c7a520491f563d387d48b631ea42d846418c561902321c62b0c8519163158644a3db01348f6519f8c66467a8ecc52123b1475636d91d4a26b1b6c89a515184ee4542892c7af224943763d790dc815703bc05550e78c62439a850c04d2141431e38590c6a19f1eb486750d18de64342815c7b1205506263d88188a1331ecc84c508f84b6423a840c039210104a601c8128856b03c415a5079810e41e2121c04b048511be026846e88e70134239446d809a11b2235c04d08d511c602684708fb71ebc3ed47d98f5e1f623eec7af0fb91f5e3d787d68fbf1ebc3ef50118f5e4042110c03b044116de3d885b68b6b1ec42da43b38f660eca2d9c7b10b6516e63d885b88f871eb43e140b1806e02c2056c037015907f631b81fc825f00e4097412b807204aa066c047019919c63198670a0d700e483540af806e02ba059c037016504b601c812c826300e409846538c62194a337c6330cdd19b6319866c843f00ec10f42278076089a111c03b0445089601d8224888b00f42224443807a110a224c03d0891111e01e8446889700f422543ab8f660eaa1d6c7b307590ebe3d983ae87631ecc1d8503d8f4a40f232ac6310ca9195e31886568f8f1eb43e347c58f5a1f123e0c7ad0f811efe3d687bea3731b748dc513b8f6244ea872c04b21c9422e01e908a8fd71fac00851f988de18d42198760a3ef1d8408c91f0a3eb1afc14382850ec247ce2a28547005947c635f86bd012e43528f7cf611f8a106c7d446618dda19828f6c43108d947ae023804b05e147a636782050529479e19283f921f54796026857ea3c718dc35f8223057947863c3878919c9477e0e586249f233b2c1648f90a3bb1bd43768be0a3b705d40f551d7a3ae2c042e48c86a3b31bf42558506a3af17742e28b2aa3ab1bf4290872c923709d41fa86f510eb1e9448d47fb8ff621d28e9c76d0d961ede3d287b6a3a321b442ec8f310b9473e7be8f17066e3f1289ac037007a14bc272485fa26a217a8e6c6fd0a4e14228e5d01d083d40de13a9036853b0a7436351c984520be416750a98dfa149c396491b8f6e42a448d489d91e622728e3c3f307e2268a8e2c5f30f99470e2e78a5ca38324643fc841ca1e71e9487987b68adf15bc3b051bf86260cea8dec33b11b7236c479886ca3770f9c1ae51b9806e00ec18291b784ee0af28dac8d9120a216a8cdc2fb233546ce35d872ca3630f94160506da0da1d0a8d7c2471bc9463e8c7805ca35b01748c780a2a3571bf42938726a3531bfc8d3c28107ee0bda8d2c06700d60c3a8d1c03700761ca435d82bca34300e401b803d1cce18ec730519f8df219ba8ced0611105466e13882cea33300dc01e84e2a32f23cc46d47ed807e1fb28cac6ed0cbd200647e880100b920fe45381e51102)) (q (ReplayFast.packedGroup 6 0x4ca49da5279a19643c43e886eb0de62b042f68ab715724ec438f9278a76b2ac41c285930f3d4ece18e879706f14ec687887d1158217b42f48ab9157612d4914539f87e22acc13d939ea75f0fc455993ad832644229d5c79b1162197a9d4c32321360d729d3c869120148963f3922527431b643e25225a73a2b0c3dc92250f7a0ed43bc8abf0ef62ac43a2838527422acc1ee93a5957e2a6410286cf270a4e944838901232e21a4322855706814e969c2879d240619cc560919f0df208e4394872701ee0c3a9d0d22506264e8443c8921224a2b1c1f893a3a1961a8c1cc53a186261eac1c292250c564e142a7c86b119a23e419e854f0f3d4e763f3939ca37f0e148df539f87da40ea9cec6d90f7d4e6e34386f90e4d4e660f3859d0c49437637d90dca72f130c14b52258f064894560539591d6215a912c78124494e4e95990caa44b4894563520783d2481a9c8c267044d4e3e24b844aa71b1f9c8a5538b87e209cc97a519da33a10729c4c4070fbd4e1e1398398a70b1da4561538384e62a629c0c7950ec144be28f912ea413248c4909197119a19043ce81ff24114dfe0bc85b6a6fb12bc0c985b6a6f70c7c828835702de04aa9bcc75507614b969728920a6ef19049bac79d26e7234c4805371a036432a9b7c2c3057e084413e802ca6db04cc84a536ba0361f329b4c77107861eda929c6e324a549863d99260a6cf103c7fa536583524c1209fc027004204fc95f5363a1364d4a9b0c337040d4d7e08981110ec14d7622a935b911e20629acc27f047a4d5e38282eea6ab4d3c3f944e58d561ae426f44dd89ca1ac426e483f81c220fc28a535382da04aa116c65d04594d463718652a69f208c09a534d805e03743f946658cca15cc237534b8d661b1427040a3835a028a9a4c49d0d26195c36b8692a68f1df432b4509911e20b2281c5030a11218e38087de86071ffc4318302a68b04d4006822aa68705cc0f553418f22449299fc175266e4cf603981eaa6771aac35c84e096f7164c2c58b7aa6731ba4934533782ea169a99ac883083d1fb604187eca667041c095533181da476a997c47d10014cb63c887e30fb542fe3cb814d217e43ea995c7950e0a090433753298dce4c9e3bd87c686fb134426b86c686eb0df43aa8374a64b158409b5323871619d410453218b5a2c1a98fc1150ec14c7618e876083f307e4111531b84ce009c84d83532633192c1115317824a001c04e53158ab61682989c10902554c463268446a61f1e5c2c0530d902e232a985c08701594c262d68832a60f208c09b530580fe02f404f917710254c0e37186c70546194a94cc125253204da407c337024a207c4078849013e00241045301865200b277bcef7102920ce0808185026e209c41952ff8c92111a97ec185101320bc40447cfa03641843e752fb910a220c43b901b0f9d4be63ae875106f54bde3d58739119e21ec49187ce8e731ce439f92f5a1964bce81c8398a5e312d42dc505da3e64afc2be814920b94bbe1318222a5db099411052eb82a64b4c0808815104e04da86fc03d21bd4ba62e985c719dd4b9e4558900a5cb23343ce52e396c20f4462c52e18f0a163c2f28564a5570ef495552df8ece1e043ce890711fe465c80d863f25bb1a54865506da0da23ba96dc80711fd4a46948841ca327464c31f52d98e7a0e6296bc36706c6467a96ac16f068e0e42969c08301793bde41381348a3300c401a80331ded144e28980550a314b463ca8670a0af0eec82b52cf8dea09d443a52cd890a38fa965c1ef045d4b26318863509be122c22352c790961ffa962cd150cea342a42fc85f08394b0e3b4877718494b06440882ca57f47cc2c052bd8f0e43c486b88e6a5771d7c2c052b984ea0b4284bc48b212d4ade13c86c6a56b1e1c87892032567233449052b183de081a957c2a904414ab61db83c907962a72955c3b916f94aa61e883bd079a2d5a2b6c44d0ad94a0613d92a125014a9e3d9832520994a960b88130a54709ec1d752a18e9a0ec294fc325250d3d6e20a8f5aa1d743ac179529d81da02ca94dc703047e19c294cc81d10494a5e07280b2a52b1bd43ea52938d660ec2948c85911094a3e091833ca51b094c401528b864a0fec1d652658d9a4992944c313076e0e6a943c3f705020eca942c7810fa14a0e8fa83aaa5031b9c1ee87c0a4ff09041bf48a181ba1474050c8a101411f663c883fb0fb1244e1de8912a4fb1b9c3e0502d8dea40b293dc70324f31e4c234866ca4ef08143ba8640a4eb1bd43e952738ef61f02478c7910e1223c2938c327048549be13b82bea4db09dc179526b8efa1d82934c2770d8d499e102833aa4cb10ec3225263843a0d72930c31f23ea426292fd0f50d8d478e3be91e2a4bb47d41d8525b8f261d8292cc51f095648a63819228a4af021401652558b1a159a929c21d0ca549463c9866ea49f0c7c1d650a78dee429a926c8cd0f3d492e403890ea493200440a524780f2491603a85a8a21714f4885524381da137a920c6730ca548fe18f8358a47b0acc36352138a7a484a91dc21d0dc6195a91cc3b9246f09cc1ce52358e161b1a919c8cd10f148c618f8760a45f09ec84c522d8112211a915c4af0b6548a62348500a44f10bc22152258f1a1c043eb52238da60f443db52218d2a1f3290fc673089a19b290ec673243716243cd50c1a182) (q (ReplayFast.packedGroup 6 0x407c2d786310c6a476c0f5807702da111c2c99452a88b1d443ad85809bfb16bc1ef86310c661b9ca2293ff28463b5c8ed81eb00ee01d40b686930c6218d4223944f1bfa514e71394518aae35c26fec7990c1637f2a27ce3f0c163912a26ce490f32380aa23c49d0d255116a239444a897183c71f5449818a141aa23c60f0c0638f2a22cdb9288718046e04bfb8c6218cc5fd867517f15106a1f942ba85636f2a1fc60f0c1a38eaa1ec6310c6e099c111543b84ce0af2a1cce2d0aaa3922a1bc30d0e5950d63188635088d407e033807101e203dc80f543385920c0aa18c937127201eaa17c931126a01ea720ce491c8218446e2542d80e201d4185826d03d637d2766c493088916be76683dd07be1d2437387bf0fc2175435e875b0c5218c43198b4915b22bb459d8b410f4e0fc418987750f0e43c4490891f11f221dc94481790b7216bc594516d8ea21d748b6542b8c1636e2929c03924a550a6a118ed7284f07ac03a8167284b1d443ae86330c6e0de41bd84030485508e033806903d550860b781308737247c43b839aa83f04b4083837aa83b370c0cf81b127f6369c6b980610251505e0d89416a837380420d8df2a83318c431a9414a82f34bc6b35415892a111a697c19f0362106c69754139b9a18ec6fd4d2f9aca04a46ca4d2ba82634c40cf81b11a5e4fbc6955413836a06a40dd8d8d27de35829ffd3ff02e6019c0f5541190d621dc19e81a52511503e35e875b0c6218cc6298c17165e3414878891f10ee4a240bc817f0b7233b29fdc19f27f550360bb807b04d2099415e540b81e214e2a04c7510eba18cc31b807502ee090c1bd54078322063486a540584ca088a656c7c9195632b2a01cdaf1b520cdc6b054018e921b9c3df4df59b8a380c20d8df49b0b38d472185611b094ffe76b9342862b0c14394411d823a0c5419e53fd8e921efa9fdcda7036206d46b98d4124a70424893c08721a93b5e03880f301da407a769c07103d53b361ee8c5716660f7c60d86331a1a1d4435e875b1d864ee468a90f10b66247c678887702fe4a22765c3b50f8d3b0e1f683ef07e22f5c68a870920213ad63bc87c68e0f1c1c8084eb18efa494a757c5f30bd2310a6adcc410bda311a538c4911ab50d4e02083531d61276635586b305e50dbe371865086a7010c75c80451d9e0dbc1b48ec313b21df42bc8ed314e212442458ed706a63b32538c77d00863ae40228ecf15263b346ad8ed706a729c475a855506a63aba4ecc0451d9e27642bc8ed293b341ac75780451d9e1554766848b20d63abc1b780451d9e10ac549864913b23b5a6adc261224d29c63cc863b14e12a4e215844693b30dbc0218eb906d23b0c3cc89d90aaa0cdc7668eb50af7193c223436f808a3b3c1b7857982d615d42a6c48f0b4911ce25a850686df3b4c0218eb9008a3b3c0248d5b1ab20dc41b9836f06d23b2c85187610af23b0c219854d0fb615ec8fc8473091a12d44dec6fd0a0d15ee0218eb9008a3b3c33482411dae1e6454983f3137915e62bc857b0ec14fe641c881d02494fde0778846a5c3150497053f5864a1e541bc53f386560a141d553f18cae099c32853ef82e204a29e5c0ef01ee137a921c0f524854efe36d871d8a6603b427047158e3a1c5436353af8092011c0ed5367832616ec55b453ba6ce14ea9d2c4af0b6d4d9e9128ac5126224d419283f9156e4efa29dc53b15852ade0c9912b076516ee3af85ba8a7744045638abd156e4e9455c858f07f214ec1c28ab126ce4fac3f45367a01a3fd49b384111f7a3dbc93cc0f323b514ee9c29101158e4e9455c8789157a2adc2c783250f3e240447f87f520361f3434a9279076a1edc562853b0b3e403293cd3a515724404563878911fe406c3e686a10fa2240487093af075a2aec55fc179153315042d8453ba4f22a649c29101158e4e9455c8789203644f456087950c661f3437588a507b61ee455890470a761594226866d0ce61a1c9bb8abea4f30f7493c524da49a2482880c6fb22014ede136817307214e969e593a5276d4fb61f690fca6d74dac47f53a5a7924e9456387e121b94e969d28ac2a76b099411353a5a7d62ac41c28781244a2af455b93a515824ed489e53a5a44a2af455b93a4a76b2484466859327694fae36c932787b64c9a9f4c3f91fa94f9e36592098cea482241ac81710694f9636c93e387b649ca398d0c10f991cbe39886ab0e5d4f8636d852f0e4d242e316890a8fb31f843ec53df8e0e43fa9eec1930b6916ee2dc84bb0b754f6e23487930af94f6691285c7158947163c491c4a7af08fc1bd53b7a76e2af29eac5db15694f3611491e6a1fb43f40c986c507654ede9128ac50b8e176c9db8abaa74b4e949e68abaa7a71b9c3e353d18dca1f1a55bc5ed156e2ae29d2c5430c664a9c3c993a5158e0fec43153a5a44a2af456185930ef62ac43bc8793270a1e041c2879f11fe406c3e893af076a0f743dc87bd27494f3e0c983aca79b48942de8abc956f17a42f78abb156e150c9e053cb8a864ec455d53c98ba62b12823c7b3208d4f1e80d913ca78b42cc49390caa78712bc81553c183264bc29dfc5c715754ef625a8500a7771e449dcc6fb080e235a9bbc6cf070a08149bb53b7a4562ad29d8c5c70b7a4ec29dad3850f3d4ec655e939fa44a2b1293cd225157a4e143f08ac70f024e7c93c8921119a) (ReplayFast.packedGroup 6 0x9b403d54cf892a01eaa66c07f2997034405e54c9891e11aaa63c08501ca02b2a62c56308a90d9e30a8fa886c30d9c1b08760a98718647d454c184da0e42a5fc4990c2e169aa48c10929214cbe022932ea97b005400e807aa977004c00d807a869b426c0954343869a0d0c3b054b988f213a428a5317a2ee4c5aa5bc06f00e616a298ac04102a21fcc4119315026d52d69b091daa967126407a8538a96309b434954af8e0619baa56c347210152ae044808b0d8d52a627680bca623125c98854a789d602f2a52c2c9017550de36e9436a94703944234517806e03b403d40a188fe035c263807f0142145a27dc4f709f61b1aa50c3b707de23baa4fc7850a7a1da43cf88ff114a15a2a4ec7650f6d475e1f882730f9d46361ef9328a30b475c8c285d32319475e2e3918489ff475c2e385df0bb62bda171c4fd09fe1b1a16cc2d905c61b1aa4dc0ff066e049214dc02b08ca090a149c2930d3a0a6a325c64b06bd52660f780430ffa1ffc0018855040e0bec1155497808611f432e87ff10aa08ba946c03302ae0104244928ca92b054c08091790269524e01280cca92305c4095506980e641a2a47c24703de0822a46c6db09c541ce07b9072890300d42408802a917020c05d5489869e5082470c2bb058203bc05648d391a62382051c0d90145521e40d882f0309521604690d4a9071d6c9785127a83e449aa40c3331b9a37e419c8d669aa7034c6a9547fa0361f42a3ed3331af151ee0a880fd026951863a8875d0396071c1bf51afa8c238ac23f8e3e9b9337248d78dd8a8f30ce4958547782c205646b85475807600dc160547381b251c6040809ca8df51bc6fc84191bd151be20b841b1bd54bbe318863725dd51b60b885a8a8d704ac1ac533d80ee4cf2999c1652665358e079816d03d50ccea358d690666358aa35c335066e373aa34c16d01da07aaa33c075042e04c2a32cdaf1b6210546d645af8dce1d242d787c69b93094c1268dc8a8c700d40198dd0a8c3121c2418e24a2d307bc8b4545f8cea3062a29c16f262550b63188635089134fe69f8b32a62f207498b542995fa19d457d541f8036017c056541d869634aaa0bc0850199504e20182f6a82305dca07c48f0b515016401883d03c9500641481369adb36d40cc8d9e9abb35b42b08d5ca7ff233c43d839ea6c301c40378390a5cb01dc03c8390a117186c3df4ed7838a07041bc4dfd82da04c22d7cdfd0b5d37fe3f387be9bfb1f9ca004bfb81a2200a4e8c109025d202e40581e48b5f0f7c31886330dce27446fe8dff2852370c2d78693093a125c6de85511b6916be4e88dff0dce0f7c6fe94291b861d443ae807504c2507c4e886e707be16bc5fd8dfd1bfe50a46e1943d1b5209846d581ef008609ac6d68daf04a200cc319908b05163584a01815b26c22114001840f285a210438f87e1045636e460f82fd257a11e43fe4dff9bfa27445fd85af07be1b9c9728daf28463b5c8ed81eb1bfe05b42a98d66a5cb18c4319908b0cea0e1460b508b870a30626fec9d117f616bc1ee83df0d6a18c431986e707024ffc6958da914c2370c69f8dfd18aa341460c87670c7636d48458727248b124ca1a508b86260ed431987e11a220fc420f8887282222126fec9d10dce0f7c9ff85af14c2370c5fd83dd0c6219d49728dc494c318c4319826d0d2601dc1c849d197f616bc1ee83df076a1b9c4e8908b14c134ae3188637280929862d78bfb13a234fc53083df1a5534fe3188633166219d45974d2b83ba34ac0da8d3f0f3234e24e8ca61248a2fec2d783df0dce37f4a078e01070a27444e793fb15a5503e13492d5072235cc03b81771c8a50d42aa8e2a9bfb1afc3188637057a5014a0d4a61a48a07745fd85af07ba0f7c373803705620aac530940f1c9a50743f08dfca81f0ed4845c6310e921efc845867525cb314c3f092c507e2503a845c3810c6218cc62a8d0518322cc43b387e11a220fc418981b1033e0cf49448d2fa0c2219a530c6b50c66506c530867518322cc41c28d2f0e56504c03b908a94c318c460b8b2f14c20e140d8819f1ace494c6cb524597f616bc1ee83df0c6218cc37392e50d2601dc1c886730e921efc39087e124894b963a486e70f7e1f84135826d00ea16bc3398bfb07ba0f7c922cdfd1a5f505c697819f0252365a6fec6310c662cc45978ad3166e2b9c3c1876707e20e1497290f097f718c43198dfd28a612645fd92450d25516e27c846ca8af18ec6da545586be4be2a27c153026d2fee1ef86310c6e37f4a2984990b5e16a403a822302ee4a9431a8447289e1d2437387bf28aa2fec6fd85571acd51566b985571c552fee31a8631088e1af45fd84e305565154a2b945aa8bb01140208d80a8b7106c6f754578aae359620d8d64a8ab36d480fc5571ac12fee31a8631088e407c35f8725057a02b40438bfb1b6a35846d48d8d280618ec0d28ad497f71d6c35e85b9070a077c5fd85c515a1514ea278dfd0b5e0f7ca2d807700f2126c24983910262514ca2b879928a9422e26a908a825b02b4010812ca8b737f42d786310c6618d422385931c4e516c38f942d0d25516e2c983df0c6218dca2d822328ba1c94724545d9c8a375c31d86bf0c621b9c15e85d50b7a155c4b28b251ae2494c89d545b87be01d40989450a8b305a4a2254578c1a370aa2ac60d1b5d513e37383df1bfa)))) (q (q (ReplayFast.packedGroup 6 0x1fc03780d3005206c424780fb0496139c235855b29ce513a125c0bd102a209c834855b11d1088e037848f005215d412540a1901e0b0c7d38eff0062015c0508fa10932088c797810f02d63cf4a5e80cf01d64cbc75d82b5902a4b4c2778fa48447008477f82e51eaa02847d081b10932203c1618fa700ae03ec00e8015004e37ac6f685a1019e0364069807b1d0e04d475d8177105620947ca8855103a049419783371ee20ad410f82a309f6505c162866705d2088a333c49906fa14e430a87288b433bfc1618fa708fa0114407866684473e1c32e823081430b947aa822302d6028479742239dfe00c402282c31f4e11f402b880f05ca3d5407087fd1086200c40f80fb0042009c2d094bd092a3e7421494d9087a18e431d80a11ee23cbc111810f065e3cf40cc81248143011402b82c31f4e11f44078eff0062038405045a180ae0b0c7d3880f1dfe00c41728f5501c24cbc41d80730b4206c42fe81e51ea9168698a8f2f0296168298ac2c31f4e11f477f82e51eaa0384018805701f64c52172cfa527523e7c1728f2f05863e9c0888fa1090e05d44078eff0ac613a49fc84951f3a10a422a888f105a23a29fcc4e90ac6010402b801d002a145c03d8e87019e039c9a680011d762044a5353a985ca3cbc02082c31f4e04447d0848702ea203c02b801d002a123c28b807b1d0e033c073934d1d76204403f94a91f490b960ba801d002a0b947cf848f0aea01ec0f485a085cb0b0c7d381111f42203c77f810f1e7a00c402b82e5038e3aec06b932f102a4b4a407ceff029e05440ae8f2f1f46203ca72411189320442407c4950a53052c2d242c39dfe007440782c302b205747aa94df1f450b0e407852905864fe47b88eff0062015c00e801529ba3e8c24e94df1eaa4ea403d85a5019e0394078855b1d763e84a7388e91e5e043c2ba8f3d1f3e020c23c9249294d539e411883703ca17f42d453a982d605dc7978f95066e03ec1b9c37302494e062af8fa4901f3a1c77f880f29cd14a602085291e5d203e77f8029093a155c7ce92ff088e110c31c84bf093a0b0c9fc8f711dfe015c07d8deb1bda4e047978151275205d40bb8f551f2a036440753a99bda37ac24e8021003a005401385a523e61e5c9d4538182d64d7e9af85770b490b0e77f938105860074a6f94e78aa63e8aa6fc49d29c54e060d88f54a6370104333c03100ae0282161c1bb1d0d0ae615c86b30585191e00e810f1e7a06640d08f551d0e059c28b4529805201140218f9f1f0e052c248866908dd092e23585290b4104460ba80f5297902863f9882301f604d202dc55b026d015e0508f2f02223e5412c8fa7049612447cf849d1f46158424b8f9d0852126c7d0805b00ae03ec09b8829111a1154172c4e91f49092e0888f9504b23e9c1288f7104963e1c0508f2f00b6015c029824501f6009c0148deb1bda537c084810d26363cf43a2866727020b143cb869308de18e4323864d1f3e3e742148135104a20a44218817087a522c25f8ebb05ca531c74382bf098e087c7d0812701d652f29fcc02927f153962ab8f9ca9c705d428b54df805204447ca82511ee209647d393f9a6223e742ab8efea703009c121832927014ea619487608c931934349436fa7f20792088c021003a005401380291bd637b40888f71048e094c7c38fa706d61924334834323e629c4935836f02ee5302324cf9f02223dc41238f8706d6094c7d3832901423cbc02d8057048a03ec010801d002a009c0148deb1bda0dbc0bb849d22d6156c8f981370ec220a497f888d1f3a10a422c86590d2649aca60436f9f4604447b882471f0e0dac1298fa727520dbc0148deb1bda125c2238649213653762a98efea9b70684a6a53a982223dc41238f8706d6094c7d380291bd637b49d4877d069e3bfc2aa8f9d0c9f125c2234111805204441b587971f0e09347d3916b1f46193c1a58eff0aaa4c447ce464f848a009c111864d06df3e742aa94211dfd0d0e248846e822337b46f5832902220dbc3b08245068642ac7d18027048a088c327934f8aa23e721b7c0a11e5e015c12280fb004e1d2c0868547022e3bfc79e8135104a20742a98fa329b64d3c10f836f0445536e0bb84950b494d3e1979319834a0492088d319022145ae0bb916aa63337ac6f6931b1dfe00a41a1838f0a8e4c447ce85551f4645ae24e85a486e74d3c40d41119bd637b498d8eff048a009c111864d1f3a04440bb85551f4504461228390814309146f58ded01423e541b4836d1f0e09341238fa726323dc2050c0a11bd637b4125825104b23e1c7b88fa706e60442325c01d002a124c8b5413d81da02b2088c64b26bd0286122810729ba0d54013811106b21df4110828b0052537c7d393111f3a3e541258f871dfe04f41b88f9b014210447aa40a184963e1c5388f9f048a536c00e801500f6145c07380f51d0e3aec7d084eb01415376a6f8fa729ba09146f58ded06d21e547c39319048e3dc2a70c0ed108d5376a6e8fa729bf093412c8f8706d23e52a6ec1071dfe09146f58ded29ba4d7c3be94db0d25537608381110e8a0db41ac54db893a125c7d185551f39536625f84c7015a3a1a98cc113004e4d7c1a19318a4d70c7493554d78856122c221530d89aa14e22fdc0d709da18042d680bd261a17eaa6ac081013d534e23c8454a2f3054c8bc8136a9a3) (ReplayFast.packedGroup 6 0x3cf40838eff1eaa06647d281130b6a0ad62d68b1481830444797810f1e7a020c15a80d31eaa07247d28f9b09de0b3430880c1001e4d7215ac1111e5e043c79e80450a52041c77f803100ae200415a4611808a14a40888f2f020e3bfc018810f1e7a028403880570042224c22d84550cba10a47d38f9d04ce09b47b88f950c22200c3ff881f1096526c41f81a11d0d184605080710042035c068861091270444797810f1e7a020c0228529020e3bfc01880a100e2015c07d8021112622443f787f30852035c0688f9d0c233e841118e868a53044479781071dfe028403a807902ba14a47d141118222028403c855b00ea1844407c5a51f45192e23594af08dd045e08b931e8c234e040884367899206ec1a7c07f06cd04461a781111eaa184430d8fa88c2302842bdc0751da50d9e068809e869f3e841b381511dfe05547ca81111eaa0d3c07d813a869f02841368fa704ca3dc412f8f8700f200a4415884b069e3e7431d948f065e37f21a7cdfd0886111c1a785138dc2194a1b3c041014201c402b80fb004200a41b38eff02160434289857b026e20a44118803269a00cc743884728ce3dc22bdc3671dfe042479e80a100e203ec01080dd01ae3a1c75d8847298e3e943748137105a22042bd8f87211209dc30880cc8af703ec06b8ebb01ba3a1c1b38eff026e20b4440882b10aa3e940848f3d0af6184627390688af702840388021108e01e402b8029282e0b1413b8231123a1964133846d0c950d9e0888f55014201c403c805701f600a4308836701ba035c7438ebb282e070c16281371e7a3e9441588251052215440e888d101e3e1c118822b0cb2003c2368f9f09d2534a1b3c611008215ec414803100ae0d9c4018f9d014201e4014848708f23e9c7cf846d0d12193a308c0310082028402b80290c2221248d6836710063e742438fa704c2099c1368f871ee23e540f78337041218e432751ad82223d5406b8ebb235a070c79e51ad89ce03ec09b882d11023e94834c6010b5a17e241fc33725620a2c423480f8142097c12d8f951ee20694a4d4611905215ee07d81368223010402b80fb0052054c0888f3d022e04540848eff006215ec7d080e10a2646b22bdc1111e7a042477f815301f606c4a278823106e155c7ce8fa5014201e4014844309aa3a1c06c860303c904460a980fb02f2513c414888d02223aec0cf857b1f42184402a880f09ce13e47d28f9f08aa002c984480f81b23a1c0ee8133014201c46f58ded004203340eb82eb05ce202e1be80ac8c973e7c32e8fa68c2303ec0cf91790c063e922bdc0fb033e0384307917886cf00d423f88028223067c07d880f1f4902860888f550142042479e83671f4215ec7d1861101e23a1c0cd81711016192c75d81071e5e03ec7d2880f0ab61692407c08301a6054c97588330bce45e22bdc80b02223d543258ebb0142041c79781091e7a15ec7cf80d302a603ec014819f0c1a07948bc88370ab6204423584e725a515ee0888f550c963aec06983671f4202840838f2f02a6010402b80fb264a11ec4148803090200bc7ce8e8701e215ea405c1111eaa192c75d80d306ce3e8405081071e5e054c020805701f6123424c84931f3e3e8c7ce9325090220a2325c3671f420284075857b1f3a18442a88fa28c23007400a81710b43126403d457b86ce3e8405081071e5e04447aa815302123cf401080290926202c7d1819f0c1a110c11184bf1d0e03642d0436782223d5405081071e5e042479e810d0216015c07d802901c2144c1b38e870af600d47ce864b01ca202c7d18611033e4e048bc480b803a00540b894ce8c9702840888f5501c2041c797815302123cf407d8ebb0c963e7c77b86468c9715ec01a8f9d0052122c221857b006a3e7424580fb0142042479e81071e5e04447aa80290216043428980e102a612fc0cf860f107e192c8bc457b80520284085810d0a2604447aa80e1020e3cbc0a9857a8ccf123c03d46478106529a289c475090e11e47d385131f3d0d9e01780e102a60d9a289cdeb1bda11fc2428f9d0cce3e8a088c0a1003a05b40888fa10a2652f428b86471d0d199e97f86650ec1191e0738ebb019e191a325c4e70ab611aa323c1091e7a3e9427684c926c9144e03980a102da07ac28994c31f45144e2898f9f09164d3a289c0a1020e3cbc0ab81111f4203ec2b09307020e3cbc0ab847500e6010402b8021113e4d3474380ad1f4a12fc27486050a250446050816d0222192c9a78fa28b430204172c80b013d0b0e24684f908d5092e25f85148447135405640a1814253747d140a1901e0b0c7d38eff0062015c07d82e51eaa02847cf848f04463e8407084870496191c1b38f2e84970b0c7d382231f42121c1728f5501c202847cf848f101e3bfc01880570052092c23584e70b423cbc087816b1e7a52f40628ebb007e492496945a181c24c6a2bdc05701f60d9e0209354849703842ba8f2f1f4a18240209404844702847cf848f05860084014822301d613e4236932b0199088e77f82e51eaa02847cf848f101e0b0c7d3801d002a3aec111807b06ce05ac7aa8ebb01a600fc77f81d502ee3e540b58f2f022a045c01481b1091e00c402b80fb1bd637b42cf855b0ae6513c3b0882510522074401812509060cdc7ce857b1ee1088e2478029044614c422194e48447088c79780f11d0e)) (q (ReplayFast.packedGroup 6 0x4fc2ac1c6d5119d5606134830eaaff154c2ab8fc8aafb097c1c8557b9e0e1544784557984f60c7c1ec83b0a45f0f649175577895216c2abad33303b153a61d986bb0d8a53a43ef45a387f6168c1d9557389a613643635571969655be2ee8ca2aadb52ac056556b89564452ab4c42d0d8d559e07780b2aacb44ac86955638d56558635c84daaabf10b4224512f8dca44ba8d6d1ad076141163708651208a194a10ac215005940d61fb9034aabb0ff4a91555b893e1b1aaacc05d112e1452aabc3851a0155565a48b212aa71e142c6879eaaa30134233802ca42f16942a69216aa9f03c47aa554d8b92340aaa5d33306b555261209356a4ff1e5493f550daa1a16caaa3c095010e1382aa2c5dd0b923222aa1c049008e0762973d2e70f3555060c9891192221b142db553f828e00b2a9ec5a502d605dc1ba4441888213842d2884701da187aa9dc32507661b1414282870b72087c3a9854b0a9200f48bf802ca1cf439c12155398f5214fc47b55378b922d1aa9ac4531d5d54ce03a825f02560d6a9f8ca95152e4d9ca985045842a411210fc65727e2087aa98cd030b922d2aa97c6db0dfa12ac8ec850129462a4c26f51158e164452918c31f250e063c0c590d507fa479c861879704760d248f99230aa5b12ac36d91d929461382a35c08701614dee18f937b021241449768358a6f70c7c9bd822100ea0994a35552b8dba1cb28e4c6f90e5647248cf5529863a0844a8f552784821e5499583772a4b19cc1c0879caa470a0484c5521818a140aa8fc27f047607f28a1d1d3121e418480d876d0d96450c1ce873d0d46432aa8ec6cb0eda1902a8dc6cf05f60a5c0cd8420a5bb1e043b2888511061fd480d92dd0f6d54662328500aa2f16d42db854b097600b2a8ac23f03f9544e2a484b90b65544625790cca53708440fe52298f2a053423492290b0e4a6c2a390f4aa1f1b6c257922b2a1b1d6c363550b8dba09ec15d53ff8f564ffaa84c3b7040a4e1c69791beaa0f0f2417d827123d1541637f8277060a1b74177835f057553ee48786a329f5540e13d903aaa0309dc36e86c6a99f404c99594a5892211aa468c6dd096a2342482c7c50d622412470c02304f2238289fc6e704f644fa860d0c12195460e29a9182a70f0c4c1df9386a78b0eec9e2525d8f664972941c7b32505409e3d39026a92f0934a4b53778eea4dda981c631260547d63d991f4a3f301348fc519d876e4672a4fc485299d475e1dc91d6a2f304048bc45fb810617ea769c7811da54d2604194a49d5f1634a4f4d5b9d5e356a09fc069027d1ce613693488d3f1a7c39c52c98dca4b22a4dc15b2935191e06b8646a94f035ca5354a981ae52a2935c63124d54c960ab9324a96b1864a5a5479848e51e2893c037224d4c160689304845b093411652038b924ec2317c783240507ce31781f2900b18bc402464984ce1922975c3db25d552fe0ba94be9bdb12c46f654b38c2e52ca958c247256150260b59408a8e7066ca39490b8dde242a332c49d0cc94e6e36b939aa5ff125c97f528187ba4a0294dc79525354abe13192ae8cc31e1c33048e982a223a2473c78711cd0b6e12e82da91af1bec46b4ab38a762acaa51c0852945505e0b6931286a700fc1a94a9389162a4a431c0e5282d1c1e20387068f1b1e34431523b8efa48ea90cc48b2431428624590a0a11f00ec84753238e16032c17b50278c5a409c878432386464c8a8dfc76b237d53fe99c84d3057946761f7919d294153f6182926ea9f741841cc54f98d1e482aa7bc6fb29eb101c808527387be49ca3ecc6fb0fb153cea6b866ca9e30f7486d53c587e205fc9e2839ca9df1a5434e92f4a9db12742d454eb895e43a2a74c7530b71455e1349156a91305bca4454e78886144c22354e581e202caa6fc4990b494c6e1db931a8c93125c3245489a9120d32a6ec07900e61bfc18754d98dfa1caca69c6b10a0d533e30284ed0a29531636e872aa98703bc7aa5467a05e1452a27c6bb0d8a142a9fcc0f503d54ea68bb834ea70310b4221536588b62c8c2e98b2aa6bf03d48ed535d89aa535a9a7c0eb019941ce1359072a65f025404986c6844703c41115323864200b298fc6fd09561b6c363531b86265284697833ca4631ecc9185315891a11b2984d2d302023bda17ac811104602f4003813485db0bd435d82eca60f12bc37285b30e961f1a75ac6df1d694bae84c877b235b1acc3e35089924e1f4a439c87309b53e9e48b8f9fa32e19127cac16d02564c4c08685b89f0f03b47aac087108d116e2de845a9e5f177c6794ed38eca1cc26f6c0a7117309f404b48938bbe176c57c48738dd2211c26e483f8df219b2407d01b21a118462298675202914a60e285b688b717242e38b34822711fc21484e92989044640188b90b310306281909729ae423438185068143110ca6b842d0a01003e050807900ea003c2ad80c1101d003e0078fa301830444797810729b9015e36b8652801f003c7cf81110af23cba007c1111e5e028403a8079005237ac6f6800f08f611dc23e8fa31f3a3e9c97f935e801f044479781071dfe043c79e81a502223cbc0838eff014203047c3825f1f2a096c7b8833704c23e9c294810f1e7a015ca4d881b103e2084448884910e63e9400784ef0225003e22d8455001e4c8a060c0c102273aec0888f2f0292071c0888f2f021e) (q (ReplayFast.packedGroup 6 0x1f6aad5c58d1fd1423e18e917f06ee425411d933306b6423c31886c7214656aab1ec77b229558de1db9636ac7705fc8185639a51258d4b1bc3bb15a558d6aa69289175158ce1c2931aac63443c20f47dd880e1f72afbd5f7076553a6200819329d154b6290952cac5f1cfc47b562d9886575c5f650058a92152c80286c6a6db14f42c6878526da554ab15c6db0a42563a9b6c38126da159ab14c5210956137ab04c1332c1158861ee9502ac230f3c1e58b5aac130e0484a437381fa05441b943ff87b60ffaaf9c35729120d72ad1d32f2b455746a5b91daab27564c59185dd1901564e2e285c915f155561dd83b9154949a637385af24d1551e2038376a40b125422544098f1e1022807c7790dbe195a384c03d0076195a10ac2152b250ffe1ff952288131c2420487de913f167c8618441a5ca4812007c00f0fca11042ef8b48888358243d887e5001e227c1de96210a5e1b6c257913509c20264aaa95132ba21bfc220913b0b7252ac83e900f0a9609fc02f802c88830ef4a7586db0a5e12bc26d84e101325554ae886ff2a26551ca618f550e5601bc220864eaba31dbc2ef8aaf2b422b1aaaac6db0a5e12bc26d87b12a26555437f830520fe5314318864eaaab14bc36d84af09c202a426d843529d60ef43b795d1122a243c45688cd20c2177c5638b212aaa5844aa6853d0b1a0e0418e81790ab216e408d874b06b20ac41ad55d1877a1dbca4e91d30bbe25fc5638b21167e0fbc29e858d0f0a1a64188831315ba3ac43be821d0d225744ad6436f83320dba92ac53d24a9227e3f2800f2be6227c14095eb2c11589e0fa82bc913f1f94007889f2be5589629786db2c3b12bc270489fac121f94007876f2c3a588429786db095e138404c85df113e2accad08aaeac470e8caf55621801e1f94b0c561f8ce641bab0ed6092c3709ecaf556198bb6177c58155a18da6488c17d82712b42245a31fc79b0aa218fab08d61115b9585e0a58547023158562019150ac271e541bb5611a9422b1ab07c687265558363cb9174ac1719d464e5609801e1f94af856078ea20c941fc90d3031e45fc0c590d4ac0b1e5c8fa560382d244dab00c27105f65622affd4ab016116562ca8597280957f606f8257280957ee35e8760abf34424afbc27b07d557d6381866c8e7f1a9439f8398875f0ecc1d7831f07d557ce2ef8af0abe3171c2ef8b2cabdf048c4ee55ed850257ae0c990d2abd3121c28a55e782f2434aab5c51f2ad5227e1e883d3155d1fb628a87ed113d579637b88ceabc707fc14a55e18ce64caaaefc17924715776025804d0ce1214e11588531051576e1c482e4abb305e488355d7870a554aaeac5df1651574e84b8500ab9f07d412145a38326168aae2c3d315c956fe57294eb15c556f62ed85df15bd45ee8bd81e485cb020406c819b05c90dbe07f815906dd168e19285a2ab2b101c3c6400f8fca003c3f38d26a137426c097551f83fe4fc6193951ea23712d42db500585063e9613f802c9d7712d488a400f8fce003a437c17f2a990cf6201927e801f1f949f895bd1d7656fc1c2886f233a2f9c18995cf0ed22d2c0078123060a0cf45d1886710d609cc8308887073e067c212486f8fca3aecadf95cf2b8a4fc4ade852f0db6565417c872b0ce60c4c1c287691696048c19e886f0b922424681906f29d633aa7d0c40321853aeeae287e50db614bc5a58ebb0e263e845a585c91a0612bc27094c327493e8654b8a950b92340c3d8959f04f2543a75dc7e51696446cae795c50db614bc9f8900507ce3e842e48d03095e1384a968fa5294633242768ebaaa9b0fbc13a839ca9f31df4a7c511bab8a1f9436d852f152e2a5417c911b17460bec5f386ff0e560c745a585c91a06544cad3959f2622547a973c6cf0c7d446e17c900596965534297831d0db62a5ca8984af29d6446c26d8ceb015210d429e87850b1a4014988864f0efa1a4497395d1871e437a802c72b1d621be437e8d211526111c6928cc9092a19d42299004ab9f1f949f895bd07762d2aadac3852b69003e1f28b4b001e048c0978efeab2b0edc18983850f561bfc37c8be72b2a3492ae6c14d03a9572e0088828a72f1b5442e9397119d572636a83b70ed2081421d91bf11b61912ae3c58911e54b6e96d9552ab8b1f9c3f29570ab87150c3b055c18dde23aaadfc7e7184d56f63f38c66ab7700ac21f821ea0df1da483755b984e60edc14a91d1237d554e3b49552aaf71da4abd55b78e1612d436355b586264a3aad9c3b7237d56c60438196ab5f09041bb55ada68e10d497355ab850600b2ad4d37f07394b9e3b4865306b619cc08d92e6ab4f12bc27184db01e23d549d2506f8f0a41baad2c3ed0839568e08b8196ab43217414b52e7a5ce1562acfd3a52a26418aacec5dd1871566e12f82ecab2b528431687830a9e21e2abfc22907020ddaabdc62d0f0654e294dc3212535153e3b4854eaad355fcabd529b84f24a6aa7fc6b10d8a0b02371c2770dc61ba413b863124760874a7f46e38c621b8c91d95692b29404601d80370571101638484052021564e9a395930ca556661dd83b9155949563c29254ab2f125430f5595a4763ac4ac9c4970885564628f958f89561382931c77d24c541f636d907cab1b0f6481a558b8f26467aac4c09b0daa0a5aac3c07500de0c3aac2c3f9245d4fc61fc87e50fce) (ReplayFast.packedGroup 6 0x2334167906f2b5217dca968c3cab5308a42b38565026619741bd879518a9423e25789e913d6100c37f8e1b20fa4014141827f2cd1311e2e48c4694c72cbc51c8f630f02598c257918d2aaa298cb2c9555095e2d44139908f292f247c43b95a8a11f4344a968bc292b755541ca858d0a7a1e043d3876912b62af455282750dea243417d90cb0f9e4bec1c484211246248448f88ff10c222cc47c887720de451416783172a9a034ca4b94950ad1298e5979663231a5554257877b0dca1eb451c858d1ec61e0418e80c30b3e1da420186ff1c3641f4137828304fe59ac78c839d10f242cc46689272aa6549c878838114c6423ab35c95d12c24014b34c18d2ccf544c0165663965e28e42c68f630f02030c2cf96552cc60eec2e48bcf04ea1bd486592fb123e21dcaa6819f08420bec8c68b80acc7163429e8781157a2c8c37a85f32196248445988cd0aca554c8378389231a1bd486589270ff2247c43b892310c209d44ad9555154a0e6417d8903228a0c5c21080d3292d59562018ff1195a2f6606591d8965f3d8c59783f117b12cbe5978bd998b2177c5734b2f8186167c7b18a390b1a53dc3f48ff308063cbc257878117b22cbab29c6f521952f667f985290bbe3db45ec819f0dea595448f90ca965f16343b48b35157a0ef413a92cf0dea3fa436587cf07ce2cbc47f961fac3e3ac251ccf630f020c74061876918860fc4a8687ad0dca2c5c1dd9653095e46345bb8a391796596637a90cb123e21dc9bf954c94730fc451c8a370f02100c37f900502f248e443c90b3119a249ca9390f119ad401689d90050b71594e06195ad8b92332aa86c0c32cb2336a962c781122a243c466901b21e2432c66b86f5223f2f2c822c4032a4d3d8e061859f29ee33742c68f632cc22cdc1fc922f17260f3c5348a6b0dca1dec9f183db206a42c488493f317b60a1c0c5937b05f641143908fa29f4b4b146884f63a9ee598c37287ad18b629a45358f632c8a1bfc88f8cf5095e16cc2db95132a1a152c0c88fa4a11f16cca898753211d447ea7b96529ec7030ca7b8cdd2cc62cdc62d918d17263d8c5ed82fb223e56b4837511f8776240448488770ff2447c91c55ada9ee598c59b85c919ea1dec33984af14d229ac2d985b72a261d4c2a58191005a41149628d11047e467a7b1d4f70186167c66e9663166e316c2e48cf5231a2e4c25787ad0b1a100c37f8e1b20fa0a0c78c923910f22334aa983812b593c660cf81a51ec63e5478c55ad88061b943bd87c70f0a163429e8a6914d60c743b4906f2a4e19cc68892c52b5a41141a881470a96063408c56658f2a467ab31d4f72cc32cdcb2fc5df1a2d597612d8242acb7301c2a78c42acb3177c58b565799b6488c5bb5655877621dcaa685df17b1411e3188779208d5846573854f15a555ee2a8879a818753ac06151f58806425234fc54f0d3d41fe3d886ff20fd030e06183251e5e595c3c091f523ce0fe4861825f07020e4403483f92c42445caed957b15a62d6c5d496111219576e6058b2317022f3c1e5890ca9f353e429d557ba4061724a7ccaa526df0f244865291870a4a428fac0c31e5e1b943bd83db064a1e5c8f383f921624424025922f27e647d4384937aa5230f24a8382fb25213b2eaed841c9bdb1dec3df40c38186595c677854f18161724569454f87e21e043d3838506260edc1ca854f18a721e46294743872a1d0c47c90b318a724849d1469fa4722d6a1cac6a50d3d030ea7b80c32cb20e54677495f879e24321cac0c3029a595c62983950b920eec3c08f2f179e09d437a90cb25f6248c48f886110ee55340bc895f070233b60cf841e92bf292c526877b063a1eb43cb837b04520b3c16a82fb016a33b45c043959e5e595c3c0877b0dca2af459186f52196248c490891f124e218446688770ff20e54765954c872b09d44ad895f0ed205e46f683810f3a1e7c339936f25ae0e54abd8b30a6df107420f825705fa16526f6c96112ba1dec18e87ad0f2e0dec11482cf05aa0bec05a8aa519db37b41ef85af06ae33b43b04c538f023cbc3bd831d0f5a1e5c8bf90fb218608a412f90e5070252243b08c530b9215142a3877b0dca257455e82750dea432c4918861059e0be417d8aa507be4dbc1ae80a719db08448f94c5396462f3c1dd82750dea243497d90cb1702107c48f83df10ee3c340cc954c81870c7479787ad0f2e53dc0a6840324fe42541bf8381045233b4a7c8c5b13d231540618c53116319d431788b10cc153e6a7b83f12ca9030e37f823b071e1e5c18e917f29f2030c9354ced863a1e5c7978403029a0dfc11d9095071e45fc93f877b0dca1eb46768cef988e17245734cedacae33b42e482290702257459886ff21e2248c49088e5119a198431786731a7e2cbc90587610187420c8f98309018533b6114838114962c8c67786ff077643c44918921124e239446687f90cc218bc20e867319da0be4905872b0a66420ab2cd64518b60fcc5d75657a9ee595667a96538b922cdab28c1d903ae0234066511780961ecc36d86ff253e0a0411d818b2c0e445ab27c3bd076e307288cc6ff2231593636983d1218148c6918955cac971bfca804f2f88b63cbc9b256498b0215fc2a2846cac8f218c0ea564587e20fbc5ed54ed84ba0c3a0a2c14529d9590e1de83b917213c262c68f08ac832404aa9563f8f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x26c59b40af815e030c10fcc2f0bba2b9a057d5551d96153c057821f1e322d6a225c7b10a861e5c2cb421f84e63b2c1f883950a9e02bc3c087a7043e112c34f8bc317521bd417d90cb272e248a5e1c69f1d960fc413980af0db2087c22586d51122167c3c08b770f62030c3bd831d19de2f0c5e58abd0dfa163404d8e0f1d2d1a7e201869e96a33e8c20d8fc2956f00ec01c835c8d3f3b2c1f88273015e1b6410f844b0daa22442cf878116ee1ec40618e071faa1634b2d8ca70ef60c7437e84b519de1b1c5e58283162e02c404d8e928897167c2a783f10f02030c5fb8c770ef60c742c68fd508062edc37a8c0b219640e491c421f815e09cc76583f1072a153c3c08b770f62030c3b485430f2e112c36a8891043e0534856858129ae123c2d494092b0e165c5d48c0105f640a481f8f9d28d61304743421f815e1b643b480c316ee1ec476583f10a9e150c3cb844b04e61b5444884030f2e2ddc2a18ecb0a9e0fc405787810f62381c10f85971752300437a903f219605e448f88770d3d224637984a125ed087e3cb8b770a863b2c2a783f1015e1ec40618e070b2e22443bc8761215a0c9ca6b821e9123305c21d8fd129ae4e3c809945f1fb1165e3bd931c88971e045fb877b063a49ac3b08c8b0c661b3c646920921e102be05780c3185e176c62c40af9d962adc3e487e907e23f6c0618769015e2da42018b50815f3b2c55b87c90fd20fc47ed878116ee030c3b491bf0daa02bc213859f1fd2163466d92cf1795109e2a18797029a42b42c09411091e16a40ba958723dd02be3b480c30f020fc43e487e91fb646fc36a80af0b3e3fa42c68cdb2cae43cc48b8cd7232e4cacb07867321723352057c76901861e041f887c90fd23f6c8df86d50a9e2ddc3d8855b0a861e5c60c8cb708763f7ca6b938f089611247f18fed00e611d42498495004a109c02286810cea02bc7f28fe908b23a6c2cb8891269932de684964d21e61bcc6829113196d3066935960f183a43cc60c51bf9922593437a8403176d3b2e76591bf07da4b6c62d964517260ee40618c9316ee1ec436c86ff258a1d443cb859f19ba163459b809b1d2f57fc74b52c58db24b8c2cf8cdd11ee4b12971cb930772030c6498b770a863d8c0a690ad183e1604a6b95c9113e342c3a68327043d4b6e1f688d78f22235a8dfcecb2776316c5c991bf258b3c6460f4f638f62150c3cb8f62a37f0ee43b4938710f221acada8b369ec7324c3bd831d24d61d846858635087611247044ecba9ee3b2c55b8b7717261fa45ed8f6305f6150c3cb814d215a3ea42c09587281d423e203905f8df61f7a7b1c59f2b563372765cecb0bb6101468b4ecb956e030c3b48c2f192632445b49223121e246483087f9080a2edc1f795a105f6553476591329e5f0fccb294f258f022da45fb8bb7070a4dba78cc77b188d28e651c8f189c1b1be47064f1997220f4c5524e478ef61f0a70dc40320bd383634394f30ca1356e18c83170fd621141034cef877209cc37a890d05f6475c1c088572bc60d5a623c6d90f8d302e37a83f10f0209cc48682fb23ae4bec1c083890842215c1ab81ff05ca0a4a5a8cb9116a2301e36892ce97b3100ca824b778186564a597d38f0896124c3934ab7ac864b8a526d63717d928e61e883cf166926d60c992868e871bf4290872a8a531e9c3a140c38a524df429489b514722cbc1fc962116ee0fcc0618b610b922f3a061c5290186167c4da8a39156e16343d9929f0502062c0c789d117b217246058a4d1496048c86a931f195a3c925ecc529050226d451c8ab707f22b4c4ae8385222e554c99188ff101e2c225bbc5290186167c4da8a39156e2cbc1fc96210b1a1e04b2a8b610b92302c1c295da96c31e04569838529f12cbe79795eb032657e255bca390f0214a41fc89b50186301c1c2950d2c422ddc58b895f17964a7c0c995ac947353dc4da8c1f070a030c66e852907f21da4aa9890110d25984372962117260f2459b8123068217241028cf51a16064c3bc953a8a5326d406185291472596c1f883f32c5a2ebc47f901b21a22f6461e4a63889a404a51cc9b50186167ca7b8cdd183e316c4f486e511ef0c4c1db87ab070a1e142c6853d0ed2554c480886911ee46fc315862d1c8e38340ff8d0b1a221ee434386528a5326d4061859f14721e04b2d858d14c65844294962d17da23fc1e5901b156e432c37a8bae8a5328e44da961114c612bc061965b0b1a1e042cf854f2c6e2adc5d486f52196247c43b963902f23c640cf85b90a52152c09781a51ddd2ade2018e1b1faa41fc1f04a63818628e44da8a630a9e302c2e4961094c71e04b168d5b28fe23fa51cc9b5018653dc3b48cdd183e316c29e8785070a0edc189964113d71eac43b962e93d31fa42cf876919ba307c62d853d0b1a1e141c287ab0626391c96d49b593d20fe49758f6313d60fcc4f483f9063a3cbcaf58281136a26cc55b49eb93d20fe49178f63063a030c2cf94f70ed227ac0c9910907b61fa47f9858d258a595a4f5c9e907f24bac79749e99ec62cbc3d686e514720fc41f989eb13d22ebc53184af0dfe40140c68191280e41f413f966694c73d8c51c83f119dd28e6597877b0dca1eb451c858d0a7a3d8c3c0831d0186167c5318ae7188e46343e38b61076a423c5d786f504e20bec48690cb0702248c49088611166) (ReplayFast.packedGroup 6 0x17142ee8ad0a5332fd42e48acaa5234a442ef85db15e94a4658f85dd18f91a5e34b9368a51733442e48b1ea4e701140208568a4d714fc29e8cd28dbf1b7c384526980de14e292fc0cb20c9496e33988cd2245492e0418832a43f1f9486e521d81fa4a62904c275073147f61dd83bd169546fe5c58fc918293c963c98f24a36b1b643f387c486770edc19d517187760edc56d43158dba1bfc18a511f818a03e2617c6f3185d42d636886cb15f5414e37e925ea08f18ac366903f8f561bd413a88ce9fe723346294c918f5a32427ecc5270c453f562d286db0a5e127424a956127c13f463b386cd0c813f2637392729f4709dc37f830505dd21f6859892710fa230c2a085f30faa1a8635085b09f3b1b643f390a89ec70e4c1f04f2588d2161a765c6f30bea1f5274bc5b50b6e1d2c8b84e078de617dc3ea4d058dea3412697cf171de606740d98ee5261639a268bcd0902ee1882684c62129be188a682c6f3178d33be37c93e099bb1a2c3c986f908c219b266dc52f0c4510fe37090d9087e00b266ac44d0ad110fe21f84da996f09ec18742158dae1df410a4ca78b1a3f22649d4ef218132463859268991718cc6454c5b98b61efa646c6f90b45322e2a1925a98b71d2c2d94c59a98e0af25d4c2751751310e1ed90990d664f8a61ec7ab04e630be2509582983f1da48fe45bb832616ec87e4c1d8ef60f6c9304c198a4254ba60bd1b523d1302e3ca95f4827b021c09e4c07a3e6160a600c31304e608141cf8d2f067d2fde37c87950b452fb61fa86f504ea4bd25edc0cb0e162f2e88a86c505e52f0e05a82f6976f418446a4ba98dee12844754b91895257925bbc0cb03b12d863ca883e96b742d44904b318d760afa328c6d70ca12be636e82bc95a7406c83093a2947319d43304a05a4f648749ed49e98dba0afa47bc62d2b81198e3768662913f40d49f9824291271604a0885868b471e142c6853d116623342b2921f20dd0ba6189924b26d1030e384807a815f02bc061961b16ed030e44980af16ee1ec417485a318861e140618c590dce16bc44f8c5b2c5a23fc80d90d1187a3cbc5d782772b6d227e2d180c327763162061c0c30b46176c61745a3a9ee0ba42cf80af0b461b9c44f854f11ee337244fca0511262b4a2d1d4f7140a0ba42cf88930ed227a4b2787e92cb60fc42a7858d172228e2174c89305d22fb41c28b770ed2168c5d794f718b61e041f986f521962484466879f1123162434fc7970a86414a2d1c79711260ba40618c2f16ee150c05785db18b21a7c1748b77018630bc2a185db18b21e5c2d142e9912658dca7b879716ee150c44980af0f6222441f69645029a42b42c0848f113e11042d4875d06ea05d412081d901960ba48f69500912353dc502879716ee150c44980af0ed22be42d78b3111220e142a78bdb2636048c59b48918a861ec45d48c1f04ea1bd43c090cb123e21dcb1a839902f20c4481f876118021de444886cd182d2cc65028b310b4702bc5bb85af0dce1ec413b95b71126030c37f8305237249a48f584b909762cd43b087b90e5a1ca4569849b070a14e403793610b452b4e2ee8ad2966b0c9c9804b3196ee02bc449869f8dce1ec413b86ff060a49a48f582bb17b216bc37387b10ef2084c3b083290d3d2be644983e529ee1fa4502879716ee150c44987691fb6100c0a6858108823f141c28a39975230746038c1e940b224c0618c930a9e2fda449c0af231a030c213c42711263242213c893084d28067f48fed0f323f124adc6730a1a472234fc6c5097212eca3a802c8b4704c434f41958ef2194a057c5a3015e06541f0832516ee030c4ad89b50bba2d6a4adc5a3015e06541f0832516ee2cdc4da8b608b472ddc05781950b460f8243cd4e52ace1cb210fc193031106560578b7701860c740ca83db2bd6064c1fc86c50b721d4c10f917f22561774501421f91262cd20caca39015e0f9c18e8b770186112c500821f018605e40ca83f10f02030c3b4923910f242cc466892721e2432c37a8a0520de19cc4ad85dd191a4cac5db495b87e2256c9958b30940b447c66b4a018186065405783e70186087c5bb911b0f0202bc1da80c30ed20fc457c8bc30a7a14a418c83170bba163429e83f10f02030c5008a0518d61bcc86885f723ae248448f88ff116621dcaa985670aca48e41c4813508a205f4ae54bc384e631dc5528ca695f309cc1f8859f015e0ed40618af9162e256c36a858d080622447f987bb16ee1ec44ae89611612256c25a870b200928e60618a39015e4eec1f3444b88961af48744b9188063fca5b4c3850f024dba5adcf2519252a9636a88908d3f01cc03784430b5255a210ac7090429109e2ee8b34815f030c21380af032a0f241e78f1915a502be06180af032b2da42ee8aa4815f02bc5bb8325032a0fb49e7419596ee02bc19280c3032a02c434f8b5b07f2167c7ea8e930b1a026c58b4b5b8b3e030c63b858d27d11a7e5bb80af064a4fb434f4a399926177459b469f96ee02bc21385430f2e411c5ad90350d3e030c0578427206a311c3bd8f250bba2d8234fcb7701862f6c7b18d0b2522307a213c69f1472109a34fc0c316d2176c5c84427815e40d45bb876916b61fa434f8781084e167c7f4858d19b62f2c1f986f52c99109e81a842696b7064c945469f815e40d406187692202324c5ed8d172b42)) (q (ReplayFast.packedGroup 6 0x168c3a28bdd27b626f41f887812aaa100c5628bbb04ea321c3e88921191a31f40a686f527b61e043e88921119a248c44e88610b461e9c5ee862b0ef61d8c3a58745140a58444798c71089a16245c884a909e21e6c364895a958b1e043e88923232e248460f8ac5191a2f12aaad3db0f021f4449088cd0b462f743bd87630e9a1d2cb278c5d158a549c5e28c7d1fdf430c1c095c70f3d2f163e88923232e42e42e2867319a22f4c93d9047094232ca562cc9b0b8a33ea4decbc507e2596456284b50e964bc45ee877d1fde10ec37e89bd0a4e0744aaa85009fdf1d2c9ed83f12cb22b1497881790f021f4448f88770b461dec5808fef0776326caa6964f08062eea562d3db0f021f4449188e50b462f743bd8ac518e23fbc64d867511ce114c22690ad18f93fbe490877b0b46283c50988cd27b61e043b18745191a31f434f814d215a118423385890b3a1e6c339919f265608a411f8239177623f4831807b016a07a40ea4ac58b461dec56285dd16212b169ed8bdd0f021f4449191972172307c21d86cd0b4618ac37984a1187a40fc7f7877b0bba2b127f7c6730efa1dec3a4874708064cac7f78b9b2abe592ab2cc77b27b6168cb2c80aeacc3177461b4bc58ef6168c61b85dd15dd168e9ed8bdd2cb658bcade93db0f021d343a58745136a064c9789661122a243c80d913d0f9a1f4479786eb0de60fb45e290fd0b462efab30c19317ba474c1da9108acb71dec27f562f8f020ef4b1756598baa174458056578b2602ba853c6cf214d59565e38bcd24b22f8231fc6cb0f0219d489e89231242465c466863eac9f44f4b22c8e312412eae37986f51755238e46688e327b62f743a68745147255fc3175643896a26f2b20c4a1208d58e624f9046ac6f09d48164c5da7b6163429e8c5cac5f474c487901b2c5d58d69ed878117ba1d8c3a587450cea1e6c2c48580ac634cac5e6562f87e21f4293ac3f324e958b61f886a2ac531e2458e52d9877a2bb2351c7d30fa21a8c96c44fd8d8a13f417b51258fca4492b08c74b0e8a161ab04c5f52221581e2938ebaabab445c1bb55378e9641029edc77b2a6e4f6caea8cfea7b74f6c3a585db0bbe48ac57f53db8ef61d2c9ed922b193d5806ab584feaa6f1dec2e39536a7b717745a351678dfe41f2502c7630e9628125eecbdd0efa459c5ee85db0efa1d2c91593daabff053479255f987ee40d41a495aea7b7177c57d4145a4f64f6c0a28f24ab5f1d343a295ae8af349fc2bc90128e2f1c5c36355f588c6161aaf2c2f921794db62e980aea5bb0d241bb508f8db6446268ed2dd083d34662ef8aa6997f1e0c9068660992f1d148474bdd8efa1dec68e8bdd015e175459e4c5d8ec61d1445988cd0ace58243cf4bdd8efa1dec68e87452b92348464b8c5d07e232fc942892111662334af28bdd080634649b64cbf8ef61df465f8ce11a3257945ee4d198efa1dec68e95c9192e31743a588f30b12053469083f10f021d8c3a6840324fe430c68c8381249a43c2af2c77d0ef63474ae48c9718ba1d2c59e83bb1a421e0437a82751e5e4f1448f8cf710ee55340bc85b4997f1dec3be8b3d192e31741dd95c91a4234743c0874b0b9217dc67b8cbf096a4bc40bc8527222a2f74aedcf2f2072553264bc77d0ef62cf43a68c9717ba26d4aed55e38de617d43e64c978efa1decae48d211a3a1e0459e874b1e5e248c42e95e319ee064c9159579192e527c5cb55e38efa1dec2e48b3cabb7172467b55c98f92003c9a0536da6da3382407c80f11fd56b662795a98b8a30daa68c50118c3123c2374c558a5e1372625c49b29a130ce1c2876b0f392bae5758c5518c256a461995ad189657063f392f4ab7712d492f55b78b1e4082575c5d515d5318663085df15d556d63c087cca8bf09fca2f4bcb829a1e5c38580cb0806386c0ec8bcb2b6a08ec11a95b7257e16142c0809308ba1d7c17988df06f156de0ba807b091e126428155b5880642fc87d932308c60a0c59a4bcb81961c2c07a80f3179556b62e48aeaab57406c79755a98bba2baaaccc023004e065aac9c72b0e5e1b643f45169848e45a29a2c82710a24d12ac1c07f0175558615594c2aaab2a4c7f7553b892a00f402380e922ad54be7dd8f030aaa3eba094c16d02513f1e2098fc6aa2b1b6c39587290a5e1fa2a86d63123a539e673c81bb1dd1541600787e8a51f0f2c94755018956148426d54f98e2652aaa79c28124690bc637f8277060a0bc28c7d18f28e531661dd83b9155d0bc662c82f0a5d71b6c97551198f664462200c40126cd165e3d68596a93f0f3cb0054998dc256eaa3fc3bd2b31517e3d895b6a0fb1ec483e49bd8a4e26f2a07c0d7293d4d2606a9348827f018409f52c98d7a4b22703c7891c0d322e3d88c8aa4cb1dcc93246638f0e198aa04c6db2c514fb635f9606a1731dcc85c53e9864e545293bc6cf24ed44fe1ee913ea72f186493c47e38fc64e5a9aac04326a94f9e3b693e6a7c700cca4c51bd8d9e49dc10291bca79f1b3c33a927726e74dcc31753a3979a2f842298bc6a72f4e5c3df8c5b0e8a1ae43eb53978d561ac49c7c7d70ea616ca9c1c6ff060a1b8a9b7c4990a714d3613a9382a60314bc27084dd267612b432793e0a5eb12bc3728c5aa5d714bc39646a5917e231447c90b30d4a0e7a971c5210a014b6e1338354a58b17445655299a532) (q (ReplayFast.packedGroup 6 0x1d2cae385bb07262f743bd87631e4a23f447180cb1796386c0098015032d238e3c0862b23ba238c5f08c9b1e5e1b34252903f124523f63c0956b23ba238c5f08275278a2d0a471c6752755128e3bd93db0b761d341f884a317a6100c47e8cfb2b5e404c120927f0702113487d81331d5e3342251c77b0946321c2dd83f127b61e043e48bdd0e8a1bd479789231242218446688e30ce619d43be8cfa91c71dec9ed87810ec61d2c3cd906f2b8e33423bec6f9233e5454253c2292bc9128e2dd83f127b61dec52a8a590f022f74315832f0ec61d14366843b0efa2f4c37a8f2f1246248448f919710c240fc46690b924ca307c25084a3094e19cc3408cfb1966467c502822919a242f429e955305f610546ad89ea8efb16ec1f893db0ef62f7420188fd19f656bc99583810ce64b7a2ddc77b09fe238c3be877b189e16ec5e9955d0e9a0d241fe8a570e8a5752471c77d0b760b4c9ed877b0bd217d42f980af11c6240c2e289bd2caa2eea4ded3db05a617a405785f30bea1dec3a6955d07fa0d244de956b218632a24decc7118fa326c06590c724f611a43918502920716ec3be88e327b60b4c2f480af0be61dec4818bcd22aa257eab585c518f9240e4818bdd27b619d43b193cd197d240e3a595c691c74f6c16985e9015e17d43bd8bb1187e55acad4477d8b8e1df42ef8ae48efb1d8c9ed85bb0f020fe4917877d122a233447185df164e267455d477da446177c55145bba7b61e045ee87630dea257c3be86cb07e6593486085c707a616ea3bec9bd05a617cc9ed87811e5e2484466892310ba0b4c3be877b120645541fc922f163e2df460c949f18f926f616993db0f022f743bd87451e5e248445988cd137a156c2c6853d20de554c8aa86730cea0e0437e8cfb07f24fd4336813319a926f69ed87811e5e2484466877b120633424afc2d327b61dec4af80af0bd2174c627495f85a64f6c3c0877b12be26f46278f2f0be6248462288cd0d4d26f69ed8bdd0ec60fcc36586f50f0226f24afc6f527b61e045ee876307da257c36589bda182171cae2495f85a64f6c3c0877b13e6313c4fb8f2f0bea17cc4908c3f188a149c466814d245258d4575495b8cea483447348fdac8a43c22d1d2bd21e21134490857d119a486a169d3db05a64db43a585a324564f6c3c082d311fa1f3437a86f30b8e177c583956b1575240e1fc86a691fb1d8c5ee93db05a6247c3fa874b0b4648ac2ef85c72c5e488c57285bb87f248bc55142d3a7b6168c3c0877b0e961d1416983f1250a24844668903133a256c4af86f504ea23f42c6922b0b76334247ec7450ef62f749ed82d307e24a144908781119a26744ad895f0dea22b44918861065e1d8c3cd879f0ce619fc340838911fa08a48cf495f991a2f324add3db0f020b4c1f89285124223344ce891f21c222b4491889d10c2168c5ee862b0ef60cbc3b1874d0e961d140a695c70f361e7c339867f0d020e041c4927b06f63414114804b047e23f44e089bf0df22f1c336844d08ce257c5e9853f2a7212a418b831909e216c427a80d70306256a4afc4af20c640aa47ec3f111fa42f401f82fd082a41645f6810501061d0418b895b92b600c401a855892b7200c3fe881f0fde10dc98c85589207240c9ed82d307e24a1449088cd115a248c43085a30f022f743bd832f0ec61d343a58745150629fc4ad8ce5029a571c353879b0f3e100c33f868107020e245f091dd06f609d411482cf05aa0bf420a88030fe641645f6881f02f204140418741062e4f0c3f58cfb086e4f14092855892b71dec4818a7f15064f6c16983f1250a248446688b3124621843c087a717ba18ac3b1874d0e8a14f48378c5d2aa6495447c914d0cfe1a04201838102660c645f091dd06f604d413a822910520b3c17e880292074f6c16983f1250a248446685a30f022f743bd87630e9619d4376964f0f3641bc20195c724562f3466886c984ea16ee9e28b1e85a74f6c3c08bdd0ef61d8c3a582d30b762bac33a913d124223343cd906f12b516ee9ed85a30efa1dec3a6874507f248bcb278a810b7623fc80d86c9222e4b74aae45bb8ef64f6c1fc964f150248bc2d187810efa1d343a286a719ca3174aa989210702575436442d3a7b61e043bd874d0e8a16ec9428921119a267416983f9245e31743538bcd16fa2c7c481957f12bd1a9e3b1874d0e963fba169d3db0f0216ec9428921119a2674491889d10c2168c25f87c917ba1dec3b1874b0e921d144fa89f117621bd437c8c8d188a571c3cd879f0ce619fc34083890cde5454336927b04520be42268c3f059e0b4c13786a7016e41f42788801189e228c2de851c933b1d8c3a690448b774f6c3c0877b0ec61d341f683f30b762ec4a938241202623fc87d844d114a484c62245bb8e8a1d341f6917f07e64f6c2d187810efa1decafc922f137e1b244908c5d179a16ec9018bd28d931e043e68c191a09168e2d193db17ba1dec3a6874b0e8a1b24b2d89b503264bc44ce89bd1426283cab249bd8f0234143e68923232e1e9c31590b9183e19cc4de8bc72bd609bc617499d832655e44cd899d2ac926f63d3890304e208a4617919f19851b262d1877b137a1b24ad6495b8b1223cc62246c9937a4f6c2d1878117ba1dec3b1874b0e8a0fc43e88921119a55542018ac50d92326c33a906f0f36571c63e46c98ef6) (ReplayFast.packedGroup 6 0x2cca39dc6f522661df4441873326e10ffe5d48a54846b294454087d907d62ecc5eb832507fe34544da8cf114ca4fb4599929f02f20a041f687b3046a33643c485410be61cec46189252bc644f465c8d0d15070904991473b8b62173424f84a9191e32e43729234846b1f645d98bd7064a0ffc68a89b519e24a7c0c783ed14ce29940a6879723ce430c5e5927f045208d411d8cb91a1a0e448f986f30bea1e1c0bb87cd0b06248c226873a8d43406c45d85410be61a848e247d997662f5c19289b519e22ccc5628a5087ff2ccc5d98bd7064a1f641ff89b5150633c25e8c28f1a611f665288a810fb20faa5e2c6ef217529465288bb387e63454200ca6714ca10046788ba98b922cca562c3db1507173c6894a81950253c46894a81966609ecaf585cf19e129fe1ec9579063e498ca2991e294b3021c0164a55832633c2528d03517ad1f5637a83f30fa9284e3d895c2940b09cc1dc839890ff07fc932473b91ca198a1d0c7410e760fd443f83a08e6b1d0439d8735077a27d61f889f1a9de324ca7d87b69383595c68a858b19d126f60eb808d03b126c68fe8af107a6319a4d7c7950e065774120840301963aec19e82ed028241ca4d5c015007600e41ad45238a4651224ceccab2315257e00a95f292b7096ca99491b82f20e72481cf130aae3f72308c6ef0c2123f625592e28fb71f943ed48e78cea242a00acc9700290ea61d4912a91c70fec82f48d38e8a44923bed223221e44ca3bdc785216d1b26248846c8cbf1bc432f46a78c56429a336c6dd29f916ee3d58ba88a6312bc16984e30a623d520fbc1f705110d2636d852f05a712bc26d4015802a1dec3a582d30692340c91595708693005416985ab0ef654c2169c74b002a16ec00a82d30bb60f4c58142d397ba1b2c1a4801527b61d8c3a585db05a63274a4e8783122a2334837879b2b8e31fa2ddd22b2be10d262dd8bdd06924f6c33a80150cda176c64e466d8b760b4c2ed83488b772f741a493db0cea19cc00a85a30cda33f437c85bb26d919b62e383488b77003c9f041438e961d142ce81430b01168e3a5922a8af31e1490944a38bd62c4a1a4d3db002a1dec1a480af0baa2d2a1a4c0150ef64f6c5ee86751a4a1be4339800f27c255c2169c0152b2a1decb0c8ca2824f307c4698568802b4f6c00a878117ba1d8c3a585bb0de6049c36584a327ba168a093c127002a1d2c2da4127802a1d2c9ed82d3245617dc3c08bdd0c561dec3b1874d032606340c88127186e311436684a12b8e42b41a4844d11c62baa1a4c9f30d3e42b42bc9551176208fc1f9902925362d92093c0150e960b4c91585f70ef64a449ed87810de60fc4865891f10ee24844668923232e00540bc874b24561e9c5ee862b0ef6049c35386cd094242e4932903f119e19cc0ff826f0cda0d245f0466d802a06440c693db0f021d1437c866d27b61dec4ce93e9137e5542353d3db0ef62c0464d83bb133a55345dd45bb802a1d2c915877b0d4e1b242ed85ba8d931d2c3648c37278231c2364d5370bbe2bca353c0150e964f6c915878117ba1d8c1f886a70d96176c1de90f32286246c8e98179122a4bc44668c6d133a2eca353c0150e9648ac3bd86a7208231c2353c0150e961dec2ddc5dd20822c422d1c5db0bbe48ac56f45698cea239a093d3db17ba19d43c087630e961d142d140158b7600545ee86cb27b6049c2b487630e96571c3a2814d0b0e113447186a70f020ef41f8891b23a6430448a86f3119a0d245e046a78e8a1d2c0a68587009a1d8c7928a5117960ef448d8bd08ad3171c00a434988061a9a093c0150b8e049c1a493db002a2f7436585bb0f021d8c65286f309470ef41f890c08693005416985f30bee177c5834127a7b600541698bdd0ec6049c38580cb23b20d242c685f30bda02bc29391150a06113447185db1906100c12084fc8693049c06591d927b62f743a283490a4e4454281804d096e12cc385840309fa08a411d824108de01b40168147212a0e044588ccd0b8a31e21a4c127019647643bd9184824f0d249ed82d30bda02bc00a8bdd0d9616ec3c0862b0ec61bf429381270dea0fd496790cb12462484430903f119a127caa98507016a105495c41278dfa4f6c16985ed015e14f42f9858d002a2f7436585bb0f021d8c3a6874b0e8a26bc4d689ab13620fc41de91430a52474c8798179020a24545e888b3119a41bcaa986730cfe1a041c4866d233e113422f8465047e08e42b48133026a20a440180cf00f6079c0ea80c9005a049c08c4349802a0b562e385df162900569ed85bb05a61e043bd84a30be600548aa82d519ca1bb41a486c917990d2616985f30ef64f6c2f4895f015d0b5616985f30ef60b54b188bcd080656bc06582410692454417683f125561c847ed42d58ef60b4c2f993db0bd202bc3be878107ea432c491886107ea09d43bd877d0e0629145ee852705aa4764283963918f90b56381874d0e8a02d406282d50452467c968868d20f60e3c0a0837a8efb1c0c37a8bcd0a4e100c120901309fa445200ad3db05a6128c2fa85bb17ba1dec3b1874d0e96571c479814d2c22113400a88e319861df46828579880615e23bec2d30bea1dec1f893db0f021f243b187452196248c4908861119a26743cd8bc70ce61df42e28c7091c71e044ad4015a7b60b4c25185e9015e0534b08804d089a)))) (q (q (ReplayFast.packedGroup 6 0x3fba82fc6bf0d5a0af4182830b21c941666ec828f1a8141366908205174540fe2018e1ea0571d443ad875d0eae1d240e481c523ed409e31886350c9d1b2631986350d91400ea0d8dc29c071d743a4835b0c6218cc7268ddb1c0635d419b8c069fdf074c8f84fdd8ea21d74319863704861f627abd46f28c93d4e3188637054e3d3613182209e7f3c4c8728f258d6a1afc2019425038e0bca789c7510eba0ddc0e4837a9da318648ed4ec38d7a18c4356863509263aee27084489d3f36d469e8d9f01b205648c74e89821e5212739c6b50d7e43ac8724d579aae387c1668de4984b57bc4bd4c2389362952603cc25184219d46114bcf96922cfc33a8b4497531acc35d872897031bfc862489f913e3ce40d48e80913f067c0da8e728cc7198c77981b51cd1198e0d88e9e876703ccac042878932456a050d1e707f244840a68797064a45fc22d80a102ee0a1c0c7818b180e05cc03b866303b215fcb2484f90c3d0a1e1fc912102de05dc22d91e704be1e5c192917f029a0ecc5d49617050e301a331c3f9064a43f433188939d5e17549b24663a3ce116c0c78797064a0fe48bf889323e608ec890825f029a02840bb818b180e227c1da8e89070208a487e83932c422e043318bce9d5f02bc11a48938f2e05341fc889322413a7e0dd8e80980f1e5c11f9551180d3a261fc9121014205dc03b814d0f2e3a249ef96489d130fe419290fd183a17242ea8cf4983b2cb4471c5bd166d028622d91e707f2448412f8797064a45fc87e8391183a028474488e32a613a263cb83f920be0fe419290fd014257c25cfc6d3293902868f3845b07f2448412f83910f2e0c948bf923107262e7c05085df156502868f3845b002a1e5c19283f922fe49841da922f22420e0411490fd0cc602845c385c915552e7e8f3845b002a1e5c19283f922fe49841da922f183a48c48908381045243f4744866301422e7a744c393156617245e94bcf9566480c2ea8bce9d070fac8584d358246081477c4ba9a50e0ffc1214b9babee0eb25c2c02b047e11b242fc6ab29a5116e42f83f9064a43f45c2913508b52e161fc832521fa217c27f4b55807200dc01d8ef91d0606b47a9485f87f2217c81a806923ce448412f83db0721116e22d936514ae1764525485f87f244841c0801723ce097c121878d064a01a41c8922f002a2adc1da83db045243f442f8b5516db29742e38a9496ab198c5a6d2031359198e37a83f30cc5217e05089988cc70bec42f919a81430fe4890838123ce08a405092a70d6a4fb4a7a8ba9133d02865c080a117020fe419290fd001e58fc5c583f9001e58fc2e48aae8143479c1fc912104be0c945c28d35170a1e043ad83f922420e048f382290f2e0c948bf814d0f665814869818f23e608ec11f81f50cc6578c7978b4d16aa22c45a986d7263e1bf429386570ca6125c05046639242233449188e50f021da42e285c70f3e16242bf844d0cc62db49c68b9a970b1e041fc91210702479c1148797064a45fc87e898b2c0a434c0c791f3047608fc0fa8b4f170a3cbc45889231706239436b92410cc1356ead588fe9a6b01a41c885c7156e0f6c4cd4ba98c6618c49f689911162265a5c0c3f9064a43f469a8b81015e2ea269ac5d507f20c9487e85bd15453456b2b879e9a272cd48264d0d9da213bc8014d07a016401c2758ed499fb3aa47a781a11e4533c63c1907699b31bccada4cd588a62baa666d1152209330e24784990a0132fe88a8c1924bd32e6a8990632a2d3276138914492234eb40c996231221325e0c98e96992734d49ca4c8f809201342c348cf88922a4c28f95912946140a266c4cd0986233a641c0ad01661b74a554c79899213b49824c6d82ae20ca333c04d0ccd317636286b323310f161e29236978708a45e14c57a6c24d0a60dc3f1270d1feea5087fb2a0d2ece37a887490fb1e2443e4b8f8dda09cc36a902696671ddc9474a658dce0f7413d92a10f8d28161d283788fb30ddc0e7837a8e7706b474945a38a8255da11acbb30e76344c5998ba919e2299468a823518ae168c39b8777183646345c78a05216653aca9689270fb1168e11a8c5714ca34545d48cf10e76344c59985a327a20ed42578c5d183646345c7827329d654b466c8cb9292e381a62ecba919e21cec6898b330b464f441da8a651a2a08d462b8313158a53ac66c45a3975233c42d18b3298a743c486b8660985f21ac62941958d0e0652599cb330bba323a60cc48d08dd299639d8a6497c31cdc3db4bc58f162f125eec7b12bf616e25ebc92321a12ece11a8ec318ad2b1629e87890a512a0611f92d094cf12dc064850a94cb4eec6894a558c6618c43494a5184e60f1c1f8887590ea294439b92f294a3432c39988748fb332e48688cd88e77177c599440184ce08821ffc32b050a0eca11ac23507fe4a7a11ac3f904690b3ea5580aa846b29445408b8f17ae0bec1ff82350e76344c1ed8b33059e4d84869958126860a1c79f8f57108e066c74442cf94a21cec68983db18362ccc5eb84011a2a1bd43ec8a81171e0bec13883ff046a299c532832521a6430c143828519b21e24797892310ba2184a839589059e341c64782290ef25264a9f83748e772f5c2008d1515022e3c17d82350f6a1fa439d8fad046a0ffc7a68a8116660ebc0cd828727ee3a7a528c3ff22111f665408b8f079e) (ReplayFast.packedGroup 6 0xd2c2aac721093a355a263c6331c2635a4324849d1c12155470742c1840234841f1838d02ca1af431886ad0c660b0453a92d518721a4c611849709be2d9c5d18c6719460ee469d8e09098e382a5b3c6bd0d5a137c5b38dcf1a76382470584c716de0a3c5f18dea96cf0ef41e88b66987335046ec8e1305222e8c1de8b6694eb0b0469083e30eba1d248dd4845892e1a4a160c2011a420f8c1c7838d0d7a1afc31886ad0c660b0415e8347061a0c144228693092e1274390872300ca01b426f8a7518720fbc7108d7503d636567208eae9aeb477c81586249aaf50e46ba4c3997ce176c5de4a7598ce176c61c48458d7e1ab469083e3058208041a3905f05160cbc0b28d411bb237946e48d73256207bc4228823108208ac53a83651aae387c1f78af128c206b46e14a75a8f6361a1f1c20102ca1afc3568d2b14c246c41f18a752552384a6acd3732a3934e68dc899e9a434fb4502ca950bbe25ea3becd311b5a0a3c6d4437183820dfa100c6bf0eba1ab410083710efa3d5c50282bd07d60f9c4d593ec940b0dc43be82011eae348401b916d0ea21d7431b86350e92494c043835b005a0f940878a049a4736546cb841b1b19348635e875b0b72331eaf8953097a3106c5e88da8980f0984121477d8402059483b877d0e921d741ab906b29022b7461383d3180d1df610087510eba1df4155905f06ee0fe46634ce9893a2952663c75d0efa080467489ab07c91df683b82010eba1d24aa583ea86e318cc31b877d20ee3c4c12e8243060a0dc41f381c1253d0dc63be8f130c6618dc12e8243060a41dc1b8820102ca1afc3ae874906ae40ec53a92a9180f384c5f1c7211c2929d63188ba3184e319c1dc904d1b9d1df631986371e261df453d826114e91df63a8875d17c60de40b3942303d601cc038877c97c70dc42bd9424882b37a46e6828f1a7108060b2820125de50f435a86ad180d080601d87510eba18c431b841504c6088418290e504020dda20acbe302ca10541338f3f1ead10567008df3082a384a5f1c1650d6a18c435686371ea62f8c2008c078e521fa4a0d8a7b1b852f8e7a98165042e3cfc80182171ea62a2e35a86ad14aa126c543d5050e5929ee35a86ad0e52186c3954a759e4a090a3bed16d1e260dc4739468180761afc35682bf042e03c403d46779b9618ec6f745a189aa1112199c6310c6e00ec131916104410a5631986350aea11ba100c6330c6e0b6c83b916d0ea21d74318874925de3d4c9578359020e074c3ec91f082cb19cc5d08d210c62059468f87650c66346c33e867b14f61d443ae82f9052a2e641e8922312321fe4199825d04020ddc3cc95a48667348453d863102ca347c53b8637052a088460393ed07cd0a560b28d2121760a54318816514f629dc68f85a10f320ccc6fc45a19c1e0cce7a98ce8852b18c40b28d1f0c6619cc53d90771a3619f433d8d210ea21d742c4816b04020ccc8ae8309061a2e641e890e522de0a52199c6b50d5a1264a828726852b18cc3188d1b17be1bc417c876514f229d45cc830f0da6488c13880cf214e245c1c4838510ba21843ff82952336212ca47420185f218cc3188d1b0f061d9453c8a750ea21d74185830704ba2e645ef83770da60f4491195a104e21bc41f68917122a1df442e8861119a036414a919b0f3e4084a478389258d059653d8d210ea21d7431986cb0eda379c17c8333150e2a2c691867f0d0219dc60383b5293a245c48c885d0ff20594185830704ba2e745f183772b4209c41f68295216e108431d82010f320e2406c87ff10aa08bc6ef94191bc5059631983331a4619cc53d90fd1bce34848b690770cee1ad435695050e4e380ca2680f702ca1682603c75d0c6218cc3a48357180e0e141e68df88cef18cc3188f531ab2541470a433394f6379c83b863321fa34843b686cb22da1d7431886370e9219dc66385fd0666376c9778f53255e098c1ac8221020e059414590d5230601f45e783d31a76382c8e988a1098e3e9a6edc3330c66348453d875d0c621d246ed83571b9e0f346034ddb94f6379c31990fd1bb618cc87e93ec866718cc87e93ed03fe348453d8de70cea18cc83b90fd18ca0ef41998ddb87ce33a68b687510eba0c1418582ab21ca3f741bb433383fe18cc3ae86310e920d5c6fc8c0720d60cca663ca7b1bce41dc69087e90ce61ab435a87270cea18cc87e86310c6a4fb40a68c6519d20ef470a8f531bb618ec7168493088a425c2908e3908a6331a87eca890cea2a42875d60b194143161478d3c9bcf19cc5d0c6ad0d6a36225cecba10cea2e7253dc6730d5a1ad453d8d89aa0a1ca253dcd212a0a29ec33986ad0d6a1c9c6f38d891c29379e7a98ddb0c7649147164d898c6218cc6acc3d3179d29ee33986ad0d6a5414393826905f2348431886330c6e29d453c8d1b1a3e19ec33e876514f638e432e8de706d2090c16e8d89062a35645cc922312321fe41e883811c2a4b546ba80fd02a204d4414880301a6109253dc63114f629dc07b82690ea21d743ab86330e9212348ae915728b247e285dc63107a62cfa853c63114ee0be4184830d17be2e6491183d112321fe420e83ef214d42de8e091d2a14f4fb462f4d218c6218cc6908d250cea349a83bc7510eba18cc31b837905b64be27f7d4571b513f763a886bf0eba1ab415e905f060a0c2c1bd8fdd028e)) (q (ReplayFast.packedGroup 6 0x1ff25efce190ea21ad43ef83f302c92f4607081e4845f38643198231045e0b1c1fa81ef1bde2bac6e892ef245e0f8a5dfce291c321d4435a8e2d1bbe1af43ad86bf0c6218cc38f94b10e423894248849d1bde0bbc71185010afa389c163855d09d22efa5d0c82517412ede2ad86330c6a157c2b18e2718c2388a5d1c369174351ec6bf4b9d808609343fe4b93808601046ef83691afd2dbe11483811e252d9e0218dd128c607bc9004a8b8cea38aa241c475090611f4543c2951c4529e63ae87491ea60d649774a7594c238ac3cc8e2714d718647164a618e4238b252ac08527ed23d604280aa91db50746958d6b065e06b444cc1590249222e7a983e31c120a2c0d9809c911301fc31986352952532c71284e709de4c547114845a3f2388a3bec41b1b691ce644590f08de335946b3434b8696012c35a86bf07fa457c1a5c75d06951a064d589dc8cfb00e431b8635011a042401641d383a60462336c66d1c6118a63148db68cef19dc24484871c7519de9668e448cdb38fc32e8de08c5336ac32e8dc28907120c2448e268aab15545a585d3166d15562ea965e86970d2c943452d8d5a1afca3a86b500f60c34a6286810575105631d8dd68697062c0c790d4861349dc5db938684031ab49fe416582ca080429684150612131c314430982ca14b420a834b061208042d78aaf098e155438f8df31b860bec209903f158d15560b28415166e1ad4356872b0aaa059420a943f0cd915560b284150ea21d743188633093a52c452a807504c245d42d3452d861214b439287211c7e05943f3834b04022cdc263860f1b8514b635693fd02c90d2e0b286ad0e9237fc1a544158fce1ad435687490c52422c396434b8612080426385550402131c29681650b5e18c431b8401069619b40ef819f036a2e4c6918f551a6e2f4420a466d8c521c7c6dc94431d5d0d2e10084c70a5a18a438f81650b5e18c431b84010c661d241a587391d5e077ca1546298d6a1ab4394872d1bea14ce1368c228a5b0c2429687250e463932296c201098e0c2429685330aab370c0ef8a6914d64fea299c26b14a914b61008309098e1ad4356852d0e4e12746ca452d80da019439093fb1b850c2635681650e920c2429687250f7d14b63198631179e05942d783090ce6080435a86ad0e4e1f9c263853303be36e43198631179e1af4356860b1b7a15542eb84e10a59155635e86ad2ace506426d45338c6218cc7d2452d8c6218cc8758c9887c718c431b8f4c861318cc0b286730d5a1ad439487e7061214b41f185af173a08043188637179e131c1e781df1a6236c43be822506a206ec6b0452d846a19d468843e38d5a05943a482010d6a19cc395872906121f1c3f385af0c6218cc5e780b31eaa077c26a83e3098f4d0ca1343e38c6218dc6c68fef034a08941a88d6086130804184863102ca19cc35686b50e521f9c68585af0c662f3c7aa913b0b8633e2184c63102ca19cc35686b50e521f9c68586bd0612138c31886b50d5a19cc39581650e521f9c68583090a5a50d2184c631193218c431985d7179d08060b285af0d6a18a431886ad0c6618dc31a807300e2019c06782210d260804184872b01e214dc29980f50a561114a3183e314f2346c5cc8d1f1a163264660877d0cf619f40f086d50dde128440193ed1052317c3d5827311da226447a8ce3027205346968d7d051e35ea1f1c6310c6a01cc22286370b5e01c41108633173a43ac33b83e31a66026c5e743e38c764312184c0730c6618c4038863702ca16bc11086bd0d5a03bc07b8309286a4f2c87583330c7613146ea43339a7a132471243098c6618c403880f70612439407480ef01e60be431b81650b5e08843148d1b17322f7c13886f1066634a46d48d311a8e36ac148865d059a36dc21092c91112133464c43338c620594039863300e21a4c35686b501ee1c9c3f38d0b03be2f3a160c3852339080603986330c6201c4349816500be019c35a86ad040203cc07b8dc30e4e1f9c16093fb166d0b0603986330c6201c4349944a840301cc319863100e21a4c0b285af0d6a1ab43958df30a6e03d41008dc31726077c55742018c6218dc03880f1044241620b2d50504020594726420186660b0410086310c6609b4349834b093a0f8c3908d57152e494c96a875d0d7e0ec44d88e1487c709b454543338402059416083330c6218cc263826d0d26308c96a806507c62f8c35a86ad150d131e35a86ad098e09a46c444c7a5aa384c1e9897f07c71afc3ae9253076226c21a5c6310c6609b4422433386660d2c1608201174203bc15595612b024a7c1f3434b8582059435a875d0c621ab431b87491c260f341e98add06ba4abc394872b1be61fa430d84191b850cce160803727da080413682c10d6a1ab41998c232a0a454c396433384020b0413686b50eba18c435686370e922984611835d255e2a1a160c2010d7e18c435686330c6e34841f1838d05820d2c1108345057e0ccc32484c686670ccc1008d2107c60b041a281ff070205943198e13077a42ec5758d5918c9131e31886330aaa1a4a199c6ad0d7e18dc31882011a420f8c1c682c104420d1415f866d06960e3c19781650c662a5c6338be706660fbc26383bb16ce192453a4b679ae6387c1b283731b0d29d669086370c6208041f1838d058208841a286ad0d7e0afc1c78a970666) (q (ReplayFast.packedGroup 6 0x34f41478def15ae0e2c5308a8a845718dc31a803714b102760e98e25081600c411780a31bf6056c0028d4f007e1ff48bb834f103e012408d86b50c621ab431b8635007629e4115832f024a03ec00380ff005a367c0438d3d013a0a2c200872a8457028c08d8a791bde00fc6fd815b006218c431b835f044a377c1459432800b074c712840b069e207c1178049014637ec0ad80310c6218dc4228def000a374401d8e891b3e03fc092832f066a0d7ca1e82251c12377c715828b05622e7469e9177045500161a7881f108a37bc0e98e25081608bc02480a31bf6056c0188337293604946cf8005001a3a243fe8037000634f41478206908b028c6fd811b14f23744a4d81cd1b3d102e06b80e11a9e071c6da434f83a63894424834f01c6035c2058def1077353c6ef859584ba0b74872434f83a6389411780a31bf6056c01886b50d5a200c0228043007e388c6ef8d4f069e01e424890e505ba1caa1a7c03103a6389411780a31bf6056c40180451c462254319863508da0a542738e271c52181428d4247a98e34f2117c475090a11e45438e268457020406d809c83a7074c6da80f50a66131a0e9c0a31bf6106c11740bf84b209541a740a3845645dc05181d31bde16546da81b101be1f7c0ac80bf0006207420984191c3238241d282471eaa41e414585af1ba20f9419788d9001a0492123c0bf03a637bc2ca8db5083238242098e19074a037c0d88159045620748bb86bf0d5a34f4123809d262e001c19788ed057a0f823efc0f101d634f46a7824700fe02722cac0a301ea05cc0f585338c3638b21b8c5950221074e0e980a2817f14cc1b88db5045645dc6cf80bf1a7a06843ef8def01fe028c40e86b50d7a0494028815d02a2536ca388e271afe12fc145849929660a5428580cb076514ce11591771b3e02fc69e81a10fbe14cc6f747df81b6091ca38453386e236d4197852d82e644da1b8cd9f017e34f4051822b22ee51cc123822f9bde074e3928e2c817f367c07f8b93014608ac40e81d31b6a35b40ac8125065e34ac6e8822f017e093c129834f9bde1c8c715422f814618cc31a847500aa14cc715848308fa14b4711882908da205c27384f925a6353a0e9c0a301e24d0c30b85531c4d02fe05180f11b3e03fc115881d1b6a35b40ac8125065e34ac6e883391c1202fc6f7826905560c3c94f83e0817f36d40ac8d9f0062037c4008815017e353ca4582c90596377c1b18e18817f00c46da815901be200441d8d6d006e028c08d875b0eba18dc31a8047010a00b408c81691c5207942fe86071c4e12642d440a38456000c08d80310eb61d7431b8635017e377c021840b014637bc124834f1b6a05642098e1906e20b246a780470fbe08bc01b808503a600b2117c7df069e02fc6ef80a31bde0924021822f006234f41238e9e8fbf028c6f780bf1bbe00c4021822b0006102c124834f1b6a05642098e1906e20b240e88d4e86e308bc40088150d7a1ab4181828b048e34f4a518d4f2916367c26d946a869f0dc40518def017e377c1a78e19058e1ad435f82ef02e61af43ad86ad03d6136c2d984ff244a1d5e0d281bb1b3e4c2c69e4371814637bc05f8ddf069e08ac001840b22ee1d443ae80ed01ce34f46a7824700fe02740d083711b3d0d3e05f8ddf014637bc124822b0006102c021822f006207146cf81c9039635fc6a7815124924d22123c6310c6e0a2c14792ed1ba1028e11591770146353c3ab8d3d048e36d43ef884506660d3a422c1a1038a367a3efc2471b6a028c6a787571a7a01fc1158003017e377c20591770d6a1afc17b83b3051606ec04e42478146353c3ab8d3d00fe08ac00180bf1bbe102c021822f1c4a45dc0188159111606b46e8834f048e200441d8815017a143c0f247578146353c134822b000602fc6ef840b008608bc01886b50d7e18c431b8749255e03bc6e882470eae0aacab0830f1b3e0b1417b80830fbe36d40ac8801102a02ea3efc17303d64a741fe938d07cd1d5e31b8631255e374405180bf1bbe08ac001881d0d6a1afc704833928f20a2c9fb80871b3e03fc0d1812502b205446da8d7f07660d9417b46c981fe2262051c22b000602fc6ef840b103a011c3ab8dd10d9236d40ac80a3006e021486a80fb11ea382419c81af0249028e05f8ddf0456000c2058757045e1b246da815922ee34f43ef828b0666028a3efcdd1048e03a4134830f058a2d9a3abc04704d208ac8bb86310c6e00ec6958221255e0d14197828b1a7a38240dc931728e205446cf8e891afd1b2605f946088173894318863701c6035c06e8def1a9e34f447a92af14aa38246e8828b28f102fe1178e2504be439405f80e301ae37bc16e8d4e845f11d411740bf817e0da46bf8151172600c4401882928f502fe12f90e5058a18c431b8ba31052205c2058def05ba353cac180bf1a7a139c27592af1c46374436482531c55102e1b18e190c62093c6e8835f068a102c704422b904a2e8c115452d9afe18cc31a8475045e14cc715847d1c4611bc2ad88e888f711d43a8875d0eae18cc3a48e2708f65114422422f8c6218cca5891ae8457377c021884f00621d4435a86310d5a18dc5d0804906ca05a43ef81651c5a2efc7158483049a08bc32e8e2317be08ac0f78dd1007634ac1328221068a16bc3f4852d2306123c712872b1c4e4abc0ae8d3d01ba) (ReplayFast.packedGroup 6 0x1af422686b5016a14143a8875b021e0ccc2c1816516090ccea0c800481471d6c35e81790b72113435a80b50a1a141458385bd010611e406b94a71032225c28d405b800a1af43ad80a300b6363419983711b72035c2dc94191b7a182c242840b097e1df46db84eb0b411f7e365876d21e51df606b86332142139c3f6440b86e236e405a86b50d7a18c431a844500e6122c05985051b6e16bc20543339b1a06a4698405b800a016c199467d80c207aa313c6311525102e275840a8a67170c14a405b816a001435a86bd0c660dc402d85072141016e051805a88f701dca1a440b881631c42e78c68881717342f08cb280b700141b8840b08f650643138533097e016a299c75b0ea215f43ae874917ba1af435a80b50a0a19f47188e330a6640bca07467d8cfa38ec2ae85ad194919f606b86471032225c30094b88c4f1d6c3a8857d0eba1d245ee86bd0d6a02d42828da31b4215742e48ca48b43519c323447b9b4a06ac7088e3506e238f423c80d7081618c431a94191c86182c2998819112e145425f8445092e11ea299c0d725a511ee07686b50d5a02cc155872a88170dc431984e7214202721b8c6310c6a124c2d040a3816a001435a86bd0c66028c1b880870446141c850809d0ea20dc4087875b0c66001435a86bd016a021c11185072142161c7c385af081618cc00290a128320592205c6b50d7a02d4283875b0b6632942e78ca886e30014199cec328690ad630b935e84574624656409d813a38f42758e3482cb36140b2855d0abe36020b2ce330ac6360a051c165016a001435a86bd1b82358415a85071b7213b431990a11ac20ad46dc8dc10d7a1d6c2d981bb0c0234c405195972869043e024810e81471d443ad80a31442161c087c10f04550ad631886350926111426a81bb1a6105960028109017f50d403b812a81471d4435a8cad2712059204ec4ed09de38c202dc635000a18c4224400580b602746cf8005292235aa04ec05b0146027415a8db5033e02fc6a78e290b5a1d6c35e81790b721ad4712850709da2c1a15ac05b14d6028a123c835030902fe71482b50d5a1af405f84db008e00146b5867d1b3e06a412342b5808e00146b5867d1b3e16b435686bd017e136c3ad85b9298e0ccc57b40bf80b6028c04ec6151c59016e05180051ad6189c02d81091b3e02740cf85331b690276713875b000a35ac9998d7f0c4e027435e805b021216e46cf87511c52160415a409d8ab6158404e405b8eb600146b593330c4e35fc71386bd26a636d4a22805b1c46158405f8d9f0b72067c58a85ad1c5102fe71380051ad64ccc6bf86270256511402d8e230ac205bc6fd80bf26a636d423d81570082028c2fe81d30816353c4a580d306e1189e71380051ad64ccc6bf8157014617f435e86ad1c4a136c3be8db501c2189c08481d30816449c6a781e51a7a0ccc9d488388c4f1d6c3be80a30c4e1ab435e84db0b721f9c27f477d8d5a1af426d80051ad63e54a0b935309fe367c01085af016234f41998e29035216b457b4757a5d2343c2de8cfa8907011c92b440b800a35ac0db81b51c1234f4a56916d24a510060b884990b4d0e2e24c946c869f171c8c343358c6218cca1442558bae176464340a38d7a1d6c3568e290b66028c6cf85ad04aa34f427181a916462bdc2ff86030666389c9af8db484ab38a40518d9f0b5a1af43ad85b3000a35ac01c87510d5a18cc31b863504aa011c04294a3298e00b42d784db020e35fc5db82950b0e1234a2d429599962c542ec8cd084ab00146b59333014600146b5946903a9028e35e875b0b6638a40028d6b0ea21ad408481d3014634f492980870092013464781971afe142c87f8bb7195628d2051c0051ad6074c04c80a30d7a1ab42718d4f1c521ad47128507066618042768c6a814700146b581d31a9e034471480a301ea03dc6da8def0c0606d44448813102245dc41b87df03ca057c6fd40a3800a35ac051817109321af4356809909c6074c6a780d100fe38a435a853909ce142c14a8d7f017a204441b822f03d636d2117c603036a054c0f240a39c5200146b587510eb6389c05185ff282e4ccc6da8581036a2c5a103c16d27f1074e023867c8147156c2ae809d9c46016e319863518310036b2b8598800b028c6fd805b1bde1df40e9809d1a7a03b400680050d7a1ab429984db0ead074e04e8d3d01da131a04ec0a3001a00140d08d9f035a36d43a8875d1dad016e006800500b606ec69e405b814637ec01b80ef013a2dbc6ef804b04ba016c83b840b02ce389403d85332679027600680051b6a35b40d795611c11016e077805b014637ec08d8a791ba20cdc006815b006218cc31b82db1c3241dc04e880310e20e2c2088db502ce29d40f5409d890608bc71587231c49016e021803f107500360518dfb023609541288def14f23742002c1d31c4a028c6fd815b000a35fc07e805b1a7a0274092800d01c641dc6f7409d814637ec3188637065e0cdc19a8dd11c120ac4112405b800a35fc07e81d31c4a028c6fd815b0c6203740068125065e0cdca2a8dd0801b03f40208e25014637ec0ad80310c6618d440d881f1046200c23a84791c46016c237400583a638940518dfb02b6046c018875d0c661d24024822f069e21c440f840b000a353c01f87fd000602746e8835b066e526c0928d9f01f6003410382090456)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc439c4449809a012c02487970b0e1d7c201837e881b013402580470e16513ca0940c3802a1b5c34780c2865b062c196928681d703ac24684f9292611b201fc02f007e2fea205d2a5002a0d321d8c7ad0f660f921b8c37115ce0ec4571844915c2410c20543b195da0dc4573840d15e217b400a83b115911126576844906e22b9c2068af10bde0054564878119b22484466902088932bb41b89656881b0dc457383e30e8a4ee2205c5bd15c90f8e2e98aee87631e041c2955311fe406c4528f2f227a484c5598a6315d50dc61d8837115de56f42e395be86e30ec45718aed06e21e0400a8ac9070a1d8c3a587450ef22ba41f1879f0c5e1e742c48aeb0ce615f42c08a9320d6562c1b4956887c71e0449e893b120e23fc8cb901b1e5e2acc1f18ae529d616cc56f86b10876499460f903303fe2bac65c8a9d047a0bc21f1c8ff20363cbc559893d1276578c5e58ae087632bb41b88781002a2b241c2874d0e961634aa988ff2036229479790d115662b848208ae50be644a489e8133067a2baa1b8c8d315e10cce16792ea85c3143430e41d38d7a1d6c0e942d58b6613fa0e9c5b30a5e13fa0d3c0370c6e18d424141638d7a1ab427140bf80a2015405f8136822310a422a410f90a604d205fc829111a1152021c47d100500160029419008502763fe917703365352021c005248a010a02dc26d21bd010e00286310c6a1ab402186bd1d75010e02d800506e2010c07080df02c638ec6f880850156382c0db9027013a154c6b7409d86e2528c2d785950d7a1d6c318863303a616e4549866d0459010e0d38043013a39142a98d72813b027431880050eb6010ca1a942d00b60dc40d3943f0d7a18cc05f85b91a7e043c088822d0cea2ca42e38b46845b2d0c2e38b268223459459e410f8e924e3205fc10f0d6a1d7431886ad0c6e1d2439592af2ac20d749729076813b0014021943500e601943188a93034e0dc402d803d27f602740cf81b11abd027604e94770eb619dca1f87510c6218cc0878f550b0651742d780bf0bbe33846728a430cf219d408840bf813a06c46ae409d836235c2021c2e126260b8409880bf00b60d1c021819f0665010e3568749017e0d1c3e3832f283a00141b881a70cee016ca1f83e300864ccc16a40438d6a1ab400283710e5603bc134875d0d7e0d1c1d887490f8e0cbca0e805b045a102c02180472946424c182848b0139010e6a48d4b00863532205c59506d252546a243e38eba1afc1d88da31b2236640b080431b260d8c2068d9c808700cc021916907a20ee457740bf87c6069c00283710d6a1d7431886ad0c6e1d2439592af06ae02ac01080be87c70b840984333836e3662170c47b00090b560b081531b0508b601f805b000a18cc11681e5058a20dc41e881125a6139c85082d5100600cc6ea86471ba50b5612290e51b9108b68bd948a82c703846a9409d8d6a1af4280886280b700140b181a700b611ec07381eb14f61654a30405b800a016c04e816305aa08b423d81eb1a8618642a98d5485ab08b4a0c8d5502da1d4435e875b0c621ab431a943508922a4c09593331f2a124c6a880211a8a160c2708561108e16bc129c2d5251508b6318863500e6146a0d3d0270009058e02d80050c6218d46a3864f248a14140d38db9008e00f431b863502c603746988085005a041c83b81a7008e18d431b803d1b72058c06e8d31010a00b40838d79283236f4305859501d21d443ad863304d2424c2458db70c52160c2b0861f19ad07be1f88aea82c7058c2ca81a71b56010c6e18db9090e36a4129803303de1ffc42a8dab1b86094c3188a930c524b2a0f7d4191b7a055ca3e41a79b8636e42438d61034e34c406e850503de056c0ae8daf2a7636f20f7c1631b5216546d580431b86094c019803d0c6218d43fe9177045a36340f794da845b16546d580470c6e18d40468e89005a35e407d935483df12fc22441a79ac207bc0ae81a683df011c31a8637007a021401680fb1ac236e46e181631b5218c419980e31b5a16546d581ef07c60b1417085a11d1236340d28627024a206c420822d0815189e1979603280516862ca87510eba0dfa1f1c595008e18d431b803d010a00b43a8875b0eba218c1f181190a3b07441bf43e38d6a1af431981492ba50ccea638dc302c636a412980331b72121c1998801114612fca0c84871b7a182c28e43338c62011420541a7a83236f20b1cdc3066636bc12c92451b72121c31886370c6a50646de81630a0a29e49578f5307c6074c6988db1051611245498d8d01ba12fc6db81a7008a40da282c6b50d5a1caa199d2450c6218dc13282210d6a1af431886ad0c6e50b427092af298902766e28005013a506430e847b0c6218d41998497088a14140f5451b888a141635e86ad0e390cce35686b50e4d0276922800480b70014319805b09ce4284a1a84930139028e0a8921c80b7016c051833288172a4c6db4333800a49143188635000a193c05a86b50d7a189c2828e370c6218cc19940a380b602d400286b50d7a18c4319844d0146409c92285051c7e0cce5868333161505962d685631065028e02d80a30d7a113435a80b50a1a141400286310d5a18cc31a8b0b161a0594270844515e6125c26483331a81059600286bd089a1ad405a850d0a0a05943198b0d0c622c2c31a864f1b4e0cce33a8b0e82cb) (ReplayFast.packedGroup 6 0xa3c3b2878100d2019c035806d2446245448788cd2036006489e928519b20fb41f8845b0ce61e741c285950dae15722cac9ed14da1c24511455d807600f4b07934713a9116e01d803d265629b436b8654881b46e42c180af051e1d943c0806900ce00ec01e806b00da103422d89910caa4d1c33986871306265c1c2879d11fe00649e3445ba372160c057828f00d2019c035806d003258bc2e389852bda262a206d1b9015e1b6c2ed8986851f02bc3b7858300d2019c035806d237226641e89223121e406c8308019051e0a04b1689ee851f1bfc2c180af0ede46e44cc9223121e406c89e8a7d0c660a3c2ed8a0a851f41f42e38a52815f1654147875d0b2a02bc147845b0aba01ac0348391070a1d442068987015e0a3c298898b0b7a18a43fec7e71d5d1d46057845b0aba1d448dc89848ea3153c2c1455da372260a22dc28f0a0a02bc2ca84f907b60f7c4c289870ffe2642147c751015f160c0578a8d05160a3c4f9854f0aba276a147c0af00d2019c01e806b00da006422d828f0aae3ffa22dc5830b2a283c3e491350fd10a3e5468069007201b422d85a5148a163479340af8b2a0a3c3ae806b00d202bc1978391040a00e401d803d070a3dd42ab8ef4815f02bc3aeca0b12d614c439cc5c914a514c63728037007a1ff2057c0af09f227242989035138d14c62c1878100d2019c035806d07e200643e8891f10ee48e40bc9049139a05fca1840af8ece160c3c0806900ce01ac03680af13920f6c4ef83f100320c743e889ab12420e04466879d0c5e1ce2057c06900ce01ac03688190eba271ca18929f0a621754057453180da019c034806b28621b94145803d0a6217244e6475d87b600543b385830f0201a40338037007a01ac0368019063a1d744d583810f3e50249c688ff13c202bc80d86de90330a2c7b187ff863a26ac1c0858307e201ac034806700da00643b385830f021f4449088cd0f3e44d4b2b428f8a0a16542c1806900ce01ac0368a6f140e1e0414789d309f20ed41ed896313da006418e83f113561f441c0891f124e21dc3fc8ced24710a3e2828a6f00d201ac19783850722141401c8037007600f44b181231cba3bd4785828f1dfa1c9426e47fd895e138a39cc673265628222cac7390b2a17743f6c5c512a91656035806900ce01b400c8505007a17442ee8eaf12d6258c21d80050b2a50c428d85a5129a16347fd45958a0a258c01d803d23721f9c2ca892a8efb077c4b5475d807200f42a885531e3d1d468dc899a8e731d448dc873913351d46035806900ce01b400c8037007a3a8c035806900ce01b400c8039006e155c7324739813625ca38ed03d0f6e0f1c4e3446f870211ba384c28115051b7e2f78cd88d7f17bc37987308d031b5c32b46798c5645f233bc3bd22e119b61ea817f1801160e20285830cda28144bd963d0bba2852336c58300d601a42028a9113ba0e441c28629807200f4313cf0b0aae3f2a2dcc9dd063a1a022c1c00f080a160a2d0c3852ad1160e53485d512f515f622990ae8abb0f9c27c448393da14144f9446f863a26aa206c3dd09050fa65488069007201ac03689dd072230941c2845b148e169478442f381961c2c20182f305da1b141208cbe824f18ac475885723d10066206807b024e0fa42378019080605342ae857d21f60c741c8457d80321014120846d215a15f450a85c514b915f600c824108da42b42be85f513fe17744aa457d93f617744a3455d8f2e0de41ba875f048211b42c3446f881a01ec093845b297652f40658e1b2086065a1f4c127081a01ec0a6840307d2032cab5942303b10fa6206807b024e085489a85a8842b1e5c0a685812c921d7c19e4127881a01ec01b803d080a049c10a83e9281215742378a2f14ba17ac1a48a6888df00dc01e94090bda17dc50d8349143d0fa650a85ed0be617dc50189ff2c0e27ea10ac405042a27f21ebd277077e305a10aca47006e00f4a04855d142e28cc2f78349146d049e206807b003252eca5e812708de085425a960f197d085628282150bb6291210ac01908d6533c25f84050afa28bc54484530a0a2a5400c91b91a721b5c10a87090b4a2a444ee874d0b1a0f5c4da83e91fc115f628285f70bb628aa2aec55d0be617c4517455d8b42291a237c5b90a0a10145b685050be6176c52b4127881a01ec00c84050afa11bc2c1855d024e032c2dc85ed0be6473452545b98b8a28ca093c55d080a103403d857d0b06049c51985a18bea285a2aec405081a01ec2be85830f4e006423795bb024e285c51d8a3d09421b348dc89890aba23dc46a8c1f1481157613782732bd62792093c405081a01ec2be85830bee288c21d8a25007a049c2ae85a514521a4c33a8ffc8b2b08147c04127824e28a22c1c01908de00dc01e8a47151229dc21d85c514ba56ec51784531d4234e404d897a8afb100c00c932b0e0a404c12094cf09fa032c88a872305d9146e3cb8015063a284a282c7790dbd13e600a831d156d120e13b86e728e910362028047009a10342418a3120ca100c2244483809a1014206804b080642fc52485f114be11242d9847b809601243af875306fd112602580470d8a1ae417b440d809a404c025804700921034224840305da07649d782f903ba120c5138a190be628740c9894908f6278a241c1dd0bee17d451f8a35032625444f3847b8776)) (q (ReplayFast.packedGroup 6 0x48c2c68f1c8747004c4ee8c252c650cde1b783a305f61b643e29135066e0f7449585dd130d0cde1d182fb0db20dbc036850500d60f5434986f90e5a01a43df8015072244d40098337078a3094314846f0fc61fb219bc01300d227e419b921f29bd11be2ee8628878b1d9c01c8037007a0f141c28f211cd2132c4e443c5807200f4783931b07890f56009872923461bec4cf43a386de01a40338039006e00f4035806d0db244d43df801507220e8c7458f011f2e0e140dd943087470e8c1c283c5887627221d1c039006e3bf474284cb0c510dbe009800e85831bf429393bc851f0fd413a963a84df06847a0412786262fb2009c26f07aa195409380130f020a3c4ed84f9076a11bc486428f87aa0fcc37a826f00261e04797892310c2327449387f9123e21dc093828b0032469417d8655007200dc282828f13a613e41ed83b512c6120c2109019036a48e4069836f1cb50a3e093826f00d2019c035806d051e0ed41e784f928610a3e1ea83f304de004c3c08f2f124618ac36790290db209c417d89270ff221742108297036a127c01b803d09c6130c4a04013824e0f5413783f304e219540098f2f1246247c493885d10ee1fe4546850514de275c27c83db076a25ac4f7951b0789004e32a8a8d0f0e1b6428287ad024e0f541f9826f04e20a2c37a80190026005c5378a7d13ae1b3c31986f909f20f6c1da89ef0512556c97b412784de0a2c00c91a507aa0bec1f982710dea19543d3803b07922da41478787151a1eb428286d914de29f436787fb040a18cc37c812713de3dc47b9849f07461b1a147c3d504de2da432a8f2f12462174a838a8d0a0a29ba137c3d50caa09bc16086d909f2130426f901128ea0be413d89ef138e1e041f983851e5e249c3fc828f0839137e137865507aa0b0427c86d90032160c4c189990ece1e048d283851e5e248446690210c5e1e744cb86730df21ca43f39656898309bc1ea84f90982260c4cc83130f022fb41e0892a898319541ea826f05821b64a3a86bb20220be401b803b29fe0fd427c85050dea00f426089d313ae1e04797892310c24ae405a85310e4a137c4e490470942141c4e5453184de0f5432a93a10581130617c83d507ea09bc37a8313233a0edca50838517da21ec859877f0f121e1c4308927148229f495c90bd0fa608a48cf90ef0e421c8c51484ed1fc90b064cd8a8d20221b7417c947509f209ec4ed82c113e509be32a826f13362a3436e83b507aa195401b803b0f0213044f9827b07b20af44ed83f31e5e0be41c2915889831e041da83d50dea195401c8037007600f41fa827517da1f3c97d96530e6e0c4418988ff123e276c43b923b13560e7453989730702107420f879d05fa077c0cd836f0cad09be1da806900da1b843a883dd04de1f9c2d48337098224dc2ea89ce89830f541898bed0f0225ac2ea8234866f01ac0348391007200f44f785a1138d09be1ee83b507aa09bc17c833713de271c3c0838507e64564b29433785f20f5437a83f504ea4bec19b831311de2fb443d87810f121e1c4308a4114fa42f4210822903ba1df4ac582350e46188a19bc3d504ea1bd41fa92fb007200dc49b842103ba198a137c06b00d20e4436c850507aa1bd401b803b057a468c13786bb0ce620641fa87cf11aa0cdc4e9893713ae1e049e289cd0a62165219bc3d50dea0fd497d8039006e00ec01e831317da1ccc3c0896b14de207c19b81231df239a47908ef30c7a508c97b92eb0982282a19bc03903ba106c5aa83371e05207e98d8e91035a107a40cc3d50caa27bc24189c70f021d9c1c28d5b0f391d464cc83d507e600648d286550b061b844c187750db20ed43c083851e5e248449388cd0ff21e74317841f0ce6265c37c872912561f9c0ef898c8dc31b641da83d50dea195400c83df07b646942c1892b238e261413a87cf25f623fc18e89ab13320e043c087670f3a18bc20f8673132e077c37c898d0fce1ca21eac655003226fc1ea84f907be260400c828b234a01a4033806b00da50bc3708655003226fc01b803d0de6269c7ce94091366175c4d246e180320f544dd8781063a26ac1c08655137e0f6c4d18273238e019c036806b00d250bc3a880150a0a26dc8eb92fb278a23fc20f89ad0c5e07740ef89b91366322c3f38d1687ab195400c89bf13421b64370893100320f5440f89808dc300644d08655137e00e4370883310323c5a419c019134201a4035806d0fce26ec1c885a9070a595c7e146e18032268432a89bf00d2019c035806d0dc22604a1780190a0a26dc01c803b1a6a1f9c2ea89b28dc3006432a89bf07ba0064370481f80320ed41e0947504f6268a370c6e11375206609189308fff01a4033806b00da177ca18475d877a1c761fa871c8ea30ed427c471d84ea2eca384c3c710e91b8600c89a30a9e268232bc6732342396232ac5df0bb6174c7579135128118fe36d86dd130d18a64a081231391165685c89c88b07266c28289908abb0e0485b445b807600f43708656881b45643e9428f879624ea057c28107ee552200cc45b0b0602bc147876500d2019c01b803d00d601b400c855d0c7e243c80d8cd9081a19cc9958a252812176c504440d8b0602bc14787810aba24544668917232e116c3b2840d2af64b9a2aec0af081a1b4c14787650f6e0ed481a84f90e39116e2068583015e) (q (ReplayFast.packedGroup 6 0x17602e8b950eca1dac5cb8b5d07b6168202ecb95154e01745cb89950b9e22245c1405d930e2e642d083db16ba0e1402e8b53253e05e40508b7903262e0c35088ff2aa501762d083db16ba0e141da898717321e04553898f13260fcc7978921124e21ac46687f9023a30cc810841d083e122412b816105f20bf40ef880300ba2e3441488a71f3a028409a868316e654d45bc45a1930e2e643c08325206a4fcc1d68b5307e63cbc49387f90b422a9c5ae83cb070a3f0420f936121023d5439d8f0c931319cc6194987a68226145c687c9001d26162ea8aa6930709d41fa839c93031f9c9f2406d862601b24bdc1af1d0125ce3b48d148c831d9c46388cd0c821e740ff838106ad25ae3e187c50e9a4a4a45bc77710170c4c562426784ce09b41ad4679997e100c36287ed04764c8a330c3130cf116661148660890709044b5444389aa110a151c0f105460926a55880a821f055c2cc88b7007902ee1e1848280130c741ab400784924d1440a80bb000e0024087496b8e064b4423280cb08060bdc141827f11da00b40a3833c92c70fd494a495d84c60d5a148ce9d05223dfa4adc4072659255608d838106b1253612d95ce928f1eb437c86d90d8d25064de88ec8a5714aca24468d84721a34b3244698f2a1c0caee90ef08d2053411f8a671066161a179c7032656404c120911308ca100c17980cb09fa1c8c283493b83ce07a403d49379216435c868433f867e474414c489b8dd21ec425792b7111513c63c584530dde17c42548541113613c2143c34f04aa33ca009c013050d0d2e009834a8ccf004c33349318026344a495c01319710ea600983a891ef004c4d748f58026414a21fc013087d23b60098b3491bf004c83148d980264012469c0132c09228e00991169133004c9f6489780265542445c0132b3d2226009936690eb004c91448718026460a191c01306452156009915690a7004c839484f8026501a424c01328192116009905c907b004c92e483b80264afa41ac013250520ce00991f2903f004c46f4819802644aa3ffc013202d1fb600990f48fc7004c86c47dd802632ea3edc01321051f5e009907a805b004c016407b802601ea25ec09509791dfe5e290d71c0d1df60098bca8ea3055409a400d890a0032336c7750cd908be06c822e8e7317f44ce42f18dba0bc2370c01512b51b263ac809a8caf1ecca7942558b8609521d0c6f50741148e255852289fb1c2c27e455d877e1572092c1510249044623b81108cab0664364463f87a22e7a31ec0d12b0518a619496168c4f005491f4357802a0d5a1aec01506b90d6600a83588b7300549f345a1802a4dea127c24f27c5165636d930086770c4c19d45838eea46f22aec775180114c63d48b908a0b1b5c70644f98f62543a26fc013093a09ac8b9412581fa0492217c42f0c9d130e15494c28983054407e856306865002006c60500190f161e983c489071fd443b831326d21a741cc446f8f1227d222dc3db206911560b0815f0f3d102e3058f6687f70acc15082e286b700541ad43df80262cd487d43d78026312a1eac56322f10276017809c803300645a38cff0b9a327a00cc0190bc2172c59443c5879a0f4454d4343902e223405e800b08a90cdea7280ad055e52aa184c45325c106b61ba927106f10576065870b234d026e0b8840a80db1dd41df827307ae46f4207830880d73c5c0d68e9a80d30094014819680cf106c7e3403d82ae04da01dc3f70dfe0a04177400d82ba157c00688b711d100e62188342806f004c024919080332bfc2e78c84802f1a2c3934013a9ee005c00c80130bc225ea00cc013003227141e2801500d2019c01b803b00d601b450a845b22ba00e417c82fb133e18fc15e833712f500e60098019138a00e44fc83ef002e0ef41e2832f0aba16e201cc01700260f544bd91c3002e004c1ea897b0072178450a4039807200dc01e94088073004c1ea8a2f00724df450a4039802600641ea89c50dee0f1400a8039007641441ec899f04e20bec00b86d312f646943d28037293e026c2508c9287ab1e441fd87db078a0c7c00b94e907aa25742e78a4a87ab174c00bc017002653dc54a43c5878a005c3ff89da878b01a4035839129ee004c54883850026005c01c803d2a0a189a19bc01700262a542f08c5d1429005e19b87e1002e00541e286ab0f7d0f163ee8336802f0f5400b806b00320f1412183de87d31efc37383e087bf0cdc3c8806b00d20e441ef87bf0e9a551a1efc3370f221aac3eb43d58fc20cda1e2d595066d0dbe3ba9266866f0dbc009833714d225ec0ef806900ce07ac00c89c5007200dc4cf91a505f60e8e77381bb1ced0dbe009836f13ba0f7c27c436f802625ec197833714d2077c034806703d600e401b806b15220e441c28e78866f0cdc282801300d601a4033806d22ba1f8c52785c912c50cde0098019066e27143f18b4c866f0cdc4b5801315221f8c39c433786de004c00c8069007201ac0368337234a44d47e48391074628544e48629243e0e142d28f0913f90e8e035806906de006419b91a51f920e44009803d00da0e8c4bd8937243e10ec1c285a5194e25321d1c36f00320cdc8d28fc907461714009843b078a0fa44fc43c580d200e401e806d07890e8e1b78019066e46947e4876700d200e401e806d0b9a10ec1d183c58fc6487c4e685a51466) (ReplayFast.packedGroup 6 0x29e62ff86031eb929de7af860d1fcd29d62ff86031ed929ce3f48a6f9fd218347b04a558e222952536c6dd21f11c0635886b90e5902c6a5180b129ca022c28341ada9ea053438081ac94d70a94a0584d10d8d29a63f6852a94cf3d4475581a11e51298e3c0902c94c316f45944a5f87e6472c7974a5d8e22558a52cc78107e20c4c7f9902094af05dc89b4a558e321b1a529cff5081e3f3a285c6fd0a15293e24e84990e5d292e3cb91f489cb1b6c2724a49a1664222523c047009a140a522c23f0059290e2528b8e94830c2c186807a928325041bc4a3fa6761caa3a1c6db0e8528f61f7920889cb13943964a3b82463ca251bd03912c528d61f983ef15e128ce231802c946328c47b48603201528c6300860f1edd11de3a6837688b33e4416382cb1d7109be1378f02882310a423b845880cf019c7cc84111f5928be47683789373034c0f248f791ee4caa4a3c6cb137114ae37e852a832b1b640ca44438926110a47ec633128d236637e88fc8d931d4c36445b98f0616e204ec0d90139030e13580c287c71ec446c432387c62b9a133c07b0646099a515c23306f52826a558a08945306244494a278a0615d40ed4a25a96e4c2a509c7ad07ba284a511c115218528860ba85a89427284c0cb4a1b8aee07622f3ca1b0bce2c4c2f48b068bcf179c2f78b2c94372cdc58485f5164528663078bd09413282442344ada422125425692049407286c2ef8a1c8e73100c4ec46358c6a1ce458385f7162918d65908b2d0be22c4a265c6350c661af435a94d0898b132c75184c51d4d132e26484cb1fed269e4769612933303e450c4985930a2cdc4d38b20930b26144d3899893db288450189ed03563b82510ca0313da3baa2b5c7890f9a43dc2b54a05836e067c6cd49db940a276c73781bb1dc1276e0d481a51cad275e4eb89db1dd912de25b88b893af06c44eb49ff834a27fa48ec02303f6247250fc109032d266e4cd8d0d1a0d285e1f383e505620d6a50aca15142e3bca50ac1b11429287650d85c91965286e58885c7160d273606b80e31d81272698581d487d327344e48ef081b7036c06e8fb680d701ac7b041b387d20f920d7c1b3035e39a2003ce511cd6001c73a4a19a87601ea50bc1b71e2d28560de8f60942716bc08b4a03837a27b40d28f36932f280c4cb819f1dc912b626e86e5242213842568446941f51fc54e83d115dd282e0cc81af1e95282637482a50d8d281e0a8815b1e6528160d8819f036a39524d6c0df1359280e0d88997932e3ce24ffc1bb037a39c24fec1a103463a6a4fdd2ad079e2d5a4f3c0d513cd26ce79181a51e9d105e4d991ef1eb2105c7cc49f98eaa04624facf030aae3eba4f9c2ab2acd27be8968184875f0ebc1f349ed836206dc0cf8ee285bb0b741ba49e782aa001a04bc4b1012d27760db89dc93cb06ac0df8e6e93c70eec1e983cf16c90e8e1d181b50362396a2f0c6ad0d7a136a1e2c3c5155a0f2456d4287863a0d6212ac255050e17842e78c8093c3544ca6442ad80f20ab2190c32106b501be039806f0b490ab603a85a4853b0ab414e49df879a2bba4eec1b5033e39c24edc1bb1cf9275e0da8e6293ab029c054887293a70a7c15786c6937f1aac59847a3937e1e8c0de81bf1cad273e96c8b46937f06dc0d881b51cbd1e8e73d81bb1dd5054e0a989be85430a8491e47a18f421ccc3d149cd836206d473349cb863a0d6a4e4c1bb1cfd206e4d2881a835b101420381ac938f00c401a802f1cc126fe4df8ed902aa3ba20d6c7910359054e0ac8152938b012c12e807a937f056c0ac81511e5926ee025807a86ab098c134835482a7057c0a98eda9373474c3b69192936f055476f49b385f247bc20c8f5a935f0134245807a935b035406d8e508087011402149ab8db654024d3c5ed0bca2cb24d2c82328f50f0e47481a3104a028c41883c3030d268e3ac874f02ce05d42c049a189d6191c9ad811091a70c94469499fa55a2b241dc8a9a800f0b2400344c188f213a4260499d933a13242628ea4933b3fe42658ea89337341c27684e91d9d09be1378e8c933317a458a4997834a3bca4cac3c704e61b4c5f083988caf0d2c32b4993802a18cc3ca931c93231f8c866498f87ba433a1ebc17301ea0f5a384c2730e11121636286bb271d004e0238012821f04042429657021d263626a80f1092605b411194e5283e01ec01282191d99262e078849326190ba63d282e888df0c4c1db877108dd261e8a6841f02a605842b34985962e17cc59148db91b617a42f68b7491b72e2c2f28b7e914f26f40cb48898092012c1ba486ba75e076c0eb80e700f51eee025826100f50a4678d8fd71d3a06e414843398ee61ddc61042919e363f5c7bf829106711cee13a93fe8e7317cc2fa8b048d430dbc46d90328d071d541d5433986722a6a115ccab045519b6a5d94bd032d08ae115873919e91686091866c8897005418f83db235901762258b6307f20172225c9871732112c5ca854f16ba005436c89851bfe2e32225cd19172d0b4e3c08c32823b0f04093405d954e01742ef8b9680bb2e5402e8b63154e261c5cc83f1077626145c6811d16f216342e48b8305a617dc5b985a10dca112a2d0d513154e233cad3844b8bba2daa169d513154e3f5c7fa8ff10f76177430a8b6b282a0b4a08ec05d16c62a9c4c38b990a9e2d742e4844b1705)))) (q (q (ReplayFast.packedGroup 6 0x15a491d8cf68adb0fbc13a83bb10de15b467586f50f024f122d1cbd30b9a2eea2b6c17f10fa173465140398072473223dc527148e1bf427c888b04f254b21d0c68b14d5066eb00817d880641043af854b0a9211ec47b867882f73abcae48eaf02f605f42ef819b19d633246818c670be2168c45f88b3118223940bf85410dfe100c4d88d270f0a1a94613831d001e0a3c692890b0b9a19cc9f08ca2851f404c2b6927e833717248aa8c4f19a232cc1dd83f11c0e248c472840303360f9c7eb419b84ee0c147d1954904522f1467d417d9d5e05ec2ef8b830bbe3abc0bd817d17ce33ac6648d0316fe231485989b110dd05f60be817f22aa066c6548bcd09520e841dd828e83371e240cd8b7f118624941f88e068337415c5e3417da2aa33446598bd30f121f4c1dd8cff0f12258c49387f91242248c472885d07ea2d5437180150dae05f47588653171207fc17d842103360a4a0bec6730d0e05f2371ccf711ce2fdc67d417d921633ea0bdc5df02f605f45c7966082fb05ec5c785df2ade05ec5c786ff0bbe1ec40be8ca919ce31f4379878108060eec1f887690a9e0e548658c091246248418e9197187a2334a938b7d19ca0c143718c1f19c105f62ef817b171e100c2ee8c710bee43441dd83f11fae248c1f388e504ee0c147d1954904522f1464d417b8bbe05ec6338c45187e2ec43c485f70faa24846319661116648ac3a98c8d19aa15e20bdc5df02f655bc297800f171505ee2ee817b179a31f467387811e5e40e40be417b972617dc8688921123e22cc43b817b24561d4c0be8be50af232349d1417da74a05e41dd898282f7434448f88771242233445985f71776327c5088a0d07760fc4aa6920902fa05ec18b955324aa15e43a884512b952e4e6628ca9178e1e141dd8f2f123e21dcaa68179274a17746384b918f560c4c3bb906c971f1bfc3d886db245612bc29784f90eb6592c270827f245a017c4454b8d8f02594a5c5ccdb0c3a079c7ea4b5587ea2d5248dc91b274903a611d82ef01d20bda2ddd06107de1cfc2dd4b838b92313a338c705047a19c25bfc5f10b451f4e8aa8c1307822f4a08ecc13023a2f4a1e0c3c10fa52deea04909711b10ffe1a5832d07fa0ffc88c419583fe06525bcc3eb2759112648f90e12bce16c21ffc3ff089123460c9948311a115b6099856c96ef0f6c9d646578956195a224c4bb097211240164b739fd23cd42af8fea93d714f44f54b6f8ce624da241c4830cf11a96189876b0f561a922d1c17f0b452db637c87950d165314246883e85d31dc41744a6b88be302a504cc830dba0aac5048a6b0e012dae0598847151655cc36d808b09b52d9e1408cb696cb1ac426d4b6388062dda4bdc1b912f52d7e1f7903093d71ddc4f54b5da54a0f944f64a378dfe0c14a9548ef9e2e3d840cc8f4a8fa70fd451b88ee846f08dc9ab439b87e20e6c3e94b5596aa381a5abd65316ab40e44c1432b895e523216ec285065607f2074c08d01d2073416e80cc9283550c4a04b538ac63f8a165c2cb059a3e22358c6b10d721c9a5a8c6c10a0d2d367478f0503423d0a59ac889145d2cc6348868f00f52c8e24993809613439c1af4af78d621ae43954a3f8db628fa515c7530ebe28aa573c4970f752ade35986bb0e55195607f94870ca92a9e10681fc943f021c50f4a959cf606a479b4903920615442a98f0e9523162c58e4a8b81e22a2ca724a8d9556163c5504a8ba45a0df2544c9ab00b61d0a541c6e52c3929ee078930a94ef09041ba4a6f802a4c724e0c8ed27ad2696a7c93f691b7269441b43e38dfe0f8a427c5930ed21562405c78126d61e722ffc7670f390a8e15187490d5a1f1c44982a3109e44ea20cce490c1a3712151ceaf0bfe202c4e087ad0db21f149938a6f08161c4439282a314ee236c5bd8f6b08323ee253bc3c9079e0afe2de8ad0854709eca8582a3057d27063ff880b8bfe202c4e08a770b7a314253bc9c10b7a31042c58f191d6a31245f58a7716be08141e48f7b1eba4ed489c8a8294ef2fac3c48eb5189a56dc47f8bd920363cbc5d649c1938216f453783b7077230548c68b8a93833ad44e086e50f8e1d143b180150b7a29441f887890bda1f44490891f119a14f44f58c11181a1dec6468675181d270678c85bd138127ae18983b713d527062e889c094a330142a78cce938332142a78bf48cc31eac330480b901629dc983880b14a231644e08f5d03be29e62e88b0294a3294453bc5d515e129468c6930714a217445fe480ba60e202c623874b002a410453d480ba60e311c3b18015101629e4528c3b714dd202e528880b0b1629dc7ae480b87e2202a53dca7b0ba230aa53dca7b0ba22fa253dc5d10f1230d4614880f2b6d29e62e88bf294ef077c9624a51876e0eec9624a0f8da629422ffc5ff1d5d278e13f9166932b21dc3fa899492bf278c50745ff91261ffc4af440b8bfe102a537ca7914ed257e4af87e914f629ba543c07724d12a0e3068b5094f751fc50783cf0bb22d924afc89312be1ffe0c987fe94e709e4016495f92be29ca53ac521263e58ac35d829f2a55102e543840b1ed5257e449895f0dba24ac47082111505257e25785b30ea61d7c3d8892b12be2a0a300ca7514f517fe2ff86030c023d92543c60d0c1e40224afc21112bd2a0e33b85d5064529f625488bd1d9529ee7b7860d2019) (ReplayFast.packedGroup 6 0x52bc168845f0472062c0a3886a85a31e5460594af08ca2912074ceaf2b9203a20bec325051d05ee297910d21a61aec9a593f725d503a62e480e8823b1acc36e8e8281d305ec01c87b31d5e177c4888a5b023a0b4414083fd01d2340c6598c8709421bfc65986f322aa33440be8cfb079e2f5a168c9111a0645545e983f307f23fd208ec911023a13fc81a82d107d504764888d0319a21e248aa8bd30faa2484466811d1825140629786db09c113d637783cf88a6227447284f517862f121a5d0d119b2333a183c91109fd0b4618286ff25d505ee2e4817a84d70fcc898417b82f600e475785df001e0c7cac289111966334452d915521a2248c44e88e504d603a465986f322aa321c2508cd119661ecc0be8cfb08a62f1427a8229016a46a2135d0d1124621845c483cf0f121bcc5e983f323362434114838119fe0fe41ba837702661e5467d893708a61e642b540e98dfe0c7c943955d07fa0cb4140834b211e228c3f181fd068a03a20bdc0391d5e05ec183826b001e0fac2d5915505a230242808c0285a316ac8aa83eb05a214045be9035179a2da467345018a824344254891f21c244742d843079d5e00e4135830688930ed48584307801e05ec2d59155060e11242d58252889312a413d854108924342183c17b05a316ac50e426b8072173c0bdc17b07d64eb42ef8b891826340c67f8b69206a2f4a0bdc27b0bbe57ac6098d03196633448688921119a0476aeb8cfe80730b44757811d02f600e4135817f0196149c36c8f9d235647345238307092211ca265c6d918b505fe36c8f9d02fe46aa168ceaf0fce0472135c26b0fce3f2416885c918810c3e466898884d71f9c7e482d10b922fac62681230eee0e1429e858d2aa6240445585590bba10d48978c2c807305ec383803882ff0ccc88140399d5e04740bd85c907820c3c669926b0fce149c36c8f9d235609ac01c8fc902fd0c3e1e085270db21f9c7ce91ab04d60c3c01c447392763f62187c7e70db246ac3398f9d1f920c14528878907760fc445b8c11174e1da42c6879b04ea1bd43e788fe80730ccc18780cb05e600e488a43c1a0821d2c9ce417fa58605fa0cdc9d12616066a199c06f240d0b4682089050e9606ca0c6c66327de227a0bdc11d1d5e256c0bd811d1d5e06343f384cb25ea56720c6ceaf023a05ec2e4818d18821f9c97a8472831b0b443d685f70a7a1b643f3818d25ea433c9088201189a1654624858d0c222bac37c8332831b17dc1e087e71d2e4e740c68015025e177451d8be885a330ec3f392f505a1132e2e48c5088e7177461543c18bba30b2168c5dd185105ee08e8eaf12b60474757817b041b00549ce417b841a05ec16892c30fce14f42e4817f8f5630546808313070a1e145998867100e18ac9088cf882f708340bd85c914a105ee0bd820d02fe17245ff83f10fce17dc1e0417f841a1724239878907e205fc70344738a9e32c2106c17b2a261b6437f87e7171e4e8462d87bf1d2e48441f086c50e8a0c1418a952b23d6126c53d892b08d60af4338820d0d250f062018ff485a31724669417f93d6247a0bed013299e10cc4c9417b82fa05ec16885c917922f041dd83f10fce1e243798e071246247c43b89eb0e7e2e9cb1e8fc9176a30f45a7417b82fa0f043f3817b2c7a17242658c1482f71f9c0bf83bb02f617141dd84cb08e646fa265c1230eee555c98d417f82fe31ca1e0c3c10fce14bc9d0963d24220f842ca82ab25d61cbc37c9563092e1a4c156861c878305f43f384cb0b92177463a86d90f1217dc3df83c1002a2fd2265c5c90bba31a2239d49f0daa16ec42b417dab8211cc0be84730fce132c2ee86d90a9e1efc00a8ba4899717745dc447388e60ed43f3890488e711cc3f38e97242205e428084cb07de17749088c9918fe1b6431587850a7a1efc5c8801517f9132e37b82750f5632842658d1e8a03177463944cb89421b3431586a92a9911ce1dd83f50fce3a5c0bc84730f022d5a239ce9702f2260c43d92110db2316c24f847316aa31ecb208cde88e731bc8238cbc85a317245ea417f8b8a32d20bec5dd177905ee13a8c73191231fc0bf8541095217c45af411d82f61c1c2ef811d02f63abc168956b186e05f42e28c4e85a3177c08e8c4518ce1e24757817b176214f4b30847b11b2318c627844d0b1a17cc5ad8f2e823b05ec383811c85373a6c0d48f4a833734bc4bd806a823b05ec08e819b1d5d04760bd8eaf0a4e0a6c757817b023a07a40f384ff11b226ac84b868d135d047614d8eaf02f6177c08e86232302003c8ee91e12196247c43b847316f600641dd85a310de0b42239c61f099601bc2b482c18dfa320ca638b50823b188c381811d2c56291c34683a10e060474291807b23b2032446c846511da1e5430f814102ee05c459a8a1703a227b208ec00f0f2a006430f87810b4615b47979217023a321c491817702e2005418e835b232e14140ff926519ed0a6e757817b0536446c0e1964285373abc0bd861f148e11cc15684b50dfa590c1608cc301923184015829b0fba0744a9e4473896a291c3818795242e11cc280814102ee032423289c111be1f722b4c8d9212e26aa168cc8707de09d41dd91dd23c21f3c08e8f2f10ae248ca4f886111ca2e2429386fd0dba15a48e68501016a531c24f86c505a2411c17c905b19ed15a667d844d212e)) (q (ReplayFast.packedGroup 6 0x7a41bb85690afe038c0aa843f011601e413080ada9b25922045c7d7147e13fa044c8930db21a22011c1cb029a03b401193b7296a4d0c96b88f30afe186c2a292e529b211b2011c0ed0806072c0508797029a02241f083e5054a3b443f38581075215ec99e875f22ea02b4011808b11fa090a056c57f0f2e20ec05691d91709022607684030f2e053407293310af6131c0f5857f0d7616044d1875f22ea16ec011808b0112170c1218a550df2564a072c0ed0806072c3cb814d0c32186c479857f0d761d643af875b0a8a45d42dd843f0046301c12194d900f211b2003c06f0142053400380e52a86075c4de80690ce20f7c0bb957c81cb001c03780a10f2e0534072959903a2052416883b107c20f9435286dd0f7216bc00d802101264d84972857d11ea2124b244149814201a43cb814d2b62021c00e85470292161c855848f26c21a3423691d926150396037879701ca054e09789da81cb01bc0a681d5008e001c06285dd298e03944f6816f1511001e03780a10f2e053400381d700d22502003c06f01421e5c0a684030ae60ec41f083e505161b742d787b9018a04bc4ed83a30336054cacc81d10d4a1dcc2be89ad00fa024c388870d26760af44eb83e91612106c22f8487000e132445040c581420f941f085af07621e5c1528249018a021c35240c5829a17740ea931f018a0b022b9c573080601bc0508797029a06b423087e7025e27b4034959903a2168c0438679022a151c2cd861522ea161c2e194d908da1be4a62951528d5170e3348c0688c31754757445f8bae170c230845e84931b643d682488d131f1cae886ba841f029c107868884931c4407882488b9f160435d875f107917363888a8a8afb18cc37c87728343150c2bf85810f2623ea0aac5cd0afa15a45a681550f1a173c0d08e531cda13b4984478d9dba3bec75689e71dfd1e2e13c87028eef4324223415b8f2e5922071c0d501c63b120aac15b02a91dce3cb80a12b4505560aa8edc8e7f41ac4e881d4856f0a9415b86c68e0700b441995f48dc7291c51985028cf315fc026883a88c7118c06482e304f219e2362c1c5038204fc2c046bb8e8a1d2c2c046a981420dda344c4dd0fc62752230c385190910fe0268461047224ea107c04d29ae122c21589af2142111c21f8689041d144e329806e841f083c289413f8ebe151c09f45738f4627444ee89e5152915be2b9856e8d4b1ee450983e08ce3550c0a687970ce119f604394b7108d19e6419884513f200b2338c9bd0291195e3cb85f08c4b05340374149ab3220ec0a4819687970f2c1dd8a4d0c4a2fc2329c0a107c917760a685dd03ad18962f48bea8be3053495d90c28bbb053420196468b9f3cac75989e71e7517367a38f1103423a522ddd1750ec2012c41981f512390dde1e58376827f021c1d58196825f04c409792a5027d168e1f28197010e1e8a204c3bb13f506b60378707080e0534204878f035a59442d1861903ce16043af832c835b101c3c68707029a1e3c03980712c9242ac0d645a38af6315c0d6457d9e923c540d08e988adb3c2c7a281a11d2114ce2998f4a8ad71ab435e8005098e10d492145699dfe3a1c0d08f3c8a6727f478b406fa9ee01ba1bcca8727f10dde1dd83d317dd047610286cf053101be03785d5023901be2ea8eaf00720ddc03794f120aa25ac0e283788753017c33e417b896a4f0437e954102f61d6c1d486c68a470e143c08a5e87ff064c1ff450b8f020e1418983f115a64cd2283d01d04d51416372865688e70fcc135901d2ca511963c5857c88bf175c2e18bf488932bac9958baa87fb0fd4524920887f7216448043cf8f4e1bd413890e2869717f42994341819658520bfc0691112065c0a38a2e82f7011c026850a824709ec224406f81d20ddc01c83b51d5e05fca7883cf0b92484464b806f0696048c0bd85dd18e905ee3c4929902f617746424123995e32c45ff8ca5040a1dcc1c281232aa64e9c1a0434b96b22e1c5b88b750eee1e042c683850bee49341a543cf9d5e00e407483772422325ca78806f2a8905ee2c6880f204101be297859502f63d54037861c86f327443d1954f1eaa01bc30f43778ffa03a2199d21909b612c48468073108d066e73c81b1036a39720bfc0e900724fac757803901d2066c3f3852702ba05fa196c37f06f24b943ed430794a63ef20cdc7e707ba44fc940898f038a0ccc0cd42d193a21e8a0b4c1932235057652388990f6605720a0c3f32ca642948cd40e9823a00e40748eaf113205041bb830682830fe491780b1028205a2058c6fd29464764058415d85020cb4065815d0476217c47a41698a4e291c34683a108e505062938a4707f21e5434683a102d224ec390911f00f60e3c0a0909482d31e54886889907f200543d982d1079e0e3c851411d82d23abc07480390a4e1bf4523845f07fa18cc34683a107f20c94886811d12762e6c85483fb0c4a062c25987ed14ae08fc4d3445f91a20fac3ff43fb8a0e421466641bb9d3606ec78b416982d203a401c83fb07fb22641bb84fe87f723445bc43778dfa47645bd90ed294505a6757803901d2149c523870307f20c94886811d0d1a0e845cd893b03160b44390816907d642c49f986c52a3200b20b4c3a10f2a0c9438186330f6609eca8188f527d208fc54082b107f60ddc1bf816913310f3e3ca910d1816) (q (ReplayFast.packedGroup 6 0x336c04340978f024e4c3cf4087a98e272203bc06f0f2e05342c086bb000e0284071807703661e8a03bc06f00ee01e6043814d0f2e028434f807880ef01dc037814d0f2e177431481d50afe16040d380472946531c3ac86e908c501e6acc867880ef01bc83580e3261d01ae12680428047008c003806f014201dc03581c521861d34098406b80d601dc0f481e700de1e5c0a6812f000e008c2fe80a10f5a046427380790ada0554064859b056a291c67e9211040206bc256893b07c206cc3de89c7048a1d3404b961122ea072c53889c5025103260378007004601ac3cb814d025e01dc08c80790c5202842c286bb0cae1604026845d0192072c49d83e1096e28ac381407989ce17f43cb814d0f5a039437385af027e166c15a8a47242206bc03c87bf12760a9415882ab0e9a584412282e322ea2a4c538851902aa26cc094c1450251055650389b6828b121c23f9000827f03942d786e703d2053435d914b21160b02094c353139a458a08cc06b00ee07a40f3806f0f2e053409780070046028408c859b056a48440d781b30e9a58448ba8a71138a1cba08cc00700de1e5c0a6806b00ee15fc2c0875f0a8a45d421f846d022b123430e40c9a4fa046203bc06f0f2e0534035812f000e028403b812900d2250420180c923f6198c05095990f2e56c4a0f930b14f604540388875048645d2064c00700de1e5c097866300d601bc03b80a1025256640348797029a001c01187ad010e0324ad886790b5e04542a3859b0b3a45d42c3846d0cd608e4a5e80ef015212f415b841680d701bc035813f038a574432b413f80de01ac99e813f14421a7a09fc00700d637f40378023027e299c86e80a1029a0f2cae885330d7606ca09fc14d01424cc435d813183661f0a035c06f0f2e05340038129026201ac5b186632086021c0508797029a5664ad88679022a151c9239175028a090a035c06f029a1e5c0948131000e198c094808700de05343cb81310142008c003815502fe04fc0354155a5ea289434f413f804604a4043806f029a1e5c098800701425664ad8817f0cf204542a38403248e45d42c382430cd6123c50a94b70b5e1eb4504413181c64fbc2c0412980de001c3cb812f132d0466204853281cb538494e802522961b948978779119d0326aa7862280d7008c003806f039e0324035946b0cfa1aec8a340c9874a0f8204bc74d0e961d149d781db2c220464064878b05c501e60948f0a80ef008c003806f25ea01dc3118e9714f6198a03bd06b13a24a9409880770341008e3128513012e03940f3807901e601bc09f859b138a008c0e283748047008c00381ae827f01e407280f3012e079c03780070c3a1c8c29a8527138a562c0ad40e580de0284037800700f2025c07283e5034606b204bc079027e49e4037809702dd04fe09f806f0ca6001c50a413f833a01ba03cc06f0ca601e2094c1a51e8901e6037814d0336055400381b900f204fc09481bb037e06f4734413f800e37f40d7407980de087c0f481e7000e37f411f8079056a06bc0e281c3031e062c7c3813d27e60eac09f86e30e9a1d54647820f0b0d06be0d781ab037a3b9203cc57f009a1ffc11f8079038a1a0c362423f84f648b20dcc19b000e0ddc0dc81bb000e04a414d41b9833601bc0dc81c5027a53ac51195b08373001c0cd8dfd06ee06be7a581a51e2d01e62bf804d00f106b60038b5d0c41068e66d862314f61e8a0aac51300de1aa40cd80071f8a3ea40b781c502a9067607192a5261d066e0038513082d05be514806e82ab103c7ed40e593a203920a9ca0b03463ce2072d06b209e0392035c15300d5039683581310e7e4a94097939901ca15fa0a9c1af1d0206e47794149833a3b92056c0ad1f6d03ae78181b11eb103963c980ea81c71d2c3ac87530eb6426a062c4591f5a3e2c1668ec081134bac29786f901160222056cfb31d823ebc4d08f4081171acc8d940898e5e1b7427286490579001e003808b0a5a01bc003808b029a295c38d87130112024e3cb86bb0d3e16043ac875b0ee5022e003806f0116024c9cb8097838a195a049c08b000e1c6c389806f029a1e5c050907701260b441d883e5265e1ee435285432a26323c498409380de02843cb814d0116001c07794c32616021c18594eb032e56642a386790b0e199c2ce84608117001c38d872500de02240799397029a1e5c05090770cae15fc2c084030ebe45d412e94ed011611843f381e7087e0f944d782db09ba07d4470408b800e03cca76939700de05343cb85810eb204bc35d80a10e361c4c167956d053e1f1cab9837712050226037879702a601bc3cb8189018a04bc4f64079a6f2173a011c06f0f2e04ba003c06f0f2e001c2a1869f215a410c87481892a26323c247846d097624ac34688ed047e42ac3ec400780de1e5c0a68007004601e4a5a81730b021d7cabe90fa80f301bc003802301421e5c0a685f11112430c30c81750ebe0c9c194857b267a476c2c38a6910d601a40bf8095012611b49df88fd04a9008e003806f0f2e05340e58023276e52d496b8c57276e186c97280ac804701bc0d680070046100c0e581c5014201e41f083e50fce574436e8797029a15fc2c0875f22ea022433c85c3117212dc13e809706f22bda044c1fb2c4d01e603781ad000e008c0e581c501421e5c0a680890fce04bc30c861b03ce) (ReplayFast.packedGroup 6 0x27ba0dec1331bee06f428f81d703aa218c17382eb03cd06f62fe8f5901d63d04a4a8f5901a6531c76040db81b606a404084c925fa027a0dbc55b1f7615447d793331e623ef4310861d0afe505c9ae8f411d1a16b40d4808118d9019e03381398c063ef2033c067074a03ac0338139036e0bd4798413982b214cc0338177027203ac0de82f51e62049440e883903ca0ab41b241bd802a37dc2ad80a31e6215c42bb831d037914ce0338fbb0aa60e96a298f0286cb03840698fb700263b0217ac36506d2073417a8fac82730cbc03380eb02723eb40db8f3106d2073417acf8b1d820bb4166801085c7188475741b780ce4204781947b1e0605640758823106e28644fa8fb71f7a14cc1178ec11d1a02341114139865e3ef4033908100ce0d947988f0302b203aca3d8823106e14cc0e88ec080cf019c7cc815f01d607440e78ec11e623ef40698533106e4d044118fbd05ea04e427384ef0ab6157c31a8fb313c23eea0dad3331e6103ae0ee80eb033e3d040db8fa9295a001c0da8e8d00ce0e9450f8fbd0c060bbc01c40f19bee03c426a82e28ad309b43eb45338c0626e2296c5d515fd146e29b94368a3324dc4a842558db612ac37e91d504aa0eac9fb45138b8e2562285c49d00f609b496d445588aa0e2420f444f889e19ec95e4501a46630ca27dc04923c9139638282410cde4b4453b826d0922207c0b987d701ce0bb2267c44b01d1131e9428c8d124112de26384cf18fa1f9c26385fd096e133c63e93e5000e2bd2267c7b5098e17f40748af4898f31dc2ea8af489770714abc44b780722bd2259d38d0a5e4bac3bc85952ac61cbc37c864f092e00943498071108d12b63c092852566448a253c6f9233e129c39442cf8db21eb49c690cf25d61de41678594802312b455e93c927622aec55984b7158e0fc42568abd270a24cc49784bb065e00541778ab90f1217b43e88921123e249c45688b310ee1fe42598ab5095e1b949e8918d076a4d341cc8741062e0c644c3910b20ce162c1b981350ab220a421a842909b6138c00880f100fa211a259c4ad096512ee55884b7158e2acc2a78ac2896f12b455e93bb279112ce2e88abc895b12cc2568ab88967572456393d9157612dc2598ac0896f4e7c55983f1077a4e1487990f10d3a1b4448f8ab510ee246a259d39f27b22aec2ad89350df24f5444584af0a5e140436d8337150254b419944ada7622aec9cf94eb27a9120e0038039063a583223fc6d30f6d11b63c491c50be615045ad4463870a025a22fc1a716421e145a4444b800e112c01c445d84fa29ca1a1c0d709d60d0a0e9c6dd03a5116636b8b310e4d109e339932b164d1066046934e825f0bbc0034005800a04ba072c00501c9105e002856e856f001415b4415800a1732204c00516d50ff6002945e87d300144f143df800a29d21e5c00513490eae00289d28747001452a437d800a29b21bcc00514dd0d86002956c853b001414e42a1800a0a821a9c0052b450d360028990866f001444d4335800a0cda190c005211d0c2e00286c885df001428d409b800a026a171c00519050b3e00282ce85b7001447a42d9800a43b216ac00522310b4600285968583001483f42bd800a544214dc00529110986002931e84ab0014a554249800a13ea11fc00505b1045e0028116847300141a64225800a0d82107c0050e290806002936283ef001499c41e7800a0df20e9c005210906fe00286c6837b00143b0414b829619e20ddc3f307e22aca0dcc4b3090506c636986d1153d06b655b82ee835705e4aed41a78f0258a20d1c3b70a15068637a83fc82831bd40a04199833219520cec5d514c105ee3d9817a83370534525416f876e29620b1c409133d054e2678b22829322244d3413f8da61c22002c16f027e1ad431886ad0c664cf42bd8693000a081c6b1872a800b05bc09f856b02de04fc99e86310c6615ec349819b1ae6155c002413f82a604fc0a9806100ca05bc2d4814882a7001421a81630bc2054c24c816f28da001480f8005086a058c2f08153093205bca368153000a10d40b185e1093205bc2d48177033a224c10087250aae1bc20cec6bd0eb616ca0b1c16f0336054c0b7859f296e491c6748dc302b638fc24c936f0b52410c0bb918504021c94a0d415b8c1e3aba0a9c16f000a10d431886ad0e92054c757819d02c617542e985bd0aa20524929913b03421f1c0ad841516490686318863319fe1d5c33a8cf6833b05bc0a9819b9d5e17442ea833515fd054e0cd816f1b86054c757419b82de001421a819b0bc21c7c20c8eae833705bc0cd871f04021064213419b82de5104757416f8e924e740e98005086a17840b7418fac060dfa0c6d4f70fd105fe1f88aec82930524002416f8d7a1d6c16a415b8c6218dc15883510449055659e83bd15d1054e3068e4482931544a284145a2b21f4209fc01d00c204aa098ca051b1e06ac6d94009a12a00241ba87952cb904b618e9095025a0dd2097c70f0e2d04b63ca95cf06b504a60fb8321051104666bb81b11b8d0396389829c81c73fa43058fe4819323bc0a981491de5021e4ff8e5f03523b8a03bc6f90d2501d60388075025901be3cb837a8047421c2364007804601dc0b9800700de315ca6092e526c244dc0a687970fb6562c39786170a4e592203bc00700ee0634037802300ee001c2209361029a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec026804b217e03a200ec3a90037006c00f85d90175006e02f801f0f6a02ec07480bb000e007400d80a105de065a02fc0470092075200fc0bb00be0ea400f80470092550c0ea817929ee2a5c1fc81bd080627dc54289c3151e0eec3c195da80bf017c03085fd0176013400e801b008e012401c81d5215a065a02fc01f009a011c02f4061803e013402381d700bf473451680bb0bfa0134023804901d215fc15a86191335007e02f80bb000e0bbc05d8007002a4e741d486d92a86006c8c687bf00be07ac3d68061003e01942d38eaf0816072c1d184030511017e05d8007002a07ac030805f008e012403180650cda4e741d481d483d702ec00389810752075e1fc95428397017c03284b5095e14e205dc06100be02ec4bb81d703d61f9c05d897703ae072c0e28e9712b208dc0eb805f00c2091c29781ea848f018402f81d703d602ec4bb81cb038a3a5c4ac804d0092019430e85c5128a452cb0885a4846f17144a241d78396075c1fc893c83af075c05d8977046e0edc1dc8939265224b211bc1cb046e101c4bf423792de075c05d897700c2018c3c0823707020e4400a8247002224349e9892c848f100c0e54237839608dc2018934846f1e040eb8061003a049c49c812b050d075e0e5804700920ed40eb893d080e100c4bf801112de1e04aed817903a9075e1fc81cb817625dc030805f2a8607ac024939d0e8a1d3400a832c817702ec1d494f712fe25840238049037a0754aa1896702f20fb43c386ed0b82432c4ac891f032621dc3fa8913127902ee0e581dd009a011c8e68949037a259c05d893d07f2550428940bba9ee25fc3c386f3009606dc1de83f1125a1f7c8658965123e249c05d87f91272107c758831d070219ccb068518839753dc4bf804700920754aa18179037a0fe42018967127a00443c383bd2bb506f6026804b0df24b420dbc6f3141d06d6369871d0021059e4e783d30776318a0a9c8a703ad050629f8b9082731404a5041338dd209e40df412dacae2a4208dc6fb09f1044e089837715dd044e1bb83cd077a2b22088c87b12461a8a087c00715b1041e37c80f18fce0b3a067c2fb001902b6114814080ff067c8bc400d8396003409c8f58801b00347de4051800e0042006c1071e6206d40068fbb02ea01fc7a0810100a23b0402380e70026199c03d8fb71f6612542b18faf0226223c416813a80a300347dd81071e620144056855b0ac63ecc2479336815b02d403f800d1f76033c24c8495091e02b2067c1071e6201fc7a0800d1f7605d40da805101e201ec15a80cf1f6e13b49698815104e23a40b340f180fe041c7988f4102020144026805f1f6613bc0788829037a4d0c7cc40f1902e2234a66864702223a347db80f11f5d01fe0db81c31d8201fc7db84ed139a00347dd81071e6206d40a880fd09823ecc026848f29c63a3477b94cc80ff07147d681c31d8200347dd8175020e3cc40da80f50932199c4dd807b1f663e2c1768563059a42fc4d4400d820e3cc4028855f021e3d040e181c51d82046c0b681731e0623a4006882510523edc8bb881700fe3a3409989f480ff06d4028807f01a2533431e84e7058a2a1c25f809f025a001a08dc10f1e82505c08d410f820e3cc4028810f1f6e01441038152821f157c302810e823707147d681c31d82041c798855f0b1206d40288f03001a3edc07a811b00f626ec27d8f8b05da0b344d441b5836a04e40e5c0511d5d06d60da8f58837b041c3a88f3081e301444c586fd01e106d6028857a82cf51b4781411b8932124ca97410780a2071c760816703d6036c0e08fbd01da03d4746826f18f23eda06dc10726a5019e1b6809a80a30144798814d00a23cc406d8fbb00ce05ac684406781b63eec7de86171f6e014479881c11e8216b40338f03034a03fc0e38ec1139a020c27680eb848e02f206dc0511e62154c9998f028183126c3dd404384b2010a042c03901d2310c0034067836a0146028806680b3236c0f2405181d6187408d8f0302da03047a0810101d63edc2fe8fbd0b5a036c74680ed037a3ecc247866700b201442ad854c80b303b47db84e709da3b0404294c72946218c0e58277046e42848f6887280a3040483488c91196209c44a8817026e016402892d30a2a3b0425f94c6837b040423c84e90ac641a446488cb104e22541a181371d82014412594c6823703047a080eb1f6e3ef408d8fb309d2158c83492c111d1046e0608f410aa63eec7de85ad02ea046c4fa81a50bfa535c54984bf242215342ad88e9014620941978831109a061c2f1839307860f947d441b7a82e3c0a060c1c3282e3c0c7de81b71f5e03ac7db8ec1139a13047d994d7097e06dc7d794171e06154c7dd849501d610ac0de855b018253220dec1b71f5e2a4c908842b282e3c0c2a98fbb1f7a3b040758fb709da27342fe8df711d22094414882d22ee225444083672bd217e47468fbf0b56199497f82530142045e08b95b0836f10d4a0b89f481d7185c7dd80eb0aa23eba075c6171f7603ac0a9c5531e0503ae075842b0c2e054c0db82c282a73ef4075842b0c2e3eec2af81571d82505c7a085ad249606a42218e8c8267135409e40eb8c2e3eec2a98f03282e3ef42fe86171f7604cc2bf855f1e8216b40a985b7162a112c12940679eb2188c0338f4102023d640758fbd0b5a06f4746822f0102) (ReplayFast.packedGroup 6 0x2024a6d406d967e01b459641218bfa1ed42aa40b9813a53dc590409d81722a840cc86d915c602741f883b9044e1f9c09084b504d600441378179247242cc49390f105e62c6a135c09d096a069c9bf95da844f2c740cc86d915c6252c4a782270f8241d400a8b19024e2b3a113c0b903320f840ffc6d91bd902e65718199013a139c05c419983fe066458f8227058208c62e38b14844f2b8c58f83bd0332069c00895db02f24e9412941ff963e2b8c55086d3078e06d41f38a0f0dda2c6c57183f1072a1cd458e81a70eca527429482e92c1e4cac48a8311159e08c458c4199963e12dc0cc8b190eda2b8c0ff8aa1078e11fc487906120362454139822700221b441f383f1141e43cc60d962d07322c6c56787cb06224cac58e82318ce619020ffc4b7044e00440cc8b190eda1b4457183f1077a43cc8e98b1b122e4cac1209197163a19cc17881ff1fa1089e368875d15c506663688ae303321d74008419995c61b441f883bd2c1e2c6c8798765163904e6ab58634813b2c140cc81a7013a12dc09c81f387e209cc1dc8aa4813b0fc437990cb123e21dc00a86d9271a2c5c090918d013a12bc55080112bbe09ba0ccc1f3159d02e61a080b90021048658a85bd162d02e658281a7163a02e48c68ace817302e458b876b0dea0fcc2c9846281731b643f391ab0ce63cbc9598c32813b2a84090892305f617bc55086f50f92218404e86d50d9e12dc58c8779044e0cbc1f99275193a248448f8927017222b443b87f90b7a4f449f583b5163a117c571826b095a28f4aed86730e8206648ca8435109d089e1138aa0813b2a8404e8227959e2da458e409d954221841f986f5233621740c187c908be2c742f7822907e600542fe8271129e1744256834d096e19cc126838927a259949be83b516362b8c14b8473089e0274aed41f38a9e2c720c1c5bd162904e68c68aa082431b7c58e409981322cfc0368b2d02422444578412181322cfc0368b2d16922b741c287ad0db60c4c1db8139155e04843508435065504e604c8b3f00da2cb456e8b4903060b0437c8b45179e00443c181388307060c8c68adc83070cbc04c8b3f16921f9c0c1806d08be53ac5964183870a0cbc0368973165a240416082bd10ee0044a508af082430e14557841507960f249e78b450df21cac33993770e7a160a04cc7e71d6a2cdc3d686db013204840c185bd165a5874257871f054243220c1c7ad05620adc269900e82433ad4388870d26760ac486440998fce3ad41da8add16920e1455783e102421be437f87110e1a4cec5a2853b219202643c182fb03fe0a4c1fd897282431f9c75a83e1024213e460e41218fce3ad459b83a700920db208ec30504ee2be204fc30504ee100c57c835f1f4501b6003809f15e22b7429f8639067211643158b4900da2abc08e8121023d060640388ff12e504861db852f0fce041c51b8b4500221e0c1f78b90823b171c5a5406d969225f44bc84bf040a1b3c03695b8813f027c08e87e7023f16f4757411d800e2d2422c811d2cae53c456e8b49070a18e45578205279e2d1434682271ef242ac7c1411d95ba2d241c28639131e0b3c0838aaf09661bfc5e782052272561c89b870f1eed027e2e38007169501b603687fb04e60edc189853f0c561ea417f830103061a841b78439086e21b4433809f10ba41844038121023a0e7c19f844b03022034428811f0fe1060e18082ff00da1b3c2078383270e027c43d84391f3d047e1188804813f168413983bf06260814367853f0eea20043f9880d10820cfc08f809f0532216c42b88c70cc241841cf81830ff608c432281f3086e1faa118c65b0461027e2d0844b013d0cfe13983bf0626081436787750aba0cfc0c1809e88970efc040844a88b317140038b02889709cc189855d073e21ec8cb85572065110e5688aa316d22ca2209cacb153e2da457f43e385f62aba1ebc0a1034d0f0e25283ce807300e41e1412f97ee2baa01cc12f0bfa00e4008412f802217240978bac87872ebc2ea8010846708cc55343bb854a4d2a1d4cad1070a2ca21d2c41300190dde201801086db16f4596412d825a3aba1b3cc310a9e2fe21b2c04d06050d363c09285065b4acc4b943038f2e0de2101c0071309005e37c8535002d05868c68006824f1d9c3c083f1076e0c4c1c281a302de54240938ad3065a058444188ff0406107461980df0cfe0c0a19ec14d06790d0e94d804c8677022c1518ba8866f57249dd8892865b0c4c1f883b7185e0cea17ac7370e660ee49c542eb8f6a224a173c313076e068200dc01b0a150b6e00d84e48587006c22e41b9803606e2156c01b08b10a8e00d83d68513006c49d428780362cc2137c01b07c5099e00d82a28497006c52042478036099a11bc01b069907ae00d833680b7006c02d41d78036137a061c01b0185075600d892a8397006c3be41c580360b6a0dec01b11d9065e00d88de8177006c469407b803621c2032c01b10a9018e00d851680c3006c429405f803620d2026c01b1065012e00d881e8093006c40c404780361fb2016c01b0fc5007e00d802c803b01ec00dc047003a17f400d801f0f6a02ec02680490c32012a023c01d0bfa006c00f87b50176013402480470c2e012e2bf80e8808f012c00e85fd0036007c3da80bb009a011c8e6899b01d207140c48a02809700742fe801f0f6a)) (q (ReplayFast.packedGroup 6 0x1de56d80770782021203bc085096a1ec436c86fd037e020456e8eaf021e1744565852100ee54b2042c10f002f021456580170ba23aba00bc09915b6021456586d9236a4e743f387450e961d343b1877915aa02cc35c84b9002e062405e88f3032e050c1f0859b007e146c00e40bd810a2b2c04c8adb0db21f9c9ce87450ec61de456a80b30972087c00bc43b0d9a18ac0408add0f022b3425086f30f4e2b3c2fb853d0b1a184456b801708d620fc33990b911aa237480d88a511d6201c4578e0724aa0e5c08181f10636156441081248167026456d87e70995021604c8adb010a57047574085821e020456e94eb159e163c56686df124217bc042409981322b3ca7580a38bb62b2a04ccacd01022b742fb810f19b216344908085916611945fb8ad681034d043e4800f1d5e1f842e98ada80ff19dc000407781e23abc3d681f700221e049a58f2f0756248492d94c480eb1ba43e387c5231a043c1b883ef0fc21f9c04c94c51d5e1e04b29901b0ce623fc891407395ce016c1bd40718de6114c236400581e244e4a6e800480d75394ab380b310f21cbc039807100ed019e7c78fab05923b22030c1cb0371016638d83ca80ab072c10a4053880606f2027c31d01dd01163b38cf080831e5416d403f84f208ca01ec6ed089100c636d84da804b48b4204402383ae018430e401b8e8a11da005c74f0eb21602000c0011fd200940754001807a00047b080c90bfa011479a80251e2e054402c8001004a2852000c001008a3cd4012881b1e2d000601e81e90c2e05d40128f170aae3f7c24a801d0002001c00d83550e5d00060ba803d03d2009478b85571fbe125400e82451fd6185c7f285fd008a3cd40a880310082049400081c31d8e035c2768c7909823a6c7f1813d1f0e2a4c25f82192ab209b48e7400182ea00f40f480251e2e155c7ef8495003a09147f586171fca011479a80fd02a2385c7a580dd1d3600047f194d7152610ac26c84d304aa4e6c011400188f205942748563001602fc000403d804a3c5c01e849501b500f6510803d1fca056c7b0403d804a00f415a8a14807b4d7c01e855b004a3c5c7b0803f009e3a6c26a80da809f011479a80251e2e03f40a88137104620dc029403f807a156c0228f35004a3c5c07e8151026e208c41b8f61007e12640278e9b00a708bc7f5404fa816410c8c2403f807a156c83a8499004a3c5c0228f350b52491c0bb80a3239e0cbc1af81f900dd00f67f594bf1ec2180c757402580fe02f40228f35020201fc0338fe501ea009401e86170932053c09a403d808a3cd47f48b73007900960128fe900fe019c15a8fe4804b209441880251d8e00fc2a88fde807f011479a810100ce3f941608e9b010206a40c285ad1fd500960228f35020201fc0338fe501ea05b4041803f00a6015402780d101aa3a6c7d4806100d63f7c24984d50446007494e8075004a3ac4222406b80ce3f9403f816d00c23fb42c4882b10ca209407a80451e6a01ac7c680851fc6123400e804b04c628047be863b0d09021632e82b680d701fc0338fe501ea05b40228f350082385c4e2825d091a3f8c21482b70fde19640f6824305be0b5c0f38334807f020c0228f3502ae20a440b8825020201fc0338fe501ea05b4020948b058a00fc7d480611fda4a347be8263003a124c2468fdf1fc600d421482b700d61fbc32c8f8d03da090a01fc0451e6a055c40b807f00ce3f9407a816d00824d247c680c11fda122412b928d090200fc7be8fdf131a3a6a033c0d901be3fac18585b5010a01fc0b680451e6a385c9a98dfd013600a4723806716a6094a06fc50d01c60b8475740d9a82e01fa05ed4171e95021603f8e1726a604341818dfc80ff3d847f5807f0bfa18243038fe507163fa203fceaf05c6011479a8f61019202142ad949100fe3d2a042cf6101920b8c7f58171008a3cd47b08e170256524404d80291e96019c7f1819f07a9019e24782bd18c1011602280bd0c42037c757404582d605342d280df010a02f47b08e1708ea12542478499093a3f7c7f18fe51fda00d402280e101b250140af81591f8a019c78b40df817a3d843018fea81b7155c7ef40d984b2093406d40c981c203647f24085829a02f406481cf0109036606f80d901a603fc7d48e9b1d8e147c12440ff9c2e037c06c80d31f523a6c76394c710c6134426b823e81b70b3c7e240bd817a3fa406d80eb8aa63c5a05ecfeb01d617f430b8fe501fe07047a585ad038e07242678ec71fb6020c06b84ed0bf602f4409883107e2061a07fcfeb01d6185c7f285751fc613a40e481c1038e289c0c493331e9606bc99040eb829a051c0e081c701d64d4c78b40eba6623d2c07f8ec7010644247f58e9b13fa034475780b90bd6179407540c9a66603220a7c14f0af60072124d2971c2e0a7c1578249060a218a0cfc19f26263d2a136c26d1fda121c23e8fe51fc6185ca0842cf86d23e32160c4d5298d0af63c985a4856f4c94284856108210a8637985ef09e50a665888bc516850a5ea898cbe84df072c2f3426b8142550431a4235846a17bc58741bd8e0a0904809833d05ee119c06381bc844f150caff420fa27a07ba0d2d32b03dd06669958afc81df264c9959013067a0bcc21994a4800b27cc37280ab0962009407782ab245a083c002877709b503762d681a501fe020406e84c9030a) (q (ReplayFast.packedGroup 6 0x16c90581992656257c8128b42817f100c3d6918d009e2aa45758b0d0a6a48e40bc80d880831f2404080ab00ba07743c08381008202fc20f88832036432c37980c11f3a2b82060c7e7034607fc03540bf808202043f38041010201740ee80bf00d6068c06040bf876a391a020c7c9010202ac02e817303ba1e041c080c5007a01ac020801114be0ed44af805b043a03b415c404188060e043e480810156077402e80c500d600f40b980bf01ce071c02d804107ce257ca518f9b1a3a107c7498aef16862ab414686ed25f502fe0b989d903d2016c1f3895f0002186c37f82870e55020602e817303ba1e043e483812686427c62b80ed01ce02fc1da834514be004420182ed0e720dac06791b70101033e073840305da090439c801501ea03b499e857b05a21bfc395914f0d264d2c9138680817f4d0c62b801501ce03b40b9909f00ba1f2405f80110e7249bc62387e912be000205fc78107020cb4797405d82e607743c087c9070201747579343213e4cf462b80e707f2028491785a701be40d4884801103260fcc4c28ff11f560bec546405d8f9202ac02e817303ba1e041c080cf206a004479789270ff2108c17d80d107224d841fc89110142443486d8265017e2a8c55088470be60a42068c981155a12ec91740cf80ba07743c08381076a297c20f801111060fdc94f901b019e070c87883db168609048d4405d8f92035c06880ab00b903463da817303ba1e043e4838101a1035e3da817303ba1e043e4838101ae03469a1909f01ce034406fc3b514be2e0400840d78eca07743e48381015634741da83cd00d629fc0b98781070240d41c6801107663cbc49088cd0f3a19cc03d8ab7216103460b987e9213e0cec858405d8702077468e83cd00d60f441da876502e61e0481a80111e5e248449388cd0ff21e74211867321b60be41c6838100ba4ad403d8aa9156e4b5c84c403d87020774062806b0f921e0418e803d12be107c68e8a5f110e2cf400888cd0ece4ad43ce95e1168503160d18aef079a347201ec0ab03ba0e041c6918d018a077401e8288818b2d1c0b3950d167500f63c0803d15de2cf495a8b430f2a337437c868b07422db433780b926562c4417c8229002217dcb1b403d9a3a0ed41de81550d9600f421182f916da2bac2dc90f0807b1e044438883119a190480d862f0ce6594c8658aeb00220bcc01e40ab82e60e0406280d7015607a4068805b07e22bb406f8ae880b73ac402d923a81bf0fcc008827707da0c147d19549045222c40f740d181ae02ac0f480c5071a0c740b981dd070203741f9801107e22bb43c086ff00f6037c3f386d901e20ab43938adf15d21da4339843b0daa034206fc3f300220fc406e86ff0f020fb4577895f0eca18fc48a8919119a1fe4a93879d084a07bc33982f90cea1cac36b8ae881bb0fc454e40ab818a0fb491780dd2a460a041ed83af0386037c0559541114613fa06fc0c507da0374a9183db245e0a041d781c3229d03760dd80d7818a0fb406b801107de2bc491783b3155e0bec007800c81af05cc062838d00f6035c5788015001e28dc62c939d01b70f9c00040d98196445428181db06d213f206bc0c516920fb40ee838108b65634a91929f16962abc1da81c30eca488c48c87f9084a0be45c040c581ae03141f6929f019f05cc0e18391226e566a062c01107e6004406b83ed001e031489f83b3019e2aba062c00f00220c940b98b9b03860e4489b825f0189035e06b8a350021035e06b800f00d62bc41db817301b20f9400040d98dfe1b64a6091370e5101fe1f2807e81af0fb40b983f101824edc30d86ff072244dc12f81ac81830dc4035939d07ca030457740d585da0314008405380a60cf4809827f05060ca444b40d1a6ea483a060c3cd000102fe84091ff02160eb205ec6db092a12745b240b3800e01aa057c367192902ae02583b329ba0bda053c021004e1e5c0a540a3829a4ecc003408d82722612040c3e70fd20002035c08d15a2171c94c8adb021e1da40408add011a2b440358acd0bea02640878cd9124e1fe449088cd124623948cb803b15921e041f8852f236a041c3f380f126760ed41f08ad7242228dcab180a7015611542278ad5002210d400686751472190c17e824e807700ec087409981663aba01dc0bd013200440358acd011a2b440408add0f02578c491891f11ca1fd40518adb0dfe18fc54d83052a2a19cc057803b0b322b5a051c08d15a202f404c80110dfe03c408f4099817e01ac566808d15a2020456e83f32c12247c87089230bea12a43d3853f0b7a16c4757817914ca2a6c3538ad500eb1f9c908406b80ea1eb456d80a300ea1eb456d808d15a201ac2e08eae80d726ac03a87ad0f662b2436186af00d603041f28011060a0262060c0750f662b244d5962b0f5a1b0c357874707622b6c0408add01320aa433b875d00021b2c390935115a9026621a852115b61bf4a6282bb0ce6193456a8677128d01d637e80c101322b6c05e852104c212acb1582d903ee0eec1d58075002102f604680bd15a103261a08010818302cc757806b8dfa149c03580bf81322b6a035d39d0db21f9c078877900d62cbc4ce8aca817b171456540b3811a0afa04cc08d0b8e2b42046c08d1d5e174c03b408d810a41042a59513223612d43d886fd2c86023400f8099159604cca9640998bb6) (ReplayFast.packedGroup 6 0x2d470d4049818a030c5bb803b00721b641ff8011002e016c002823524ea248445980a116ee00ec01c805b161e005c0028235032601d40968b1d0ba2119457f8b41095e012447e40c3819e03140618074819f53ac0628075002e016c570809d15da17bc868858f124222cc232812e818b175403a4017800a3abc2ea93bb14f217549dd94eb1642162c02d80050b3e2d2401c8017231a2abc06282fb00220fa40ea40c58baa4eec5a4803900b6005c0ff918d018a53ac3728b130f5a033ca51841506663af47da84eb1f61033e2ea93bb169200e402d801703fe463406294eb095e1b942718a8324321c7c7d88b61010503163d680590e4a2a0a041cb13168a114c590405b82d2410c02d84b5000a1eb405990412236075475781912a2607fc8c6875f0ea6152c36c86fd0a560ff40df859f03f6020c20585250e3e192ca2781cd0a39020e0029353268604a202dc32f000e016c00880390db21c1c0bd808315da0edc1898bed0f0e069c1138b40810700e45a4405b865e12d464880052bda0f849568707000e3abc01c9043017204b42cf8b490bda3f9a01cd3bb000a0cbc003805b0f0200e40418385065a027e05080050f023cbc008826f00a6083c9424083865e00e40028203000e3abc0c18005065e001c757805b0f0200e42c7902302de23fc80d88a51e5e1b7c942913d00220fb40418b0715c22c342a0817c81070cbc00380051d5e016c3c0902311fe406c797801100720bcc59381ef0b7e141457e405b80720cbc0038005183900e64888075070a0cbc003800501061e0404f80b90b3e164c2f6902302de23fc80d8f2f227a3f3401c8aeb2c1e016a04fc08300ea0cbc00394eb013e030e2e88ade813f22440b7408380ea0cbc003808329d629e2041c005065e001cb2b8af106261eac1c2876b08be02e4810853d12020604434862b0c5a56cc59f8195168901de90a8a9880b7016c0ee800525ca110400380750d3e544c0ea84470172408c480887710d201dca5095b32a3e004203bc40b0c021eb42e88adf0dca4c1c25784e307c20a941d1405b800a508462b8441000e0e143b5869f025a02e46df8dbb1dde1e1402d83310a7a060202dc007000a01d4220869f0172408c48487f9120221dc62b812d1ed617ac2f6838500b6107ca5083ed15e24524570405b800a01d4220869f18ae004409680b9080a3dac7ae805b06820f8203aceaf000b1f9c9a0800480db0f840b18000800b01b4041820d00ee1f9c04f914b219e0ed4003806b018600144c7837107e2041c51b80c500210016106809f00ea0012061c20d00da027c003806b0fce433c8a580750a9e0dc41ee8004813f46d4061809e815f1e1c0298b40813f027c036820d00ea02bc003806b15be24fc57f8943024d027e03a820d00da0f74061809f00762a7c57d841315fe0e149e780110f020664339937680db083403b85ab00ea001c0364083841a01dc2d5807501a201dc04f85c5010614bc57f408380ee4e7404185c5041a027c01d876300ea0e142978afb0a4e46d457983dd0bea1bcc54f841310164f3c00886730331020e9ce820d01061f9c03a8077041a4e7406786e70f8a0ed40698763000e01ac189853f07e2153c294878708be2d042348b0f0bea014c0d0920281a716ac068c5c900d9033e10683e12369030e2e28076813f0834003405f80be0072040c1e90512017e370805e800b1f9c3d690cf096600142ca40238c46187438086b102ea008a03bc0750fce1eb403b80c325ea325c48281ff076a0f840d98e97000e02cc06886e7010205e45818b3f0626316c58986cd0c56127c35c851b06c2027c00886f70e75030e03b820d000e2cb203bc0750fce01dc64b820d000e2c943f38c97000e2b441fc80a1227e069c594844307522a8c00893cf084e4dda03bc7e70f6a033c37a86f3041a001c061890500ee034400881b303aa1ef41fe854f161d030e106800701862b42067c7e703fe001c06783f100ea034c59486d9000e1f9c3d692f5120a043c57f83e116760ed474b8c5b06261b343158179093e1ae494493ff0a3621ec13a8361232e004443f811c81a7153c05940cf841a033c068c0070fce24141b881b2819f001c57240c596822bb431687870281030e594854f15c9020e003837080070ee43c090cb123e21dc1cc83172472041460d892310c24bec8eb88ff05ea115442b839505f64ae4486847301060e1c06981e5106e20e4408882f00064b4c0c281f30a620b943678209052503064af80da81770ef43b287ab0d3241c4a4e40678182019a055d39122721ca2040c74b0ef24104036405b8bda128a009c5eb0bca2c1a004d55d0156440405d801321620fe4884828500b6020419d81c1001102ae8808013018602ec055955d018a189c061910908320fe4aba40c5818a14dc29a8040818b440400980c30176099a061c31f0c3603d4103934306b102ee05d83f9213102ee00a80ba81830b2c75b82c71d7d016e18f80f700b62d9a05fc6011d5d02ae293826681031884133405f808201ba02ec25f04b60d5a009c3f9249e52441fc8499063e00541ac835d02ee099400e807b002603d42d38a1b00bd016e134895c80830e341c7801c807b05cc0ee87810f920e0402e80810156010417c80f3009644dc2118015110a220c43b87f52036594c87890cb00221bcc05f803d0186)))) (q (q (ReplayFast.packedGroup 6 0xcc557873501ba0ef455587650f0202ec18880f7122a243c466901b020243c40089045155103de0198aab0f02037439a80bb062601ac188876501a60ef43db869d0d2a06c408d87cf069253ac45488ff086a047405c40ab896a410c14b403380662b7c2ed80aa806703dc0198eae81ef17f407b4033815600cc2e38ae481fb5724757403381fa2bc43f2803281fb11ec57094eb0172589425787b101562bb43b28371024a4344490891f116623343fa80fd08fe474c54e8ae90b1a41bc232867315d61be498140fd88f62b84a7580b915da434449088cd115a0ed408f80fc824b58942fb8ae10dfa07ac058411f863a02ac3b28349086a04762c695530a7a25542ac411b9546171c060410184ea0fd437a87ce818b2c742ef80c4800300bc0808000822304440508af08223038c000807d0726044402d408396921e142ad807d01c6046c0358eb10ce641bc2ed89071606038447287b127061a1c1ef8011168a020c32f411b81c601f419783cd0002016c03e827b2bd6171c5964113814201f4071800902230bbcaf8410f8a4e187a075c07d16921d942ad845f0c721b2c08780eb293a003c48a85db0b1a2334581879b0ce633bc5e7410f80fa1ecc13d90db07f257ac86983b5165a05e4a4e85410b96243c58188bb04c22c4c1359576821b0c54009410b8f02245449092212939025e2c48096820f00544e5952500ad041605080128207035c0004005800a0632080c005078901fe002807e81ff001414c40fd800a044a074c00501d103de002832281eb001450b4019800a0062078c005045903be002834e81db00142aa40eb800a26c2073c0052a29038e002950481c3001466340df800a341206dc00509fd0366002897081af00143f440d3800a0f9a068c0051799033e0028b46818b001467340c3800a2caa060c005155902b60028b1e81570014577409f800a2d0a04ec005162102660028b00810b00144ba407d800a2d2a03ac00517c901c60028be680db001459e405b800a0f9202cc00500d619dc1e292a313bd0126002895e807f0c9c01f403b86261e94490891f11f21fd434b4039800a53ac2fe878901d20272019c485023500be00283ea802f00141a582950b822c7a009c00501810026002800700d60f94000867713bd001606280050092005c02d8aa2800b001408f94f7002e2ca4596803900d60c740048b150f0200e40358017000a027c49088cd12e60e040cd80332c19002636c8059001200ec009802f07da0124006806d00221bfc3968729015a0fb4151830680db0fcc1f14059a68200260098009000a3abc00b8a6080270014757855b002e2614383801280131b643f0802f000a00e404c8eaf0b1e00ec1f687ad001219cc38f8059146a00440278bdb0ab6005c0368b2d168a2c4c04185410dde4052036c02f002e0fc40f78ae500e22b8202cc00500724fac04c4009800a00e404c803b005e0fb402c83db2132002455b4059805e0014757858f0076012400b87ad146a004437f932b0e56143420a8059165a2d142788b130e8601f202cc58f07e20694572807115c216fcb158ade807700bc2ad8017000a00ec03a89850db21c84036803900b20262036cb4900da05fa02cc02f00ea00ec39287210f5a012402c87130db2156c00b8005130a0fb4757858f1e320f6c51a8011265602145968b4500fa58ac270934b1626127c27a88b506110216017807500761c840028a3500224cac39287ad0092016436c80171d5e0fc40f78ae500e22b84ac7808480eb1f8401dc02f0ab6012400b800500761bfc37c86fd0df65374008822b08e20fcc041900680db2ca45a4854107e6004499582d5253e2d0424f8179117a44f201dc049007607fc036403b805e0fb40028eaf002e310c01d8039165217949088049188600ec01c8aab0db22cec05582051f0900be2ad8075000a005c02d80c316523abc2c7855b130a00bc7f840c391ae00be0028eaf0b7a005c0248aa30186001475785ed0f121f444918b290b1e100c00882fb124e1fe449088cd11662174067842107f22b940178bec819f012400b8aa307720fe457240c3802e030c2038b2c8187101c00288e2815b3fd41d28f6e810b16fc56f407d8b7e2c0a03ac0050b3d01260b08005009200e48c6809880b7001408f4049800a3abc00b819c808710c400f403584fa09e41b24033815a0042017c1e103c61d0439b85670aca1e7c01a841b006600bc1498928806b1cdc18c877b0f3e04d40218828802f012400b83f100ea0e4c002808501860cbc02d87810ed2595c062809d0bda14f4942834d095a24844928389070e22b445988cd0fee442c833927306e611f442785d1006a10a478c83b5158a0c6409a88251052210c4468803087a078c02286130a22115a02dc0c3231a001400b87c90186021402483f100ea0e4c02d87ad1e320ed4062809d08be04b4587823512d225b4555853d0de6444413982f50a52248497d8319062e22cc4c3910b20ce119409a844d08a22d0441286f913262a043f7854b0a9201f400f40c3800e02140248017018600e405940c387e20e4c08783b7116e0272042c049002e0fc402d800501860bbc003808500720edc11a82e706ee3f5a061c2ef076a53ac024801707e201d402d8005000e021401c83130a5a08d458781a102221bcc28784a1002222741cd82a102f2) (ReplayFast.packedGroup 6 0xa022c0450005016e81185ed119a016a03ac79101ad01c603885df002101c60509101002201d4068807101d217f42f681df0b1e035c806933f1edd0146917805080e73abc2e980c080df17d453e40658076120a026c4030099016e019810a802f17f400b405980661f7a02ac14d0125010e8488095008501362fe800701d20c7488380a31c3643ec00480c7047601344794053876a493c02c400f867627a2004d5d100a6003c30c81e900820022007c5fd0b36003a029c05521b6014a02ac0532ba217f40ba805501e6019489b859b07b2003a02ac0532ba205d402a839107b2000c02bc5fd0512166c0744055871a097cae8861900a6001c02d827b07f2434c0e180d480a7574430c801300a609940ba8391068a574430c90350766293c1444053aba2186408295d10c32185c02980f300ca0ecc05e93f103aa036a029d5d10c32185c8b5872e8003001c00040458bfa001c17780e880770284074403387a20f4c01d811b024600ca01ec015044a0d8c1a1403b806600e61da93ac80670f4c001400f81d2000a006c50724e9000ea7b8033001e003401c80b9007601f4067803d013e000cb07801080071e041f882750dea3cbc0018921123e030446688772942011201ec033001e003401c80b9007601f41f880cf0dda43c4490891f119a21dc01e801104ea000ca5080c1008b587c035403d801e01f401983f121e224844598659007202e4067803d013a17dc2298578807b003c2018039001a3abc019807d07e255ac065809922a2149c8e6804901a602c484b8fd2807701f41f880cf00da00f404f90f10cea00ea01ec0cf01b201f4042806d024e01ac18e87671d5e0fc43ca804510c200f4995801104ea1bd437c919f000608a406090bd0dba0be48e480e70a4e0264b20809c808b1e044838923208a594c008403d8ce61e5406c807d010a01b4093806b1d5e465c01e80c30f620de421790b90692026201ec67300fa0fc42f9928500772484466906e807300e40068eaf0066003c03e83f1019e05342a7806b002a0bbc061803b1d62030413986d70ca2015c10d803d013e1bb4521800301320044905852f0806066c02a86ff05121caca9d81d8807b09cc1f8960f24f6004406f8002807701f4067854f00d60bbc061879707e201b401d8675013e1be493d919f00a6027411480110bea09d453180db05f2039a01dc06d1d5e01f42a7806b05de030c18e87970f020fc401e85ff07023e84b068011045209d437a80031e5e314c0608923013e1b748cb8861239242e4297809880730034757800f019e01f43c0803307e2021406c8673007201b4093806b063a0bbc061803b007b241c47f9197203642e487895e30132027c92c809c807705343b386730bfe1e6c1c085892c1a29c42bf40398ce6003c0068eaf019e01f43c0803307e200e438f868f0d0e1a4404f86ed21e2314c4908229119a30cc035831d00fa0a24b06861f07021da404b4039801e033c03e878100660fc4009803905de48ec061803b11fe406caf196530192027201dc497001e00347578039063a19cc067807d0f0200f41818547029a020401d403d801a3abc01c800f063a19cc3cb80cf00fa1e040a6803b134607a4039403b8c4216243b4879a801b003c067807d0f0200cc1f885fd01ae004c01c800d1e5e248c4908861119a00f401d879700fa1bd4758806d0dba129c04f9657008900f600780cf00fa1e040068f2f1242233449188610dea17f406b8039063a004c01983f101721b7401e86731d6201b433a809f0f2a129a01ec58f0f021dec3d087370ece0e045f6806d076a478a006c00d002100ee3399122801b003c2fe80d70072004c019807d07e2033c0868a37060a19cc286800d007602e4177826f095900ee2f6858f250a248449288cd0fee1e8420d8612807301fc019400f806601bc007878107e21cd405d831300d60c441de80830eca00e4046840301561bcc01d90cb21823e8448f869d007a21dcaec839c815709dc1828fa32a9208a45868c530fbe19cc7588b0a807702e401c8403006601bc007878107e21cd405d831300d60234a948311077a09dc3798e070bee3b4c49189210d3622cc0ea828f0dfe13d4078400f8ba63abc0468033077a003c01d88f10071020e0468341007101be04680390682023401c803300de2d241f883bd161e020c05c80af015601aa057c3130ee202bc4f840ab85de0372041c3f1077a11bc703806b123e1fd48e98b3b1d621a1c055406f8ba603f201cc5d31d5e572401985d31d5e02341de8039007700ec59f811101d602e201dc083022602e201cc03300220fbc04683bd0e6a1c7408086cb11fe00e43b28b8d0f0214a401d831100d603dc2e38b251d6208743398687020e41bc3ce8b27266602e41c08c53045201ba07bc08d006600441f783bd0e3a040447f8039171a248445987650e6a1e0401d806b2bb605e488d818901721b2c837858d0ce63ac485a8b0b209617dc2328753098e2ce201cc033077a00442e98eaf00661c743688aff007203762e38b2881572dbc5a04039807206ac9d2408da9ee03740098033077a03dc07183f1027e06dc0da89950dd61bb448f8403015602340ea951304fe08f49ac93230e424944a67408d81b655ac5878053011a4a12055cb0d2ad602ac06d40f781a600cc1de810281bb034c01983bd0206)) (q (ReplayFast.packedGroup 6 0x3a40a68007063a00241818547000a15fc31081150101001600184610bfa00ec06980e9000e00241818547000a0534011831d0b361674040805f02a6003c4e5803d014a198a007c4610bfa03a400380090606151c0a6803b063a166c040800301a6001415886628013001c00184610bfa03a401d80d3000a053418e800b00120d6c07a821700ae198a004c4610bfa03a40a6800b000e000c01d80d3000a002408c4005851605343cb855b063a00541978351068e00347d0960d000a002c0b8859b025600a401380fb0b86539c7178d8b1bba3814727813b04a218ec415884b0415001604d82010c41000e00180170036005c003831d00060d6499e804b000a42c488080d706750016003831d00060d6400b838f06ba099499e8063009600140078012803753dc06b8a14802f001c18e800306ba0d64132838f002a17f401180e900761e5c00b800900f627b43d18069022e130c35786b70d821cac988803101b5005e2fe80e9029a15fc005803b0046001c18e800306ba0d64132838f002a01ec30f81e9005626bc32880170d561b740248221004a566404340178bfa03a40a6857f000e0c74001835d06b209941c7807b0c3e07a44d780170dfe01540264017829a15fc30f81e90056005c30e80198046297406d401783d2008c39595810552004662a80da8007001c18e8015000617f401180e900761e5c0a68011014e002c9a9829b0c42187c0878fa10e321c4400d83532b99004600185fd01d21e5c003831d01365244008806500ba015c0984011800617f40748797013652440048130801b15fc18585868007000ca7b800d01ae3abc84e8e4a801b000c00380d71d5e28c4006830b06061002006c0d7017d000e00186b321621b7402491410205000e0b6909f267a15ec0318207001a022c8588002801b001c0b6801500ea035c3d7823880071cb44df80128003000c000800d1222030a006c001002e01f400c801107e6003475785e907f2007a00cc00d0002005c03e8eaf0bd2006418f87b3250e05e4050804f015a027c89e891f01de4384190849f153100360508001015a000401180c3002e01f42f98019063e00b403686d7001a0044943960f05aa05e404f849f00ed003600b800107f2033c01180c30a8201f42f987890bfa00dc06080d9010a1bd41f9827105f61f544918921124e218445987f9193a02d4017809d00de02dc0bc8053083a00344c38387280a52542c89128805f0fe4000801700fa1e9c01b8e1d0162476474e84cd013100b600b80190002008c061807d0be61e2418f8037018218ac367802d013a149c058815d2c5600441e18098805b000401b80c10d9e18ac00b807d0be61e2425490d1079e247c00890e1157e4a1a00cc001002e01f401b80c100d600bc0388b69019d005e88080028003000c022801900e61b4c3b780451d5e00fc00b85ed005a000c3e480d700020c7c0d38047136a004437a80390e61005e01f80451d5e00b40018019034e031455080330eca1b4c35f8b0502d2005a023c2eb008b008c02280030032046a022c023007e00b40d380030b8e2c54594863f121e406c79790d100222c1c293815c807f000c88080ed2b92008caf840378032000a016c0a1000500ae0b985688003000403f40239222011200dc01b269e023c1d1401f81ae3fd2000c0190001006e04884f7269d0066b0d83372b0a001c1fc827b21620064153961b01420ed4869817903160ac4159801b00223e8c37f81f5006d006eac2800708be02cc00f801b0059007eac2800704f61ecc101863521521bf401581c48037006c0718b2d00fa04842e58eaf01122c0a00dc6f5008e1a6c00d876f0e61006e37a87cd124e1fe449088cd01b2033c04283f320461dac1c2852305a61154810803f08190066ac280070142117c13d90d302f242c41da83f92c3602cc00d82290032007c0288023005a56140e9849f008e038c5a48b2d00fa04842e58a991d5e2c0c45f830f27c1011e37a87cd1242247c49388cd21c21fe454c80c31652254c4ab83a907e6016c3b7852305a611548108145007f1644afe402388be1bac37e86f9004600b611880ac804703843e68923123e239487087f501fe1dbc3db869b15322c1c59383f30efd007e13d90d303160fe49f883050dfe09ec11b926d298e2be200cc27b21a6062c050961b2162561400387b30c6a00640088061218e1c2c14e4019ab0a001cb0d80a10c6a080c22f827b21a6062c85883b507f202cc3d9801f01c61b7437e82611e5e0fcc0e2892700561fe417c841d070a006200fc27b0f660df42938022803709ec869818b2b0a001c050961b064a1ecc0fe801b0c6a011c1be401ba21a09ec869818b064a07f400f9585000e0fe485887b30dba3e8c0e28051007e5584186801b019a019c07180e50e4a1c84016842d2cca19442628afd0132016457d40679f263fd41668ed4807f3e8c57c886300cd006e3a2818f003500de13d90d3031608dc06d402b84f6434caa090db03a6035c36e802b006e1cac0738527097900de01f802b04f6434c88683252b0a038caa080d70ce61c7c04182b1042607d4046868b0f2a05241bf9361006d02363248693288e137497284bd06ea07040874083ab0a001c1eb80b304f64fc49f482dd00a208a479783f31242314c46682d3168101c681a807080b30fcc02c407f800e) (q (ReplayFast.packedGroup 3 0x10408b95210bb9002e00184610bfa00ec06980e90012166c002859d0496185430c86dd0046001c18e8015082e1adc360872b001600a4010800f0212091c05480da801f009c23085fd01d2000c003804d0c52170c1a380648017053418e805f2b6214ac2ee4009800611842fe803b01a6001436e80e9029a001c053857f0012002c1558079001e043c2ee400f829a0c74040861b0922122c00c872a8017029c3cb814d0b021514161857f00462be43908eb115260042004c00308c217f401d80d301d2029c3cb814d0b021514161857f00161b74003831d068a0d4415882111f4258344a6843f0086276a002c4610bfa) (ReplayFast.packedGroup 2 0x2000c23085fd0076034c00282b10015001600184610bfa00ec06980e90012166c002859d0496185430c8007001a2be41a28351042e028c4ed801d03a203e2006c6c30069002e23085fd01d200242cd80050c2a18640a687970076008c0038015001600342c389cb0eb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36095 : (runProg 6 (evenMask 217) (s36095,get4 s36095 0) p36095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h32 h42 h46 h64 h78 h79 h91 h96 h106 h111 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36095 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,(R Z7817 u64 64),(R u1 Z4 1)⟩,⟨Z871,Z4485,Z871,Z871⟩,⟨(R u79 Z1595 79),Z5366,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u46 Z2456 46),Z6526,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u1 Z180 1),Z3613,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1064 117),Z4702,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1833 4),Z5680,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2681,(R Z6792 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z398 1),Z3859,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1196 32),(R Z4847 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2024 u111 111),(R Z5836 u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2843 117),Z7110,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,⟨Z1394,Z5165,Z1394,Z1394⟩,⟨(R Z2238 u111 111),Z6206,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3000 57),(R Z7545 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3418,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z913,Z4528,Z913,Z913⟩,⟨(R (R u32 Z1630 32) u64 64),Z5407,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6598 u64 64),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩⟩,⟨⟨Z251,Z3690,Z251,Z251⟩,⟨Z1107,(R Z4759 u78 78),Z1107,Z1107⟩,⟨(R u53 Z1874 53),(R Z5706 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2728 53),Z6856,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u42 Z456 42),Z3883,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u121 Z1270 121),(R Z4875 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2059 120),Z5862,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2903 120),(R Z7151 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z657,Z4190,Z657,Z657⟩,⟨Z1473,(R Z5191 u124 124),Z1473,Z1473⟩,⟨(R Z2290 u106 106),Z6266,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3077 u64 64),Z7646,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3477,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z961 91),(R Z4610 u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1750,Z5551,Z1750,Z1750⟩,⟨Z2582,(R Z6670 u64 64),Z2582,Z2582⟩⟩,⟨⟨(R Z307 u15 15),Z3738,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1127,(R Z4779 u78 78),Z1127,Z1127⟩,⟨Z1931,Z5742,Z1931,Z1931⟩,⟨(R u117 Z2749 117),(R Z6981 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4002 u78 78),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1314,(R (R Z4895 u78 78) u124 124),Z1314,Z1314⟩,⟨(R u57 Z2095 57),Z6022,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),(R Z7342 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4247,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1506,Z5260,Z1506,Z1506⟩,⟨(R u46 Z2351 46),(R Z6338 u111 111),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3206,Z7688,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3540,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1006 68),Z4652,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1799,Z5579,Z1799,Z1799⟩,⟨Z2635,Z6740,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z352 4),Z3786,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1163,(R Z4815 u78 78),Z1163,Z1163⟩,⟨(R Z1974 u110 110),Z5805,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2785 117),Z7053,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4024 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1368 91),Z5108,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2198,Z6110,Z2198,Z2198⟩,⟨(R u121 Z2945 121),(R Z7452 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u32 Z777 32),Z4378,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5305,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u46 Z2368 46),Z6426,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u120 Z3292 120),Z7749,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3372,(R Z7834 u111 111),(R u1 Z13 1)⟩,⟨Z888,Z4494,Z888,Z888⟩,⟨(R u79 Z1599 79),Z5388,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2463,Z6538,Z2463,Z2463⟩⟩,⟨⟨(R u65 Z207 65),Z3617,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1070,Z4706,Z1070,Z1070⟩,⟨(R u4 Z1838 4),Z5686,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2696,Z6820,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z418 65),Z3864,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1218 120),(R Z4852 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2028 u111 111),Z5841,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2847 117),Z7123,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z623 u15 15),Z4154,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u32 Z1413 32),Z5170,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2242,(R Z6230 u64 64),Z2242,Z2242⟩,⟨(R u57 Z3011 57),(R Z7575 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z4542 u124 124),Z917,Z917⟩,⟨(R u1 Z1663 1),Z5521,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R Z6618 u111 111),Z2507,Z2507⟩⟩,⟨⟨Z270,Z3707,Z270,Z270⟩,⟨Z1114,(R Z4763 u78 78),Z1114,Z1114⟩,⟨(R u53 Z1885 53),Z5723,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2736 53),(R Z6873 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3977 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4880 u78 78) u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2065,Z5895,Z2065,Z2065⟩,⟨(R u120 Z2907 120),(R (R Z7171 u64 64) u111 111),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u46 Z661 46),Z4220,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1487,Z5201,Z1487,Z1487⟩,⟨(R (R Z2294 u106 106) u124 124),Z6294,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7651 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3493,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),Z4620,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1763 u106 106),Z5560,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2600,(R Z6686 u64 64),Z2600,Z2600⟩⟩,⟨⟨(R u79 Z322 79),Z3753,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1135,(R Z4785 u78 78),Z1135,Z1135⟩,⟨(R u46 Z1939 46),Z5752,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2753,(R Z7006 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z532 79),(R Z4008 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1327,(R (R Z4902 u78 78) u124 124),Z1327,Z1327⟩,⟨(R u121 Z2126 121),Z6046,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2932 121),(R Z7359 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4266,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1511 32),Z5277,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u46 (R u42 Z2355 42) 46),Z6350,(R u46 (R u42 Z2355 42) 46),(R u46 (R u42 Z2355 42) 46)⟩,⟨Z3211,Z7707,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3564,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),Z4670,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1808,Z5655,Z1808,Z1808⟩,⟨Z2649,(R Z6747 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z366 68),Z3800,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1174,(R Z4820 u78 78),Z1174,Z1174⟩,⟨Z1982,(R Z5815 u124 124),Z1982,Z1982⟩,⟨(R u117 Z2789 117),Z7071,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4037 u78 78) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1375 91),Z5131,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2213,Z6130,Z2213,Z2213⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7478 u64 64),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u79 Z793 79),Z4394,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1551 u78 78),Z5328,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2404,Z6450,Z2404,Z2404⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7762 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3382,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z895,Z4507,Z895,Z895⟩,⟨(R u32 Z1612 32),(R Z5394 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2472,(R Z6558 u111 111),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z214 65),Z3642,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1093,(R Z4726 u124 124),Z1093,Z1093⟩,⟨(R u68 Z1854 68),Z5691,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2705 120),(R Z6838 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3874,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z4857 u78 78),Z1235,Z1235⟩,⟨Z2039,Z5846,Z2039,Z2039⟩,⟨(R u120 Z2893 120),Z7131,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u79 Z640 79),Z4166,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5176,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2250,Z6238,Z2250,Z2250⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7604 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3443,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z942 u27 27),Z4552,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1698 65),Z5526,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6630,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z279 u78 78),Z3716,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1119,(R Z4768 u78 78),Z1119,Z1119⟩,⟨(R u117 Z1907 117),(R Z5729 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),(R Z6916 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z3982 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1294,(R Z4884 u78 78),Z1294,Z1294⟩,⟨Z2071,Z5970,Z2071,Z2071⟩,⟨(R u120 Z2911 120),(R Z7237 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u46 Z665 46),Z4224,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1498,Z5233,Z1498,Z1498⟩,⟨Z2321,Z6310,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7668,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3501,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z984 4),Z4630,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1776,Z5565,Z1776,Z1776⟩,⟨Z2607,Z6716,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z335 4),Z3762,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1153,(R Z4791 u78 78),Z1153,Z1153⟩,⟨Z1954,Z5794,Z1954,Z1954⟩,⟨(R u53 Z2761 53),(R Z7026 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4016 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1331,Z5066,Z1331,Z1331⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6074,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u121 Z2936 121),(R (R Z7396 u64 64) u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4288,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1515 32),Z5287,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 (R u42 Z2359 42) 46),Z6370,(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨(R Z3234 u64 64),Z7733,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3585,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1027 53),(R Z4683 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1816,Z5661,Z1816,Z1816⟩,⟨Z2665,Z6769,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z373 68),Z3823,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1178,(R Z4825 u78 78),Z1178,Z1178⟩,⟨Z1998,(R Z5820 u124 124),Z1998,Z1998⟩,⟨(R u53 Z2819 53),Z7080,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4041 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1384 91),Z5140,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2219,Z6150,Z2219,Z2219⟩,⟨(R u57 Z2953 57),Z7502,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z828 1),Z4413,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u32 Z1557 32),Z5339,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2412,Z6470,Z2412,Z2412⟩,⟨Z3321,(R Z7788 u111 111),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z4520,Z903,Z903⟩,⟨(R u32 Z1620 32),Z5398,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2499,Z6570,Z2499,Z2499⟩⟩,⟨⟨Z228,Z3682,Z228,Z228⟩,⟨Z1101,(R Z4751 u78 78),Z1101,Z1101⟩,⟨(R u68 Z1862 68),Z5697,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2723 53),(R Z6845 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z436,Z3879,Z436,Z436⟩,⟨(R u57 Z1254 57),(R Z4870 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2054 u56 56),Z5855,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u120 Z2899 120),Z7140,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z653,(R Z4178 u124 124),Z653,Z653⟩,⟨Z1469,Z5182,Z1469,Z1469⟩,⟨Z2267,Z6254,Z2267,Z2267⟩,⟨Z3072,(R Z7642 u64 64),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3470,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z952 91),Z4596,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u42 Z1726 42),Z5531,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2560,(R Z6650 u64 64),Z2560,Z2560⟩⟩,⟨⟨Z297,Z3729,Z297,Z297⟩,⟨Z1123,(R Z4775 u78 78),Z1123,Z1123⟩,⟨(R u117 Z1914 117),(R Z5735 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),(R Z6970 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z3988 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1305,(R Z4889 u78 78),Z1305,Z1305⟩,⟨Z2078,Z5986,Z2078,Z2078⟩,⟨(R u57 Z2920 57),(R Z7306 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z669,Z4234,Z669,Z669⟩,⟨(R u32 Z1502 32),(R Z5255 u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2346 u110 110),Z6326,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3197,(R Z7679 u111 111),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3528,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z990 4),Z4643,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1789,Z5570,Z1789,Z1789⟩,⟨Z2613,Z6734,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z345 4),Z3778,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1158,(R (R Z4796 u78 78) u124 124),Z1158,Z1158⟩,⟨Z1969,(R Z5799 u124 124),Z1969,Z1969⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7038,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4020 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1337,Z5080,Z1337,Z1337⟩,⟨(R u42 Z2160 42),(R Z6098 u64 64),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2940 121),(R Z7433 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4303 u124 124),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1531,Z5296,Z1531,Z1531⟩,⟨(R u46 Z2364 46),Z6394,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3259,Z7739,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3593,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1056 117),Z4691,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1825 4),Z5675,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2670,Z6782,Z2670,Z2670⟩⟩,⟨⟨Z384,Z3837,Z384,Z384⟩,⟨Z1182,(R Z4842 u78 78),Z1182,Z1182⟩,⟨Z2010,Z5827,Z2010,Z2010⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7094 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z599,(R Z4045 u78 78),Z599,Z599⟩,⟨(R u91 Z1390 91),Z5159,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2230,Z6174,Z2230,Z2230⟩,⟨(R u121 Z2977 121),(R Z7521 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4418,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5357,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R Z2423 u15 15),Z6494,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3339,(R Z7807 u64 64),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3355,(R Z7822 u64 64),(R u1 Z8 1)⟩,⟨Z879,Z4486,Z879,Z879⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5371,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u46 Z2458 46),(R Z6530 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u1 Z186 1),Z3614,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1065 117),Z4703,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1834 4),Z5682,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2689 u56 56),(R Z6805 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u1 Z401 1),Z3860,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1205 u56 56),(R Z4848 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2025 u111 111),Z5837,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2844 117),(R Z7117 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z619,Z4126,Z619,Z619⟩,⟨(R u32 Z1406 32),Z5166,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2239,Z6214,Z2239,Z2239⟩,⟨(R u57 Z3001 57),(R Z7560 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3422,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z914,Z4530,Z914,Z914⟩,⟨(R (R u32 Z1631 32) u64 64),Z5411,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R (R Z2504 u110 110) u111 111),Z6602,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩⟩,⟨⟨Z254,Z3691,Z254,Z254⟩,⟨Z1108,(R Z4760 u78 78),Z1108,Z1108⟩,⟨(R u53 Z1877 53),Z5707,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2729 53),(R Z6860 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u42 Z459 42),Z3884,(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R u121 Z1271 121),(R Z4876 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2060,(R Z5867 u124 124),Z2060,Z2060⟩,⟨(R u120 Z2904 120),(R Z7162 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z658,Z4198,Z658,Z658⟩,⟨Z1475,Z5192,Z1475,Z1475⟩,⟨(R (R Z2291 u106 106) u124 124),Z6274,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3078 u64 64),Z7647,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3481,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z966,Z4613,Z966,Z966⟩,⟨(R Z1760 u106 106),Z5552,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2584,(R Z6678 u111 111),Z2584,Z2584⟩⟩,⟨⟨Z310,Z3739,Z310,Z310⟩,⟨Z1128,(R (R Z4781 u78 78) u124 124),Z1128,Z1128⟩,⟨(R u46 Z1933 46),Z5745,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2750 117),(R Z6991 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4003 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1316,(R Z4896 u78 78),Z1316,Z1316⟩,⟨(R u121 Z2121 121),Z6030,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2929 57),Z7343,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4248,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1507,Z5261,Z1507,Z1507⟩,⟨(R u46 Z2352 46),Z6342,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R Z3207 u110 110),Z7692,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3550,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1008 68),Z4654,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1802,(R Z5584 u124 124),Z1802,Z1802⟩,⟨Z2639,Z6742,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z353 4),Z3787,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1165,(R Z4817 u78 78),Z1165,Z1165⟩,⟨(R Z1975 u110 110),Z5806,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2786 117),Z7058,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4026 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1372 91),Z5109,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2207,Z6114,Z2207,Z2207⟩,⟨Z2946,Z7456,Z2946,Z2946⟩⟩,⟨⟨(R u32 Z778 32),Z4380,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1548 u96 96),Z5306,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u46 Z2372 46),Z6430,(R u46 Z2372 46),(R u46 Z2372 46)⟩,⟨Z3293,(R Z7753 u64 64),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3373,(R (R Z7841 u64 64) u111 111),(R u1 Z14 1)⟩,⟨Z890,(R Z4502 u124 124),Z890,Z890⟩,⟨(R u32 Z1608 32),Z5390,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u46 Z2465 46),Z6546,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u65 Z208 65),Z3619,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1076,Z4707,Z1076,Z1076⟩,⟨(R u68 Z1848 68),Z5687,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2698 120),Z6821,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z421 65),Z3866,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1221 120),(R Z4853 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2029 u111 111),Z5842,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2848 117),(R Z7127 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u79 Z637 79),Z4158,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1418 u27 27),Z5171,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u42 Z2243 42),(R Z6232 u64 64),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3013 57),(R Z7577 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3428,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u27 27),Z4546,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1689 65),Z5523,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6622,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z275 u78 78),Z3708,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1116,(R (R Z4765 u78 78) u124 124),Z1116,Z1116⟩,⟨(R u117 Z1900 117),Z5724,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2737 117),(R (R Z6882 u64 64) u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z3978 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1279 121),(R Z4881 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2066 120),Z5958,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 Z2908 120),Z7178,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u46 Z662 46),Z4221,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1495,Z5224,Z1495,Z1495⟩,⟨Z2295,Z6298,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7657 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3495,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),Z4622,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1764 u106 106),Z5561,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2601,(R (R Z6708 u64 64) u111 111),Z2601,Z2601⟩⟩,⟨⟨(R u79 Z327 79),Z3754,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1137,(R Z4787 u78 78),Z1137,Z1137⟩,⟨(R u46 Z1942 46),Z5789,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2758 53),(R Z7008 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4013 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1328,(R Z4903 u78 78),Z1328,Z1328⟩,⟨(R u121 Z2128 121),Z6050,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2933 121),(R Z7361 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z739 79),Z4270,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1512 32),Z5278,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u46 Z2356 46),Z6354,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3228,(R Z7711 u64 64),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3566,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),Z4672,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1813,Z5656,Z1813,Z1813⟩,⟨Z2658,Z6749,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z367 68),Z3801,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1175,(R Z4821 u78 78),Z1175,Z1175⟩,⟨Z1984,Z5816,Z1984,Z1984⟩,⟨Z2806,Z7072,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4038 u78 78) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1376 91),Z5132,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2214,Z6138,Z2214,Z2214⟩,⟨(R u57 Z2950 57),(R Z7480 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4396,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5332,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2406,Z6454,Z2406,Z2406⟩,⟨Z3317,(R (R Z7767 u64 64) u111 111),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,Z4508,Z897,Z897⟩,⟨(R u32 Z1614 32),Z5395,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2479 u64 64),Z6562,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z3644,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1097,(R Z4727 u124 124),Z1097,Z1097⟩,⟨(R u68 Z1857 68),Z5692,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2716 u124 124),Z6839,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z428 65),Z3875,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z4858 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2051 u56 56),(R Z5850 u124 124),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 Z2894 120),Z7132,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u79 Z641 79),Z4167,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1447,Z5177,Z1447,Z1447⟩,⟨(R u42 Z2254 42),Z6242,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z3039 121),(R (R Z7631 u64 64) u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3445,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z945 91),Z4590,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u65 Z1700 65),Z5527,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6634,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z280 u78 78),Z3719,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1120,(R Z4770 u78 78),Z1120,Z1120⟩,⟨(R u117 Z1909 117),Z5730,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),Z6922,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z493,(R Z3983 u78 78),Z493,Z493⟩,⟨Z1299,(R (R Z4886 u78 78) u124 124),Z1299,Z1299⟩,⟨(R u120 Z2072 120),Z5974,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2914 57),(R Z7247 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z666,Z4226,Z666,Z666⟩,⟨Z1499,Z5247,Z1499,Z1499⟩,⟨(R (R Z2342 u110 110) u111 111),Z6312,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7672 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3503,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z986 4),(R Z4638 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,Z5566,Z1782,Z1782⟩,⟨Z2608,Z6721,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z339 4),Z3763,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1154,(R Z4792 u78 78),Z1154,Z1154⟩,⟨Z1957,Z5795,Z1957,Z1957⟩,⟨(R u53 Z2762 53),(R Z7030 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4017 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1334,Z5067,Z1334,Z1334⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6078,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u121 Z2937 121),(R Z7410 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4290,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1516 32),Z5290,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u46 (R u42 Z2360 42) 46),Z6374,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨(R Z3235 u64 64),Z7735,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3586,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1032 53),Z4686,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1817,Z5662,Z1817,Z1817⟩,⟨Z2666,(R Z6778 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z377 68),Z3830,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1179,(R Z4838 u78 78),Z1179,Z1179⟩,⟨Z2001,Z5821,Z2001,Z2001⟩,⟨(R u53 Z2820 53),(R Z7081 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4042 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1387 91),Z5142,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2223,Z6162,Z2223,Z2223⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7503,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z833,Z4414,Z833,Z833⟩,⟨(R u32 Z1562 32),Z5354,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2413,Z6486,Z2413,Z2413⟩,⟨Z3323,(R Z7790 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z905,Z4522,Z905,Z905⟩,⟨(R u32 Z1623 32),(R Z5400 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2500,Z6582,Z2500,Z2500⟩⟩,⟨⟨Z248,Z3683,Z248,Z248⟩,⟨Z1102,(R Z4752 u78 78),Z1102,Z1102⟩,⟨(R u68 Z1863 68),Z5700,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2724 53),(R Z6847 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z440,Z3880,Z440,Z440⟩,⟨(R Z1256 u27 27),(R Z4871 u78 78),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R Z2055 u56 56),Z5856,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 Z2900 120),(R Z7142 u111 111),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z654,Z4182,Z654,Z654⟩,⟨Z1470,Z5185,Z1470,Z1470⟩,⟨Z2273,Z6256,Z2273,Z2273⟩,⟨(R Z3073 u64 64),Z7643,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3471,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z954 91),Z4598,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u42 Z1729 42),Z5534,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2576,Z6654,Z2576,Z2576⟩⟩,⟨⟨(R Z302 u15 15),Z3733,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1124,(R Z4776 u78 78),Z1124,Z1124⟩,⟨(R u117 Z1917 117),Z5737,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),Z6972,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z3994 u78 78),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1310,(R (R Z4891 u78 78) u124 124),Z1310,Z1310⟩,⟨Z2083,Z5990,Z2083,Z2083⟩,⟨(R u57 Z2921 57),Z7322,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4242 u124 124),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u32 Z1503 32),Z5256,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2347 u111 111),Z6329,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3199,(R Z7681 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3530,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z999 68),Z4644,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1790,Z5571,Z1790,Z1790⟩,⟨Z2622,Z6736,Z2622,Z2622⟩⟩,⟨⟨(R u4 Z346 4),Z3780,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1160,(R Z4797 u78 78),Z1160,Z1160⟩,⟨(R Z1971 u110 110),Z5800,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7042,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4021 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1338,Z5081,Z1338,Z1338⟩,⟨Z2189,(R Z6100 u64 64),Z2189,Z2189⟩,⟨(R u121 Z2942 121),(R Z7443 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4306,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1533,Z5297,Z1533,Z1533⟩,⟨(R u46 (R u42 Z2365 42) 46),(R Z6398 u64 64),(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨(R Z3260 u111 111),(R Z7740 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3594,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),Z4692,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1827 4),(R Z5677 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2674,Z6783,Z2674,Z2674⟩⟩,⟨⟨Z387,Z3841,Z387,Z387⟩,⟨(R u32 Z1184 32),(R Z4843 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2013,Z5830,Z2013,Z2013⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7097,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z605,(R Z4046 u78 78),Z605,Z605⟩,⟨(R u91 Z1391 91),(R Z5162 u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2235,Z6178,Z2235,Z2235⟩,⟨(R u121 Z2979 121),Z7526,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4470,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u91 Z1592 91),Z5358,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2425 u15 15),Z6502,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3341,(R Z7809 u111 111),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3357,Z7825,(R u1 Z9 1)⟩,⟨Z882,Z4487,Z882,Z882⟩,⟨(R u91 Z1597 91),Z5382,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2459,(R Z6532 u64 64),Z2459,Z2459⟩⟩,⟨⟨(R u65 Z202 65),Z3615,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1067 117),Z4704,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1836 4),(R Z5684 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2692 u56 56),Z6818,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u1 Z404 1),Z3861,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u120 Z1212 120),(R Z4850 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2026,Z5838,Z2026,Z2026⟩,⟨(R u117 Z2845 117),Z7118,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z621 u15 15),Z4134,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u32 Z1407 32),Z5167,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2240 u111 111),(R Z6222 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3002 57),(R (R Z7565 u64 64) u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3424,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,Z4534,Z915,Z915⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5416 u124 124),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R Z2505 u111 111),Z6606,(R Z2505 u111 111),(R Z2505 u111 111)⟩⟩,⟨⟨Z257,Z3692,Z257,Z257⟩,⟨Z1110,(R Z4761 u78 78),Z1110,Z1110⟩,⟨(R u53 Z1879 53),Z5717,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2732 53),(R Z6862 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z461,Z3885,Z461,Z461⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4877 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u120 Z2062 120),Z5868,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2905 120),(R Z7164 u111 111),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u46 Z659 46),Z4206,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1476,Z5196,Z1476,Z1476⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6282 u111 111),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7649 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3488,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,Z4614,Z970,Z970⟩,⟨Z1761,Z5557,Z1761,Z1761⟩,⟨Z2585,Z6682,Z2585,Z2585⟩⟩,⟨⟨(R u79 Z316 79),Z3741,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1129,(R Z4782 u78 78),Z1129,Z1129⟩,⟨(R u46 Z1935 46),(R Z5750 u124 124),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2751 117),Z6995,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4004 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1325,(R Z4897 u78 78),Z1325,Z1325⟩,⟨(R u121 Z2123 121),Z6034,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),(R Z7352 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z734 79),Z4250,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1508,Z5263,Z1508,Z1508⟩,⟨(R u46 (R u42 Z2353 42) 46),(R Z6346 u64 64),(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨(R Z3208 u110 110),(R Z7696 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3560,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1010 68),(R Z4662 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1803,(R Z5585 u124 124),Z1803,Z1803⟩,⟨Z2647,(R Z6745 u111 111),Z2647,Z2647⟩⟩,⟨⟨(R u68 Z361 68),Z3789,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1167,(R Z4818 u78 78),Z1167,Z1167⟩,⟨(R Z1976 u110 110),Z5809,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2787 117),(R Z7067 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4028 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1373 91),Z5113,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2210,Z6122,Z2210,Z2210⟩,⟨(R u57 Z2947 57),Z7474,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z780 u15 15),Z4386,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5310 u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2402,Z6442,Z2402,Z2402⟩,⟨(R u120 Z3298 120),(R Z7758 u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R (R Z7847 u64 64) u111 111),(R u1 Z15 1)⟩,⟨Z891,Z4505,Z891,Z891⟩,⟨(R u32 Z1609 32),Z5391,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u46 Z2467 46),Z6549,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u65 Z212 65),Z3620,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1079,(R Z4722 u124 124),Z1079,Z1079⟩,⟨(R u68 Z1851 68),Z5688,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2699 120),(R Z6828 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z422 65),Z3868,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1224 120),(R Z4854 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2030,(R Z5844 u124 124),Z2030,Z2030⟩,⟨(R u120 Z2890 120),Z7128,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u79 Z638 79),Z4162,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u91 Z1422 91),Z5172,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u42 Z2245 42),Z6234,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z3036 121),(R Z7596 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,Z4548,Z940,Z940⟩,⟨(R u65 Z1692 65),Z5524,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6626 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z276 u78 78),Z3710,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1117,(R Z4766 u78 78),Z1117,Z1117⟩,⟨(R u117 Z1903 117),Z5725,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),Z6891,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z3980 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1280 121),(R Z4882 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2068 120),Z5962,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2909 120),Z7191,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z663,Z4222,Z663,Z663⟩,⟨Z1496,Z5227,Z1496,Z1496⟩,⟨(R u46 Z2299 46),Z6302,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7659 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3498,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),Z4624,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1765,(R Z5563 u124 124),Z1765,Z1765⟩,⟨Z2602,(R Z6710 u64 64),Z2602,Z2602⟩⟩,⟨⟨Z330,Z3756,Z330,Z330⟩,⟨Z1146,(R Z4788 u78 78),Z1146,Z1146⟩,⟨(R u46 Z1944 46),Z5791,(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u53 Z2759 53),(R Z7015 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4014 u78 78),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1329,Z5062,Z1329,Z1329⟩,⟨(R Z2131 u106 106),Z6062,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2934 121),(R Z7369 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4282,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1513 32),Z5283,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2357 46),Z6358,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R Z3232 u64 64),(R Z7724 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3568,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1016 68),Z4674,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1814,Z5658,Z1814,Z1814⟩,⟨Z2660,Z6754,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z371 68),Z3803,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1176,(R (R Z4823 u78 78) u124 124),Z1176,Z1176⟩,⟨Z1986,Z5817,Z1986,Z1986⟩,⟨(R u53 Z2817 53),Z7076,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4039 u78 78) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1377 91),Z5133,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2215,Z6142,Z2215,Z2215⟩,⟨(R u57 Z2951 57),(R Z7482 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z811,Z4398,Z811,Z811⟩,⟨Z1553,Z5333,Z1553,Z1553⟩,⟨Z2407,Z6456,Z2407,Z2407⟩,⟨Z3318,(R Z7768 u64 64),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,Z4510,Z899,Z899⟩,⟨(R u32 Z1617 32),Z5396,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2497,(R Z6566 u64 64),Z2497,Z2497⟩⟩,⟨⟨(R u65 Z219 65),Z3647,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1098,Z4730,Z1098,Z1098⟩,⟨(R u68 Z1859 68),(R Z5695 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2721 53),Z6842,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3876,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),(R Z4868 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2052,(R Z5851 u124 124),Z2052,Z2052⟩,⟨(R u120 Z2895 120),(R Z7134 u111 111),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z645,Z4168,Z645,Z645⟩,⟨Z1453,(R Z5180 u124 124),Z1453,Z1453⟩,⟨(R u42 Z2256 42),Z6246,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7633,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3446,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z948 91),Z4592,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1712,(R Z5529 u124 124),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6642 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z281,Z3721,Z281,Z281⟩,⟨Z1121,(R Z4772 u78 78),Z1121,Z1121⟩,⟨(R u117 Z1911 117),Z5731,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2742 117),(R Z6958 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z3984 u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1300,(R Z4887 u78 78),Z1300,Z1300⟩,⟨(R u120 Z2073 120),Z5981,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2917 57),(R Z7256 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u46 Z667 46),Z4228,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1500,Z5250,Z1500,Z1500⟩,⟨(R (R Z2344 u110 110) u111 111),Z6318,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3158,Z7673,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3505,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z987 4),Z4641,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1787,Z5567,Z1787,Z1787⟩,⟨Z2609,Z6732,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z340 4),Z3775,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1155,(R Z4793 u78 78),Z1155,Z1155⟩,⟨Z1963,Z5796,Z1963,Z1963⟩,⟨(R u53 Z2763 53),(R (R Z7035 u64 64) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4018 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1335,Z5068,Z1335,Z1335⟩,⟨(R u42 Z2151 42),Z6082,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2938 121),Z7424,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4294,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1517,Z5291,Z1517,Z1517⟩,⟨(R u46 (R u42 Z2361 42) 46),Z6378,(R u46 (R u42 Z2361 42) 46),(R u46 (R u42 Z2361 42) 46)⟩,⟨Z3237,Z7736,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3589,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1038 53),Z4689,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1818,Z5672,Z1818,Z1818⟩,⟨Z2668,Z6780,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z378 68),Z3833,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1180,(R Z4840 u78 78),Z1180,Z1180⟩,⟨Z2003,Z5822,Z2003,Z2003⟩,⟨(R u53 Z2821 53),Z7084,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4043 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1388 91),Z5157,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2224,(R Z6166 u64 64),Z2224,Z2224⟩,⟨(R u57 Z2955 57),Z7514,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4415,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1568,Z5355,Z1568,Z1568⟩,⟨Z2415,(R Z6490 u64 64),Z2415,Z2415⟩,⟨Z3331,(R (R Z7795 u64 64) u111 111),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z4524,Z908,Z908⟩,⟨(R (R u32 Z1628 32) u64 64),Z5401,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6589 u111 111),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩⟩,⟨⟨Z249,Z3684,Z249,Z249⟩,⟨Z1104,(R Z4754 u78 78),Z1104,Z1104⟩,⟨(R u68 Z1864 68),Z5701,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),(R Z6853 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z446,Z3881,Z446,Z446⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4873 u78 78) u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2056 u56 56),(R Z5860 u124 124),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2901 120),Z7147,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z655,Z4184,Z655,Z655⟩,⟨Z1471,Z5186,Z1471,Z1471⟩,⟨Z2275,Z6258,Z2275,Z2275⟩,⟨(R Z3074 u64 64),Z7644,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3472,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z956,Z4602,Z956,Z956⟩,⟨Z1735,Z5535,Z1735,Z1735⟩,⟨Z2579,(R Z6662 u111 111),Z2579,Z2579⟩⟩,⟨⟨(R Z303 u15 15),Z3735,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1125,(R Z4777 u78 78),Z1125,Z1125⟩,⟨Z1919,(R Z5740 u124 124),Z1919,Z1919⟩,⟨(R u117 Z2747 117),Z6977,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u91 Z522 91),(R Z3996 u78 78),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1311,(R Z4892 u78 78),Z1311,Z1311⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5998,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2922 57),Z7333,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u46 Z671 46),(R Z4243 u124 124),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u32 Z1504 32),Z5257,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 (R u42 Z2349 42) 46),Z6330,(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨Z3202,(R (R Z7686 u64 64) u111 111),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3531,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1002 68),Z4646,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1796,Z5575,Z1796,Z1796⟩,⟨Z2623,Z6737,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z347 4),Z3782,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1161,(R Z4798 u78 78),Z1161,Z1161⟩,⟨(R Z1972 u110 110),Z5801,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7043,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4022 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1339,Z5082,Z1339,Z1339⟩,⟨Z2194,Z6102,Z2194,Z2194⟩,⟨(R u121 Z2943 121),Z7448,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z758,Z4310,Z758,Z758⟩,⟨Z1535,Z5301,Z1535,Z1535⟩,⟨(R u46 (R u42 Z2366 42) 46),(R Z6400 u64 64),(R u46 (R u42 Z2366 42) 46),(R u46 (R u42 Z2366 42) 46)⟩,⟨(R Z3261 u111 111),Z7743,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨Z175,Z3595,Z175,Z175⟩,⟨(R u117 Z1059 117),(R Z4698 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1828 4),Z5678,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2675,Z6787,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z389 1),Z3854,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1190 32),(R Z4844 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2016,Z5831,Z2016,Z2016⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7107,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z607,(R Z4047 u78 78),Z607,Z607⟩,⟨(R u91 Z1392 91),Z5163,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2236 u111 111),Z6186,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2981 121),(R Z7530 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z859,Z4478,Z859,Z859⟩,⟨(R u79 Z1593 79),Z5362,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2454,Z6510,Z2454,Z2454⟩,⟨Z3351,Z7810,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3359,(R (R Z7831 u64 64) u111 111),(R u1 Z12 1)⟩,⟨Z885,Z4490,Z885,Z885⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5383,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2461,Z6534,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z206 65),Z3616,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1069 117),Z4705,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1837 4),Z5685,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2693 120),Z6819,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z415 65),Z3862,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1215 120),(R Z4851 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2027 u111 111),(R Z5840 u124 124),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2846 117),Z7120,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z622 u15 15),Z4142,(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R u32 Z1412 32),(R Z5169 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2241 u111 111),Z6226,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3010 57),Z7568,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3425,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z4536,Z916,Z916⟩,⟨Z1659,Z5417,Z1659,Z1659⟩,⟨(R Z2506 u110 110),Z6610,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨Z264,Z3696,Z264,Z264⟩,⟨Z1113,(R Z4762 u78 78),Z1113,Z1113⟩,⟨(R u53 Z1881 53),Z5718,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2735 53),(R Z6871 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z469,Z3886,Z469,Z469⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4878 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u120 Z2064 120),(R Z5872 u124 124),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 Z2906 120),(R Z7166 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z660,Z4210,Z660,Z660⟩,⟨Z1481,Z5200,Z1481,Z1481⟩,⟨(R Z2293 u124 124),Z6286,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7650,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3489,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),Z4618,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1762 u106 106),Z5559,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2599,(R Z6685 u64 64),Z2599,Z2599⟩⟩,⟨⟨(R u79 Z321 79),Z3743,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1134,(R Z4783 u78 78),Z1134,Z1134⟩,⟨Z1937,(R Z5751 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2752 117),(R Z7000 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4006 u78 78),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1326,(R (R Z4901 u78 78) u124 124),Z1326,Z1326⟩,⟨(R u121 Z2125 121),Z6042,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2931 121),Z7356,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4258,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1509,Z5266,Z1509,Z1509⟩,⟨(R u46 (R u42 Z2354 42) 46),(R Z6348 u64 64),(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨(R Z3209 u110 110),(R Z7704 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3563,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),(R Z4664 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1805,Z5586,Z1805,Z1805⟩,⟨Z2648,Z6746,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z365 68),Z3799,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1169,(R Z4819 u78 78),Z1169,Z1169⟩,⟨Z1977,(R Z5814 u124 124),Z1977,Z1977⟩,⟨(R u117 Z2788 117),Z7070,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4032 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1374 91),Z5114,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2212,Z6126,Z2212,Z2212⟩,⟨(R u57 Z2948 57),(R Z7476 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z791 79),Z4388,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5312,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2403,(R Z6446 u64 64),Z2403,Z2403⟩,⟨(R u120 Z3304 120),(R Z7760 u111 111),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3376,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z894,Z4506,Z894,Z894⟩,⟨(R u32 Z1611 32),Z5392,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u46 Z2469 46),Z6550,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u65 Z213 65),Z3633,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1088,(R Z4724 u124 124),Z1088,Z1088⟩,⟨(R u68 Z1853 68),(R Z5690 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2704 120),Z6829,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3873,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1229 u96 96),(R (R Z4856 u78 78) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2032,Z5845,Z2032,Z2032⟩,⟨(R u120 Z2892 120),Z7129,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u79 Z639 79),Z4165,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u91 Z1423 91),(R Z5175 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2248,Z6236,Z2248,Z2248⟩,⟨(R u121 Z3037 121),(R Z7602 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3441,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z941 u27 27),Z4550,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1694 65),Z5525,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6628 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z277,Z3713,Z277,Z277⟩,⟨Z1118,(R Z4767 u78 78),Z1118,Z1118⟩,⟨(R u117 Z1905 117),Z5726,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2739 117),(R Z6900 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z3981 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1288,(R Z4883 u78 78),Z1288,Z1288⟩,⟨(R u120 Z2070 120),Z5966,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2910 120),Z7228,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z664,Z4223,Z664,Z664⟩,⟨Z1497,Z5228,Z1497,Z1497⟩,⟨(R u46 Z2302 46),Z6306,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7666 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3500,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u4 Z982 4),Z4626,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1771,Z5564,Z1771,Z1771⟩,⟨Z2606,(R Z6712 u64 64),Z2606,Z2606⟩⟩,⟨⟨Z334,Z3757,Z334,Z334⟩,⟨Z1151,(R Z4790 u78 78),Z1151,Z1151⟩,⟨Z1951,(R Z5793 u124 124),Z1951,Z1951⟩,⟨(R u53 Z2760 53),(R Z7021 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z546,(R Z4015 u78 78),Z546,Z546⟩,⟨Z1330,Z5065,Z1330,Z1330⟩,⟨(R u42 Z2140 42),Z6070,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2935 121),(R Z7387 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4286,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1514 32),Z5285,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u46 Z2358 46),Z6362,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R Z3233 u64 64),(R (R Z7731 u64 64) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3570,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1023,(R Z4682 u124 124),Z1023,Z1023⟩,⟨Z1815,(R Z5660 u124 124),Z1815,Z1815⟩,⟨Z2661,Z6764,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z372 68),Z3806,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1177,(R Z4824 u78 78),Z1177,Z1177⟩,⟨Z1995,Z5818,Z1995,Z1995⟩,⟨(R u53 Z2818 53),Z7077,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4040 u78 78) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1381 91),Z5137,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2217,Z6146,Z2217,Z2217⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z7487 u64 64) u111 111),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4410 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1555 32),Z5338,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2409,Z6462,Z2409,Z2409⟩,⟨Z3319,(R Z7773 u111 111),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z901,Z4518,Z901,Z901⟩,⟨(R u32 Z1618 32),Z5397,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2498,(R Z6568 u64 64),Z2498,Z2498⟩⟩,⟨⟨Z225,Z3651,Z225,Z225⟩,⟨Z1100,Z4732,Z1100,Z1100⟩,⟨(R u68 Z1860 68),Z5696,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2722 53),Z6843,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3877,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R Z4869 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2053 u56 56),Z5852,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2898 120),(R Z7136 u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R Z650 u78 78),Z4170,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1458,Z5181,Z1458,Z1458⟩,⟨(R u42 Z2258 42),Z6250,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7635,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3469,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z950,Z4594,Z950,Z950⟩,⟨(R u42 Z1720 42),Z5530,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6646,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z291,Z3725,Z291,Z291⟩,⟨Z1122,(R Z4773 u78 78),Z1122,Z1122⟩,⟨(R u117 Z1913 117),Z5732,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2743 117),(R Z6968 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z3986 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1302,(R Z4888 u78 78),Z1302,Z1302⟩,⟨(R u120 Z2076 120),Z5982,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2918 57),Z7297,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u46 Z668 46),Z4230,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R u32 Z1501 32),Z5251,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6322,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R Z3180 u64 64),(R Z7677 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3527,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z989 4),Z4642,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1788,(R Z5569 u124 124),Z1788,Z1788⟩,⟨Z2611,Z6733,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z341 4),Z3776,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1156,(R Z4794 u78 78),Z1156,Z1156⟩,⟨Z1966,Z5797,Z1966,Z1966⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7036 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4019 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1336,Z5074,Z1336,Z1336⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6094,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u121 Z2939 121),Z7425,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4302 u124 124),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1518,(R Z5295 u124 124),Z1518,Z1518⟩,⟨(R u46 Z2363 46),Z6382,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R Z3258 u111 111),(R Z7738 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3591,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1053 117),Z4690,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1822 4),Z5673,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2669,Z6781,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z379 68),Z3835,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1181,(R Z4841 u78 78),Z1181,Z1181⟩,⟨Z2007,Z5826,Z2007,Z2007⟩,⟨(R u53 Z2822 53),Z7087,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4044 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1389 91),Z5158,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2225,(R Z6168 u64 64),Z2225,Z2225⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7520,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4416,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1590 91),Z5356,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2418,(R Z6492 u64 64),Z2418,Z2418⟩,⟨Z3337,(R Z7805 u111 111),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z4526,Z911,Z911⟩,⟨(R (R u32 Z1629 32) u64 64),Z5402,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6594,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨Z250,Z3689,Z250,Z250⟩,⟨Z1105,(R Z4756 u78 78),Z1105,Z1105⟩,⟨Z1871,(R Z5705 u124 124),Z1871,Z1871⟩,⟨(R u53 Z2726 53),(R Z6855 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u42 Z450 42),Z3882,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u121 Z1268 121),(R Z4874 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2058,(R Z5861 u124 124),Z2058,Z2058⟩,⟨(R u120 Z2902 120),(R Z7149 u111 111),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u46 Z656 46),Z4186,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1472,(R Z5190 u124 124),Z1472,Z1472⟩,⟨(R (R Z2289 u106 106) u124 124),Z6262,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3075 u64 64),Z7645,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3475,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z958 91),Z4604,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1744,Z5540,Z1744,Z1744⟩,⟨Z2581,Z6666,Z2581,Z2581⟩⟩,⟨⟨(R Z306 u15 15),Z3737,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1126,(R Z4778 u78 78),Z1126,Z1126⟩,⟨Z1924,Z5741,Z1924,Z1924⟩,⟨(R u117 Z2748 117),(R Z6979 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z523,(R Z4001 u78 78),Z523,Z523⟩,⟨Z1313,(R Z4893 u78 78),Z1313,Z1313⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6010,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2927 57),Z7334,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u46 Z672 46),Z4246,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1505,Z5259,Z1505,Z1505⟩,⟨(R u46 Z2350 46),Z6331,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3205 u110 110),(R Z7687 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3536,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),Z4648,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1797,Z5576,Z1797,Z1797⟩,⟨Z2634,Z6738,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z351 4),Z3784,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1162,(R Z4814 u78 78),Z1162,Z1162⟩,⟨Z1973,(R Z5804 u124 124),Z1973,Z1973⟩,⟨(R u117 Z2784 117),(R Z7052 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4023 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1340,Z5107,Z1340,Z1340⟩,⟨Z2196,Z6106,Z2196,Z2196⟩,⟨(R u121 Z2944 121),(R Z7450 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u32 Z774 32),Z4374,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1544,Z5302,Z1544,Z1544⟩,⟨(R u46 (R u42 Z2367 42) 46),Z6418,(R u46 (R u42 Z2367 42) 46),(R u46 (R u42 Z2367 42) 46)⟩,⟨(R Z3263 u111 111),(R Z7747 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3596,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1062 117),Z4701,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1831 4),Z5679,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2680,Z6791,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z392 1),Z3858,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1193 32),(R (R Z4846 u78 78) u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2022,(R Z5835 u124 124),Z2022,Z2022⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7108,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z609,(R Z4048 u78 78),Z609,Z609⟩,⟨(R u91 Z1393 91),Z5164,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2237 u111 111),Z6202,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2999,(R Z7536 u111 111),Z2999,Z2999⟩⟩,⟨⟨Z864,Z4482,Z864,Z864⟩,⟨Z1594,Z5365,Z1594,Z1594⟩,⟨(R u46 Z2455 46),Z6514,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3352,(R (R Z7816 u64 64) u111 111),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36095 ok36095)
