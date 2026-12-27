import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s18010 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139647037456504) (lf 90117) (lf 90117)) (node (lf 105015105872015) (lf 1022407284762116108) (lf 105015105872015) (lf 105015105872015)) (lf 123709890977997) (lf 3162391)) (node (node (lf 5033287691) (lf 819284) (lf 5033287691) (lf 5033287691)) (node (lf 12819243169) (lf 1022431475360464928) (lf 12819243169) (lf 12819243169)) (lf 128108608413863) (lf 3211609)) (node (node (lf 14429642899) (lf 139646433427500) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 140752723869788) (lf 1663171) (lf 1663171)) (lf 8523735087) (lf 1089588)) (node (node (lf 55528894341157) (lf 1144026463994871884) (lf 55528894341157) (lf 55528894341157)) (node (lf 5704933445) (lf 1153022671488221232) (lf 5704933445) (lf 5704933445)) (lf 2023655) (lf 112155823800327))) (node (node (node (lf 1204363) (lf 17046683692) (lf 1204363) (lf 1204363)) (node (lf 1080961229026295952) (lf 1022407284896333838) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14967070935) (lf 3162407)) (node (node (lf 918813498284261508) (lf 126458467762266) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 13356277955) (lf 1022424878693253158) (lf 13356277955) (lf 13356277955)) (lf 66528037642313) (lf 3514795)) (node (node (lf 828750302635278484) (lf 6711574580) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 121510062301381) (lf 1153011674090078222) (lf 121510062301381) (lf 121510062301381)) (lf 13577312604388730732592) (lf 15033171973)) (node (node (lf 8486285992611741450374) (lf 1144037459110920276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 52232641372183) (lf 1153042464845299792) (lf 52232641372183) (lf 52232641372183)) (lf 14020088513050675347548) (lf 123151745449991))) (node (node (node (lf 581639) (lf 688180) (lf 581639) (lf 581639)) (node (lf 16577257623) (lf 1022424877485293588) (lf 16577257623) (lf 16577257623)) (lf 141302345490641) (lf 3277113)) (node (node (lf 3288604689) (lf 15436021862) (lf 3288604689) (lf 3288604689)) (node (lf 12027736542807803314182) (lf 140749300326448) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 811083) (lf 3457393)) (node (node (lf 1269909) (lf 1144040757645852724) (lf 1269909) (lf 1269909)) (node (lf 1071978771065127054) (lf 1153018271696814102) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 974931) (lf 17046741118)) (node (node (lf 11879653541) (lf 1035945570093285462) (lf 11879653541) (lf 11879653541)) (lf 8120868889) (lf 17248952545) (lf 981902375571374166))) (node (node (node (lf 1384583) (lf 16107044922) (lf 1384583) (lf 1384583)) (node (lf 11585104751532957909034) (lf 1022407285701640218) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1892579) (lf 3162439)) (node (node (lf 14161207443) (lf 139646432919596) (lf 14161207443) (lf 14161207443)) (node (lf 7047028805) (lf 1022425980218163268) (lf 7047028805) (lf 7047028805)) (lf 7584194661) (lf 3391869)) (node (node (lf 1318945) (lf 1008918473160163404) (lf 1318945) (lf 1318945)) (node (lf 15101206673) (lf 1153042461624074272) (lf 15101206673) (lf 15101206673)) (lf 8121131061) (lf 95666572329006)) (node (node (lf 11068532859376786292748) (lf 126452159529060) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 9224362949183415074970) (lf 3178765) (lf 8926462052)))) (node (node (node (node (lf 155655) (lf 11677319212) (lf 155655) (lf 155655)) (node (lf 8781505959783715618958) (lf 1022424876948422668) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 123160135155916) (lf 3293463)) (node (node (lf 10403029131) (lf 1015892) (lf 10403029131) (lf 10403029131)) (node (lf 1450145) (lf 1022408385884373028) (lf 1450145) (lf 1450145)) (lf 1908841) (lf 3342681)) (node (node (lf 3825410071) (lf 1144009971319914542) (lf 3825410071) (lf 3825410071)) (node (lf 14698504331) (lf 1152999579327774732) (lf 14698504331) (lf 14698504331)) (lf 1958119) (lf 13690830853)) (node (node (lf 92370051022980) (lf 1080981565829988436) (lf 92370051022980) (lf 92370051022980)) (node (lf 6241820693) (lf 1153035865627951152) (lf 6241820693) (lf 6241820693)) (lf 13872496543863466164280) (lf 112159112495180))) (node (node (node (lf 106501) (lf 11677630510) (lf 106501) (lf 106501)) (node (lf 1466531) (lf 1022424877082640398) (lf 1466531) (lf 1466531)) (lf 1843297) (lf 3375405)) (node (node (lf 1215997189231337478) (lf 139652607492186) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 55531042021443) (lf 1022439172344627238) (lf 55531042021443) (lf 55531042021443)) (lf 1080992019110232232) (lf 3457381)) (node (node (lf 1270046982567772170) (lf 117656066375732) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 8707854109071898132676) (lf 1153025967741452302) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132506789224625) (lf 1106020)) (node (node (lf 3825541159) (lf 139646433263700) (lf 3825541159) (lf 3825541159)) (lf 135804116066455) (lf 14093884496544902529118) (lf 9060515924))) (node (node (node (lf 1630343) (lf 15435874356) (lf 1630343) (lf 1630343)) (node (lf 1107986675349635222) (lf 140752723279892) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 141302345474209) (lf 3440955)) (node (node (lf 11879456911) (lf 16107143280) (lf 11879456911) (lf 11879456911)) (node (lf 14430036163) (lf 1022421581366280248) (lf 14430036163) (lf 14430036163)) (lf 109412288176133264657432618) (lf 3424627)) (node (node (lf 1810587) (lf 139646433460276) (lf 1810587) (lf 1810587)) (node (lf 62128917192781) (lf 1153035863883120662) (lf 62128917192781) (lf 62128917192781)) (lf 111830139851395718072385586) (lf 8925954092)) (node (node (lf 15637881001) (lf 119854821310554) (lf 15637881001) (lf 15637881001)) (lf 12691900407449786056728) (lf 3227907) (lf 1080981567373705302))) (node (node (node (lf 1384581) (lf 13690896460) (lf 1384581) (lf 1384581)) (node (lf 69823216705583) (lf 1022431474957811738) (lf 69823216705583) (lf 69823216705583)) (lf 57731139018789) (lf 3342663)) (node (node (lf 46732801155093) (lf 126450682986540) (lf 46732801155093) (lf 46732801155093)) (node (lf 13490512069) (lf 1044959921273897028) (lf 13490512069) (lf 13490512069)) (lf 8389501029) (lf 3506557)) (node (node (lf 158336117121040) (lf 112158239785036) (lf 158336117121040) (lf 158336117121040)) (node (lf 1728595) (lf 1153018272636338212) (lf 1728595) (lf 1728595)) (lf 7852564565) (lf 112159112134708)) (node (node (lf 26941189349391) (lf 139646433460324) (lf 26941189349391) (lf 26941189349391)) (lf 53332555817037) (lf 3326221) (lf 126452763656294)))) (node (node (node (node (lf 548875) (lf 688172) (lf 548875) (lf 548875)) (node (lf 11215841098488869093392) (lf 1022439170599796748) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 69825498701911) (lf 3277083)) (node (node (lf 7453250302387237781643) (lf 14362116182) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 17248493745) (lf 1022424878559035428) (lf 17248493745) (lf 17248493745)) (lf 57731273498665) (lf 3473755)) (node (node (lf 204821) (lf 95665834098734) (lf 204821) (lf 204821)) (node (lf 44535388872717) (lf 1153018271025725452) (lf 44535388872717) (lf 44535388872717)) (lf 1958063) (lf 688135)) (node (node (lf 88859811084653856798556166) (lf 119853479051348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102762974726246480931749908) (lf 1153025970560024632) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1007675) (lf 1144026464464650316))) (node (node (node (lf 1155205) (lf 11677761582) (lf 1155205) (lf 1155205)) (node (lf 11363716796102272647188) (lf 1022439170734014478) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 6510338081) (lf 3457327)) (node (node (lf 1187857) (lf 15033401440) (lf 1187857) (lf 1187857)) (node (lf 97926681079912863791333380) (lf 1022418282294476848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 909421) (lf 3424615)) (node (node (lf 14698111123) (lf 1144034160575987764) (lf 14698111123) (lf 14698111123)) (node (lf 14966988999) (lf 1153042460416114702) (lf 14966988999) (lf 14966988999)) (lf 8892402629997261095088) (lf 16107217008)) (node (node (lf 7046766629) (lf 131949449314388) (lf 7046766629) (lf 7046766629)) (lf 1108003719927611542) (lf 115457101795695841518534718) (lf 126452897726548))) (node (node (node (lf 204817) (lf 17046683700) (lf 204817) (lf 204817)) (node (lf 66524279119913) (lf 1022413882503069718) (lf 66524279119913) (lf 66524279119913)) (lf 9445746397716005126304) (lf 3244351)) (node (node (lf 1204243) (lf 17046683772) (lf 1204243) (lf 1204243)) (node (lf 8486466154191170060422) (lf 990893079735795768) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941675) (lf 3252619)) (node (node (lf 1319053) (lf 8053882938) (lf 1319053) (lf 1319053)) (node (lf 12396716473473078722576) (lf 1153012774809681952) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2056403) (lf 8926461996)) (node (node (lf 3959808043) (lf 1144034160576233562) (lf 3959808043) (lf 3959808043)) (lf 50033349713947) (lf 3514795) (lf 1080983766396960858))) (node (node (node (lf 1646737) (lf 126457528238156) (lf 1646737) (lf 1646737)) (node (lf 17114325167) (lf 747685505717813280) (lf 17114325167) (lf 17114325167)) (lf 107598678076771388835266596) (lf 3211601)) (node (node (lf 10182981059645284720644) (lf 1008926169741606956) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 15638012101) (lf 1022439174492110918) (lf 15638012101) (lf 15638012101)) (lf 8389500973) (lf 3408255)) (node (node (lf 2617548835) (lf 981896875664425036) (lf 2617548835) (lf 2617548835)) (node (lf 5704933395) (lf 6789194543922755797030) (lf 5704933395) (lf 5704933395)) (lf 8121147495) (lf 126452763508788)) (node (node (lf 25841409253391) (lf 1144040757646032998) (lf 25841409253391) (lf 25841409253391)) (lf 68725718605901) (lf 3260687) (lf 1144040758115811430)))) (node (node (node (node (lf 1138823) (lf 15435874348) (lf 1138823) (lf 1138823)) (node (lf 11879702673) (lf 1022399588314824718) (lf 11879702673) (lf 11879702673)) (lf 123710025195735) (lf 3277089)) (node (node (lf 9887797105876965343236) (lf 14362312790) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1597507) (lf 1022439172210409508) (lf 1597507) (lf 1597507)) (lf 62129454227529) (lf 3162463)) (node (node (lf 10268893333) (lf 981896874993221684) (lf 10268893333) (lf 10268893333)) (node (lf 100344237589254090412032012) (lf 1153006176531857422) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13577312605488510992464) (lf 14630469637)) (node (node (lf 11745419427) (lf 1144034160575987796) (lf 11745419427) (lf 11745419427)) (node (lf 6376054807) (lf 1153035866567475262) (lf 6376054807) (lf 6376054807)) (lf 14020088513050675347548) (lf 117656804573268))) (node (node (node (lf 1105927) (lf 11677958190) (lf 1105927) (lf 1105927)) (node (lf 12416508055) (lf 1022405086275698708) (lf 12416508055) (lf 12416508055)) (lf 53332555735073) (lf 3424565)) (node (node (lf 5435957263) (lf 983140) (lf 5435957263) (lf 5435957263)) (node (lf 112163408068740) (lf 1022431476434206768) (lf 112163408068740) (lf 112163408068740)) (lf 909411) (lf 3457387)) (node (node (lf 10805797005) (lf 8053882932) (lf 10805797005) (lf 10805797005)) (node (lf 14966907023) (lf 1153025968144105492) (lf 14966907023) (lf 14966907023)) (lf 974965) (lf 1015813)) (node (node (lf 11342766245) (lf 1080981565830103126) (lf 11342766245) (lf 11342766245)) (lf 8120967255) (lf 9445881521099197104318) (lf 9060712532))) (node (node (node (lf 598057) (lf 14630469690) (lf 598057) (lf 598057)) (node (lf 1515673) (lf 1022438071759241238) (lf 1515673) (lf 1515673)) (lf 827491) (lf 3195205)) (node (node (lf 1812127763) (lf 119852807651372) (lf 1812127763) (lf 1812127763)) (node (lf 598087) (lf 140752723574840) (lf 598087) (lf 598087)) (lf 1859787) (lf 3473785)) (node (node (lf 14832279693) (lf 139646433427514) (lf 14832279693) (lf 14832279693)) (node (lf 16174948557) (lf 1153022670414479392) (lf 16174948557) (lf 16174948557)) (lf 1126035161941164210) (lf 918829990421299246)) (node (node (lf 11745452195) (lf 8855473106447699329120) (lf 11745452195) (lf 11745452195)) (lf 122610379350171) (lf 3227913) (lf 123154362826848))) (node (node (node (lf 7379454317793767374980) (lf 139651667968076) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1564833) (lf 1022421579755667488) (lf 1564833) (lf 1564833)) (lf 108203214782563847118798918) (lf 3424597)) (node (node (lf 10256777027746147745798) (lf 1144037459110920236) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 6107521035) (lf 1044959922079203408) (lf 6107521035) (lf 6107521035)) (lf 8523751535) (lf 117656804573189)) (node (node (lf 29140078338083) (lf 1035940072535146572) (lf 29140078338083) (lf 29140078338083)) (node (lf 14430134467) (lf 1153025969352065062) (lf 14430134467) (lf 14430134467)) (lf 7986798679) (lf 8926167098)) (node (node (lf 91277957880799342247591950) (lf 1022398488668962828) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 68725718556749) (lf 3227925) (lf 9060712568))))) (node (node (node (node (node (lf 155653) (lf 139646433460229) (lf 155653) (lf 155653)) (node (lf 7010555477762724118670) (lf 1022408384273760268) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 15101305051) (lf 3211543)) (node (node (lf 2885902347) (lf 15435874388) (lf 2885902347) (lf 2885902347)) (node (lf 1515697) (lf 1022438072430329888) (lf 1515697) (lf 1515697)) (lf 9076870068535266394310) (lf 3227993)) (node (node (lf 963853893275631750) (lf 139646433460268) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1794251) (lf 1044959923018727518) (lf 1794251) (lf 1794251)) (lf 17114734831) (lf 1089594)) (node (node (lf 88253503491431971867082756) (lf 981902372551442516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5704933397) (lf 1153025970023153712) (lf 5704933397) (lf 5704933397)) (lf 2023639) (lf 112159246417996))) (node (node (node (lf 1335443) (lf 11677368366) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 1022408384407977998) (lf 1466419) (lf 1466419)) (lf 17114587355) (lf 3211559)) (node (node (lf 1171471) (lf 131956025983066) (lf 1171471) (lf 1171471)) (node (lf 14161600707) (lf 1022425978204897318) (lf 14161600707) (lf 14161600707)) (lf 66528037642281) (lf 3375461)) (node (node (lf 1269787) (lf 8053751860) (lf 1269787) (lf 1269787)) (node (lf 114912724033677) (lf 1153012773601722382) (lf 114912724033677) (lf 114912724033677)) (lf 132507057856721) (lf 15033475168)) (node (node (lf 1384489) (lf 126450683117652) (lf 1384489) (lf 1384489)) (node (lf 122609976631447) (lf 1153043564356943952) (lf 122609976631447) (lf 122609976631447)) (lf 2089087) (lf 6711574533))) (node (node (node (lf 1171591) (lf 14362001460) (lf 1171591) (lf 1171591)) (node (lf 855785096216887446) (lf 1022431474555158548) (lf 855785096216887446) (lf 855785096216887446)) (lf 123710025113761) (lf 3309881)) (node (node (lf 5436088337) (lf 15436054630) (lf 5436088337) (lf 5436088337)) (node (lf 98531217821732469624815622) (lf 140752723509296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 811051) (lf 3482023)) (node (node (lf 14832328853) (lf 131949449314356) (lf 14832328853) (lf 14832328853)) (node (lf 1071978770662473870) (lf 1153022669743390742) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 974899) (lf 17046683655)) (node (node (lf 12416524453) (lf 1080981566367072342) (lf 12416524453) (lf 12416524453)) (lf 8120967241) (lf 141304291786976) (lf 117656670470230))) (node (node (node (lf 1646727) (lf 983098) (lf 1646727) (lf 1646727)) (node (lf 11585104751532957843482) (lf 1022413882771505178) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1859779) (lf 3211591)) (node (node (lf 7748434236364146507923) (lf 1144026463994478636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 663625) (lf 1022431477776384068) (lf 663625) (lf 663625)) (lf 8389533805) (lf 3416479)) (node (node (lf 158331889188880) (lf 112156897607756) (lf 158331889188880) (lf 158331889188880)) (node (lf 132505178579145) (lf 1153043561135718432) (lf 132505178579145) (lf 132505178579145)) (lf 8389566565) (lf 1144009971319816199)) (node (node (lf 11068532857727317475340) (lf 1144040757645852772) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 9224371956382669815962) (lf 3195149) (lf 9060712548)))) (node (node (node (node (lf 548871) (lf 426028) (lf 548871) (lf 548871)) (node (lf 8781505959233624260750) (lf 1022425976460066828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1826911) (lf 3326231)) (node (node (lf 10403045515) (lf 17046683732) (lf 10403045515) (lf 10403045515)) (node (lf 2105521) (lf 1022413883442593828) (lf 2105521) (lf 2105521)) (lf 62129454243941) (lf 3359067)) (node (node (lf 204823) (lf 918829989548884014) (lf 204823) (lf 204823)) (node (lf 1679437) (lf 6493974566855176880140) (lf 1679437) (lf 1679437)) (lf 16040911023) (lf 13691314252)) (node (node (lf 11074289796) (lf 117655797940308) (lf 11074289796) (lf 11074289796)) (node (lf 5704818709) (lf 1153042462697816112) (lf 5704818709) (lf 5704818709)) (lf 1024123) (lf 112159246712908))) (node (node (node (lf 172037) (lf 117659421818926) (lf 172037) (lf 172037)) (node (lf 1466515) (lf 1022425976594284558) (lf 1466515) (lf 1466515)) (lf 6510338141) (lf 3440941)) (node (node (lf 1215997189164187654) (lf 126458870415456) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 46734412161093) (lf 1044959919260631078) (lf 46734412161093) (lf 46734412161093)) (lf 128108541313192) (lf 3506533)) (node (node (lf 1270064574753816586) (lf 1144031961552699444) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8707800064226900869260) (lf 1153029266276384782) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 141303419117745) (lf 15436128358)) (node (node (lf 7046766631) (lf 1080990361923141716) (lf 7046766631) (lf 7046766631)) (lf 1108007568553951430) (lf 14093884496544902529086) (lf 126450682986501))) (node (node (node (lf 139271) (lf 16107044916) (lf 139271) (lf 139271)) (node (lf 1107989974287171734) (lf 720658410395402262) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1153045214564942032) (lf 3473723)) (node (node (lf 14026940559) (lf 139654083887216) (lf 14026940559) (lf 14026940559)) (node (lf 15503777987) (lf 1022424879901212728) (lf 15503777987) (lf 15503777987)) (lf 1958125) (lf 3473779)) (node (node (lf 10805747853) (lf 1144026463994478650) (lf 10805747853) (lf 10805747853)) (node (lf 62127843418129) (lf 1153042460952985622) (lf 62127843418129) (lf 62127843418129)) (lf 2023651) (lf 8926167084)) (node (node (lf 1400875) (lf 8855473103149164445786) (lf 1400875) (lf 1400875)) (lf 12691900407449651839000) (lf 3260675) (lf 117656804884566))) (node (node (node (lf 1646725) (lf 117661435084876) (lf 1646725) (lf 1646725)) (node (lf 174826577149998) (lf 1044959918455324698) (lf 174826577149998) (lf 174826577149998)) (lf 64328208785445) (lf 3457357)) (node (node (lf 10182836929063844724740) (lf 8322187308) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 14027399367) (lf 140752723673156) (lf 14027399367) (lf 14027399367)) (lf 7315693645) (lf 3539325)) (node (node (lf 1297089471455625232) (lf 112158508220492) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5839167571) (lf 8560118002699601379364) (lf 5839167571) (lf 5839167571)) (lf 7852564533) (lf 8926167092)) (node (node (lf 34637904994343) (lf 1080990362728530022) (lf 34637904994343) (lf 34637904994343)) (lf 68725987057755) (lf 3162383) (lf 126452897874022)))) (node (node (node (node (lf 286739) (lf 14362001452) (lf 286739) (lf 286739)) (node (lf 91882494582086001678942224) (lf 1044959917515800588) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 69825364451415) (lf 3178785)) (node (node (lf 1155085) (lf 126458199326806) (lf 1155085) (lf 1155085)) (node (lf 17248493729) (lf 1022425978070679588) (lf 17248493729) (lf 17248493729)) (lf 66528037642343) (lf 3490139)) (node (node (lf 3825475609) (lf 119852807700532) (lf 3825475609) (lf 3825475609)) (node (lf 51132727140365) (lf 1153002877996924942) (lf 51132727140365) (lf 51132727140365)) (lf 1974385) (lf 1106004)) (node (node (lf 10847144904496058220550) (lf 1035947767908483156) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1761367) (lf 1153043562746331192) (lf 1761367) (lf 1761367)) (lf 2089211) (lf 1144026463994478599))) (node (node (node (lf 1220741) (lf 126455514972206) (lf 1220741) (lf 1220741)) (node (lf 12416606359) (lf 1044959917650018318) (lf 12416606359) (lf 12416606359)) (lf 53332689952801) (lf 3211569)) (node (node (lf 1140973581) (lf 139653010145376) (lf 1140973581) (lf 1140973581)) (node (lf 97926681115941660810297348) (lf 1022421580829409328) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 893027) (lf 3457383)) (node (node (lf 14698111115) (lf 1144037459110920244) (lf 14698111115) (lf 14698111115)) (node (lf 14027382927) (lf 1153043559927758862) (lf 14027382927) (lf 14027382927)) (lf 9445818464107209818288) (lf 16107233392)) (node (node (lf 3825606697) (lf 139646433427540) (lf 3825606697) (lf 3825606697)) (lf 1108007568553853078) (lf 141304358756543) (lf 8926462036))) (node (node (node (lf 335889) (lf 13690830906) (lf 335889) (lf 335889)) (node (lf 1405154423310975000) (lf 1022424877619511318) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1153045214564843680) (lf 3350935)) (node (node (lf 1543675923) (lf 95665565057068) (lf 1543675923) (lf 1543675923)) (node (lf 1646665) (lf 1022438074040942648) (lf 1646665) (lf 1646665)) (lf 1958115) (lf 3375481)) (node (node (lf 14832377997) (lf 126451891093562) (lf 14832377997) (lf 14832377997)) (node (lf 101553901350691461164236816) (lf 7674638256163890004000) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1859795) (lf 139646432804869)) (node (node (lf 3154468875) (lf 1144034160576266330) (lf 3154468875) (lf 3154468875)) (lf 104576584825608357357961290) (lf 3383707) (lf 119855828107354))) (node (node (node (lf 1384601) (lf 131955086458956) (lf 1384601) (lf 1384601)) (node (lf 17114325167) (lf 1022408385615937568) (lf 17114325167) (lf 17114325167)) (lf 1892455) (lf 3244369)) (node (node (lf 83572884127876) (lf 119853479051308) (lf 83572884127876) (lf 83572884127876)) (node (lf 15638077641) (lf 1044959921408114758) (lf 15638077641) (lf 15638077641)) (lf 7315497005) (lf 3441023)) (node (node (lf 3422871587) (lf 981896877275037772) (lf 3422871587) (lf 3422871587)) (node (lf 6107619411) (lf 8560081975002093977638) (lf 6107619411) (lf 6107619411)) (lf 8121147479) (lf 8926462004)) (node (node (lf 34637770711055) (lf 139646433460344) (lf 34637770711055) (lf 34637770711055)) (lf 53332555767885) (lf 3326223) (lf 1144040757645852679)))) (node (node (node (node (lf 1204359) (lf 16107044908) (lf 1204359) (lf 1204359)) (node (lf 16174686383) (lf 1022401787338113038) (lf 16174686383) (lf 16174686383)) (lf 15101321435) (lf 3359011)) (node (node (lf 81000834017446539126980612) (lf 139652339056726) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4765294659) (lf 1044959919126413348) (lf 4765294659) (lf 4765294659)) (lf 62129454227497) (lf 3277151)) (node (node (lf 10805780631) (lf 112158508154932) (lf 10805780631) (lf 10805780631)) (node (lf 100344827939109294114947084) (lf 7674566188674247294990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13577312605488510992432) (lf 14630821978)) (node (node (lf 127005338427555) (lf 123152013983828) (lf 127005338427555) (lf 127005338427555)) (node (lf 7986667591) (lf 1153043563148984382) (lf 7986667591) (lf 7986667591)) (lf 1711436586065756268) (lf 119855827861588))) (node (node (node (lf 122887) (lf 139649654702126) (lf 122887) (lf 122887)) (node (lf 16577405079) (lf 1022407285298987028) (lf 16577405079) (lf 16577405079)) (lf 6510223393) (lf 3473717)) (node (node (lf 2214731789) (lf 1015908) (lf 2214731789) (lf 2214731789)) (node (lf 112163609419908) (lf 1022438073504071728) (lf 112163609419908) (lf 112163609419908)) (lf 1007727) (lf 3285391)) (node (node (lf 1319067) (lf 139646433263668) (lf 1319067) (lf 1319067)) (node (lf 1071978771065159878) (lf 1153042460818767892) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 958547) (lf 1089660)) (node (node (lf 11879653543) (lf 117655798054998) (lf 11879653543) (lf 11879653543)) (lf 6510256201) (lf 9408965512754617893054) (lf 139646903238740))) (node (node (node (lf 79791760605869320014184452) (lf 15033172026) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34638576115739) (lf 1022439171270885398) (lf 34638576115739) (lf 34638576115739)) (lf 843875) (lf 3227973)) (node (node (lf 10134659219) (lf 123151745187884) (lf 10134659219) (lf 10134659219)) (node (lf 7047028807) (lf 1022424880303865918) (lf 7047028807) (lf 7047028807)) (lf 1663147) (lf 3187075)) (node (node (lf 1810581) (lf 139646433460282) (lf 1810581) (lf 1810581)) (node (lf 15101206729) (lf 1153025968949411872) (lf 15101206729) (lf 15101206729)) (lf 8389599349) (lf 95666437783598)) (node (node (lf 11745452171) (lf 9371981940512506298464) (lf 11745452171) (lf 11745452171)) (lf 9224371956933029675210) (lf 3260681) (lf 1035951068658057312))) (node (node (node (lf 1006739467) (lf 14362001492) (lf 1006739467) (lf 1006739467)) (node (lf 2105535) (lf 1022424878290599968) (lf 2105535) (lf 2105535)) (lf 108203214782563847118798886) (lf 3473749)) (node (node (lf 1252047977019793414) (lf 139646433263660) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1679563) (lf 140752723771472) (lf 1679563) (lf 1679563)) (lf 7584210991) (lf 1089580)) (node (node (lf 29140078370853) (lf 9371981929517390020684) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430134419) (lf 1153030367398641702) (lf 14430134419) (lf 14430134419)) (lf 17114783959) (lf 8926298170)) (node (node (lf 105015240155303) (lf 1022399588180606988) (lf 105015240155303) (lf 105015240155303)) (lf 12839366271999406669900) (lf 3277077) (lf 139646433427461))))) (node (node (node (node (node (lf 548869) (lf 139646903238780) (lf 548869) (lf 548869)) (node (lf 8781505959783715651750) (lf 1022413881831981068) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832853197) (lf 3227927)) (node (node (lf 5033385995) (lf 16107044948) (lf 5033385995) (lf 5033385995)) (node (lf 1515681) (lf 1044959918857977888) (lf 1515681) (lf 1515681)) (lf 9076870068535266394278) (lf 3277145)) (node (node (lf 1677910037) (lf 981880382318608430) (lf 1677910037) (lf 1677910037)) (node (lf 1663115) (lf 140752723886174) (lf 1663115) (lf 1663115)) (lf 1974511) (lf 475143)) (node (node (lf 88255274414891845003001860) (lf 117654455763028) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734814781461) (lf 1153029268558086192) (lf 46734814781461) (lf 46734814781461)) (lf 66528440295481) (lf 963882479503720524))) (node (node (node (lf 1597587) (lf 11677417518) (lf 1597587) (lf 1597587)) (node (lf 3959857203) (lf 1022413881966198798) (lf 3959857203) (lf 3959857203)) (lf 17114587351) (lf 3227943)) (node (node (lf 1215980696489771014) (lf 14630715482) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1613893) (lf 1022431475763118118) (lf 1613893) (lf 1613893)) (lf 131957033582792) (lf 3391845)) (node (node (lf 50031738707987) (lf 8322187316) (lf 50031738707987) (lf 50031738707987)) (node (lf 121510062301325) (lf 1153018271159943182) (lf 121510062301325) (lf 121510062301325)) (lf 141303419314385) (lf 15033171975)) (node (node (lf 2751782949) (lf 131948912345172) (lf 2751782949) (lf 2751782949)) (node (lf 118211661586583) (lf 1153043565162250332) (lf 118211661586583) (lf 118211661586583)) (lf 69826975096895) (lf 8926298196))) (node (node (node (lf 1237127) (lf 14630469684) (lf 1237127) (lf 1237127)) (node (lf 1107989974287270054) (lf 1022438071625023508) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 141302345490593) (lf 3359035)) (node (node (lf 5436219409) (lf 139653412798566) (lf 5436219409) (lf 5436219409)) (node (lf 12027736550504451858438) (lf 140749300523056) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1007659) (lf 3359091)) (node (node (lf 1269901) (lf 131949717749812) (lf 1269901) (lf 1269901)) (node (lf 1712209) (lf 1153025968278323222) (lf 1712209) (lf 1712209)) (lf 811091) (lf 17046757502)) (node (node (lf 15637749925) (lf 1008926171620704346) (lf 15637749925) (lf 15637749925)) (lf 12691792315561036808216) (lf 3162371) (lf 117656804687958))) (node (node (node (lf 1187973) (lf 1015866) (lf 1187973) (lf 1187973)) (node (lf 11585104749883086422042) (lf 1022424877887946778) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1859747) (lf 3260743)) (node (node (lf 1220629) (lf 119852807913516) (lf 1220629) (lf 1220629)) (node (lf 7047094345) (lf 1022438074846249028) (lf 7047094345) (lf 7047094345)) (lf 7584194637) (lf 3441021)) (node (node (lf 1297089471455625232) (lf 1035940071327039564) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 132506252353741) (lf 6789194542823244169252) (lf 132506252353741) (lf 132506252353741)) (lf 8389566549) (lf 1144009971924451374)) (node (node (lf 1433647) (lf 8322482276) (lf 1433647) (lf 1433647)) (lf 1810525) (lf 3244301) (lf 139646903238756)))) (node (node (node (node (lf 155659) (lf 475180) (lf 155659) (lf 155659)) (node (lf 1450033) (lf 1022431474018287628) (lf 1450033) (lf 1450033)) (lf 53332690034775) (lf 3162395)) (node (node (lf 11476787339) (lf 119861129461846) (lf 11476787339) (lf 11476787339)) (node (lf 2105505) (lf 1022418281489170468) (lf 2105505) (lf 2105505)) (lf 66527500755045) (lf 3391835)) (node (node (lf 2214797333) (lf 981880384332185646) (lf 2214797333) (lf 2214797333)) (node (lf 51132458688581) (lf 7674566187574735667212) (lf 51132458688581) (lf 51132458688581)) (lf 2089199) (lf 688133)) (node (node (lf 1368103) (lf 117656066375764) (lf 1368103) (lf 1368103)) (node (lf 7852433429) (lf 1153043562209460272) (lf 7852433429) (lf 7852433429)) (lf 1040507) (lf 112159246745676))) (node (node (node (lf 303109) (lf 119858445107246) (lf 303109) (lf 303109)) (node (lf 31339638464533) (lf 1022431474152505358) (lf 31339638464533) (lf 31339638464533)) (lf 53332690051105) (lf 3457325)) (node (node (lf 11745222795) (lf 131956428636256) (lf 11745222795) (lf 11745222795)) (node (lf 55531042086981) (lf 140748629237798) (lf 55531042086981) (lf 55531042086981)) (lf 1080992019110232232) (lf 3359079)) (node (node (lf 1270064576834265106) (lf 119854821228596) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8707854109071898132620) (lf 1153030365788028942) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9445818464107210014928) (lf 15435874311)) (node (node (lf 3288670245) (lf 126451891093588) (lf 3288670245) (lf 3288670245)) (lf 999917328870719638) (lf 14093884496544902398014) (lf 126452763508820))) (node (node (node (lf 204807) (lf 983092) (lf 204807) (lf 204807)) (node (lf 1107989973884518550) (lf 1022405086409916438) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1013431976714698912) (lf 3506491)) (node (node (lf 14027071633) (lf 1015928) (lf 14027071633) (lf 14027071633)) (node (lf 127008023044291) (lf 1022425979412856888) (lf 127008023044291) (lf 127008023044291)) (lf 1941731) (lf 3506547)) (node (node (lf 1319061) (lf 139646433132602) (lf 1319061) (lf 1319061)) (node (lf 12396644407632368042000) (lf 1153018271965249562) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2023635) (lf 126452763508780)) (node (node (lf 3154485291) (lf 1035947769116541018) (lf 3154485291) (lf 3154485291)) (lf 1794139) (lf 3326211) (lf 1144031962157006934))) (node (node (node (lf 1253521) (lf 119860458373196) (lf 1253521) (lf 1253521)) (node (lf 1564847) (lf 140752723329050) (lf 1564847) (lf 1564847)) (lf 107598678076773038304280644) (lf 3490125)) (node (node (lf 10182981044251920580612) (lf 139646433132588) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15638012103) (lf 1022431477910601798) (lf 15638012103) (lf 15638012103)) (lf 7315693613) (lf 3359103)) (node (node (lf 1297089471455625232) (lf 963882478497087564) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 6107603027) (lf 1153025969217847332) (lf 6107603027) (lf 6107603027)) (lf 7852433461) (lf 5637570567)) (node (node (lf 26941189316623) (lf 126452159676518) (lf 26941189316623) (lf 26941189316623)) (lf 51133398294605) (lf 3211535) (lf 126452763689062)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630469676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11216124826914660876304) (lf 140752723214348) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1576312652513886294) (lf 3211553)) (node (node (lf 42334217707533) (lf 131955757547606) (lf 42334217707533) (lf 42334217707533)) (node (lf 17248428193) (lf 1022431475628900388) (lf 17248428193) (lf 17248428193)) (lf 62129454243881) (lf 3195229)) (node (node (lf 270361) (lf 8321974324) (lf 270361) (lf 270361)) (node (lf 51132458639373) (lf 8559964868217642598414) (lf 51132458639373) (lf 51132458639373)) (lf 62129722499121) (lf 14362386518)) (node (node (lf 10847144907794660253702) (lf 119854821228628) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6376054855) (lf 1153029269497610302) (lf 6376054855) (lf 6376054855)) (lf 2056411) (lf 1144026464598868044))) (node (node (node (lf 1351813) (lf 131953073193006) (lf 1351813) (lf 1351813)) (node (lf 12819308711) (lf 140752723230734) (lf 12819308711) (lf 12819308711)) (lf 6510321745) (lf 3309873)) (node (node (lf 2214731791) (lf 15435874404) (lf 2214731791) (lf 2214731791)) (node (lf 918844288368394372) (lf 1022424879364341808) (lf 918844288368394372) (lf 918844288368394372)) (lf 893003) (lf 3359083)) (node (node (lf 119857170497674) (lf 126450683117620) (lf 119857170497674) (lf 119857170497674)) (node (lf 14966988943) (lf 1153049057485979662) (lf 14966988943) (lf 14966988943)) (lf 9445818464106941382832) (lf 1089656)) (node (node (lf 7046832169) (lf 139646433460308) (lf 7046832169) (lf 7046832169)) (lf 6510272597) (lf 9445881521099734106334) (lf 8053751815))) (node (node (node (lf 598033) (lf 688186) (lf 598033) (lf 598033)) (node (lf 1405189058262794264) (lf 1022425977131155478) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1153045214430625952) (lf 3547567)) (node (node (lf 1812111379) (lf 95665833492524) (lf 1812111379) (lf 1812111379)) (node (lf 4899528773) (lf 990893081346408504) (lf 4899528773) (lf 4899528773)) (lf 1958091) (lf 3424633)) (node (node (lf 1810593) (lf 131949449314362) (lf 1810593) (lf 1810593)) (node (lf 14027432137) (lf 1153018272367902752) (lf 14027432137) (lf 14027432137)) (lf 1859763) (lf 139646903238700)) (node (node (lf 3959775267) (lf 1035951066443448416) (lf 3959775267) (lf 3959775267)) (lf 104576584825608357357895706) (lf 3178761) (lf 119855828140122))) (node (node (node (lf 1646745) (lf 13691191372) (lf 1646745) (lf 1646745)) (node (lf 1564857) (lf 1022413883174158368) (lf 1564857) (lf 1564857)) (lf 65427989127207) (lf 3260753)) (node (node (lf 1237015) (lf 119855089664044) (lf 1237015) (lf 1237015)) (node (lf 1663051) (lf 140752723689542) (lf 1663051) (lf 1663051)) (lf 16175177933) (lf 3473791)) (node (node (lf 87650737709102135901454371) (lf 1008918475039309900) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 6107586579) (lf 1153018272770555942) (lf 6107586579) (lf 6107586579)) (lf 8523800679) (lf 139646903238708)) (node (node (lf 61026049777679) (lf 127558583541864) (lf 61026049777679) (lf 61026049777679)) (lf 68725987057749) (lf 3178773) (lf 1144040758250029158)))) (node (node (node (node (lf 1335431) (lf 983084) (lf 1335431) (lf 1335431)) (node (lf 16174686377) (lf 720654012348891150) (lf 16174686377) (lf 16174686377)) (lf 15101321431) (lf 3195173)) (node (node (lf 9887797121270329483268) (lf 123159932829786) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 5033746499) (lf 140752723410980) (lf 5033746499) (lf 5033746499)) (lf 66527500738633) (lf 3318163)) (node (node (lf 12416393367) (lf 1144026463994478644) (lf 12416393367) (lf 12416393367)) (node (lf 100344827939107644646129676) (lf 8560009904213916385294) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13577312605488510795824) (lf 14630469639)) (node (node (lf 15503515811) (lf 1035951066443415636) (lf 15503515811) (lf 15503515811)) (node (lf 5839052823) (lf 1153049060707205182) (lf 5839052823) (lf 5839052823)) (lf 1711436586065756252) (lf 123151745449989))) (node (node (node (lf 188423) (lf 475188) (lf 188423) (lf 188423)) (node (lf 12013854871) (lf 1022413882368851988) (lf 12013854871) (lf 12013854871)) (lf 123710025212113) (lf 3178809)) (node (node (lf 3288473613) (lf 17046683748) (lf 3288473613) (lf 3288473613)) (node (lf 1630279) (lf 1022439173015715888) (lf 1630279) (lf 1630279)) (lf 909387) (lf 3375473)) (node (node (lf 14832378011) (lf 1080990361923141684) (lf 14832378011) (lf 14832378011)) (node (lf 999913480043151502) (lf 1153009475603660822) (lf 999913480043151502) (lf 999913480043151502)) (lf 958515) (lf 1015815)) (node (node (lf 12416524455) (lf 117656066490454) (lf 12416524455) (lf 12416524455)) (lf 8120967253) (lf 17249067249) (lf 139646433132551))) (node (node (node (lf 1187975) (lf 819258) (lf 1187975) (lf 1187975)) (node (lf 34638576050203) (lf 1044959918186889238) (lf 34638576050203) (lf 34638576050203)) (lf 811075) (lf 3260741)) (node (node (lf 10403094675) (lf 139646432870444) (lf 10403094675) (lf 10403094675)) (node (lf 5436416069) (lf 1044959920871243838) (lf 5436416069) (lf 5436416069)) (lf 9224444023323630321834) (lf 3219847)) (node (node (lf 1810573) (lf 963882476215369804) (lf 1810573) (lf 1810573)) (node (lf 16174948553) (lf 1153030366995988512) (lf 16174948553) (lf 16174948553)) (lf 8121131109) (lf 963865986829303854)) (node (node (lf 26941055082509) (lf 1080990361923141732) (lf 26941055082509) (lf 26941055082509)) (lf 9224371956933029675162) (lf 3293449) (lf 126452763508836))) (node (node (node (lf 1812045835) (lf 14630469716) (lf 1812045835) (lf 1812045835)) (node (lf 12819308721) (lf 891800693793931296) (lf 12819308721) (lf 12819308721)) (lf 108203214755541699262988326) (lf 3490133)) (node (node (lf 1252047976952643590) (lf 1144040757645852716) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 14698520779) (lf 1022439175968505948) (lf 14698520779) (lf 14698520779)) (lf 8523735143) (lf 11678031918)) (node (node (lf 55528357437477) (lf 1080976068808933452) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698569923) (lf 1153035864956862502) (lf 14698569923) (lf 14698569923)) (lf 2089207) (lf 8926462010)) (node (node (lf 97318524477583) (lf 1022401787203895308) (lf 97318524477583) (lf 97318524477583)) (lf 12839492374438441861204) (lf 3293461) (lf 139646903238776))))) (node (node (node (node (node (lf 90119) (lf 139646433460231) (lf 90119) (lf 90119)) (node (lf 8781442908838841073806) (lf 1022418279878557708) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 15101305037) (lf 3277079)) (node (node (lf 9597722763) (lf 983124) (lf 9597722763) (lf 9597722763)) (node (lf 2105529) (lf 140752723378208) (lf 2105529) (lf 2105529)) (lf 9076870067985174806694) (lf 3293529)) (node (node (lf 2214797335) (lf 95665833541678) (lf 2214797335) (lf 2214797335)) (node (lf 14698504387) (lf 140753059471464) (lf 14698504387) (lf 14698504387)) (lf 16175194287) (lf 1105978)) (node (node (lf 92370051022980) (lf 1035945568885194836) (lf 92370051022980) (lf 92370051022980)) (node (lf 6241820741) (lf 1153030368069730352) (lf 6241820741) (lf 6241820741)) (lf 8121032761) (lf 1035940073407561804))) (node (node (node (lf 7158066364012550996100) (lf 112161863598126) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557187619) (lf 1022418280012775438) (lf 3557187619) (lf 3557187619)) (lf 1144037465621479638) (lf 3309863)) (node (node (lf 9961448974183116652550) (lf 14630748250) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 55530505150531) (lf 1022438072832983078) (lf 55530505150531) (lf 55530505150531)) (lf 131957033582760) (lf 3424613)) (node (node (lf 50031738707979) (lf 139646433132596) (lf 50031738707979) (lf 50031738707979)) (node (lf 121509793800333) (lf 1153022669206519822) (lf 121509793800333) (lf 121509793800333)) (lf 141303419314353) (lf 15033491552)) (node (node (lf 3288670247) (lf 8053882964) (lf 3288670247) (lf 3288670247)) (node (lf 122609976533143) (lf 1153049062854688862) (lf 122609976533143) (lf 122609976533143)) (lf 69826438225983) (lf 6711574535))) (node (node (node (lf 1368199) (lf 15033172020) (lf 1368199) (lf 1368199)) (node (lf 1107989974287270038) (lf 1044959918052671508) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 141302345474257) (lf 3391803)) (node (node (lf 9731956877) (lf 16107110512) (lf 9731956877) (lf 9731956877)) (node (lf 14430052551) (lf 140754334122032) (lf 14430052551) (lf 14430052551)) (lf 614443) (lf 3391859)) (node (node (lf 14832328845) (lf 139646433427508) (lf 14832328845) (lf 14832328845)) (node (lf 62127843418185) (lf 1153030366324899862) (lf 62127843418185) (lf 62127843418185)) (lf 811059) (lf 95666437472300)) (node (node (lf 15637815465) (lf 1035947767908565082) (lf 15637815465) (lf 15637815465)) (lf 12691900401952093700120) (lf 3195139) (lf 1035945571099918422))) (node (node (node (lf 1253509) (lf 17046683706) (lf 1253509) (lf 1253509)) (node (lf 1564735) (lf 1022425977399590938) (lf 1564735) (lf 1564735)) (lf 64328477483077) (lf 3293511)) (node (node (lf 46732801122323) (lf 123151745450028) (lf 46732801122323) (lf 46732801122323)) (node (lf 860233) (lf 1022439174357893188) (lf 860233) (lf 860233)) (lf 7584194605) (lf 3473789)) (node (node (lf 158336117121048) (lf 1080976068271833164) (lf 158336117121048) (lf 158336117121048)) (node (lf 8855446076609772716176) (lf 8560081973902582349860) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8389566517) (lf 8925954100)) (node (node (lf 26941189349415) (lf 139646433427556) (lf 26941189349415) (lf 26941189349415)) (lf 53332555817045) (lf 3260685) (lf 1080990363332509798)))) (node (node (node (node (lf 286731) (lf 13690830892) (lf 286731) (lf 286731)) (node (lf 62125695688749) (lf 1022438071088152588) (lf 62125695688749) (lf 62125695688749)) (lf 69825498701915) (lf 3244315)) (node (node (lf 13624270987) (lf 123159664394326) (lf 13624270987) (lf 13624270987)) (node (lf 12416589985) (lf 1022421580024102948) (lf 12416589985) (lf 12416589985)) (lf 57731273498697) (lf 3440987)) (node (node (lf 3825410069) (lf 95665565499438) (lf 3825410069) (lf 3825410069)) (node (lf 51132727140421) (lf 7674638245168773726220) (lf 51132727140421) (lf 51132727140421)) (lf 17114718383) (lf 1089620)) (node (node (lf 10846892702916925472774) (lf 1008926169741606996) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 51132995510293) (lf 1153049059767681072) (lf 51132995510293) (lf 51132995510293)) (lf 1007707) (lf 1144026463994478597))) (node (node (node (lf 565253) (lf 123156980039726) (lf 565253) (lf 565253)) (node (lf 11363716797751741530148) (lf 1022438071222370318) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 6510338129) (lf 3522861)) (node (node (lf 783705509597364358) (lf 15033368672) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97926090784102505085681668) (lf 140752723427366) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 131957033337000) (lf 3408231)) (node (node (lf 1270064576834265098) (lf 119855089664052) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 8707854107422429315212) (lf 1153035863346249742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9445818464107210014896) (lf 15436144742)) (node (node (lf 3825541157) (lf 1144040757645852756) (lf 3825541157) (lf 3825541157)) (lf 1108007568553951382) (lf 14093884496544365527102) (lf 126450682986503))) (node (node (node (lf 335879) (lf 1015860) (lf 335879) (lf 335879)) (node (lf 1515577) (lf 1022407285433204758) (lf 1515577) (lf 1515577)) (lf 1153045214564941984) (lf 3522875)) (node (node (lf 14027202705) (lf 17046683768) (lf 14027202705) (lf 14027202705)) (node (lf 15503909063) (lf 1022431476971077688) (lf 15503909063) (lf 15503909063)) (lf 1941707) (lf 3539315)) (node (node (lf 14832378005) (lf 119854821228602) (lf 14832378005) (lf 14832378005)) (node (lf 12396716465226405969936) (lf 8560036935707285307424) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2023603) (lf 131948911886343)) (node (node (lf 3959791659) (lf 9371981937213971415130) (lf 3959791659) (lf 3959791659)) (lf 52233044189211) (lf 3416479) (lf 1035947770123173978))) (node (node (node (lf 1384593) (lf 123158993305676) (lf 1384593) (lf 1384593)) (node (lf 2089151) (lf 1022407286104293408) (lf 2089151) (lf 2089151)) (lf 107598678076773038304280612) (lf 3178833)) (node (node (lf 83418980840614172431630340) (lf 1144031961552699436) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 14027399365) (lf 1022438074980466758) (lf 14027399365) (lf 14027399365)) (lf 8389501005) (lf 3383707)) (node (node (lf 1843361) (lf 8265123241897275113548) (lf 1843361) (lf 1843361)) (node (lf 5704933443) (lf 8560172045895129923620) (lf 5704933443) (lf 5704933443)) (lf 8523817079) (lf 123151745187847)) (node (node (lf 34637904994319) (lf 1144040757646000230) (lf 34637904994319) (lf 34637904994319)) (lf 68725718605909) (lf 3244303) (lf 126452897906790)))) (node (node (node (node (lf 1138821) (lf 819244) (lf 1138821) (lf 1138821)) (node (lf 11879702697) (lf 1022398488803180558) (lf 11879702697) (lf 11879702697)) (lf 1576329145255452758) (lf 3244321)) (node (node (lf 9887652990688889487364) (lf 14362280022) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1153025970560958624) (lf 1022438072698765348) (lf 1153025970560958624) (lf 1153025970560958624)) (lf 66528037642341) (lf 3342685)) (node (node (lf 466969) (lf 112155823800372) (lf 466969) (lf 466969)) (node (lf 100344827939109294114947140) (lf 1153003977508569102) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129454063665) (lf 14362402902)) (node (node (lf 10847144907794593103878) (lf 119855089664084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7986733143) (lf 1153030369009254462) (lf 7986733143) (lf 7986733143)) (lf 68727329366109) (lf 117656670355540))) (node (node (node (lf 1613957) (lf 11677925422) (lf 1613957) (lf 1613957)) (node (lf 12819308695) (lf 140754333843470) (lf 12819308695) (lf 12819308695)) (lf 6510321697) (lf 3375413)) (node (node (lf 3288473615) (lf 16107044964) (lf 3288473615) (lf 3288473615)) (node (lf 109964384813188) (lf 1022425978875985968) (lf 109964384813188) (lf 109964384813188)) (lf 892971) (lf 3391851)) (node (node (lf 10805797013) (lf 131948912345140) (lf 10805797013) (lf 10805797013)) (node (lf 14966939847) (lf 1153018271562596372) (lf 14966939847) (lf 14966939847)) (lf 9445818463007429755056) (lf 1106040)) (node (node (lf 7046897705) (lf 1035945568885309526) (lf 7046897705) (lf 7046897705)) (lf 8120885333) (lf 9445881521099734106302) (lf 9060679764))) (node (node (node (lf 335897) (lf 14362001466) (lf 335897) (lf 335897)) (node (lf 1515689) (lf 1022431474689376278) (lf 1515689) (lf 1515689)) (lf 1859683) (lf 3490115)) (node (node (lf 3422724115) (lf 1144009971319816236) (lf 3422724115) (lf 3422724115)) (node (lf 5436416071) (lf 1044959920468590648) (lf 5436416071) (lf 5436416071)) (lf 1958059) (lf 3449251)) (node (node (lf 1220749) (lf 1144046255204073530) (lf 1220749) (lf 1220749)) (node (lf 15101206733) (lf 8117396142730743578656) (lf 15101206733) (lf 15101206733)) (lf 1728691) (lf 139646432804871)) (node (node (lf 3959775243) (lf 1080987063388242016) (lf 3959775243) (lf 3959775243)) (lf 104576584816600607743361050) (lf 3211529) (lf 1144034161180262490))) (node (node (node (lf 1646761) (lf 13691224140) (lf 1646761) (lf 1646761)) (node (lf 1564849) (lf 1022418281220735008) (lf 1564849) (lf 1564849)) (lf 57731273252903) (lf 3342673)) (node (node (lf 1252013892092182534) (lf 123153624596524) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 6107537483) (lf 1022438075651555408) (lf 6107537483) (lf 6107537483)) (lf 7584211047) (lf 3539327)) (node (node (lf 11208532131) (lf 8855473095452583051340) (lf 11208532131) (lf 11208532131)) (node (lf 14698602707) (lf 8560118003799113007142) (lf 14698602707) (lf 14698602707)) (lf 8523800663) (lf 112159112134714)) (node (node (lf 91277957943850287122169894) (lf 1022395190134030348) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 68725987057741) (lf 3195157) (lf 131950456045680)))) (node (node (node (node (lf 1597575) (lf 1015852) (lf 1597575) (lf 1597575)) (node (lf 16174686353) (lf 1022405085873045518) (lf 16174686353) (lf 16174686353)) (lf 17114603743) (lf 3260709)) (node (node (lf 13758472331) (lf 14630551642) (lf 13758472331) (lf 13758472331)) (node (lf 97322144410151951708749891) (lf 1022413883576811558) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 66527500738601) (lf 3342687)) (node (node (lf 12416458905) (lf 117653516222516) (lf 12416458905) (lf 12416458905)) (node (lf 100344827939109294114897932) (lf 1153009475066789902) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13577312605488242360368) (lf 14630838362)) (node (node (lf 15503581351) (lf 123153624596564) (lf 15503581351) (lf 15503581351)) (node (lf 52232641470535) (lf 1153035867104346182) (lf 52232641470535) (lf 52232641470535)) (lf 1711436586065690716) (lf 123154228576340))) (node (node (node (lf 319495) (lf 13690830900) (lf 319495) (lf 319495)) (node (lf 12819161239) (lf 1022418280415428628) (lf 12819161239) (lf 12819161239)) (lf 141302345490653) (lf 3227961)) (node (node (lf 5435957261) (lf 131956831289446) (lf 5435957261) (lf 5435957261)) (node (lf 12027664485213765386246) (lf 1044959919931719728) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 909355) (lf 3408241)) (node (node (lf 10403094669) (lf 126451891093556) (lf 10403094669) (lf 10403094669)) (node (lf 1071971074081079438) (lf 1153012774138593302) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 974947) (lf 1106044)) (node (node (lf 15637749927) (lf 8855473100950141190230) (lf 15637749927) (lf 15637749927)) (lf 8120868937) (lf 17249067233) (lf 139647037456468))) (node (node (node (lf 1253511) (lf 15435874362) (lf 1253511) (lf 1253511)) (node (lf 32439015923739) (lf 1022405086678351898) (lf 32439015923739) (lf 32439015923739)) (lf 811043) (lf 3342661)) (node (node (lf 10403111059) (lf 8053538860) (lf 10403111059) (lf 10403111059)) (node (lf 598085) (lf 140750239850558) (lf 598085) (lf 598085)) (lf 1941613) (lf 3375485)) (node (node (lf 990879889287708812) (lf 981896874993287244) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 16175079633) (lf 1153035864554209312) (lf 16175079633) (lf 16175079633)) (lf 8121131093) (lf 95666438078510)) (node (node (lf 11068532859376786292772) (lf 126451891093604) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 9224371956933029609626) (lf 3326217) (lf 126452897726564))) (node (node (node (lf 1812062219) (lf 15033172052) (lf 1812062219) (lf 1812062219)) (node (lf 17248542905) (lf 1022425977802244128) (lf 17248542905) (lf 17248542905)) (lf 108203214782563297027211302) (lf 3178841)) (node (node (lf 14429659287) (lf 131949717749804) (lf 14429659287) (lf 14429659287)) (node (lf 13758980235) (lf 1044959922884509788) (lf 13758980235) (lf 13758980235)) (lf 7449927727) (lf 11678048302)) (node (node (lf 55528894308389) (lf 1144026463994839116) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698569875) (lf 8560118009296671146032) (lf 14698569875) (lf 14698569875)) (lf 16577781975) (lf 139646903238714)) (node (node (lf 105015240155279) (lf 1022405085738827788) (lf 105015240155279) (lf 105015240155279)) (lf 12839492374438441812044) (lf 3326229) (lf 139646433427463))))))
set_option maxRecDepth 524288 in
private def p18010 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xec05540a9807602a20c8c03f0321064e01f8192831f00fc0c74197807e065a078c02b01e1065601f819481db00ac07642c180820b02161c04105850afe02082be858b010416245ad8b1a16b223dc45b08f51a7e37186a48baf1bbc2eb41758dde05d233ac6ef0d59172635d85c88cbb1aec32e461f8d76187a2f3c6bb0bcd17c635d85f08ccb1aec33a465b8d7619922e3c6d10b8d1956368865a8c4b1b4431246058da218122fcc6d10bf118be32a862e853f1a8414f467d8d4219f2336c6a10cd9132636184c88d3b1b0c36046998dae1b5231cc6d70c7119e636b86788d2f1b5c35346538ca61a7a34ac6530d2d197e329865e8d13194c34446778ca619da334c6530cd118d634e86348c4f1a7431345b18dba16c232cc6dd0d29195e36e86588b8b1b6c2e246218db61a6230dc6db0c41152636785488bbf1b342a445dd8d9615222ebc6c50a910a7e32b829e82eb186c0ba405b8bbe016a2eac5dd00b517362eb805a8b97175402d40158b9a00522e4c5cb0029171e2e480148b63171c00a42618b220982132c59104c916862c585a08b3f162c2cf45938b1a16c21eac58f07a90f4e2c783d287af163c1eb446f88b211ba238c45908e1140e2c985029247164c4914bdd80662f72097c595025d2f3e0e48bce84e3164c13841a1808e0682168c04905a116de2c985b68b73164c2dc45b58b2616d22ddc5930b75129e2c984a687bf16541ef43dd8b2a0f721f1c59507c50f6e2ca83da87c316541f0448788c2121a081c045020502be02180ae814300c405040f3806603ca242c4610909120e2308482831300d40c4418b806a062a15ac03705690ae601b82b8856f00dc15b42bb806e0aea5dec58b1779274e2c589d2988f00d46234c0b8b2a302a35ac0470d6917162e28014811f0b5c616408d815e023404784dc86f30de41bd802698a313f423d4c4f8086011c1034c4d89da06040ef4c4b9162103c45349d38b1e16344e94c49965207b45bc4c4780c200740c445d38b16174a622c56318870744620c2690a0216ae2c585aa987f043c3204c3d8ac613a422c858b0d4618dc36f847104620e3c2d04c3b8ac613a42cdc58b0b3530e611781df186f18ec316c6c30c5916762c5859c976f07445db4bdf8a0a0d7c29945ab8b362f7c2d54645882616a22e9c5d30c891aa635486c30c7530d620e845297af0694555409d80b62f5c04e45038a0616da619c50506be14b2618c6c30d5117ae01d86db0bd60292617c4fd08f1176636885d900b530b61a88baf975e016a615c6a70dae1b920fdc1fb0341180636d86008d8f1b8c36385488bb7176c02d4c2982ca306e60d8604984f1a042fbc6dd0bed309602d809717af30642eb49c58c2e05b24cbc3eb132d25be4c783f912dd265e1f883ef12c125d606980f892e725cc4cb897507da267a4cbc3e707d225aa4b9c9c512e60fcc4cb45e397ae178a611c56b0d931b5c36485488d071b443414c218c26307e36d85ea983b05943418c1b8da2185a60cc6dd0bc5305e0218049067d305606680788bb7176c07686bb0bf52f6e02d8bdb0d092ebe2ec86d10ce51bb610f821d00f116665d78565096a1662327c6550c9d1ace36186b28b571bb4322858d0b56150c1304c1397921b7a608c51b041a0812607c373081a0f4a606c57509fa16a2605c4d90aa60f82604c359067d301e17d8328980b0bc403c460d8db61832601c61918032f6c02d463f8da218fa321c69d0c852ffe24084aa97fb13d429646e189f216a235cc5070a65132635c84c88b9f173c3704be98b1e0bdc2778be88ba7174c36f859a97f70d5c226468b8dde1a2a2d7c58d0b5d2fe616781869247140c2dc43b38aca248a1d6c3b30a9a0eb2180c3050602009a5fbc58d0b322f8c5fac58d0aea13f42d5447f88b611fa5f9c4610a120b3c2bf84868d6b118423281a08d27174c35a84c88ba31744349468d8dc61a325e3c5a9178e1a32358c6b10de52fc62318465004d19ae361866a97df146c5f6c6e10dc61afa5f5c36d07da0f4a5f4c6f10b9e1a3437685d30dbe0fc42cc853b07a52f9e27c8be58b1a16aa5f1cbdf0dd91ac636b86b08d6f1adc26445a98b1a16a25f0c68b17bf1bbc36f46318d8618c25eec0db01e5190612a805b0c822f6e35d85da837308ac2ac80e1048d05de01a81b902ed2f662fb8bd78dba1852097c37707b904b6097800d02592ea605d8162830f16045d4417782ee061a19bc33717ae0b4419882a106512f5e17482eb06512f5602381bd00f12f4e0d9825297a301241768078979f0bcc29284ac8c3b1b7430e400f801e00040c184ed03092f3600880070002016c15f85d50cc31b6c33042718a1e09c42db464985e601e2259c5650b1a15dc1b584b30b421b7c2e986450d8a09842618548896712cc25b854904c21b2436b86489783165420d8bc0979714441a14bc98dde19125e3c5cf0de12eae5d583e2976b11642b584ed17692f1630286d10bdd2f0e2ca837708422f0618183da977f16541bb842106060f8a5dec56709e2166a5ddc58d0b5a16bc29c84b10b352ee637886478dc6191a5dbc22504c12ed60c0847097671634345868d0ba6173c36f86f10b3212c42d44bb189921bc435bc6e30d6d2ebe2c7836d07de0f4a5d6c6ef0dd92eae1be837f004d2ea6230850b033e121a253c57d0b7512962528077094d) (ReplayFast.packedGroup 6 0xb845714d0f8176030c5064d0d864e0ae2685c9b71376124c4dc498b930a262a684c43b15f12a7e54f8abf034e2aaa54fc1b503562a7a617c43b148526fe2948c2e936f11844db89c1092e26fa683c461136225564d3848b1359254e4b48965091a258a4a1c48b128525464a9895109162552682c0bb00fa025c2f1c5e302c9276623281c293af161c56949d593ae275424b89d893af123424989d69a072f2431b4d01959e2b2c1888a0699ff11a453d4cfd820e03e24c3c041007a29524c2c461130e12344c24cc58a96154c1d88331075d12065ff848115052ffe21d843715ed2f6e23281c503112f4e1c58aea96670e2c53d4a5b88c60ada51bcafb08762a1a4e2c32105de0ad2240c43515010ea654d8a47045a2b5a1d2ca7714de08b451c413395e20e7452d4131826604c401342a389f215bc5f241b985da06e2026c03d009a2c5a120cbdb078908fe2ea864317a508f632d8684837306fc5ff416b85420ada03ac65d0d09013601f8b23047e013411c8b26809b093c0268b1f023600fc5918041165a28dc51a8241047a06e408183a507521562026c03f164601045968a37146a01341d283a91989013e0b586150bee03aa026cb33007e2c8c0208b2d00960134027807509022cd411c8b270b0e095431f89c480eb00fc5918041165a28dc51a8075047e090411c81b9020501d603a82d1054609046624b3380822cb421d8431165e0cc45994bdd82322f7267dc2ad19c514de2bb83730a6d33e62788cf798b616a229bc3eb176514d629b84cb0a6933d608d810299e711e415e83aa99e30af41a2833a8ceb19d436f4cef8dce1a7428c4ced86ee0eaa322c2cf0afe0eaa319c5770c8910662ec89c4880310642004211817a084404b8c190c6533ae5f284bf04c133a6261825f0d8d339e133826099cb13242ee469198621a42671c46d062e338633686aa99bf073c1304cdd8912083428d4c0786ae301a47bc8f70de91afe34f86be995b32b43794c5d98ba1b6247bc69d0a3523d62b3859a91e30ddc1f048e787ea15942d048e591ce23c447283eb11d523c61f383f511e9239e47388f107de23da0f9c1f3031d336e15f85f38cd217ca66accd50b95336607582530c8617f20c8c4770321335e06186730699335630080f699a730741e246358cd2182a1a0c22d0716248219ec33d0681084e2ea86350425334607b8013031d333e24589c08bc303542f04ccd80fe17aa5f7c4e317dd153e16d85d884971604285819f0909090e125854f0485332e1ce80f899930bec19640a1818e0282663c0d301d908ce11d82330ab1331611e85589987323c0764cc181aa03b265fc6ad197b180c65dc5f701d932e60068098996b01ec65a4c9781d6325c07c422b8456009a65bc07b014d32d60528cb30bd9183e06c812b01f218143074cb3983202622f0c07d012e04ac30685e08a8f15542a582488a7f14fc2a38cb197ca32be5dc8260838307040c44bef97de16820e1c1c30311301601b8c04985b0b8c21d80c31859028604380a0995b1a642c44cab882631aa654cc2b08d9150e2a18260994f01fc0524ca58c0a03da651c2e315f132861c480ec993f0de41d74c9d8aae0eba64dcbe30b3d32665f1859c992f17dc3014c958a121372649c5010b2532460d88c0098fb13ac63e4c8f8bce17ea646c2f7063932266008c88991715bc2d64c898d0a0f1a4c4cc8913120ef44e14c8987720ed44d84c87833e0932642c0df020531ee2b78c7a890714242bf82cf0905320e0c0856b08dd317e1b6856f18bd09c62be8270990315c436445b78afa09bc2db4c7f830208ba63ec2ad08e116e628685b898f716845f185ac98cb14246324bab8ace2eaa63cc087004d31de27786ee98eb159c2ce4c738bae1b7a601cc0302c516de28685b698e312e42d44c6f8a1a16ea636c30307b52ebe2fb85cc87c30bf420283e0869f2ebc1a74c6b8ade156c5d94c6989d2158c2d04c6786da317a200c2fd08013196167833a97672ecc1e984b5097a318e2d08be30b5131862b686c898bf15941f7821917660f4c37884bd0b513176618846c98b72f8c2cd46e98cfa1ba262cc66b0cf5315e34683d298ab05bc2294c53855e197c02d45df8ba2177a628c08b015d30be0e484a8981f1574246858897d71754313818e976f1234367c4eb0d9d2e9e378868d0d411b2e3658ba6975713c42d04599880e115210cc68d0b9e166210bc219042e01e2352c3e905ee1a925c9c4ef0b411b5e18186d692eb156c371c4ef07e21b8c377cbe10b411b8e1b983f10dbb0bdc1e9440188020f6a36dc50d083e16d236bc40307b51b162bd84250d890f5617b83d4842b175431a82148dab13bc1fb8bf68da310641bb83da8d9f0ab423646cd838e12b219ec4d506791b2e2c38b928d8b14342da41f183e21322350c2f70d41023e020808e813b00a404e408d808602322ccc58b0b311b0e2ca8baa866f012419b46c188b6314235dc591176d1ab601e89748d4f116c61741fb808e07ea352c58f181d1a862c78bea88fb116c23e42638b22098a236c45908d903ae01580ea88f3116c23c4185805a06120c1c02d03050ac601782b0855f00bc15742b3805e0aca04dc0290135025e0148096813300a404c40f9807a03e207ec03d01f903ee01e80fa81ef00f407b40ef805603ba053c03b014d029601d80a48157)) (q (ReplayFast.packedGroup 6 0x1a3e364868f07a51c862c6845b09fa3392283cd931b390bf6283859509ea0bf200ac015116110162028bc28987066412241d789e2359a00acdad09860e4c6d7856f079a162c2af8db910b61c843928847044a167437286df175a2f246758269105e2efc5fc812311560994606897b03aa075c20a836f06e200526dcc4c307ca2f0a6dbc4fd08fd36ce16483aa9883073c2788c40898736cc261889d06da36bc6358db58826223a6d7cdaf1165130e2c58daf0abe216c44e836d07de211c45982250ade167426186e504d225ec4178bf9115536ce1f7889c847f06cc11f4c73844a31cc47a4db189c213226d7c26f1a8236b61db888e9b5709bc6a04d658afa09bc6b24da987f22e4a115c2290455369e1ed814907c531be2118c6e9b33048c5df4bb189fa2ec25e3cbc70d41360e28283590a61130e2c684c29933104c63346c78a022f922a4c4f909c6316a261c4c30a921b2432786f319d514fe5fa86c70de1130e261853e87c3360c35d437f99322f921bec4f5006e00c46d242fd85fa10141f08c0b06fa0dfc6cc84dc9b4b0d6417d832a85770bbc15d4c81891a22fa329c38708d90056329801492f7116c6404559891a25ea1eec4d90ab1066e0cd83dc856311a41584da38912092a6d0c0470092121a6c8c4f71b210c6e17b831a88f713dc249857108f5308661081648bc701f405d85e2809f0354086804e9b3f00ac01783909b3b124c2b885888cdf105c310866e87bf048c181841b07bd366e12e8d8e9b33076c0ec80269b2f13b42364ce199c232361f68c8c84c71a3432383d7098e098a363c55f0d8d36560618c289b27063412782448d8f116c2b886c69b1f0fb46c7450f883e31ba139c50f04e6129a664c35719913646249851a9b1f0db417b83d699bb175c3514c8780920b340134ad58b02321a568cad515a2175a4f1c49313c51b1e2c7836d0d8d315e31983730826315c3784485823a040a237c19f0b02092c1228489049e16221eec50b040a3374242430989d2158c237430788060c1c09883dd07be0dfc1848026860f0df418383da9b1b11843d88bf091ef13e427082a3092e23da6c5c1cd18993046285824b033e12246084d818dbe12fc6c0440186ee1002375c1cd041e2ef4626862f8c5e1baa62dcc5b17c9362647a8c130d75337e1128cde9b0f1724308812a92ef125c4bb4bb18b1a2ec203ac2df00e9349608a8d24878f04441e34d2f85aa34ba002c04100091926086864899b3043c66c4c2d822a30b212ac11704a935d61738d74985303646144d678ade359a3a2c0bb0e8933a60838164898b1314674453f897214fa6bdc10b1af535ce1738d72982b011460a4d27821e349a04dc0bd0135361605c80a492e70b844b94ccb8216332a699c10d01d906460d5819084330fbc10c4c0f8ae2303a0bac45f02e90a7e22e829e8d83046469942f185e20ad2356c5750d811a9e08286ac85d315d435341fb837607ea026c03b009905ae174816a9763116c5d88bf4984f04446134d838c9e1bac2ce4d81979209826bfc4b1096e32c26bec581090d35ee1ce80d901f108f61ca842f1af608f41e24d7b872a0afa12ac58704a935e601e810b0bb135de288833e994303540888ca09aeb06dc08b85d89ae7045c2c383ca8cab00bc32a85d900160aba064c0c918a1135e26b84db068535c61918d48819f071c06745eb8bd605926b7c4ef05ee0fc418b4c158236305203ac075055d15ee2bd85029adb2fb428e4209983e1804052800d01ed080e10484d7040535ae22d84f70d251bde37b85ae9ad3138c47a4d678ab633da663c105198d35962de85029ac7300434283c89ac330646a14d5f9a560b426aec3131ab701ec05980989a7f0a6c69f4ccd82ca333430945e38bc602626acc0410831355e04c8d558bd219dc1a64d53861602626a8c07d1a89148e29184ae9a9f198415f463581f218d41614cbb8c0e196c15f43c7878e32ec340407580ea0f126a6c29b057d352e17682d09a6f34dc0754d4985420ba415a4d478c1a04aa6a2c0bf062202626a1c07d013134d60868d349a8315ec2128c6e9a7f0b5c15f4d3d879e2272614c107185203e269dc1c900f132d60598cb49a7301ec05980a49a6f17dc30a81629a6b034c3244d3381b6040a2f5c5eb0c251d1660c86571a651d063a2874100f134ce18a82af002202622a7c0410a9d34c600b801900f134be020829b18a534b60e484aa9a5714242424cc1821a3302694c2f1056d265e30b81628bb700ac2ed4973853611dc160496f932e25cc4b783f507ee257a4cbc99712e5349e06a822d01d5026e0ee809a9a4b10dc1c48cd28bab1754691c64304a5348631381929a3f041c06c8c2901ed347606a81110712309e0768c2707890e8e1d180e1020506160d281710309001632d8c01000a0afa5ecc0c1083119260b28bd901d9033e0678648814f01fc0534d1b873a297268cc43b1419345e0458bf09a2b10ec5344d13808a011c2a34d07816a28b24bec517150125e60888a3892ef124c4d14939820a034c07b493788c224dc68382ad12fa122c4bc4937892e12344bb82ad135524d623089351272124c49b4d119a222ba416e8af897af344c5eb8a9a8a4f149c25240c7818e021c0574ccf8176270e03e8096937711940e0494388c2270c66789ba927f250c49f4d13836206ac5444d1185ca) (ReplayFast.packedGroup 6 0x30ec1868946878713c403784d3099a09dc13d853307860d6448e43c39276158c6fc89268427084c46e430d8dce1b942b88c310d661a642c4846d08fa0ee41e18117093e0a6c6a7863c8427240c037854b0aaa1184232821304ce09141868611852e13fe10e821b03410c362e0890111f20ef447642138ace162c18c806f09b2115c266846111f623f447084e90426190446b84ff0d7607443258dad186213241f2846d054a0c3430888e28c83152c2aa846104da091456e8559837e12aa109c7570ea638b4037851305a615640f2826d043629e45478ac9156603040d781130425156647d890311ba235c47084e91b11151e544846915410c6645e89f1063201bc248c54b0aaa087410d86b504ee091218cc9f10632151a247c7f1091a1ff218cc06f09121334269852f0b8214c46898463063200dc17782b506420c8c247848d13ae11844f389ce891f11844f787fb0ffe22bc248848f0ab20fac4f389d08ab32b4c5078abb022e02f4320431980de122426684d30a620d640378489099a134c29785c10a620d14230855908c226844d788e707ea1b9c618866b055a31f418c8acb156a07742c389008ab315644bf4cff9202123447e49f185061224266806f09a626ce143852e935f26bc24689b28a8f27a423089f1091a27ca0fdc54b0aaa1184232824703f6151a55fccff14dd278e4f48181120501be0378287157d01be0378e2513c638b41d488509c5b11940c549e393c6232a715c22d19b12afe71588ca93b700b40d78418813f1364266809e939f276c1f589ce80df232c2a5855508c211945ee82470a8e38b413681fb034201bc03980f30042037405789e31c6e297455f8a6b146610a40b780b71a3e2a124f3c46508c6279a716c54b0aaa091c2a3826d1c5938de2e18c6c9c6b08941174e33947a0e2c55a4e31953a2b0c0ee8a149c5f2a7456c822d149138b60df86b49c5731b44f1c46113c5279e0988c0a93c7278c24b848b13dd278e23089e313cd38a62a5855503fe07f4122497d950a25f453a4e2789b2133423182ef065a0ae268bc0df1a2d389623084a4934326844574db785e632ba4d0c01513411ac660686b11b6d388e00a88ae9c432d8421d8ba099570dcc6554e1f89de156c2498cef1725302628682fb068522b6282804900860bec60445eb912a1044456407b80f617aa70ec10b0c1d386e452840f119d386634183ca9c23107c7084e17839e09a470ac5010a79384e1f88b929c2316fc2dc4e0f85d60b426d6c2250ace36b21eec59507ba0f8a6d8c19d1af931861b68c608ba711646d8409f813e0cba18fc5d304c90c6618f84b5063132be23084aa863713bc1f8831a8b5730c4641453d8b56383c29e8cae9c1f2f9429c85aa9767138c2cd41f586e6104c2bb8bb283e307d40f840898112009a706c26d040a085c07f825904853606080824c98b735fc62d8d810b35080e0c3819f0672080a6ecc2fb1bb1382e2e0845286570cac1944cf38ae233ca195c15d065538265c2846916d11b4620186d097df125c27d820f17dd381e43282691071127e24f82529c0b21f4209887a9c07141419d4d2383c602f40ef449f893e06bc18446099a461822329c4e9091a303437a86f11862173c3298c689b83370441548e789d2239a2d7c2690b5d150e2d785ad097e150a2ccc3650b310e461b682ad07da0e42670c2ad19c231f2700c48b118137fe2108644993315dc64c4dfd89f216ba6fdc3b5112d37e61fc86cf185616826ebc48b1bad34de06a810d1a6d2f866c78be11b5137de020803f1b6d37d61de80149be716fc36d46d788361b5a6f8c21b0a6119d6271847b0cea16826f7c16b067d32b62b78cad196126c64d289b1091a26aa4aac97712a937b6350869118f937ae06f808b026934ee1798d3a9bd310442bb86e099a3103c63346058c0a18946684de782ca306c49c4de5966e0e2c5c24c5d981e123462e40ef822203540774de38d9e0ab46704dd38716374a352c2fb0c230d6419445df8b1e1a941b985de847b0b6411e45c98b9218440944c879756060464386e497fb0d642828bfc9bc30c246158c689bb713d46ed4ddf81a6176a6eec2f709910ac617082b084ab06dc12a4537881e14da63ec56918f936de2ba8db69b5315946d44da589ea3692367c5690d9d320e2768c8299ab00fc66a4ddb86ca14ca6ecc3590675316662c831c9baf13dc28c4dd59186124c4644dd3862e18861a28452882f188420b4bfb883a2fea64bc0d3192d37460e882609b9f263c1dc89829b9b141419f4dcb8692139428e4dc789f214625d7c123174f0c0c1f1454582de2eba1e8c54507a216440e784e70991164e5d38592975f0d7c6e3420789b6081a077cbaf01dd371e2018dc69b93141427a83590a5a0a2c2984dc7883611426e2c16f083a370e203836508a1370624188329b7f120c42f42ff813e0bfc1964dbd89260ba26ddc4031785316e6bf8c5a9b7307446d64d038036340a6d7c61302cd36b61308c130b41321e31c822e890f321c2434d9389c61682681c05f01e501b6036822082d3123427688aa82cf059c0288168833707640cd4bb78abe2eda675c49308f132c62b786e08c6713e43194c6d88c2129458348ab8302320c354823090b708940e7818104ca340c11846b984361ae2423c2250ade20be134850103a232c2392c36918d9))) (q (q (ReplayFast.packedGroup 6 0x21c514863f14f602d41098a65038610a408a8ccc8d6b005c520863f14f6282405d86b517ba294a35ac21314ca064c31f8a7b038610a40c18c288427005c0a08a40832718fc53d819315ca070c214801714822b8c17180c30d6a299406e813f145228241098d551ab51ad600b8a4102ae1ad23b7c76f138a22241f8887c938b0fb41fc88a68edf21dc43683ef10d11ad60e1863f032629ec08a8ae50852282410985e28c7f05bc0e1418387260e740c141c3802e29045ee81c281e7046407941c38386294a30ec0bb185118462a58553008a01241d845f180c2018c65741c383262b940e18393002e29040a6814102ae29ec5328a09020e02ec06c807d01ee347c307860307d232ca19bc4a9115d070e00b8a410d82294c0c98ae50066070c4f38c0b009204dc5708a7b073a10dc44741c3802e29040e1814d14f5070e00b8a410d82294c0c98ae503861334230843710fe227444783ed073a21bc19b8ae08a4b010c63c44a988c22752168c0db17e1094e29284a483871364266819303860cbc572855307b625ba0e1c01702ae29020dec42d19d1064e00b815b1481037602180dc83072b84064c46108c6383a053c3c51bea0f2200bc0a7002e2b2c0d981af1511029e0538ae3002e2b2c08780c914a6034c0e180eb030603140fd8ab48307034c01e8ae3002e2b2c087802b08c2118c2fa85fb0c02300416982d715c20b441c980f88193029c57180171596043c015804505c6094c2fd81bd019228a401d85cd183238b4548822d1a4e03ac53280d1011228246ad821314490226232846300620222064c4650326094c2fd80c9156a029c57181bd05c6011400b8acb021e00ac1168d2701d6299400480131a2e1734018861d141207740c140c9802e2b2c4dd8a911a4e299471480c884a7029c2f8825283fb06ec0fe86b484a700ac0538ae305c6005c565810f180200ec514804115c20ce4573842f007e2a8400b8acb021e05dc548822d01521dbc0b6816f14f5029e00b80a714ca035456581c304a633620e1c01715961194116819383162a42053c0a7038602ec0c941c3802e2b2c08781c302c5094e23081a3036e06cc5748ab50a520bcc25441c3802e2b2c0548e2d152102a630b863f021e06bc1168252802f11840548283156a005c53d810d138a185c0e18ae9179e2baa11ac4eb19c5070e1418ab5036a005c53d80c1021a27c401582e70bb1005e09d80168327051450440a7827629ea00bc19314f6005c60c8a65014e28240e1828f1569070e05e81c31385064e53280a71412005c60c8ccf0386064a053c9f1015205444ec8a91046a029c0d681b1156a18445744235815215641738ae8814f029c0c9c2831569029e53d810d14ca00ac06085d90bde064c51480a703da07bc550823515b5064e0158a7b021a03042ec861701520cd4573843102c902a61418ab501522a84015803f034e27bc53d8ae3032630b20e1c46503ba070c5484a3d89b213340ae8329014128960a48ae493df054450480170be2306409d815514ca2b941098d428be32b8c0dec0bf018628240a88a7a815317c457181bd0d6a02a406280b9156a07f451445f185a627ba054c0a90472294c08289f1005630043038938815306f435a81e5147a181c2f88a25156a07f40548a28944b06f423281ad03122a4200bc603147a005a4f7c4611a5a34420c9c4610a26145c2528ae8802f2a843118a25046e005c0c98ae903562a3c4f7818e951f2b6c57581eb05222ad253cc0c302c9064e2698aeb09b211845e78d2d05da0cea00bc111046e2b6c311802b151e005c574819313df05c44ec8a90832707cc0c98a2908ee0ce4570401794f208dc56d811d008a00fc31181c915662a440b881f3031e28a40f281eb015e2ad400b80871a62282416989ef0b992ace0e48465006a01e46db82d315c6173406281c1156929e653c8a8f834a069c544ca9113762ad253cc0b100e200fc23085cd05ce34b45744a258c06289251ec239144b24e452949f1807e00f4550823914a527be05f80b315c628a402180ce878702d40608a24861b134c26683c3061927a60df8db693c7123424588c6939f294406d8a3c938b03040b149bf8a362fb45d949b388c2170425240dd80661194231808b01ba009a4d7cc1f1283184c0b148fd91fa2bb247dc8fb14fd24ce1738ca29203118c4e248fd95f211dc55248fb94e611dc54248e795c211a454948d794120e2c4fc4803966628e23fdcb0715d611a454e4641957e2a1231ec4d309b2305a308c46105e626fa2acc1c91b6d071e0e38cae89ff2a5450083111521084e504831315c501be10984ff039201bc6db84d3099a0a0c143853289ff084c03784d3099a0a0c4d9449188c6296c15c84071c4d0c665e98a4884f327fc53a81dd14dd084e037854b0aaa084c248828d04f20c6412244918a9615541e1828104890c6626984cd061b1184299852f05e61562109c31904260c342488bbd0dce30c464188bc89230c340378491042638b418c854b0aaa11844f48803100e278c6418a9b151a2a2c53786a308fa044c0608bc912b6337c1338245180606fc16984aa861b252410983190619127e5588a8d03ba281a23ec1af03662a2a1e1c46108ca13fa186c06f0a96155423084650786091418689330b821842186c5550a960f0c122818d1276158c230894109e2) (ReplayFast.packedGroup 6 0x5c038850f027a022c480846305720c9c5068a070b0e10ec20388ae8a1f11940d1850f036e06c40c48a8c8a1f068c2328ad7035e06460c48a9a827b04f40458115002e01c448089330322022c05d8029002e05ac6ac8af28323005c0388901032204f404580bb00520454499816b1ab22b32248ca43028629a20c8c13d0126005c2c38491115d04f6045801700e22404684850f185e02ec014854b022a24cc01b855308c210ec5678587036e064430d8aed0082153c2e685e50bee1a141da89ef14b628b403180771a2e04f41d888fd13811a1626984d9198e295c0228d17067d186e0b580168323022c00b8071120202ec68a819102d62bb20c8c07d0052118c2a785e50321143e04580bb0052045400b80711202118c15c816b0616050c68a807d01321794287854f08762bb2287c43b065907260e48c0488db27645eb8a93073a08e452743cb94022764503432d836e06c456789d915290b4602282d080e3005c2318d29002e1b3403842ff818202ec5024213873a0902038c4d3002e01c44f840a3808200fc551407180e2022c5ff80a3115d060e1098aee8147022c0c181610a961134051850f00dd028e0388461014627b4051808b02c211340388017006e010c4f38461139a26b464c841d1381028e0458161089a102c03880170306010c01b89e7181a1bd43788c3101460bfc4e48219134d0bfe274856308da17044f140a3919a01c60458071002e05ac0c18043006e279c12780a304022ffc0b0854b08c60ae4146844d08160bfc196850f00de3034379869907960edc6078bfb13790f2e27e85710abe102c4f383cb0ca633e4479450f8b66143a1e5c5710816319c1e5432d82c21134230832d138e27841b6840b07de31ac254c41f00dd0cb60b0844d0816093c25485c1065912a62af840b092e32b41e5c5bf00dd0cb623089cb08c216fc0378c5f13d50bfe1468463002e0ae4185808b08c20bfc3d787ab11d2268c19689770b8226aa196c93315f22a6c08a80c319ae05f42ec42ff88c6005c15c830b049e24cc045846105fe1e9c3d185c1134a25dc57c81150186335c34185d9078a2f5c11c80da85ff157462e84ed09d223aa146ce2310fd060e5ff816109a6133422a88af0a5a12a4583407180e2060a100c4650311070e0618d068307136400b84d31bdd01c60458017006e1334232804302d6296c03880770306070c17f81890402345c057828d08c20cb41e589550c3519ce4ce848d1335186e26984cd1c5214c444243cb97fe05842698457099a11842b68e23089a102c20e841f00de38a42c685310796231c4a184f906d615dc2d486f30d9208944a843cb93ae161c1c48a3e865b134c2668df101350a364998aff15ae29ac5798af9148e2a6c1d48041018600ac1c481af01dd08060218017006e13340e182ff17e2155452d8e270aa61a120c1c01709b2133423182b902ae0cb20a9ca6b15f2297406d8d94827b152c2aa846108ca0684100824681b7346c57940a380ee296a04ec943136e124c24689b88137118449a815313c6125c49e408b81160a3409e408b827a028c00b8463143e34a43668a85030629bc0d8802d15020b94045809d14ea25f4062809b1af22f74526409b818a037452f85e50ce6026c06d8a828137118c68682b913fe0c2c03e809a81b7118c21a8a6d06a502760458a81008600dc2328463013a02fc4ff8087004e036c14881fa813b060c53781fd14e6022c06e8a8515020b940d8802d008600dc2328463013a27fc043802701a2036c526810b19a90276539803f14be2a1454082e514de06c4016846300fa02742e68c190323354c15c409d822e0a4453b408b950a2a041728a39032227fc05f809d0222060c53781fd14e600fc54281b1005a00dc23185cd1832022c52f8a6d1a85022e0fe8a7300861194231808b1a2e009c52680d119a90276540819113fe02fc51c8a8505ca060c53781b1005a010c01b84d3099a25f429882790e9e0f2c68b8a4d020a118c536809c87971d3c4ff8a3914be270c2f281110bb1064651c81110086118c2328037010e009c0688a3915022a140c18a6f0796031453a81fd14e605c406381e5146a03ac2fa861b0322282251ac291074924fe2a985550d0b051407143cb88c60ae4542818314de06c40168a8105ca24fc60086850bb219cc1858327150628e41728461086a0e241a98977079524fe0208a0883072a144ec8a770d9a161c4dd84d3099a25f429888c6827b028c54380170c7e005c5298a35030605bc09e415388c224fc49a413d88c60ce452a813d029e054c5328a6d86160ae2532c93315ea2bec5838a1514da29240208029017e350c08885e50bb235d40da8ad9051e2b0a52ac4cd09a614b457d8b07160210d419b418382de1334269852d160e060c19b4a538d9a005a520c4d3099a118425281c70a6528a60828c96944b13b46224a0982d629fa051c0170d9a005c05184d313e313646f749ef88c60e2415c8af706160c9c6ad8a0c93ab04146ef49c5852a285235ac4610d691b361778a5a8d6b14a4366463f88c634a2109c39d14b1070e23182b883272bf457783a114b1060e57d842f160904ce099839507322952044c11b190900ce02280df0111005e0e184290c7e29ec08a81930426299400b8a5301b2060c07c86011b5d005e00b8a410d6a00cc02280db17e2)) (q (ReplayFast.packedGroup 6 0x2bc38780f70e2a0edc39a40f786ee0c0c2058da681cb0ab45da40af881609cc05880790e3602bc3a0840f0e461c0c3878bf90e5615d422d873b0b1e0db407283ef01ee1cc427185a10dca1b24112870081ef086c2e0835f095614d2075c4e317ed03962af87348163102c13980b10e81038e02380450aae153412640dd808e010c26d84d5041502c602480470086102c19e851117960c0c26b8c4f04160834133871f081e1c9c1af87330e6e23dc39440af8e821c6c2098714810f15f436d408589f213a46b3405189d633ea025c00f009601440a88a4c80a724641f7891680a3012c0ab804b00a605440078051001a28e450f838b01a602e40768a810bea33140648601199629fa029c04b127e00c423284630a49012e007804b017a021c66280c900a62adc53a8a51073a055400682a509b2133419780851575014e0fd804b0166003c02981fd051e287a029c1fb010e03d466280c9001e014402a8053001a02bc1478a7311f629fc14d839d058618d433380131a4102be0fd800f051e2932043c04b017a02fc0078a8115720a5457d4085862a0e1c4ae404b801e27fc0a6804b141602145088087019202ba043c00d054a235c4fc808713f502be19c8a0d017227da043c39301a6014465f40858096282c4fd80550a96154c20583af13f2034c00682a508c2118c6a58a1311ae0e64058404b93f6012c4fc80d3010e0e84006829b0109021e0438a11015e0cd44fb40b1930a0f1a057c04b13f2003414d89fb00aa02e405b8a0d140a03d450980af141e02c423489bb140102c6006838f0566197c2ff8cc6815f003c0aa89fe809727ec1ce804b010f28340628a05001e27144ff404b801e27fc006829b13f6014402a804b13ee02dc50280f51426021c5088443026e27f406c80f90c06182c32b868903f6093c1e580a708d20ac40a782b307e6283a043c2bd09a6136420583428097003414d89fb01ba27f406c8084801f02ec00780e5016a27dc0fe8a031a1e03d45098333141611dc00684611376280423488b4801f0034152800f147a070a007c031001e119407281c1016a28840258087008a28ac00680f5146611a402a80b1015e038c51181bb047201e451381190682285a071c00d053611a44b986630cae0acc1c58bdd142d02be072835b06ba0a0c05a800f001a039407a8a3308ca07045108469144e0cdc1a08437142e05645174087816a28ac00680e501ea28cc234854b0aa628641d8839d1121021602880550265012e05a80e5001e003407a8a3308ca0704510846901920cc40258a31086228cc00680850716056450b408588c2266c1af89551349012e518800d145e2f0c025803314360f3c1c389908097152c2a983ae801f051407180430062021c5f880d101ca07f407a84650382012c028805500a602c4006802f0a96134c22b8335066603dc0578af314ba2aac5358a9b13ea0a6c168819302e2291c2dd8add00de16942d381a101d617d42fd86610c1a171430f82bf010a020c0078185073e104c264846b025a096c2ee41a188ca070414183a8815f119407281c101ea021c19a833301ee15542a5855307ba07f402980b1001a0a9426981930b7601bc05781e50342151c473897308ee199c313819483430ccc19a854b0aa6227c20983ab1121064e0ff80ae81ef03940fe800d08c22aa454c8af1160611a423b88b481eb0bcc35a40e3810e010c0188bf10aa6155407a80e301a205640c98335066603da099ccbb01f103de068805101ee015430386010cb6184c0998af1085a059a099c0f5001a0a6c09982be832703d40288055001a0cd4199819315de03e414d8cba81cb030406185530aaa0f0c17f8ab90086021c0188bf101ca03d40d08abb028e056407141a181820bfc1e180c3157203940218031010e2fc406881a1066a2af20d0c42d02ce184c3008cfd07260e840648ab681cb010c018808717e2273c528803314c606840728cc10bee18540b340e5808600c40438bf1139e039400682a51c65068619a8abd085a2aec19280a082a706d40db81b104022ac209ec46104a5022e23281a3035a062454b4071817633046478d42802f0354324400d802e18fc00b807108c63434006405788ca2a7c0e08bd6801b003409e808b02a6003402b81b1027a068c0da820100a608e40d0420193b22a2a0d0c46108ca06840f281fd040228ec5008a4f144232dc5e28938811727645eb405782a6003409e801700e224040458d09148e276402b805301162f5c11c8de714b9054e006813d002e01c4480808b13b205ac5eb814304720a446848152852327645eb823900a606c4196846d149e298421d8c28801b04f400b80711202022c0b086cd146e10ec00680c105222ae2006c08b0d9a04f400b8071120224cc30d850f022a118c248802b0b9a016c60c85f70cd20ae400b80711202186c045843b15da0c2c1938a0d013200340088d33076a0afa248c08b0d9a10ec09e801700e22404499861b0a1e045412784631a1a0ae4248854f141a0c2c6b085cc8d9b005c2318a6d00e2005c4808933027a186c287808b022a093c00b8901006e118c52d82b900c60c9c687854f0b9a016c60c8677069a2bb45068d4314d202646ad8bcd145a0e7468b8a568a9f00b401483ca8a1f028c11c8986827b005c03884630a1e04f42a78d0d14251a1606a85da8a9f) (ReplayFast.packedGroup 6 0x2c92361c0bd017e2e2235ac0b501762c22354c87f11620fe443746a5820e044c5a1432f87ea0f9c453432986060bec20441b7899a136419441b3899a136419741b1836e06cc5b281b116fd1a460868c028c83138c6778d688a43148432041b7836606da290c0c10a41190629080c5017a2c3213cc64104f2205a347c68f1172124c45a433f85f60cfa347c4971c0102de06280b6836706d40d681b30ca62daa0dbc1b70ca705dc32941b7835e06dc5b3468586722e1a33dcc851699153e218854e8ceb03746bb451f8186147a24ac4a3093612544ef45218a4202ec0618b0e8a432c2c05f8b5287f70f3c1fd451f816a2cba258c5210962147a336c4e30ab626fa333cc3b0ac632a205bc0b716350a560838294842700f4109465b935e029232ac4f50d49002e0868cc10d0a17ec005865d055d194e3298655036a069c5bb46558ca62dc40d58b7e8ca706a40db81b316e50b7608989da80230b74008463f892633ca08fc44f0896043e08f80cd021d14f60e7853c8c6b0fa46ad461b89e2385a302c2e7036e161c6b145dd807a082405280010b9516b608a8cd28b4f034c67e40738b1631ca036c07300d915462068551116516961348828837f011c0df80788b2f0d841ad80788ad3133c265804300920d0a2aac5690ada24ea2a8cdb51139153e21d8ba28387070c3548bb48403249c4768201129910362a788a9081a226a2a7c411081e223229dc4b50a76165c1e942ff84d20bfa2a3c1b308310c5e17b82ad18fa37b4355842f0cda0c5a183c41b060d05c60b88de881630894058452581aa38aa14ac295132d148e08582d9073a029a28dc0bf1a8512f61bb8dfe897312f425c868e8a1f09a464944db83b608aa182c57d1be5067608b85d4811b16042848da117e60b3c241819d037e19142a88379060a31941a182f30196148c04644c98b1e377225bc4e3193637a2248c56507de12443748d92895f00a401783ed05ee139462c8490840f081c6bb44ab8aca03aa248c36d1b3d123e1188c3703c50b462b283ef06da367c33d866b005200bc2778c8c806300c416844878062279a242c0311c1911b60188486845700c411542fd80620bf2183c031060d11ae0188d8c88d300c460a4131806204c2067c031019d10b60188c9e86f300c41bc42178062085a1f0c0310dd90c06018830087bb00c45f843cb80621b0a1e1c03117a90ece0188bd0804f00c40134079806201e2109c10b04250ea62c78c6080cf089403341bd817606f21d1c55b17dd0e862b38c86872315a41c8439f89d6378a1c2c4eb19c10e062ad867486fb0b546a64091860a02421aec5750e410d066fa8dce865b15ac42d42ff8ace0f8215fc02f1a5d093649b800c80d736142198c2080230c4432a85e50132001c008806a848b173c323822511ea12dc13040e1849a0914070848485731cdc6fa871285631a8434886ce852b07ac0d3860485233074053428f851e37d46fd88ae851f21fc43d83b9110d08ce08e83a30465043e0188d3a8153043c0548ba884e70a6c16a82b284e315bc2ba89cc84b7156c2b2899484a7156c111c5670765082e05d8d42840326a4276820119061a5c37288f5136908064d484ed136a1ef447a81ff839e08940c0856b09da1b9c37286df186218b431c8bc9176a077c6918e350462099417081b3021e1a120fdc269118907460168c908123076c056809080d700bc18882dd18a501a658e81ed169d019e2b38db880cb083c6c54031806201941378d410e6a1c541db870e80cb019c032806900d61d020e1c56b18fd00c6018873a806b08944174031838600c427181d1006a310c3a44035806a1d1c0e8c0350dfa070c0188c410ece1bac3bd41c38aca158c3d241c184d2070201bc577006d00c601880350eb61d2c3d28a250ef107060e88e14806f10442d440318e6200d401881c30ade1d7c3b9837d0f1236a436f8bc903821df2018c031006e1bc432385cf1b52369401a87590ed207043bb41c3806a070c36386fc838700d437e82690e05070613486ba83770fbc2b284ef0dde1a820d0c6e102e32f8c6c9412d855a0fe4096416989f2146a096cbab18562ed2057c03d13a900d609681bb006a019c032806900d602bc0d086e70dbe30c45d68c0d02d21eb2096c1bb0df600d439d81710ab6019c0328031006e01a403580af0342194c37386df18622eb4658812d0912092c3f38da50f0e0ab45da8770825b00d439d817100d2019c032806b015e15bc0d086df175a16b413386e50d321b9c61881bb0ab6194c22c86fb0b1a365c1c083870d92088c237812c837700d4033806500d201ac05781a10dbe2eb460681710f4a1f741db8bf90f85068639d86fb09e205c42ad859a832713e42718cf682e31d44033806500d201ac057873b09e21ecc2b280350b361b9c36f8c31175a30343f4824b09121dcc64187e082d3092c244874b19061daa0a2c4130dc504ce17b83f118ad04b63f6874d0ee203de0c08de081631164611403581ee1d5407b87bb0ffa1dfc3ba8225100a13c42c8855f006a00dc034806b0fca11640c08c3d025a04cc3f884ab091e15c40588b6e82671f9427887fd0abe01a4035824b091212bc6fc837d0f2104b60b488ab1b461fc207bc2710e6a03dc09685bf002904b61de80f78f6616fc3cf8273077210943cb40b1870a175a057c0b100f2)))) (q (q (q (ReplayFast.packedGroup 6 0x2c0c07a8af301de0a6c1ca830b00e903d600682df001e03241c98d2481df2c0c26c8553000e0f6c2a583ab15e60e544ae898307e22632042c461094a001c054876d0eee003415281b7089a2be4205830f12d6258c4b48967010a12a204bc00708aa0d7c04b40a988c21294003800d15fe29141c58776812f00340518387012d028e0038b0080e31844147400782b6055400389bb00e2057414580a880e30a0c003c4d9000e154c6d380ef00e2028c07a85ab081103d62a584d304f6170a077c0a3027a001c03884d90aa6369c38040a3814605743be800d005e2a1c5838a490eb60b840a98177155e00fc34840a380e2001c05184d90aa615646db81c51b4e0574269854b0b6a2c147178e310e99028e26984cd0a660cdc5828afb08662a1a003c15502b6001c14580a3000e26ec0ae80a9950e2b6454e8a4901522852051c283000f056c003409b8ee21ddc542400780e20f9400682a508ca026c051815d029205543be80ef06620a1c0c58279000e37240d884610eb203d4347804115e5001e14381b10ee610241e680f502c6010400380090c26351c53340f58eea044a077c54b09a6133429887010b8616cc63740a3813601c409e87750e020f341ec815d02aa2f6c2908773050e06b407780f50ef6028c3c385e10c0e08b424f40f59c461e842e640a3985e28e204dc4d3099a028c297809a8147134c2668461094a14cc198815d02aa1df423084a50ee6134c26685331b6e07140d189e90a260034017877501462b0c718821480e3056c03881fd01ea111c2668c3302d907f60ad8071088e13345ef816d888e026a038c16f02b601c204dc00d054a0c6404bc77718d901c60ae842909a6133403889bb05160a0c04b87730eea00342308a41094a0bb4289830d03fa026c54089ff0ee211f4008409b801a0a94007835309fe0b7468040978a5a026a038c1490ee605743ba8429001a0a94232877903160e9414389b30b8206b413c876700e205b40038e3311ae185460c8099012e077427f43a589a613342308533094a1d6a077c3a501dd01c6006877715f2291c509807114d51dde23089550eed1d9e006802f001e10621a9c78908fa05b430c866506a61d9a3c4c00d005e016c20c867706a62a023bbc46113610906006802f146600ec1204213870e084a3b6c3870019044e006802f180604340898a3e8eb70034152875a83fb1ddc0fe80a28ed306a40d38ab08c0f003c30340ef9472297c3b880ee8c0f30bc69b8d1481df1db407745e1801e30bc2f08d1483a31dd43b4804b152e2bfc52c8aef03a2181c665478788762a523bfc43715fd1df60078a75017a27fa380c00d054a136426687008ef734644ff4779801e2a040628a748ed700343c28799055a1f122e6c00d005e173420c8c191502297c6a889fe88fb29bc0d28a72835b1dac23e81ad15191da608a87688eef010401d8a2a8eeb0b7c0064773822a25e23b8c00d054a200a3b5c47d15611da60858a4c8ecf2a940d28a94840f1444103436780c601741b34673915e0054339447788ee1f1a3afc8af0fb212343ed475b8ff638c440b4759918e22dc640884b116e206c07b88c88eab11842ca83031929026e6368e2f013510b61d6804908591d4645780150f3a1e843a5474f85c60d32046c46101191d3646e88db081e23623a5c2e304811d260c084ed03c5193e134864f1ba106862b7855b03410d3e16b834e8e8f156c6c9473b8ab6251c2b389f28b2715dc20985928d77170435c45ef892e320a2eec4930cd90ba6271855b09f22ecc67b86e70d66124c1ca82e880e7159c03945cb859608aa287c2690a1e1aea178c6b501662c7a150c2a105e1153e2e5895d077a25b21fbc54f0bb901fe03e807f16110f0e1e18d5e87e70fdc1f945dd96c610bc5af45cb87720ed44b4431f871221fa104c567044a0c7a001c2090bba172c2f78003194900060008c0286830d044ca473584122502121c19f0485167e2cf88ca8cb702d432d44e989e213a2398c889076a22621fbc3f507ee21a212bc25904ae01e2396c55b18f51cae5808437150d164622c8591044a33745da40b18b2202c226ac4d51c4110ae2158b6108622e9226ac437086a2d7a1f9c87707e62222215c42b086e2d8a267c4cf09aa14ca19bc33718d91ca627881cf063d1c9e58b81ed167d1bde00682e105aa2bca038c31100e1193e32786f68e47010c024833c8e43227c422812d10291c6e6e88261039e20222cfc86104d220d229dc59f0a76167238acbe9181916ae27a8d828a1f2ee428744e989d2205a0ffc6e703fe16aa1aec1cf06b9019e13480668e1f0ddc6d3470389f213dc4624701865610220f7cc4903d607bc59146fd915e00544b0406b80fe01aa2d3cc1b0b4d1bee69c8b248be7375446640a58be60292377c3271a9103e630986150c02306465c80f88417306410546ed81b233f2375c7431bee1cb2374cb010ccf121c4b74011817e0042035c0c300d503862ab80e080f7043403d465389d2199a05bc0c1016d16ee2828dd88aff0e246e940ef805603ba03dc0bb00f5134627b8e1e88db15fc23644cb8e3e1c4c397857518cd0cbe19788b1113a0fbc43f432f865e21f41f5888884f709ec2dd41b18ca606c221cc43914f1081626584d104091b6e0158c3e8d9b2144405884f107a186c41140cb81963142363c0b9018a) (ReplayFast.packedGroup 6 0x111c21f840313a6101c445887906da1cec1f282f705a2232c3a188cf02a6231404b816d8a12319432282cf1b620dec180415397261b9434c86e70d3a1b7c277838112f636742688d6b1b220f040b981a9077e0d2c0f38bea827b101c1f2816d027a21dc09e8889119223340a988ba827b05dc43984f909c621a42b28c990b421b9c34e886b083a31541a2835b06c2147412b820d027a15bc43a417782ee06ec205841318aa0d140be8da90dce19ac6b782ad116d05f62b284ef05ee13e45f08da90dce1b94335869d0c720c6c28c851d00fa12240da817d03060704112821103ba15fc1184183909a210c2688483109105f642b8dbf09a2218a0bbc4ef110a13e4018840b18aa0d141ad836104ae221c2b7855b027a2e4c1068d6c82db101c1f288791116232c46781531179058e30e8b1082a7157c17b82ad092e0ac411a840b0c4104f614b826706fd0466452886d09a22282003c0070465044e00384dc81d71a64271856509ee36441c08d9d0926069c01f83bf01d6146207ac101085903be0c38c1108de0b3426d40eb818a0672070c29b0585036e283838081af231c655889481a319bc1a840c9903a22e4641884c80e321e4413883f10a621a4435826900e1027e2ad8d930dca1a64373869d09c60e042688d911b3a00fc0d3834b013d03062b8809a817b30440c3846f03b6172a054c83304d2217a051c1990202009a04fc1170e95027645281a11151026e27b8cea812f233c44d83b71115022e125885e810b03ac15188c080eb15bc2bb889680e30894259406f8a02193a02bc56b0b21012e1f383168083024c178403b81820a52019c54d01c100c61f88be90dc214e417b854118ee0f4a017c1150521005625d84b880230fcc354400f89e214f2006c1af0a49001e00a80710022001c2438015001e0034152896f02a206ca008c00f000e003415280110366052c0184011801e053400a8461000e121c0088aff0ce6003416f802f08ae2914054838b022201bc0198a0f06222bdc051852b1576054c05e803b13ae1ed44d689a7132a32242ed84670af2035c2ef403b8526003a008c00f029a001c0068461148a0e2c0888033141e028c09e852715ee2aec0458010806705440074031800e00341528655015100560b7800f801a0a942308465001e018402380490be2005447d8a850fbe062455f4015801e00ec23080150ebe10dc04b800e802b003c2f8804514ba041c02380490dee012c01c800d005e015c601400f801e1db400682a5000e01d401986550eed003e00682a5000e01d4185803b08c200cc33984810e5600542328a83001e04542188afd06622bbc02080850716291404f83dd006203440c581d0810b001c0068777057e14ac0da8aba80eb00ec03a80070ccd01d60198075000e00ec23080330ce62a0c218800d010a37d415689e50376121c4e44085801a001c01d8461006619cc2408a8308622bf41988aef0536010408a800f0e560b8401787770a562aec0da805b0cd2197c15980850726322424682c2810b00cc0068007007611843398481150610c457e833115de0a6c1708041001e0454017872b0eee14ac55d81b500b6197c15984670e62262c3718487068101d6003803b08c219cc2408a8308622bf4198800d0a96154c037854f07160ec45ee8a4480670054003803b001a00bc57f8a85001e1dfc16f8387022a266c3d0848711ca106423281a302fa064200ac007001a0a9423084a50caa001c01d8015027a1ba200ac0070076199c01d800709021bf43ba846108c62a0c57b800f022a00546a582ed03720e4c0e38d2d154e1da43a84015800e003401d88af002a2a0c08a8aef00660f1433f86611a7d00ce01d88af002a001c4cf800d13360a9c541811515de08f41888a0f0aba060c0198c0b0dc6263a01dc085007617c4024804508520034308809701360d9403a876b01b602741fc82ad0fc5027600d801908d61edc24687a88137025c2f88049008e0114006805701360e1c3bb409b8dee012c006802f14ba084c57940978c2217c40248047008a001c2308aff154e2bbc0c18476810b18f401d4075809201142f886110ed6036c3c583b700dd00ee04b85c1007501be23089528077025c0038429001a152c26c855308c2129403a803b00de11041ed809b01920ccc1c983af06ae04640428597150a068c00782df070e0454120409b812e01bc220803b000e003415284cd180e13642a9800707b61184252800d010a0e1c077406f8076118425280070852003415281b71a2201bc15e809b010a2a1457c800f070e0c3c4b5896312ca259c3c089690ab615c427b84790d5e1acc34f86d906120b746ce409b800e154c5e0406f800e003415281b7007611842528429090e01bc042c4610be61ddc12683f907de25c2037c00d054a34445428af915e6003c1c3830f05360abc32b86710e9d00ee03a8097000e10a4006802f0a96154c541800f05be04540378441010a032419982eb075e0d84517811900f200ec0d18418810b001c57e8461094a2bfc2a5855307562bbc1ca809c80df025c0038461094a2bfc2df806f1506045400682df00ea10a415281b7089a09342058bdd14b2021401e82bd0ece12540d586b113b902160038461094a2bfc2a585530762060c685407588c2129404b8429001a1dcc054809b0eda1ddc52380850882)) (q (ReplayFast.packedGroup 6 0x349406a806a800f002401f8b8b071203e45a080450852001c5c6844b023e2e3c17380250726347406d8b4d0d0e1a0411b86270bee08e45c18b75035603b4009818f03e607940658b24804b2e3c17380cd007e2e2c07c8b41085202245a68d1d072a2e1c175811d19ea009411d83c2800f03e45a08009158e001a004c03f171601ec6508b4d027601ec5c0803f17160e24015842916aa113c22a8d3302a60464078800902ca106430b82511c3101ee01f84290bee185403d8b55089e054c0b2407b970201ec0a88b1080f700fc5c58389085217fc3448d730bee185434a85fb0c3e01ec0508055017602cc06d8b55164a110c1998b8d072a2e1a050cb8f05e600fc5c580f9168210a40b28b550236110c0668469027606fc5c681c5169a2dd41e78b6907f60ff41168185062a194a03dc5ff0d1217ec2f3803f171603e45a084291712115417183130236036c28d806b872619ea01fc183085200fc5a6814702862c4459b806b00f62c92035c03f169a100c07c8deb168100fe08a8403080e10a401f8d051622056459b8b111022205440f880f014236a40dd8b250dce01ac335831a807f03e45a0803f02c72f7459b403f880e059c08a8429009e00fc0b14167817602d458880a11649058e0b1815d1621058e0b286130c1a0354324856d02c201f42f1812909e608940e781df187218a41278bc919ce0a5a01fc0d50056045420380f9168210a40bd822d02f22e040ae8b11017601f42f1864902c600fc11c8b7482c7059430a84190b620b4c1558299056a2e12035c10d00d503e60b780f903422e2421e8b8d07322d542148167028605640b18b4c834306840b780f902b22c440d0816f16aa030c083842902ca184c30a86011832068c6a28099170a0c2c6a48b8702de03e40a18d7b1699068e0b780f900fa050c5a641a182de2d5406181070852379c59b419d994e2c920cbcb8905c62d340a58b110d8601f41898d5682ef04dc59b416d9986357207ccb55089e05b407c8177170903e65aa8107171610a41c38197164a02d469a8165166e185407c8b11027e347c5a64197866a113a0b3c1670b4e2cda0b6cb55020e2e2c5c484510872184c30a86011832065c5a6816d164a3574588813f12722cda0b6c16d020e2e2c21c86190cca030c214834d06160c4c0508b10832f2d545c480c30852347a0c8c3331649062e5c58393070e2e145ee8b41083a2e34227844b075a04dc6b88b4d16220f3c03e8e1c830705bc5aa417782ee03bc58840f3971610dc0798bdd168103e616f83870e8903ce08a8b110176059430b86830a462e1c3098c1f06721bea06fcb8b086e04540b08b8d089e037c5a08399111e027c1d68b37027e2c4405d81bd005e03e417382df06162e3c1508b8481bf037c0c180f3166d060e0b0844f171605f621b831e82ef04545c58437017605943098c1f066a1bea0b6c2d70d09054e06180b5171204f619a8b2482330b6407dc331170d03be19182ba81b70e241e240d791760fd444040ad89e202b431781de819313dc2ee40bd8ab615bc2a440ad89e2166a051c5811a55027e08580d30d4e0e2465e407186be30d4033c0671aca0212033c08506be114c04f80a309d2102c20183e500e2019a051c21b0d7209b40cf820480e3114c205840707ca01c405140ab8826210a04fc40b0806101c1f2809f0156028e20382530816107405140ab84b626644c9895f04e213f42778c62813f10741f28407010a10f4205809f00e30db42b2807104361ae429a84df091206ec2d086e7186203246358878813f101c201809e80cf019c42c88a9015620b2033c067129d02ae134872c80cf27444968067121901c60dd8070814721a4371887a813f1c84436409d86be107462a4085810a16fc04380858806021445380850806228c04e809f010a138c27c843f0806101c1f2825b1b261b9c37286df0d3a1a645d6887d0e3a21b438c88a50ade0a8c133885904d220b41db888d0b06028c07788a08153124c06d855719e5027604284031146027c27184f9010a100c20383e504b6364c37386df0d3a2eb404e88a510b2102c151845304d20d1441681191b46146204fc085013d028e6d486e50d321b9c359856509de116c27b857109260e042688d9d19e606a41df83c106960da403985d4813f100c45440858806274c20383e5027a10fc2238177010a21dc44482f7119213e462b889909ca21941b688cd02da17cc461809f05462ec429f86f104be098a04fc4e505ee0db404f868b1b3635aa04fc55f0ade139439c873d0d7a1b4c6e38169078216241a58347047e207c112835c810b027c1b6856519320214439870910a621ac2718d930dce1b940b6869d10e2116c2ba807301d621d2042c09f13a636a43738be109de1594214808510c2035c0b688bf08b613f45fb825d099102166d486df175a1b9434c86e70d3a13bc64c8565010a05b427c889700ea215c151826904ce02f4415408589f236a436f8bad0dce1acc5f082d109de0bdc64c856506da1bac042817d02a6217c05488c1024a049c12e81fb0d26117422f85c50b620efc1e086130cc617b4301862302ce0b1405580fb032e29f450e8a4b14e20b2405680a282a736a436f84ef0aca054c6b5825d10c505f62b2889702a6224a04fc42910d222143868887006232ac702809f02da220a0bbc8d1027a) (ReplayFast.packedGroup 6 0xcf4399802d084a0a3402480450a1a00f438b870b06922e7c1ce8b48805b107c391402b8092010c33a401f803a00ec39f801f00560c2c016857b1246102c211802f0e2d00b638380430092373406e805f00ba0184031874104d21bfa00fc01d0076007c2be8502803f1cfc2c5803b003a01240238043003e22b46e6879505ea0c0c06e84ef0fae1d94400855b1c26002456f8b7903e21b9a00fc03b003a2e6439f8513003e018c6238b6d005a0adc5ca402d808e2de40d2802d00922e5c0218009008a2d1401c829b009a340c59c404d85ae02e408280af011e016c1a785650cd21b54160403b8092010c01d840b067900ee01d826f0083017c02e806100c61d0201dc51304ce1c8c456804300923734181803b0ff21edc3e981bb0f1500ee64586f10d1a010401d878317d21e6a01dcdf5076e00ea020c78d0faa1a843dc403f8e160fe4389403d8092010c19f402f8e6e1c2c4ba871e804b0894037401d857200bc00e85c10fed007601787f90e46107420d8061003a11cc01280630a2612b4017840b181a1bd434e86b309fa10a46de847b092600fc6c884b1096a139427087c505ae0edc01e80b9069a19c432c83ff18ae1c7a01fc049008e010c10682070f9600f40f68760807b010c022839d162900be391801d004a102c60686f30d321bd434e86b308e611142148049008e00e4021806100c600bc28984e3095a106c20e803d0ab636f46ce84931b22045c10680b7040e00fc16c875d0df2151c034403f8aea0ba201ecc0d0de21f4c10c87b6805f1c8c00e802508163034017803b8816106c20e87c90f8222b45f48784805f1c8c00e802509fa00bc099841b0b821f42017c733005722b438540258b7e1c8c012841d0f99009640083b70f7d0076391801d0092011c2848d7c803b102c3f5841f08361fd43e7856f0fde319c3d8401797e6109a00ac04300921c8c604836680270214226400d97f20232005c5831822067c0c3850b0336076c166846d0456040456a4003807a02e4001400980122c9c1428b1f00122c9c0238b23008a2c5c13a8283165200ec0034009808a2c5c004800b001a28a4589400d801600240238045164606a458b8109001a052c09f8b1f16321824376400d961200a40248b2d003e0534020800d05b60b5459a8d29165500360058047008a2c8c0d48b17021201342ea400b803a018400581891641002e0048045162e04241168b13029a055c0a0815b163e2c2435a8b19166201fc61486ed0c1e180c1f4820a8013011458b8049073a2cb2003c00b16aa00245a0810b001a001c59b8025171a005c1ce8b8700562e2c1c48013169a04e419c8b11002a2c940b68b888027002c5aa80091682042c0068007166e00ac5c5838901da17d460f8017073a2e1c0128013171900ae005815516a9004e19c8012802f001c59b800b16aa002400b8b40804b001c59b800b16aa00245a08399002f027c0aa8b8a800f002c5aa80091682052c0a7813716222e2c5a6807d000e2e341cc83cf1c39001e0058b55002e2e240a58b11026e2d3403e814f171600340048b41002a387407e86031832001c31a813c800f002c5aa8007002e2e240048b41001a005407e860b0d12148c07d401580162d540048014802f002c5aa8137029e2e2c1a28435032d00565a08331073a2e1a005c00b02a600ac00a8025169a05740ab8b8b166e10dc00b402b802a055c59b838902ba2e2a00acb11017600945a6800b005e0f940ad8b37002a10ec5c4802b198217d460f8335033900ae6f283b507760c846a4833505de2e1c59282b50532336c6534015966e035403e80bb0016102c08a8007158a2b04324804f02ca178c682802b071a0e0c309861709e62e1c306868305b204a409580a7039e089417b839b002a3392017c00b02c2001c079815e804b001c0a48141171605f459b400b80160e4c5c6839916821b041ca8b8708620094588802b169a052406f4025971a10c408a800b07260e545c3802502ca18542fb839916821b0459b802f169a33046508de50dde2e2a017c14701bd009606180b503222e22005cb8d08620454003800b170e0b6401780a7018602ec33f8b8916221984077837d1709002e5c68431000e223c012800b02922d32005c15b166e03540158b11001601540618c27171203bc6f2400b800e056c0158b11166e0354017864900b237940058d4880572cdc06a81150176178c324830b1a923792012cb8d000e2e2c06f812f1a7a2d32009cb250662329c3638b8880170c2c192832702b22e245c28de5166e030c171800a801b00245a080d901a605dc5a640098276053459b8111029a2cdc5a680d500122e2408d8045001a2e040878b8f002600245c480cd008a095a009c2e7166e01dc17782eb170a37945c380ed0bea17ec330865d04e638240098393078e123407040138206008c0c4400d969a00245c480130bfa190c00682f304aa2e3a006c11b008a00245c480cd00f22d3400985fd0c86053459b800d04aa2da40e28b8e8027053459b815519422e2a004c14d166e04ec5a6815102aa2c445c583130a3617942fc8ca0800f001c0b78b5501f22d040868162800f05bc0038b37007e10a45aa844f08aa054c08c80090726062c2d6400981f22d0400386c1166d001e01f8b8b01f22d042148389001204740038b55089e11540a981190c92))) (q (q (ReplayFast.packedGroup 6 0x20d443088471095015646f8055109901ae181870e80b336a4709887c800715c40014055848a1bc42a18c131775010e34685cf00b1008600588c6803f0ee400589888027004c2e1400f82de010a003c51308160104146800700b6222c1de800a800f001c36288a909f2229c146840b108a0fdc1a2864100aa124c70d400788161b1445484f9114e0a240038815041e20b442c800f04ce0a140a8858300d600840488017003e36ca03ccb9b08622d6a00ac48b0d9e1afc00a40718b1a2eb463885d680c70db41b9891e808f012445f400b90c6233411184e300f2168436f8bad001622bc03888cf02e2225c0318e1b181a011c4608bf9106d018e03888cf0a2623341118079001622bc0b888971b32018a03cc8cd001622bc1fa888680e336ac147800b909a233443185130016229420183df00c5002e18288cf119a218c6b486df175a18cc44b8bc90dce1a7427181c1106e089427c881d00e209b400588c108b615d40394063918e213440e84e300c50006705800080ef144c0004071839e0f44132405580aa2282035c229098501a62c18c9d048d008e2f588ca80430084011858301e9019601f845080c7073c1044029805222f2030c851107a09a4411405f9722161c5ce405184de129a020c041089d012e2898040808b076c02240298052012c27a805106ca101c17d8cc9180e05ac6e686bb018d0146014804b1116017c02886e70dbe30c4316868b00c6102c030406386da0f4c2638063054a369404988510e922082031c36d07a612d42aa805708e101861ac82fb09ea16ec0b5832a80bf0f9c4d0405790a20604410405198d22342025c0510096222c02b895b121225641f783a311c1015e025895680a32144025888b12b60fbc4ab88e101ee1224245808a80972144465888b0aaa208446884e107de168407b804b0dce122424587f30c5a092c0328762809713842d086e50c721b9c3168c31044a06040e780f7074217bc69182310932126c36d402980a221442b584590b1e08041b680290f261e3c471894b09da060411281cf00ae01846268d2303c606d402f804b013203a42f28231065a189431d8637024a30c45e485d708e2337c15485c702ea07ac0314061844a06041b6856b0c5618e4058822f0b0a25fa02fc1cf044a0604276836d0ad617642f2805f00c2078c3158639016208bc2c286da80c711d40ca40618096026202fc1cf044a0604276856b065a123c093809880af12744bf404b80fa0be402f402984020db40288851055a012c2148063030204b407283851bda1aac01480950cfa01844ad8807044a015c0e183970c09018e10083ed055a13ac17b805110a215ac3a9875700c6240a025c489009623e4034848319fd01a61da88ee809713ac0c0804b1341018e2d08be10dce1b94618866b0cf231f418e8d6f00c205fc03e82e5017e3092028c87900d221442b584590b1e0bdc445836d095e0ab41cf82b10d9e1a8c355868b0cfa363c1c8807d01ce01441db8395072e0a7c2eb8225044e1ffc2e4405191160fb4428856b05ee01441a280690a260ac4205806b00c637d2035c2b107da15ac17b805106920b8c36786ab0cfa01841e484170cfd01a6445806910a226041f780f711c501a642886cf073e1a8c3458d8f07da0ac417b856b00a210bc17180bf00d2270c2f4867706a101a617b839f056221442b583ed00a21b3c34b86e5017e2eac21782e313e60edc06840678a26018e0b7800080c304441c8405f86da073c112832d04ca192c3268c310ba22ed41c783d680bb157c2b0855d1241016e207828c80b30fac29d4055881600342a8402b859200aa027c35f186901360e780ac802717040094049883a0032023c5010b5d01160c3846f059600ba009c43f088e1124000c0010025002e000800a8087000403840418002021201fc00100cd00f6000825680770004183403980020722018c001090900be000822a805b000417e402b800204c2013c001019d007e0008378803b000410b401b80020f8200cc0010795005e0008026801306340fc400389ee124c04d8cf10a31000600b873f057200041ab835f0012000c39980310e15005e38f82b902de011c022840308361b5c2ab854d01c6092413f844e80130024001801708261c5a00bc71f08160ae400180010092010c1af8357060615a426b87330e0e1c4c5e587550dfe1cfc3978269007e12aa00ac4e11bad00260248045075a006c00c80150012101409a400980121cfa00ac41d0816000c2d180470e7e00244788017099500262058003008e1c2c2108bf30e3e1c5439740038082000c2df85bd002a1094146871707721cda001c003010e0102001c0410d8a0a3a000c01f0e6600ac000826d0dfd0006015801d005a1c8c20580430012017c02e8049008e0184031800100062dec5be874101720b5c55684fb04ce16346fe86f50de218c4359802f000e07a428b85150d5a1adc14e8081014a0b02017c267041a0a040fb8b5103a600ba001c001003a010c004804903da001c140827d00722d745af8b5905ae06a408480028073007402180090a3e041c39a4001803a010c0048049008e00e40228b49167e2d1c39380b905ae001c140827d167a2d0c35281a90002196a015c02b0086007400f805d008e018401d81ef0442001a01dc02b0dfd00be083865a805b007c00e80490086) (ReplayFast.packedGroup 6 0x215c015800d0ace167436f8bad181a102c017c58319d9005e1468041001a004c2b3859d0dbe2eb46068bf504ce102c37386b30dca15d427e845b003e168c2c58859081a089441786c9105a0da401881d903b6013c2c182bd059211fc0178017031a3602027c583075500c62c183ab0a220af4163847f031a00c2021c00d0aea116c2b384e3032601cc20587248083206400680130ace217c1468225003e22843948123177e23041dc8892803f0a3400680130ace14dc02d80430de230341f5801f007e2304006856f19a2220a01fc00d0ace16743738c310047092c2448bf91026320c448401f801a159c2ce86e71862007c17f88091b8212246418830803f003442b8dbf003712240284015906612f44154013909a37d4420400d81020234466856f00be00345f285a90816016400f8e070036008c0098bf9118622240b7800117f60d1443b80151175008e0468081003623342b7805f001a16a4205816f0081006e04688cd0ade017c0068be51c0e020413385a90816001c0128027007e008c02782050372014a006c8650de2191c006884f00ba073c40f400d80b2048c006887700c222241b683cd0036003443b80630de21a3402a83d3009a0cba02ac01b079a003443b808d08160154625400d919a222409186f51862017c02c808d0ade2efc4538bc7081600344618bb71175006e03188cd1112157c378808d0ade1cf439c8065010613140ea801a80c7048c37984c100d2018c43b406980b20bdc5df88a680cb1bd4046858d00be174c45d40639112016404688cd0ade213c11283a900c323c4453405f80b2023428084fd10722fe4461405d844a099202bc02500ad016644c8889076e2332026c00700720094026400981160022003c0070011015e02c800880ab01f4004400f801e0022020c5130081014e7018008809f133c004404d9bb60022023cd65001100b60168008807f2f7c00440398a0a0022013c35f001100962e08008804714d400440218aca1b941b685750b1a116c36486df175a2fd4373869d0d66138c0b486ad034e05cc0c786250ca209aa00ec0250041002644288c900120fd400e8c69116d007600e88cb004615bc46340238dbe2eb400e88cb0012232466888a30046303445f84bd076a2252011c01d0012218421488c90aca102c011837710962e9c11281230e52206a00ec26f001235044c4401b86da0dc41b78d8680130a34464800907de0fe44518873080222541db88c680130a3443088c90aca162c463884b044a31d437283b7112a36ec451836d12f6011a003c28b000e0a24004828d00360d6426a401b84ee0a2400480070436087410f8359003a0ca45fe8259076600e46e680c71b49002604e800705121664147400784ee001c1458e11004e0024046803f011621e2004c28904ee086c003828b0036009c026840b0a8a38440048567007e013c03a850f00a602244134053912e242c0a2890c809f022c429400990ca086c0048897122215dc2874009844a086c7038513001101361af8e1100ca009441c8865108e0232013c00705160a24027401b84ee001c708828b0506086c144884d0036018402f85291869006e426805d04ee001c708828b0436006c2a2802700c6013402980ab10a1014e635892b0dc62472026c3f100a5009e48988d9120a186c498401b84ee001c708828b0a26006c4a489251252245448d850104d2164c2a2892e804b021c466401d800e0a5a009c5130025006e4a2821b120d002664586f10c8e15bc0378d7f04c212fc0e78d6711fe086c46a40078036013401380090436001c205801d12220094426401d8436102c00e88d304d2015200ec21b041a186c426801d121d006e013856f009a002410d801b000e102c10686cd0a1e20e4404801d106101360138009000e102c10d88250a02203443181d710c9009e00d808d0e7608344338821117a015c026401d8ac60072004c009004100760c0804c8013001c00d840b041a0024046881f10ca23242738085196220e437a869d1b2201fc0b44009800e006c146840b041a156c00e80271196208443384e31766073c373862d03c2002427d883b17f20ee444d40098ab62ecc373869d0c6219b46e58489196a092c05180091075009e10680070816006c00e855b0ade064c003828d050609dc03d8243030e0e9c4c4401d8ab6007445f88cb103615c427e8cf8803b1c0c27180c91ace231200dc28b0b6d001e14582770b720a3c146828b05060a24215800702b603fc090400785160a241fb8007003a10ac03583550811001e145828904ee01e41fb842b003601ac1418069004e05242cf80070d960082034c06d003701ac145828304ee0a2421583f7011e006c07f8068811f0d8c204408d803e2342045c0870113156c02c83f117261b7c345816f16c210a41af84511742102c20e80c307aa06ec4ba86dd18520dd45a586490d822cea01fc155007d021e2e088cf010e225c02c8c99110d021e2e0835f001e05bc20e845080b30164043854510fa0edc44640598112022c043855b0092151402c887d11421b9c6188bb7113d022e2a288a6811315144368dc5111a021c1db887c810f15144524085919a2344427856f0a1d014641e885d01ee203200fc01f060a0a3200fcd650a1a0144212801f113102064668df5111101fe6d188c280fb05bc2e08dc280f7)) (q (ReplayFast.packedGroup 5 0x3427180070092231422d8571000701cc4334001801a138c003801d0ab610a42b784f90002002c6b481930dce1b94359869d0d32000c43e83c1076e1054446869b009222842498d9d1b22030428c8251018a0b640024003860600346b486e50d321b9c34e86b30ab615bc0c9840b017a099c27c84e3002221542d285110006220c0228c10802300342b780bd04ce0edc181800700761b5c3688033033200aa005c001108a2104003801d1b760edc4214001800e007427c856f001a156c003800b0e8e07d436f8bad17ce1b84133840b0022004c000884300922122000c00b09f200342ad81f50ade1d1c36f8bad17ce099c370840b002212441b686e70d3a138c003801502de000428e834500ed000625084a30782161c003816f001a1d1c36f855b0852012c000835b06c200f45ab8ad117b208943824015801a15bc3a386df175a1b8420586e70d3a13e427180070a320d140334013801a12441b6856f0e8e1b7c5d68be70dce1a7437284e308b6124c1c08d9101d601cc0f58020802300343a386e50d321b9c359855b000e21ec2c180490152220a005c3cd0ade00342ad800707ca0fbc3b7816f03262fec70240078016001c4678df51115002e146804704de002c6a083bd077221ea003c00d0026159c00f8011002e001c42c859d05fe1b9c4168c31049620542448c83113d001e00b801108e600340098567051a167436f8bad1792001c00c822505fe1c6c41b8015076e1692003c011002e001c006801b0495001e0098225001a0a340088017005a001c2b3859d0dbe2f245d686e718620c0c0118577082200dc62d8071097e099c1b4805d0246080c1f1402d801a12dc25e885705fe00fc4154019904a140401b84bd10ad005e146800d07ea21541468013001a0fd44088711177a07fc06b4011802e0cbc146800d002601042ba801707ea0064018822507ca159c021801102461ca44084011805a0042018c225105e20a200cc28d001a005c1fa8854802f01042ba84fd001a004c2b3828d0b3a1b9c36f862d0d662eb46068bf5006e102c00b8303003200ac1bb8bbf024600c440680350b061b7c5d68c0d08161b9c35984fd007218fc0054035904a073401a82bd08fe07ac626885c806b0d0c065833a806300342b38225105e1ca4404402b90ae00d44154019851a010400680130ace167436f8bad181a005c1818595081613f401b857508b6144400c811309be00ac42b8813044a01cc3948369175d00ae146800d0026010427e85670b3a1b7c5d68037181a005c00c840b0dce1acc2ba837700610066181800d0ace167436f8bad181a102c5e481cb03b2076c00c812300ba) (q (ReplayFast.packedGroup 2 0x940068869001e0022002c56f000e00940068c670816009c62a4003800e000401480568003000400184591179000e0008851111600342718007003a0014024889b0ae60dac0014005800a001c20d800110a2007400688c51ad21b9c35980c1057a00bc04b4005800222a4003801d0002222c1b68851012e) (ReplayFast.packedGroup 0 0x38305000e00040268007003a000402b8003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18010 : (runProg 6 (evenMask 217) (s18010,get4 s18010 0) p18010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h44 h64 h78 h79 h91 h94 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R (R (R (R (R Z2998 u90 90) u106 106) u114 114) u124 124) u126 126)
  have good : Claims4 f s18010 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4728 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1172,Z5974,Z1172,Z1172⟩,Z2376,Z3422⟩,⟨⟨(R u1 Z188 1),(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u96 Z1640 96),Z6326,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2649,Z3726⟩,⟨⟨(R u91 Z535 91),(R (R Z5191 u86 86) u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6698 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u53 Z2821 53),(R (R (R Z4058 u15 15) u79 79) u90 90)⟩,⟨⟨Z882,(R Z5707 u126 126),Z882,Z882⟩,⟨(R u44 Z2138 44),(R Z7642 u64 64),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4475 u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4920 u15 15) u79 79) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1231 u86 86),Z6046,(R Z1231 u86 86),(R Z1231 u86 86)⟩,(R u103 Z2438 103),Z3498⟩,⟨⟨(R Z277 u86 86),(R (R Z5031 u15 15) u79 79),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u65 Z1689 65),Z6418,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2683,Z3763⟩,⟨⟨(R Z595 u108 108),(R (R (R Z5376 u90 90) u106 106) u114 114),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1961,(R Z6958 u64 64),Z1961,Z1961⟩,(R Z2885 u64 64),(R (R Z4093 u15 15) u79 79)⟩,⟨⟨Z966,(R Z5773 u106 106),Z966,Z966⟩,⟨Z2207,(R Z7839 u64 64),Z2207,Z2207⟩,(R Z3183 u30 30),(R Z4563 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R (R Z4942 u15 15) u79 79) u90 90) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z1387 91),Z6138,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2488,Z3585⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1788 u39 39),(R Z6489 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u53 Z2731 53),Z3829⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z5411 u90 90),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u103 Z2028 103),(R Z7237 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u57 Z2921 57),(R (R Z4118 u15 15) u79 79)⟩,⟨⟨(R u68 Z1008 68),(R Z5808 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u44 Z2258 44),(R u96 Z3310 96),Z4592⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4975 u15 15) u79 79) u93 93),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1469 u30 30),Z6238,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u121 (R u117 Z2544 117) 121),Z3642⟩,⟨⟨(R u65 Z428 65),(R (R Z5114 u86 86) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u4 Z1834 4),Z6602,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2754 53),Z3874⟩,⟨⟨Z758,(R Z5665 u106 106),Z758,Z758⟩,⟨(R u103 Z2065 103),(R Z7485 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u57 Z2950 57),(R Z4248 u126 126)⟩,⟨⟨(R Z1100 u30 30),(R (R Z5855 u114 114) u126 126),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2346,Z3372,(R (R Z4682 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4904 u15 15) u79 79) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1180,Z5998,Z1180,Z1180⟩,(R (R Z2395 u106 106) u126 126),Z3428⟩,⟨⟨(R u65 Z206 65),(R (R (R (R Z5019 u15 15) u79 79) u106 106) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z6350,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,Z2666,Z3732⟩,⟨⟨(R u4 Z554 4),(R Z5234 u93 93),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u117 Z1917 117),(R Z6730 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 (R u103 Z2844 103) 117),(R (R Z4073 u15 15) u79 79)⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z5757 u106 106),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u44 Z2149 44),(R Z7677 u64 64),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R Z3074 u64 64),(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6070,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2454,Z3527⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z5035 u15 15) u79 79),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1720,Z6438,Z1720,Z1720⟩,(R Z2715 u114 114),Z3780⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5388 u90 90) u126 126),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1971,(R Z7008 u64 64),Z1971,Z1971⟩,Z2904,(R (R (R Z4100 u15 15) u79 79) u114 114)⟩,⟨⟨(R u4 Z978 4),(R (R Z5778 u106 106) u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2235,(R Z3232 u64 64),(R (R Z4568 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4947 u15 15) u79 79) u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z1391 91),(R Z6166 u64 64),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2496,Z3593⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5052 u15 15) u79 79) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u103 Z1802 103),Z6498,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u53 Z2736 53),Z3837⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R (R Z5417 u90 90) u126 126),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨Z2044,(R Z7282 u64 64),Z2044,Z2044⟩,(R u57 Z2929 57),(R (R Z4134 u86 86) u93 93)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5825 u114 114) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u44 Z2267 44),Z3321,Z4608⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1568,Z6270,Z1568,Z1568⟩,Z2576,Z3651⟩,⟨⟨Z456,(R (R Z5152 u86 86) u106 106),Z456,Z456⟩,⟨(R u68 Z1848 68),Z6622,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2758 53),Z3878⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z5669 u106 106) u124 124),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z2083,(R Z7511 u64 64),Z2083,Z2083⟩,(R u57 Z2954 57),(R Z4266 u90 90)⟩,⟨⟨Z1132,(R (R Z5862 u114 114) u126 126),Z1132,Z1132⟩,Z2350,Z3380,(R Z4698 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1203 u32 32),Z6018,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2407,Z3446⟩,⟨⟨Z225,(R (R (R Z5023 u15 15) u79 79) u114 114),Z225,Z225⟩,⟨(R u96 Z1650 96),Z6370,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2670,Z3738⟩,⟨⟨(R u44 (R u4 Z561 4) 44),(R (R Z5310 u124 124) u126 126),(R u44 (R u4 Z561 4) 44),(R u44 (R u4 Z561 4) 44)⟩,⟨Z1937,(R Z6828 u64 64),Z1937,Z1937⟩,(R u117 (R u103 Z2848 103) 117),(R (R (R Z4083 u15 15) u79 79) u106 106)⟩,⟨⟨Z940,(R (R Z5762 u106 106) u114 114),Z940,Z940⟩,⟨Z2161,(R Z7704 u64 64),Z2161,Z2161⟩,(R u57 (R u53 Z3123 53) 57),Z4510⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1313 u30 30),Z6090,(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R u44 Z2461 44),Z3540⟩,⟨⟨Z334,(R (R (R Z5040 u15 15) u79 79) u126 126),Z334,Z334⟩,⟨Z1735,Z6450,Z1735,Z1735⟩,(R u53 Z2721 53),Z3787⟩,⟨⟨(R u78 Z632 78),(R Z5396 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u103 Z2008 103),(R Z7033 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2908,(R (R Z4106 u15 15) u79 79)⟩,⟨⟨(R u4 Z986 4),(R (R Z5783 u106 106) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z2239 u108 108),Z3237,(R Z4572 u106 106)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4951 u15 15) u79 79) u90 90),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1409,Z6186,Z1409,Z1409⟩,Z2504,Z3609⟩,⟨⟨Z387,(R (R (R Z5056 u15 15) u79 79) u126 126),Z387,Z387⟩,⟨Z1815,Z6517,Z1815,Z1815⟩,(R u117 Z2741 117),Z3854⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R (R (R Z5574 u93 93) u114 114) u124 124),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R Z2055 u39 39),(R Z7422 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u121 Z2940 121),(R (R Z4178 u86 86) u124 124)⟩,⟨⟨(R u53 Z1038 53),(R Z5836 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2313,Z3337,Z4636⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4997 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1588 96),Z6297,(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2585,Z3690⟩,⟨⟨(R Z466 u14 14),(R Z5165 u86 86),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u68 Z1860 68),Z6642,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2762 53),Z3882⟩,⟨⟨(R u1 Z814 1),(R Z5681 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2093 57),Z7567,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3001 57),(R Z4294 u90 90)⟩,⟨⟨Z1141,(R Z5868 u126 126),Z1141,Z1141⟩,Z2356,Z3386,Z4706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4916 u15 15) u79 79) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1216 96),Z6034,(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2428,Z3472⟩,⟨⟨(R Z250 u14 14),(R (R (R Z5027 u15 15) u79 79) u126 126),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1659,Z6390,Z1659,Z1659⟩,Z2678,Z3750⟩,⟨⟨(R u68 Z574 68),(R Z5355 u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1946,(R Z6931 u64 64),Z1946,Z1946⟩,(R Z2880 u64 64),(R (R Z4089 u15 15) u79 79)⟩,⟨⟨(R u91 Z954 91),(R Z5767 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u44 Z2196 44),(R Z7786 u64 64),(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R Z3179 u64 64),(R Z4556 u106 106)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4935 u15 15) u79 79) u126 126),Z88,Z88⟩,⟨(R u91 Z1375 91),Z6110,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2469,Z3566⟩,⟨⟨(R u4 Z341 4),(R (R (R (R Z5044 u15 15) u79 79) u114 114) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1763 u106 106) u114 114),Z6470,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,(R u53 Z2726 53),Z3806⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5405 u90 90) u114 114) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u103 Z2021 103),(R Z7144 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u57 Z2914 57),(R (R (R Z4113 u15 15) u79 79) u126 126)⟩,⟨⟨(R u68 Z999 68),(R Z5803 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u44 Z2248 44),Z3261,(R (R Z4584 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4971 u15 15) u79 79) u93 93),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6218,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,(R u57 (R u53 Z2512 53) 57),Z3633⟩,⟨⟨(R u1 Z398 1),(R (R Z5080 u86 86) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u44 (R u4 Z1827 4) 44),(R Z6530 u64 64),(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,(R u117 Z2747 117),Z3862⟩,⟨⟨(R u78 Z696 78),(R (R Z5585 u93 93) u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u103 Z2059 103),(R Z7443 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R (R u121 Z2945 121) u122 122),Z4206⟩,⟨⟨(R u117 Z1062 117),Z5843,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2325,Z3353,(R Z4652 u114 114)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5001 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6314,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,Z2634,Z3710⟩,⟨⟨(R Z515 u15 15),(R Z5177 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u53 Z1891 53),Z6666,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2808 53),Z3938⟩,⟨⟨Z869,(R Z5699 u124 124),Z869,Z869⟩,⟨(R u121 Z2123 121),(R Z7604 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3013 57),(R (R Z4382 u93 93) u106 106)⟩,⟨⟨Z1152,Z5958,Z1152,Z1152⟩,Z2365,Z3415,(R (R Z4724 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4729 u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1176,Z5978,Z1176,Z1176⟩,(R u78 Z2378 78),Z3424⟩,⟨⟨(R u1 Z192 1),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z6334,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,Z2660,Z3727⟩,⟨⟨(R Z541 u79 79),(R (R Z5192 u86 86) u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6702,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u117 Z2834 117),(R (R (R Z4066 u15 15) u79 79) u93 93)⟩,⟨⟨Z885,(R Z5753 u106 106),Z885,Z885⟩,⟨(R u44 Z2140 44),(R Z7659 u64 64),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4476 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4921 u15 15) u79 79) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,Z6050,Z1235,Z1235⟩,(R u103 Z2441 103),Z3500⟩,⟨⟨Z281,(R (R Z5032 u15 15) u79 79),Z281,Z281⟩,⟨(R u65 Z1700 65),Z6422,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2684,Z3775⟩,⟨⟨Z599,(R (R (R Z5379 u90 90) u106 106) u124 124),Z599,Z599⟩,⟨Z1963,(R Z6970 u64 64),Z1963,Z1963⟩,Z2897,(R (R Z4094 u15 15) u79 79)⟩,⟨⟨Z970,(R (R Z5774 u106 106) u114 114),Z970,Z970⟩,⟨Z2228,(R Z7841 u64 64),Z2228,Z2228⟩,Z3211,(R (R Z4565 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4943 u15 15) u79 79) u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z1388 91),Z6146,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2489,Z3586⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5049 u15 15) u79 79) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1789,(R Z6490 u64 64),Z1789,Z1789⟩,(R u53 Z2732 53),Z3830⟩,⟨⟨(R u78 Z685 78),(R (R Z5412 u90 90) u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u103 Z2029 103),(R Z7247 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u57 Z2922 57),(R (R Z4119 u15 15) u79 79)⟩,⟨⟨(R u68 Z1010 68),(R Z5811 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u44 Z2259 44),(R (R Z3311 u124 124) u126 126),(R Z4598 u114 114)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R (R Z4976 u15 15) u79 79) u93 93) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1471 u30 30),Z6246,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u121 (R u117 Z2550 117) 121),Z3644⟩,⟨⟨Z436,(R Z5137 u86 86),Z436,Z436⟩,⟨(R u44 (R u4 Z1836 4) 44),Z6606,(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,(R u53 Z2755 53),Z3875⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z5666 u106 106) u114 114),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z2068,(R Z7487 u64 64),Z2068,Z2068⟩,(R u57 Z2951 57),Z4251⟩,⟨⟨(R Z1101 u30 30),(R Z5856 u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2347,Z3373,(R (R Z4688 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R (R Z4905 u15 15) u79 79) u86 86) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1181,Z6002,Z1181,Z1181⟩,Z2401,Z3430⟩,⟨⟨(R u65 Z212 65),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 (R u94 Z1647 94) 96),Z6354,(R u96 (R u94 Z1647 94) 96),(R u96 (R u94 Z1647 94) 96)⟩,Z2667,Z3733⟩,⟨⟨(R u44 (R u4 Z555 4) 44),(R Z5255 u124 124),(R u44 (R u4 Z555 4) 44),(R u44 (R u4 Z555 4) 44)⟩,⟨Z1924,Z6781,Z1924,Z1924⟩,(R u117 Z2845 117),(R (R Z4076 u15 15) u79 79)⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R Z5758 u106 106) u124 124),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u44 Z2151 44),(R Z7684 u64 64),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4928 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6074,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u44 Z2455 44),Z3530⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R (R Z5037 u15 15) u79 79),(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨Z1723,Z6442,Z1723,Z1723⟩,(R (R Z2716 u114 114) u124 124),Z3782⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5389 u90 90),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1973,(R Z7015 u64 64),Z1973,Z1973⟩,Z2905,(R (R Z4102 u15 15) u79 79)⟩,⟨⟨(R u4 Z980 4),(R Z5779 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,(R Z2236 u108 108),(R Z3233 u64 64),(R Z4569 u106 106)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4948 u15 15) u79 79) u90 90),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u91 Z1392 91),Z6173,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R Z2501 u108 108),Z3594⟩,⟨⟨(R u68 Z367 68),(R (R Z5053 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u103 Z1803 103),Z6502,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u117 Z2737 117),Z3839⟩,⟨⟨(R u78 Z689 78),(R Z5531 u93 93),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z2046,(R Z7289 u64 64),Z2046,Z2046⟩,(R u121 Z2936 121),(R (R Z4150 u86 86) u106 106)⟩,⟨⟨Z1023,Z5828,Z1023,Z1023⟩,(R u44 Z2268 44),Z3323,(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4993 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z6286,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,Z2580,Z3675⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5155 u86 86) u106 106) u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u68 Z1851 68),(R Z6626 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2759 53),Z3879⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5670 u106 106) u126 126),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u57 Z2086 57),Z7520,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2955 57),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨Z1134,(R Z5864 u126 126),Z1134,Z1134⟩,Z2351,Z3382,(R Z4700 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4912 u15 15) u79 79) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1205,Z6022,Z1205,Z1205⟩,Z2413,Z3469⟩,⟨⟨Z228,(R (R Z5024 u15 15) u79 79),Z228,Z228⟩,⟨(R u96 Z1651 96),Z6374,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2671,Z3739⟩,⟨⟨(R u4 Z563 4),(R (R Z5332 u90 90) u93 93),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1939,(R Z6900 u64 64),Z1939,Z1939⟩,Z2859,(R (R (R Z4084 u15 15) u79 79) u106 106)⟩,⟨⟨(R Z941 u27 27),(R Z5763 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2189,(R Z7731 u64 64),Z2189,Z2189⟩,(R u121 (R u117 Z3142 117) 121),Z4511⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4932 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z1370 91),Z6094,(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2463,Z3546⟩,⟨⟨(R u4 Z335 4),(R (R Z5041 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1736,Z6458,Z1736,Z1736⟩,(R u53 Z2722 53),Z3789⟩,⟨⟨(R u78 Z634 78),(R Z5402 u90 90),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u103 Z2010 103),(R Z7035 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2909,(R (R Z4108 u15 15) u79 79)⟩,⟨⟨(R u4 Z987 4),(R (R Z5787 u106 106) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,(R Z2240 u108 108),Z3247,(R (R Z4578 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4967 u15 15) u79 79) u93 93),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6202,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R Z2505 u108 108),Z3613⟩,⟨⟨(R u1 Z389 1),(R (R Z5070 u86 86) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1818,Z6518,Z1818,Z1818⟩,(R u117 Z2742 117),Z3858⟩,⟨⟨(R u78 Z693 78),(R (R Z5578 u93 93) u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z2056,Z7428,Z2056,Z2056⟩,(R u121 Z2942 121),(R Z4185 u86 86)⟩,⟨⟨(R u53 Z1039 53),(R Z5837 u126 126),(R u53 Z1039 53),(R u53 Z1039 53)⟩,Z2316,Z3341,(R Z4640 u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4998 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u91 Z1597 91),Z6298,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2613,Z3691⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z5166 u86 86) u114 114),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u68 Z1863 68),Z6646,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2763 53),Z3883⟩,⟨⟨(R u1 Z825 1),(R Z5685 u126 126),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u57 Z2095 57),Z7576,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3002 57),(R (R Z4302 u90 90) u124 124)⟩,⟨⟨Z1146,(R (R Z5872 u124 124) u126 126),Z1146,Z1146⟩,Z2359,Z3390,Z4707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4917 u15 15) u79 79) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1217 96),Z6038,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u103 Z2429 103),Z3477⟩,⟨⟨Z251,(R (R Z5028 u15 15) u79 79),Z251,Z251⟩,⟨(R u1 Z1663 1),Z6394,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2679,Z3754⟩,⟨⟨(R u68 Z577 68),(R (R Z5361 u90 90) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1948,Z6940,Z1948,Z1948⟩,(R Z2881 u64 64),(R (R Z4090 u15 15) u79 79)⟩,⟨⟨Z956,(R (R Z5768 u106 106) u114 114),Z956,Z956⟩,⟨(R u44 Z2197 44),(R Z7795 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R (R Z3180 u30 30) u64 64),(R Z4560 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4936 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z1377 91),Z6114,(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u44 Z2472 44),Z3568⟩,⟨⟨(R u4 Z345 4),(R (R (R (R Z5045 u15 15) u79 79) u114 114) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1764 u106 106) u114 114),Z6478,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,(R u53 Z2727 53),Z3823⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R Z5407 u90 90) u114 114),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u103 Z2024 103),(R Z7169 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u57 Z2917 57),(R (R (R Z4114 u15 15) u79 79) u126 126)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5804 u114 114) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u44 Z2253 44),Z3263,(R Z4586 u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4972 u15 15) u79 79) u93 93),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1459,Z6222,Z1459,Z1459⟩,(R u57 (R u53 Z2518 53) 57),Z3635⟩,⟨⟨(R u65 Z415 65),(R (R Z5081 u86 86) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u4 Z1828 4),Z6570,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2751 117),Z3866⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R (R Z5586 u93 93) u126 126),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u103 Z2061 103),(R Z7460 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u57 Z2947 57),(R Z4214 u106 106)⟩,⟨⟨(R u117 Z1065 117),Z5846,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2342,Z3355,Z4656⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 (R u94 Z1636 94) 96),Z6318,(R u96 (R u94 Z1636 94) 96),(R u96 (R u94 Z1636 94) 96)⟩,Z2635,Z3712⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z5182 u86 86) u114 114),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6670 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u53 Z2810 53),(R (R (R Z4050 u15 15) u79 79) u86 86)⟩,⟨⟨Z875,Z5701,Z875,Z875⟩,⟨(R u121 Z2125 121),(R Z7617 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3037 121),(R (R Z4398 u93 93) u114 114)⟩,⟨⟨Z1160,Z5962,Z1160,Z1160⟩,(R Z2370 u14 14),Z3417,(R Z4725 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4730 u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1177,Z5982,Z1177,Z1177⟩,(R u78 Z2383 78),Z3425⟩,⟨⟨(R u1 Z193 1),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z6342,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,Z2661,Z3729⟩,⟨⟨(R u4 Z548 4),(R Z5200 u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6706 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u117 (R u103 Z2835 103) 117),(R (R (R Z4067 u15 15) u79 79) u93 93)⟩,⟨⟨Z888,(R (R Z5755 u106 106) u114 114),Z888,Z888⟩,⟨Z2145,(R Z7666 u64 64),Z2145,Z2145⟩,Z3061,Z4480⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4923 u15 15) u79 79) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1242 57),Z6054,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u103 Z2444 103),Z3501⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R (R Z5033 u15 15) u79 79) u124 124),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1712,Z6426,Z1712,Z1712⟩,(R (R Z2713 u114 114) u124 124),Z3776⟩,⟨⟨Z618,(R (R (R Z5380 u90 90) u106 106) u126 126),Z618,Z618⟩,⟨Z1965,(R Z6981 u64 64),Z1965,Z1965⟩,Z2902,(R (R Z4095 u15 15) u79 79)⟩,⟨⟨(R u4 Z973 4),(R (R Z5775 u106 106) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2230,(R Z7850 u64 64),Z2230,Z2230⟩,Z3230,(R (R Z4566 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4944 u15 15) u79 79) u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z1389 91),Z6154,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2490,Z3589⟩,⟨⟨(R u4 Z353 4),(R (R Z5050 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1790 u39 39),(R Z6491 u64 64),(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u53 Z2734 53),Z3833⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z5413 u90 90) u126 126),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z2030,(R Z7264 u64 64),Z2030,Z2030⟩,(R u57 Z2926 57),(R (R Z4120 u15 15) u79 79)⟩,⟨⟨(R u68 Z1012 68),(R Z5821 u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u44 Z2264 44),Z3317,(R Z4600 u114 114)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R (R Z4977 u15 15) u79 79) u93 93) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1472 u30 30),Z6262,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u121 (R u117 Z2551 117) 121),Z3647⟩,⟨⟨Z440,(R (R Z5149 u86 86) u106 106),Z440,Z440⟩,⟨(R u4 Z1837 4),Z6614,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2756 53),Z3876⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5667 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z2070,Z7501,Z2070,Z2070⟩,(R u57 Z2952 57),Z4252⟩,⟨⟨Z1129,(R (R (R Z5860 u114 114) u124 124) u126 126),Z1129,Z1129⟩,Z2348,Z3375,(R Z4690 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z4907 u15 15) u79 79) u86 86) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1182,Z6006,Z1182,Z1182⟩,Z2402,Z3441⟩,⟨⟨(R u65 Z213 65),(R (R Z5021 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 (R u94 Z1648 94) 96),Z6358,(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,Z2668,Z3735⟩,⟨⟨(R u4 Z557 4),(R Z5289 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1929,Z6787,Z1929,Z1929⟩,(R u117 (R u103 Z2846 103) 117),(R (R (R Z4081 u15 15) u79 79) u106 106)⟩,⟨⟨Z917,(R (R Z5759 u106 106) u126 126),Z917,Z917⟩,⟨(R u44 Z2152 44),(R Z7686 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4508 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4929 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1302,Z6078,Z1302,Z1302⟩,Z2458,Z3531⟩,⟨⟨(R u103 Z323 103),(R (R Z5038 u15 15) u79 79),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1729,(R Z6445 u64 64),Z1729,Z1729⟩,(R Z2717 u124 124),Z3784⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z5394 u90 90) u124 124),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1974,(R Z7021 u64 64),Z1974,Z1974⟩,Z2906,(R (R Z4103 u15 15) u79 79)⟩,⟨⟨(R u4 Z982 4),(R (R Z5780 u106 106) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z2237 u108 108),(R Z3234 u64 64),(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R (R Z4949 u15 15) u79 79) u90 90) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u91 Z1393 91),Z6174,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2502 u108 108),Z3595⟩,⟨⟨(R u68 Z378 68),(R (R (R (R Z5054 u15 15) u79 79) u124 124) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1805,Z6506,Z1805,Z1805⟩,(R u117 Z2738 117),Z3840⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R (R Z5550 u93 93) u106 106),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R Z2052 u39 39),(R Z7342 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u121 Z2937 121),(R Z4170 u86 86)⟩,⟨⟨(R u53 Z1027 53),(R Z5829 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2295,Z3327,Z4620⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4994 u15 15) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z6290 u64 64),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,Z2581,Z3677⟩,⟨⟨(R Z462 u14 14),(R (R Z5156 u86 86) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u68 Z1854 68),Z6630,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2760 53),Z3880⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5677 u124 124),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u57 Z2089 57),(R Z7538 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2956 57),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨Z1135,(R (R Z5866 u124 124) u126 126),Z1135,Z1135⟩,Z2353,Z3384,(R Z4702 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4913 u15 15) u79 79) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1208 u32 32),(R Z6026 u64 64),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R (R Z2423 u15 15) u39 39),Z3470⟩,⟨⟨Z244,(R (R Z5025 u15 15) u79 79),Z244,Z244⟩,⟨(R u96 Z1652 96),Z6378,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2673,Z3743⟩,⟨⟨(R u44 (R u4 Z564 4) 44),(R (R (R Z5338 u90 90) u93 93) u126 126),(R u44 (R u4 Z564 4) 44),(R u44 (R u4 Z564 4) 44)⟩,⟨Z1942,Z6915,Z1942,Z1942⟩,Z2875,(R (R Z4086 u15 15) u79 79)⟩,⟨⟨(R Z942 u27 27),(R (R Z5765 u106 106) u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u44 Z2194 44),(R Z7775 u64 64),(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R u121 (R u117 Z3148 117) 121),Z4512⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4933 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z1372 91),(R Z6098 u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u44 Z2465 44),Z3550⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1760 u106 106),Z6462,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2724 53),Z3801⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5403 u90 90) u114 114),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u103 Z2012 103),(R Z7036 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2910,(R (R (R Z4110 u15 15) u79 79) u124 124)⟩,⟨⟨(R u4 Z989 4),(R (R Z5788 u106 106) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u44 Z2243 44),Z3258,(R (R Z4579 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R (R Z4969 u15 15) u79 79) u93 93) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6206,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R Z2506 u108 108),Z3620⟩,⟨⟨(R u1 Z392 1),(R (R Z5071 u86 86) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u4 Z1822 4),Z6519,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2744 117),Z3860⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R (R Z5581 u93 93) u124 124),(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u103 Z2057 103),(R Z7433 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u121 Z2943 121),(R Z4186 u86 86)⟩,⟨⟨(R u53 Z1041 53),(R Z5838 u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2319,Z3351,(R Z4644 u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z6302,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,Z2622,Z3692⟩,⟨⟨Z493,(R (R Z5170 u86 86) u126 126),Z493,Z493⟩,⟨Z1871,(R Z6650 u64 64),Z1871,Z1871⟩,(R u117 Z2782 117),Z3884⟩,⟨⟨Z833,(R Z5691 u126 126),Z833,Z833⟩,⟨(R u57 Z2102 57),(R Z7577 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3010 57),(R Z4310 u90 90)⟩,⟨⟨Z1148,Z5947,Z1148,Z1148⟩,Z2360,Z3412,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z4918 u15 15) u79 79) u86 86) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z1226 96),Z6041,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R u103 Z2432 103),Z3489⟩,⟨⟨(R Z254 u14 14),(R (R Z5029 u15 15) u79 79),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u1 Z1672 1),(R Z6398 u64 64),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2680,Z3756⟩,⟨⟨(R u68 Z580 68),(R Z5362 u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1949,Z6944,Z1949,Z1949⟩,(R Z2883 u64 64),(R (R Z4091 u15 15) u79 79)⟩,⟨⟨(R u91 Z958 91),(R Z5769 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u44 Z2198 44),(R Z7796 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R (R Z3181 u30 30) u64 64),(R Z4561 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R (R Z4938 u15 15) u79 79) u90 90) u93 93),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z1381 91),Z6122,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2482,Z3581⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1765,Z6482,Z1765,Z1765⟩,(R u53 Z2728 53),Z3826⟩,⟨⟨(R u78 Z682 78),(R Z5408 u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u103 Z2025 103),(R Z7201 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u57 Z2918 57),(R (R (R Z4115 u15 15) u79 79) u126 126)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5805 u114 114) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u44 Z2254 44),(R u96 Z3299 96),(R Z4587 u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R (R Z4973 u15 15) u79 79) u93 93) u114 114),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1461,Z6226,Z1461,Z1461⟩,(R u57 (R u53 Z2524 53) 57),Z3637⟩,⟨⟨(R u65 Z418 65),(R (R Z5087 u86 86) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u4 Z1831 4),Z6594,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2752 117),Z3868⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z5663 u106 106),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u103 Z2062 103),(R Z7473 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u57 Z2948 57),Z4220⟩,⟨⟨Z1088,(R Z5853 u114 114),Z1088,Z1088⟩,Z2344,Z3357,(R Z4674 u114 114)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1637 96),Z6321,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2637,Z3713⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z5186 u86 86),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u117 Z1905 117),Z6690,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2817 53),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨Z877,(R Z5702 u124 124),Z877,Z877⟩,⟨(R u121 Z2126 121),(R Z7622 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4410 u93 93) u124 124)⟩,⟨⟨Z1161,Z5966,Z1161,Z1161⟩,(R Z2371 u14 14),Z3418,(R Z4726 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4731 u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1178,Z5986,Z1178,Z1178⟩,(R u78 Z2389 78),Z3427⟩,⟨⟨(R u65 Z202 65),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R Z6346 u64 64),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,Z2665,Z3730⟩,⟨⟨(R u4 Z551 4),(R (R Z5206 u90 90) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u117 Z1914 117),(R Z6710 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2836 117),(R (R (R Z4068 u15 15) u79 79) u93 93)⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R Z5756 u106 106),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u44 Z2147 44),(R Z7672 u64 64),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u44 Z3072 44),Z4494⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4925 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1244 57),Z6058,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2450 u79 79),Z3505⟩,⟨⟨(R Z304 u39 39),(R (R (R Z5034 u15 15) u79 79) u126 126),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1718,Z6434,Z1718,Z1718⟩,(R (R Z2714 u114 114) u124 124),Z3778⟩,⟨⟨Z619,(R (R Z5381 u90 90) u106 106),Z619,Z619⟩,⟨Z1968,(R Z6991 u64 64),Z1968,Z1968⟩,Z2903,(R (R Z4096 u15 15) u79 79)⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5776 u106 106) u114 114) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2233,(R Z7852 u64 64),Z2233,Z2233⟩,Z3231,(R (R Z4567 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4945 u15 15) u79 79) u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z1390 91),Z6162,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2494,Z3591⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5051 u15 15) u79 79) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u103 Z1796 103),(R Z6492 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u53 Z2735 53),Z3835⟩,⟨⟨(R u78 Z687 78),(R (R Z5416 u90 90) u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z2042,(R Z7277 u64 64),Z2042,Z2042⟩,(R u57 Z2927 57),(R Z4122 u86 86)⟩,⟨⟨(R u68 Z1015 68),(R Z5823 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u44 Z2266 44),Z3319,Z4604⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4978 u15 15) u79 79) u93 93),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1553,Z6266,Z1553,Z1553⟩,Z2574,Z3649⟩,⟨⟨Z450,(R (R Z5150 u86 86) u106 106),Z450,Z450⟩,⟨(R u44 (R u4 Z1838 4) 44),Z6618,(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,(R u53 Z2757 53),Z3877⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z5668 u106 106),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z2082,Z7510,Z2082,Z2082⟩,(R u57 Z2953 57),(R (R Z4258 u90 90) u93 93)⟩,⟨⟨Z1130,(R (R Z5861 u114 114) u124 124),Z1130,Z1130⟩,Z2349,Z3376,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4909 u15 15) u79 79) u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1186,Z6014,Z1186,Z1186⟩,Z2404,Z3445⟩,⟨⟨(R u65 Z214 65),(R (R Z5022 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1649 96),Z6366,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2669,Z3737⟩,⟨⟨(R u4 Z560 4),(R (R Z5300 u114 114) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1935,Z6823,Z1935,Z1935⟩,(R u117 Z2847 117),(R (R (R Z4082 u15 15) u79 79) u106 106)⟩,⟨⟨(R Z938 u27 27),(R Z5761 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2154,(R Z7687 u64 64),Z2154,Z2154⟩,(R u57 (R u53 Z3122 53) 57),Z4509⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4930 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1310 u30 30),Z6086,(R Z1310 u30 30),(R Z1310 u30 30)⟩,(R u44 Z2459 44),Z3534⟩,⟨⟨(R Z328 u79 79),(R (R (R Z5039 u15 15) u79 79) u124 124),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1734,(R Z6446 u64 64),Z1734,Z1734⟩,(R (R Z2718 u114 114) u124 124),Z3786⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z5395 u90 90) u126 126),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1975,(R Z7026 u64 64),Z1975,Z1975⟩,Z2907,(R (R Z4104 u15 15) u79 79)⟩,⟨⟨(R u4 Z984 4),(R Z5782 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z2238 u108 108),(R Z3235 u64 64),(R Z4571 u106 106)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R (R Z4950 u15 15) u79 79) u90 90) u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1394,Z6178,Z1394,Z1394⟩,(R Z2503 u108 108),Z3596⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5055 u15 15) u79 79) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u103 Z1808 103),Z6510,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u117 Z2740 117),Z3841⟩,⟨⟨(R u78 Z691 78),(R (R Z5563 u93 93) u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z2053 u39 39),Z7421,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u121 Z2938 121),(R Z4175 u86 86)⟩,⟨⟨(R u53 Z1032 53),Z5831,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2299,Z3331,Z4632⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4995 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z6294,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,Z2582,Z3689⟩,⟨⟨Z464,(R Z5164 u86 86),Z464,Z464⟩,⟨(R u68 Z1857 68),Z6638,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2761 53),Z3881⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5680,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u57 Z2091 57),Z7544,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3000 57),(R Z4287 u90 90)⟩,⟨⟨Z1137,(R Z5867 u124 124),Z1137,Z1137⟩,Z2354,Z3385,(R Z4704 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4915 u15 15) u79 79) u86 86) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1213 96),Z6030,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R (R Z2426 u15 15) u39 39),Z3471⟩,⟨⟨(R Z249 u14 14),(R (R (R Z5026 u15 15) u79 79) u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1657 96),Z6386,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2677,Z3749⟩,⟨⟨(R u44 (R u4 Z566 4) 44),(R (R Z5353 u90 90) u106 106),(R u44 (R u4 Z566 4) 44),(R u44 (R u4 Z566 4) 44)⟩,⟨Z1945,(R Z6916 u64 64),Z1945,Z1945⟩,Z2878,(R (R Z4088 u15 15) u79 79)⟩,⟨⟨(R Z943 u27 27),(R (R Z5766 u106 106) u126 126),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u44 Z2195 44),(R Z7781 u64 64),(R u44 Z2195 44),(R u44 Z2195 44)⟩,Z3175,(R Z4554 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4934 u15 15) u79 79) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z1373 91),(R Z6100 u64 64),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u44 Z2467 44),Z3563⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5043 u15 15) u79 79) u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1762 u106 106) u114 114),Z6466,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,(R u53 Z2725 53),Z3803⟩,⟨⟨(R u78 Z679 78),(R (R Z5404 u90 90) u114 114),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u103 Z2014 103),(R Z7117 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,Z2911,(R (R (R Z4112 u15 15) u79 79) u124 124)⟩,⟨⟨(R u4 Z990 4),(R Z5802 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u44 Z2245 44),Z3259,(R (R Z4580 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4970 u15 15) u79 79) u93 93),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6210,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,Z2507,Z3629⟩,⟨⟨(R u1 Z395 1),(R Z5072 u86 86),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u4 Z1825 4),Z6526,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2745 117),Z3861⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z5583 u93 93),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u103 Z2058 103),Z7440,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u121 Z2944 121),(R Z4187 u86 86)⟩,⟨⟨(R u53 Z1043 53),(R Z5839 u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2320,Z3352,Z4648⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5000 u15 15) u79 79) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6306,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,Z2623,Z3696⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z5176 u86 86) u126 126),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u53 Z1879 53),Z6658,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2807 53),Z3886⟩,⟨⟨(R u65 Z840 65),Z5698,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2121 121),Z7586,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3011 57),(R Z4374 u93 93)⟩,⟨⟨Z1151,Z5954,Z1151,Z1151⟩,Z2362,Z3413,(R Z4716 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z4919 u15 15) u79 79) u86 86) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1228 96),Z6042,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u103 Z2435 103),Z3493⟩,⟨⟨(R u78 Z263 78),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1680,Z6402,Z1680,Z1680⟩,Z2681,Z3757⟩,⟨⟨(R u68 Z589 68),(R (R Z5373 u90 90) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1950,(R Z6945 u64 64),Z1950,Z1950⟩,(R Z2884 u64 64),(R (R Z4092 u15 15) u79 79)⟩,⟨⟨(R u91 Z961 91),(R (R Z5772 u106 106) u126 126),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2200,(R Z7822 u64 64),Z2200,Z2200⟩,(R (R Z3182 u30 30) u64 64),(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4940 u15 15) u79 79) u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z1384 91),Z6126,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2483,Z3583⟩,⟨⟨(R u4 Z347 4),(R (R Z5047 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1787 u39 39),Z6486,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u53 Z2729 53),Z3827⟩,⟨⟨(R u78 Z683 78),(R (R Z5409 u90 90) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u103 Z2026 103),(R Z7226 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 Z2920 57),(R (R (R Z4116 u15 15) u79 79) u126 126)⟩,⟨⟨(R u68 Z1006 68),Z5807,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u44 Z2256 44),(R u96 Z3300 96),(R Z4588 u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4974 u15 15) u79 79) u93 93),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1464,Z6234,Z1464,Z1464⟩,(R u57 (R u53 Z2525 53) 57),Z3641⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5112 u86 86) u93 93) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u44 (R u4 Z1833 4) 44),(R Z6597 u64 64),(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,Z2753,Z3873⟩,⟨⟨(R u78 Z700 78),(R Z5664 u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u103 Z2064 103),(R Z7478 u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u57 Z2949 57),(R Z4242 u124 124)⟩,⟨⟨(R Z1098 u30 30),(R (R Z5854 u114 114) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2345,Z3359,(R Z4676 u114 114)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1639 96),Z6322,(R u96 Z1639 96),(R u96 Z1639 96)⟩,Z2639,Z3725⟩,⟨⟨(R u91 Z529 91),(R (R Z5188 u86 86) u126 126),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u117 Z1907 117),Z6694,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2819 53),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨Z879,(R Z5706 u124 124),Z879,Z879⟩,⟨(R u121 Z2128 121),Z7641,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3039 121),(R Z4418 u93 93)⟩,⟨⟨Z1163,Z5970,Z1163,Z1163⟩,(R Z2374 u14 14),Z3420,(R Z4727 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18010 ok18010)
