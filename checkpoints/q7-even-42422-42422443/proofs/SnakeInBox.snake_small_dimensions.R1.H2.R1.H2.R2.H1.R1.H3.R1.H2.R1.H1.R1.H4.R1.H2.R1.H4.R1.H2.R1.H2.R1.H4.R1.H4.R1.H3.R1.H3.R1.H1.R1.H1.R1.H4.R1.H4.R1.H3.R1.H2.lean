import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s29727 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 98965106622494) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 5771804702) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 9150666036628746534988) (lf 4899528773) (lf 4899528773)) (node (lf 9445818464107209818288) (lf 1153024868766679062) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10403045515) (lf 1035923578652311557) (lf 10403045515) (lf 10403045515)) (node (lf 7583703057) (lf 918828887084285996) (lf 7583703057) (lf 7583703057)) (node (lf 132505178579145) (lf 124807187529788) (lf 132505178579145) (lf 132505178579145)) (node (lf 136905641238713) (lf 103364831182908) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 47830836387863) (lf 1026922978548154426) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655849) (lf 9150422825756193669166) (lf 3825655849) (lf 3825655849)) (node (lf 128108474179749) (lf 738678309214519308) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162391) (lf 7231970450385677025328) (lf 3162391) (lf 3162391))) (node (node (lf 55528894341157) (lf 1080989262411497477) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341791) (lf 125351037091894) (lf 4228341791) (lf 4228341791)) (node (lf 1958059) (lf 7305658328797149446158) (lf 1958059) (lf 1958059)) (lf 3457359))) (node (node (node (lf 1597579) (lf 138546786844677) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 112155958018078) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012101) (lf 1080989262411497558) (lf 15638012101) (lf 15638012101)) (node (lf 2023651) (lf 972865490777735194) (lf 2023651) (lf 2023651))) (node (node (lf 918828891648401540) (lf 98964972617780) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3691421747) (lf 837764097147093036) (lf 3691421747) (lf 3691421747)) (node (lf 16376168596) (lf 1022421580158320678) (lf 16376168596) (lf 16376168596)) (node (lf 14020088513050675347548) (lf 972886381901316166) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5972893717) (lf 1035940073541779532) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 1116988373556199470) (lf 1531963) (lf 1531963)) (node (lf 135805189808295) (lf 7231862344203410636812) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162407) (lf 1153049059767681072) (lf 3162407) (lf 3162407))) (node (node (lf 56628540203047) (lf 126452293746693) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819316910) (lf 1135039055815114806) (lf 12819316910) (lf 12819316910)) (node (lf 16175177957) (lf 1153049057485979662) (lf 16175177957) (lf 16175177957)) (lf 3424613))) (node (node (node (lf 581639) (lf 918828891043889196) (lf 581639) (lf 581639)) (node (lf 26941189316623) (lf 138546787303454) (lf 26941189316623) (lf 26941189316623)) (node (lf 59929625501773) (lf 1117019159881777254) (lf 59929625501773) (lf 59929625501773)) (node (lf 2072821) (lf 828752502127525924) (lf 2072821) (lf 2072821))) (node (node (lf 5435957263) (lf 1135006071070359604) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 1135001672419557420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777817) (lf 1044959920468590648) (lf 1777817) (lf 1777817)) (node (lf 1720444884832075838) (lf 1153012775078117412) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12550627467) (lf 126450682937349) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 837768495193604148) (lf 1548349) (lf 1548349)) (node (lf 66528037642281) (lf 7969840193544191967244) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522869) (lf 1153035866433257532) (lf 3522869) (lf 3522869))) (node (node (lf 7046766629) (lf 138547391611004) (lf 7046766629) (lf 7046766629)) (node (lf 4765294659) (lf 1035930175722405946) (lf 4765294659) (lf 4765294659)) (node (lf 7449927759) (lf 6936768486617095995412) (lf 7449927759) (lf 7449927759)) (lf 3441009))) (node (node (node (lf 1384581) (lf 1135001673023848492) (lf 1384581) (lf 1384581)) (node (lf 131404458746023) (lf 138546921832478) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062963875027697804) (lf 140752723230734) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16712130791) (lf 972874287273410608) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 126450682740741) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 8412526041208705155118) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17248690337) (lf 140753059471464) (lf 17248690337) (lf 17248690337)) (node (lf 3211529) (lf 6789194543922755797030) (lf 3211529) (lf 3211529))) (node (node (lf 34636696870927) (lf 125353386082390) (lf 34636696870927) (lf 34636696870927)) (node (lf 1024061) (lf 9298239976024551850036) (lf 1024061) (lf 1024061)) (node (lf 8855486620552901755048) (lf 6124994650483552600078) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522881) (lf 1153035867104346182) (lf 3522881) (lf 3522881))) (node (node (lf 3154485291) (lf 1080959575597105182) (lf 3154485291) (lf 3154485291)) (node (lf 15369609413) (lf 112155958034508) (lf 15369609413) (lf 15369609413)) (node (lf 141303419363561) (lf 855771900197453846) (lf 141303419363561) (lf 141303419363561)) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 102263641554974) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 136347495350302) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416069) (lf 1117004866230616140) (lf 5436416069) (lf 5436416069)) (node (lf 958563) (lf 7674737329858134196246) (lf 958563) (lf 958563))) (node (node (lf 13624369291) (lf 1116988374160179246) (lf 13624369291) (lf 13624369291)) (node (lf 132503030849709) (lf 1035922479140749356) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948553) (lf 124808529707088) (lf 16174948553) (lf 16174948553)) (node (lf 141303956054201) (lf 891817190561988670) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 47832447049751) (lf 1116994971095728186) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639465) (lf 918829987267182638) (lf 3825639465) (lf 3825639465)) (node (lf 9003056068993060733092) (lf 846764700271607820) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293463) (lf 846773493143404592) (lf 3293463) (lf 3293463))) (node (node (lf 125905692565667) (lf 1117018059967332357) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523341879) (lf 125351037157430) (lf 8523341879) (lf 8523341879)) (node (lf 1071986468854513834) (lf 7969786151448175050766) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3260753))) (node (node (node (lf 7158066364012550996100) (lf 8926511134) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 1117004865827602462) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 1135039055815114838) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 1153011674895384602) (lf 2007157) (lf 2007157))) (node (node (lf 43433863667727) (lf 1026919677798285317) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959840787) (lf 8855355984270085161004) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419557713788998) (lf 1022418282294476848) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 114852565098911132447113276) (lf 972891879459455056) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12416393367) (lf 1117004865827602437) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559987) (lf 98961281433652) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076843046387410583718) (lf 1153011673955860492) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375405) (lf 1153024871048380472) (lf 3375405) (lf 3375405))) (node (node (lf 127005338427555) (lf 1135039056419192944) (lf 127005338427555) (lf 127005338427555)) (node (lf 12819316910) (lf 138546921832502) (lf 12819316910) (lf 12819316910)) (node (lf 16980484325) (lf 1153006176934510612) (lf 16980484325) (lf 16980484325)) (lf 3359079))) (node (node (node (lf 1630343) (lf 94567060389932) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122169870) (lf 1117018059967332382) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827885064449117683724) (lf 1135039055949430896) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2007221) (lf 90170691649572) (lf 2007221) (lf 2007221))) (node (node (lf 9731956877) (lf 98965107228724) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 9298185928430976794668) (lf 101716973740181) (lf 101716973740181)) (node (lf 1663131) (lf 1022431477239513148) (lf 1663131) (lf 1663131)) (node (lf 17249050865) (lf 7231916400593078714404) (lf 17249050865) (lf 17249050865))) (node (node (lf 6241345557) (lf 131950455947342) (lf 6241345557) (lf 6241345557)) (node (lf 8389107771) (lf 1116991671688085556) (lf 8389107771) (lf 8389107771)) (node (lf 128108608659625) (lf 1153029266142167052) (lf 128108608659625) (lf 128108608659625)) (node (lf 3277113) (lf 1153029269497610302) (lf 3277113) (lf 3277113))) (node (node (lf 11342766245) (lf 837764092583575582) (lf 11342766245) (lf 11342766245)) (node (lf 1017924579749298371) (lf 8486529196882861523002) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 7449731119) (lf 1153024868632461332) (lf 7449731119) (lf 7449731119)) (lf 3539313))) (node (node (node (lf 1646737) (lf 810743599364210734) (lf 1646737) (lf 1646737)) (node (lf 8781442908838841073806) (lf 8412499018511429255212) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920481182758551622) (lf 1022418280549646358) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13872496543863466164312) (lf 846777895753318456) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013707411) (lf 131950321729590) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930791) (lf 837765192095285294) (lf 34638441930791) (lf 34638441930791)) (node (lf 1876195) (lf 6051198665889813790732) (lf 1876195) (lf 1876195)) (node (lf 3326217) (lf 7231952430489609371686) (lf 3326217) (lf 3326217))) (node (node (lf 1288063580368977934) (lf 131950321729622) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8389107757) (lf 1135006070600597556) (lf 8389107757) (lf 8389107757)) (node (lf 909421) (lf 1153006176531857422) (lf 909421) (lf 909421)) (node (lf 3195205) (lf 8560262142076933308496) (lf 3195205) (lf 3195205))) (node (node (lf 3959808043) (lf 98959670804510) (lf 3959808043) (lf 3959808043)) (node (lf 47834057990211) (lf 1035940071327055948) (lf 47834057990211) (lf 47834057990211)) (node (lf 132507191877809) (lf 87970997305366) (lf 132507191877809) (lf 132507191877809)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 9060401182) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 102260353220638) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 138546787303502) (lf 7047094345) (lf 7047094345)) (node (lf 974931) (lf 1153049058022850582) (lf 974931) (lf 974931))) (node (node (lf 81000834017446539126980612) (lf 95666572345390) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030833297) (lf 94566456148012) (lf 132503030833297) (lf 132503030833297)) (node (lf 16443449541) (lf 17181728928) (lf 16443449541) (lf 16443449541)) (node (lf 9445854497302812229816) (lf 1044939577892864062) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 83573018345606) (lf 112159112151116) (lf 83573018345606) (lf 83573018345606)) (node (lf 136901614280873) (lf 9298077843139431333934) (lf 136901614280873) (lf 136901614280873)) (node (lf 108203214782563847118798918) (lf 936836692819181580) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522845) (lf 1153025970023153712) (lf 3522845) (lf 3522845))) (node (node (lf 125906229469349) (lf 1135032459349426276) (lf 125906229469349) (lf 125906229469349)) (node (lf 34638576148511) (lf 1035953265466703926) (lf 34638576148511) (lf 34638576148511)) (node (lf 7584194637) (lf 1153024868229808142) (lf 7584194637) (lf 7584194637)) (lf 3211609))) (node (node (node (lf 565253) (lf 94561624227845) (lf 565253) (lf 565253)) (node (lf 8707709976289488486564) (lf 131948912164894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 8855473108646722584676) (lf 13758980235) (lf 13758980235)) (node (lf 8389566565) (lf 7010609509406131847194) (lf 8389566565) (lf 8389566565))) (node (node (lf 96216999387275) (lf 1035926879268028468) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550824099) (lf 1026915279751987244) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 140749300326448) (lf 1777753) (lf 1777753)) (node (lf 140754468897004) (lf 118757993971800) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 14563877013) (lf 1135019265209892940) (lf 14563877013) (lf 14563877013)) (node (lf 103916399583387) (lf 1116991671687888948) (lf 103916399583387) (lf 103916399583387)) (node (lf 66527500755045) (lf 1153018271025725452) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522861) (lf 1153030368606601272) (lf 3522861) (lf 3522861))) (node (node (lf 1035923583015338118) (lf 131950456062064) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4094107697) (lf 8486421110491804434490) (lf 4094107697) (lf 4094107697)) (node (lf 16980484269) (lf 846764700808478740) (lf 16980484269) (lf 16980484269)) (lf 3539303))) (node (node (node (lf 79791760605869320014184452) (lf 1026915282100977708) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155303) (lf 1117019159478976542) (lf 105015240155303) (lf 105015240155303)) (node (lf 112713566560397) (lf 1022420478901846028) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 855775199403425830) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 5234933765) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447573) (lf 9150666019036560490540) (lf 103916265447573) (lf 103916265447573)) (node (lf 2105561) (lf 140752723607612) (lf 2105561) (lf 2105561)) (node (lf 3285391) (lf 8560118002699601379364) (lf 3285391) (lf 3285391))) (node (node (lf 4093812749) (lf 138546787237893) (lf 4093812749) (lf 4093812749)) (node (lf 4094124077) (lf 98964502921268) (lf 4094124077) (lf 4094124077)) (node (lf 132506789388489) (lf 1153035863212032012) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440955) (lf 140750239793214) (lf 3440955) (lf 3440955))) (node (node (lf 11879653541) (lf 1080958476085461022) (lf 11879653541) (lf 11879653541)) (node (lf 11953940561512800755716) (lf 9150620990736868098106) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131957436235950) (lf 140747421220884) (lf 131957436235950) (lf 131957436235950)) (lf 3375481))) (node (node (node (lf 7379454317793767374980) (lf 918829990421299246) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 6862999537914772619308) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 124805308432410) (lf 1712209) (lf 1712209)) (node (lf 141303956299993) (lf 972878685319921720) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 801725406134829203) (lf 138546787041285) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 93696104730989123407855654) (lf 1116988373153005614) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876069) (lf 720658413146783756) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 1153024869840420902) (lf 3244303) (lf 3244303))) (node (node (lf 2886000675) (lf 136348502523990) (lf 2886000675) (lf 2886000675)) (node (lf 139100905971885) (lf 1116994970222805046) (lf 139100905971885) (lf 139100905971885)) (node (lf 614443) (lf 855771899660582926) (lf 614443) (lf 614443)) (node (lf 3211591) (lf 140753058463836) (lf 3211591) (lf 3211591))) (node (node (lf 12550774955) (lf 1026919677798285342) (lf 12550774955) (lf 12550774955)) (node (lf 98531217821732469624815622) (lf 112158642454604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141303419347121) (lf 1153012774138593302) (lf 141303419347121) (lf 141303419347121)) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 131948911771653) (lf 1335431) (lf 1335431)) (node (lf 103915728511147) (lf 1116994970222805022) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564270279) (lf 1135039055815114830) (lf 14564270279) (lf 14564270279)) (node (lf 111830139851395718072385586) (lf 846764701211131930) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 774698310208405636) (lf 837768495663366196) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080961229026328720) (lf 8486340038001930223660) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16376332484) (lf 1044959919126413348) (lf 16376332484) (lf 16376332484)) (node (lf 1024123) (lf 972885282389688388) (lf 1024123) (lf 1024123))) (node (node (lf 1677910037) (lf 112159246434380) (lf 1677910037) (lf 1677910037)) (node (lf 136351858458776) (lf 9150611976940543574062) (lf 136351858458776) (lf 136351858458776)) (node (lf 131407277777095) (lf 140748226920460) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178789) (lf 1153035865627951152) (lf 3178789) (lf 3178789))) (node (node (lf 8412526037914533249156) (lf 1117019159478976517) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216672815) (lf 125352782102582) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315693613) (lf 1153030365788028942) (lf 7315693613) (lf 7315693613)) (lf 3318163))) (node (node (node (lf 1613957) (lf 837764097616855084) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488437388) (lf 125351037157406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921869) (lf 1117018060370149476) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712114405) (lf 1153035864151556122) (lf 16712114405) (lf 16712114405))) (node (node (lf 95667109314694) (lf 1116991672560844852) (lf 95667109314694) (lf 95667109314694)) (node (lf 33538930286613) (lf 1026915279752052780) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900403601495359512) (lf 1022421581366280248) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 139104597409980) (lf 17181179996) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 7969822190145161576596) (lf 9060401230) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 855787295844221082) (lf 8486340042399976734772) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66527500755017) (lf 828739303424589836) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309873) (lf 1153025970828460092) (lf 3309873) (lf 3309873))) (node (node (lf 3825541159) (lf 136347898544133) (lf 3825541159) (lf 3825541159)) (node (lf 175926021685296) (lf 918836587021303866) (lf 175926021685296) (lf 175926021685296)) (node (lf 8523751535) (lf 972865490375082004) (lf 8523751535) (lf 8523751535)) (lf 3457387))) (node (node (node (lf 1384583) (lf 1080958477495304236) (lf 1384583) (lf 1384583)) (node (lf 131404458762415) (lf 1135039055815114782) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886822541) (lf 1022418280012775438) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800631) (lf 846773497706807344) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027071633) (lf 125351036895237) (lf 14027071633) (lf 14027071633)) (node (lf 134702322458773) (lf 1135001672554086444) (lf 134702322458773) (lf 134702322458773)) (node (lf 2105505) (lf 140752723689542) (lf 2105505) (lf 2105505)) (node (lf 3514795) (lf 891802892347424804) (lf 3514795) (lf 3514795))) (node (node (lf 1279055281267048460) (lf 8926511182) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 499765) (lf 8855473082258443518004) (lf 499765) (lf 499765)) (node (lf 136905372803273) (lf 1153049057351761932) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375425) (lf 140750642446404) (lf 3375425) (lf 3375425))) (node (node (lf 15637815465) (lf 95661135872030) (lf 15637815465) (lf 15637815465)) (node (lf 15369543875) (lf 9298239979323086733370) (lf 15369543875) (lf 15369543875)) (node (lf 13577312605488510992432) (lf 747685509140365334) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3473785))) (node (node (node (lf 9597722763) (lf 95666437799982) (lf 9597722763) (lf 9597722763)) (node (lf 7583703087) (lf 9150395803058917769260) (lf 7583703087) (lf 7583703087)) (node (lf 12396576851988690042896) (lf 124805711134758) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136905775325369) (lf 855787294031331388) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12147925139) (lf 8926511158) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 837765193437495342) (lf 1515577) (lf 1515577)) (node (lf 107598382910851810972958756) (lf 675616916093714444) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195157) (lf 6936804530807277813808) (lf 3195157) (lf 3195157))) (node (node (lf 12013838499) (lf 8926511190) (lf 12013838499) (lf 12013838499)) (node (lf 138551150149804) (lf 1080976068271767606) (lf 138551150149804) (lf 138551150149804)) (node (lf 1941707) (lf 87970460434446) (lf 1941707) (lf 1941707)) (lf 3457357)) (node (node (lf 11745452171) (lf 98964502642718) (lf 11745452171) (lf 11745452171)) (node (lf 1035937878814244998) (lf 1026932873683042380) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141303419117745) (lf 6936804516513626652694) (lf 141303419117745) (lf 141303419117745)) (lf 3539327))))) (node (node (node (node (node (lf 155659) (lf 3624124421) (lf 155659) (lf 155659)) (node (lf 26941055131685) (lf 125351036895262) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416071) (lf 9298239989218691383372) (lf 5436416071) (lf 5436416071)) (node (lf 9445818464106941382832) (lf 7305766419586253045782) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11476787339) (lf 1035923580733145134) (lf 11476787339) (lf 11476787339)) (node (lf 91882494582086001678942224) (lf 94563234922540) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16174948557) (lf 124807321747518) (lf 16174948557) (lf 16174948557)) (node (lf 136905641107641) (lf 1044938478381236284) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 47832447000599) (lf 1035930177802911802) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655833) (lf 9297996778346138517550) (lf 3825655833) (lf 3825655833)) (node (lf 9003074085041039229124) (lf 747685508469276684) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211543) (lf 7305757426680649449520) (lf 3211543) (lf 3211543))) (node (node (lf 88253503491431971867082756) (lf 1080989263820882020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341883) (lf 131948912164918) (lf 8523341883) (lf 8523341883)) (node (lf 1859787) (lf 1153012773601722382) (lf 1859787) (lf 1859787)) (lf 3490127))) (node (node (node (lf 1335443) (lf 138547391594526) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 1026932871938015262) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564335817) (lf 1117018059967332438) (lf 14564335817) (lf 14564335817)) (node (lf 2023603) (lf 87971265740826) (lf 2023603) (lf 2023603))) (node (node (lf 1171471) (lf 98961818288133) (lf 1171471) (lf 1171471)) (node (lf 3959857203) (lf 918828887218683948) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587159) (lf 1022425978204897318) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020088513050675347516) (lf 108862389321798) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5973155865) (lf 1080976068271767557) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 1135002772065714222) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076870068535266394310) (lf 7305649320498383061004) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227943) (lf 7010609525898806263864) (lf 3227943) (lf 3227943))) (node (node (lf 88858040197222780681601030) (lf 126452763705446) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564858) (lf 131949851967542) (lf 1564858) (lf 1564858)) (node (lf 16980517101) (lf 720658413683654676) (lf 16980517101) (lf 16980517101)) (lf 3457381))) (node (node (node (lf 1171591) (lf 94563234840581) (lf 1171591) (lf 1171591)) (node (lf 34637904994319) (lf 8456421406) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132727140365) (lf 1135033558391292006) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980549813) (lf 846766900637040676) (lf 16980549813) (lf 16980549813))) (node (node (lf 3288473613) (lf 1135006071204577332) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 94566456410156) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711884953) (lf 140752723574840) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544902529086) (lf 6789194542823244169252) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 102264984453258) (lf 126452897726542) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094124085) (lf 918833285802065972) (lf 4094124085) (lf 4094124085)) (node (lf 108807751456828358694338600) (lf 846753701934104588) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424567) (lf 1153040264479834172) (lf 3424567) (lf 3424567))) (node (node (lf 3825606697) (lf 138547525828732) (lf 3825606697) (lf 3825606697)) (node (lf 97322144410151951708749891) (lf 1080966172667199546) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7449927727) (lf 1153018271562596372) (lf 7449927727) (lf 7449927727)) (lf 3457393))) (node (node (node (lf 1646725) (lf 1135001673158066220) (lf 1646725) (lf 1646725)) (node (lf 131404458745999) (lf 783720896786710572) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062962225558880396) (lf 124805308383252) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16645021926) (lf 96767761416240) (lf 16645021926) (lf 16645021926))) (node (node (lf 1812127763) (lf 126452763508790) (lf 1812127763) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 8855247898978539700270) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140751985574048) (lf 720654015100207116) (lf 140751985574048) (lf 140751985574048)) (node (lf 3227913) (lf 6936768496512700645414) (lf 3227913) (lf 3227913))) (node (node (lf 34636696838159) (lf 126450683002885) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094074925) (lf 1080962875072053300) (lf 4094074925) (lf 4094074925)) (node (lf 9150634525732254580904) (lf 7305586271203111387150) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3547567) (lf 8560262136579375169606) (lf 3547567) (lf 3547567))) (node (node (lf 3020251171) (lf 1116988373152940062) (lf 3020251171) (lf 3020251171)) (node (lf 8412634141899923931268) (lf 1117004865827618892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507192074449) (lf 891800697216483350) (lf 132507192074449) (lf 132507192074449)) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159246352414) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 138546787041310) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286981) (lf 1135019264740130892) (lf 5973286981) (lf 5973286981)) (node (lf 958547) (lf 1153030366324899862) (lf 958547) (lf 958547))) (node (node (lf 1155085) (lf 1135002771930857477) (lf 1155085) (lf 1155085)) (node (lf 132503030849705) (lf 1080958476085542956) (lf 132503030849705) (lf 132503030849705)) (node (lf 16174948497) (lf 124809066578008) (lf 16174948497) (lf 16174948497)) (node (lf 136904835801273) (lf 936853186835775550) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84022336846697872777953286) (lf 1135009369605242938) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120639541) (lf 8412634127599762243630) (lf 8120639541) (lf 8120639541)) (node (lf 9003074083391570215076) (lf 855771899526365196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375389) (lf 8560136023695180660784) (lf 3375389) (lf 3375389))) (node (node (lf 125906229436579) (lf 1117018060839911524) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228243487) (lf 131948912230454) (lf 4228243487) (lf 4228243487)) (node (lf 1941613) (lf 1153018271159943182) (lf 1941613) (lf 1941613)) (lf 3342673))) (node (node (node (lf 106501) (lf 9060728862) (lf 106501) (lf 106501)) (node (lf 103915460010125) (lf 1135019264605519902) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 131949851967574) (lf 5302231115) (lf 5302231115)) (node (lf 8389599349) (lf 6936768489915630878746) (lf 8389599349) (lf 8389599349))) (node (node (lf 81604190059559036492267526) (lf 1026919680013271092) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550840499) (lf 9150503889449974857772) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713788950) (lf 1022420481317765168) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304224719085) (lf 114359947460688) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14563877015) (lf 1117004866700378188) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559979) (lf 98961818304564) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076870067985174806694) (lf 747674510131773452) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440941) (lf 1153025970560024632) (lf 3440941) (lf 3440941))) (node (node (lf 783718705347707014) (lf 1135039056553410672) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4228358201) (lf 918836583800078394) (lf 4228358201) (lf 4228358201)) (node (lf 15906676941) (lf 738678309751390228) (lf 15906676941) (lf 15906676941)) (lf 3408231))) (node (node (node (lf 335897) (lf 1026915279751708677) (lf 335897) (lf 335897)) (node (lf 97318524510375) (lf 1135032458745249822) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 1135043453995942008) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023543) (lf 140748495519780) (lf 2023543) (lf 2023543))) (node (node (lf 10805715087) (lf 102263507337270) (lf 10805715087) (lf 10805715087)) (node (lf 103915996995733) (lf 1026915281496997932) (lf 103915996995733) (lf 103915996995733)) (node (lf 1654938) (lf 124807186972732) (lf 1654938) (lf 1654938)) (node (lf 17249018097) (lf 8560081973902582349860) (lf 17249018097) (lf 17249018097))) (node (node (lf 4093861901) (lf 136347495546885) (lf 4093861901) (lf 4093861901)) (node (lf 33539064504365) (lf 98964502855732) (lf 33539064504365) (lf 33539064504365)) (node (lf 136905372803303) (lf 891789698207891468) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309881) (lf 1153030369009254462) (lf 3309881) (lf 3309881))) (node (node (lf 11879653543) (lf 918828887084204062) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 8855464078357723643962) (lf 1613893) (lf 1613893)) (node (lf 16175194343) (lf 1153025968144105492) (lf 16175194343) (lf 16175194343)) (lf 3391859))) (node (node (node (lf 1384601) (lf 810743599498428462) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651726) (lf 9150368781461153497132) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920481182758551566) (lf 1022420479572934678) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13872496543863466164280) (lf 855785095008075832) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10403111059) (lf 131948911968263) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 918829986595913774) (lf 34638441930775) (lf 34638441930775)) (node (lf 1892579) (lf 7231790286609372577804) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 8560118003799113007142) (lf 3195149) (lf 3195149))) (node (node (lf 10551816850382935736334) (lf 131950455947350) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 103916399665325) (lf 918836583665713206) (lf 103916399665325) (lf 103916399665325)) (node (lf 893003) (lf 792721504877281294) (lf 893003) (lf 893003)) (node (lf 3260741) (lf 140751447752784) (lf 3260741) (lf 3260741))) (node (node (lf 3959775267) (lf 837768490630152222) (lf 3959775267) (lf 3959775267)) (node (lf 56630687948871) (lf 1080976068271849548) (lf 56630687948871) (lf 56630687948871)) (node (lf 141303419347177) (lf 1044923084547358742) (lf 141303419347177) (lf 141303419347177)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 125353386082334) (lf 1597573) (lf 1597573)) (node (lf 90673421238057828838834188) (lf 1026922976333217822) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047159881) (lf 1080989262411497550) (lf 7047159881) (lf 7047159881)) (node (lf 974899) (lf 738678310154043418) (lf 974899) (lf 974899))) (node (node (lf 112709673787531) (lf 98959670804485) (lf 112709673787531) (lf 112709673787531)) (node (lf 797232803100295312) (lf 7527109346167288709164) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564237461) (lf 1022413883442593828) (lf 14564237461) (lf 14564237461)) (node (lf 9187586568371679461560) (lf 140750240350270) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10201784454) (lf 112159246368844) (lf 10201784454) (lf 10201784454)) (node (lf 136901614280857) (lf 1026916379263615022) (lf 136901614280857) (lf 136901614280857)) (node (lf 108203214782563847118798886) (lf 972865489838211084) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408159) (lf 1153029268558086192) (lf 3408159) (lf 3408159))) (node (node (lf 125906229502117) (lf 125353252077668) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216705591) (lf 1080989262411497526) (lf 69823216705591) (lf 69823216705591)) (node (lf 7584194605) (lf 7305766415188206534670) (lf 7584194605) (lf 7584194605)) (lf 3227993))) (node (node (node (lf 1155205) (lf 94566925910060) (lf 1155205) (lf 1155205)) (node (lf 8707655931444491223180) (lf 136347495546910) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663171) (lf 1035953267077333092) (lf 1663171) (lf 1663171)) (node (lf 8389566517) (lf 1153024869035114522) (lf 8389566517) (lf 8389566517))) (node (node (lf 783705509597364358) (lf 1080962874132037637) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550824083) (lf 1116987273641574444) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882073) (lf 140752723509296) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609204256956) (lf 1044953871544025176) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12416458905) (lf 112159112544332) (lf 12416458905) (lf 12416458905)) (node (lf 105015911276699) (lf 1135006070465806388) (lf 105015911276699) (lf 105015911276699)) (node (lf 66528037642343) (lf 6936804511016068513804) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 1044936275599786040) (lf 3359023) (lf 3359023))) (node (node (lf 1384489) (lf 1135043453861691397) (lf 1384489) (lf 1384489)) (node (lf 1441185969646010416) (lf 8855355991966666555450) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 15906480301) (lf 855771900063236116) (lf 15906480301) (lf 15906480301)) (lf 3211625))) (node (node (node (lf 1106053) (lf 1035922479140667397) (lf 1106053) (lf 1106053)) (node (lf 97318524477583) (lf 1135033558256893982) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 1044959917515800588) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147447) (lf 91270203277350) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 9060335670) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 9298239971626505338924) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777825) (lf 1044959920871243838) (lf 1777825) (lf 1777825)) (node (lf 3416479) (lf 1153022670682914852) (lf 3416479) (lf 3416479))) (node (node (lf 6241296397) (lf 138547391594574) (lf 6241296397) (lf 6241296397)) (node (lf 68723570860077) (lf 8855464075059188760628) (lf 68723570860077) (lf 68723570860077)) (node (lf 132506789388457) (lf 1153040261258608652) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473723) (lf 1153049060707205182) (lf 3473723) (lf 3473723))) (node (node (lf 12416524453) (lf 1116987273641295902) (lf 12416524453) (lf 12416524453)) (node (lf 13490495683) (lf 9298194943326812946490) (lf 13490495683) (lf 13490495683)) (node (lf 1974385) (lf 1153049057888632852) (lf 1974385) (lf 1974385)) (lf 3408249))) (node (node (node (lf 1138699) (lf 918829990555516974) (lf 1138699) (lf 1138699)) (node (lf 3288719405) (lf 7527082324569524437036) (lf 3288719405) (lf 3288719405)) (node (lf 62127843434573) (lf 1022418280818081818) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303956299961) (lf 101165807927352) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1220629) (lf 138547391594550) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 1135002771930923054) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 57731139018789) (lf 6051207673089068548108) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260687) (lf 7231979452087373643814) (lf 3260687) (lf 3260687))) (node (node (lf 3422871587) (lf 138546787303429) (lf 3422871587) (lf 3422871587)) (node (lf 103916332548268) (lf 102263037575222) (lf 103916332548268) (lf 103916332548268)) (node (lf 109412288176133264657432618) (lf 891800696679612430) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260743)) (node (node (lf 11611234443) (lf 1080962874132037662) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821735768226848774) (lf 8486529206778466173004) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132507057660081) (lf 6936768487716607623190) (lf 132507057660081) (lf 132507057660081)) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 131950455947294) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 1135009369000722462) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012103) (lf 131949851967566) (lf 15638012103) (lf 15638012103)) (node (lf 2023669) (lf 855771900465889306) (lf 2023669) (lf 2023669))) (node (node (lf 918813498284261508) (lf 918833285130780677) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1080961229026295952) (lf 8855274919476792344620) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14497120404) (lf 140752723410980) (lf 14497120404) (lf 14497120404)) (node (lf 1040507) (lf 107762877694020) (lf 1040507) (lf 1040507))) (node (node (lf 3825410071) (lf 1026932871938015237) (lf 3825410071) (lf 3825410071)) (node (lf 1116994424494424216) (lf 1026916381008625710) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 135805324288199) (lf 6493992581253686394892) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227941) (lf 8560262124484747264048) (lf 3227941) (lf 3227941))) (node (node (lf 8412526040113556504708) (lf 1117019160351539302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216672799) (lf 1080990361923141686) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389501005) (lf 1153035863346249742) (lf 8389501005) (lf 8389501005)) (lf 3514795))) (node (node (node (lf 122887) (lf 918828887084204037) (lf 122887) (lf 122887)) (node (lf 1433647) (lf 126450683002910) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1135032458879664228) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 1153040262198132762) (lf 2040053) (lf 2040053))) (node (node (lf 1187857) (lf 1116991671687872519) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 1035922479141011500) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549304248486395928) (lf 1022424879901212728) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1720444884832141422) (lf 140753058922600) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1269787) (lf 125351037091845) (lf 1269787) (lf 1269787)) (node (lf 855787295844155546) (lf 8855274923874838855732) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66528037642341) (lf 8560117989505461846028) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375413) (lf 1153029269363392572) (lf 3375413) (lf 3375413))) (node (node (lf 7046766631) (lf 136348368355448) (lf 7046766631) (lf 7046766631)) (node (lf 175926021652528) (lf 1035930175722340410) (lf 175926021652528) (lf 175926021652528)) (node (lf 7584211023) (lf 87970863087636) (lf 7584211023) (lf 7584211023)) (lf 3285391))) (node (node (node (lf 1646727) (lf 1116987273641295877) (lf 1646727) (lf 1646727)) (node (lf 131403519221903) (lf 131949851967518) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027697860) (lf 1022420479036063758) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7986798679) (lf 855780696961564720) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 125353251864630) (lf 14027202705) (lf 14027202705)) (node (lf 6936804533563976614036) (lf 810743594062610478) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 17248755921) (lf 140752723771472) (lf 17248755921) (lf 17248755921)) (node (lf 3547567) (lf 1153030367264423972) (lf 3547567) (lf 3547567))) (node (node (lf 1279072875734794252) (lf 9060728910) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8389107765) (lf 9150620987438333214772) (lf 8389107765) (lf 8389107765)) (node (lf 136905372803241) (lf 720657313769357326) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408193) (lf 1153049061109858372) (lf 3408193) (lf 3408193))) (node (node (lf 15637881001) (lf 837765192095219742) (lf 15637881001) (lf 15637881001)) (node (lf 13758963909) (lf 1080966173606936634) (lf 13758963909) (lf 13758963909)) (node (lf 111225344864161882050265136) (lf 792721505414152214) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3539321))) (node (node (node (lf 10403029131) (lf 95666572017710) (lf 10403029131) (lf 10403029131)) (node (lf 3288702993) (lf 9297969755648862617644) (lf 3288702993) (lf 3288702993)) (node (lf 101553901283135817486237712) (lf 124806382223408) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303956283625) (lf 891816091050360892) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12147957909) (lf 9060728886) (lf 12147957909) (lf 12147957909)) (node (lf 3825655861) (lf 837765193974366254) (lf 3825655861) (lf 3825655861)) (node (lf 107598678076771388835266596) (lf 1153003977374351372) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227925) (lf 828759094633889840) (lf 3227925) (lf 3227925))) (node (node (lf 11476983971) (lf 9060728918) (lf 11476983971) (lf 11476983971)) (node (lf 1564735) (lf 1117004865827602486) (lf 1564735) (lf 1564735)) (node (lf 1941675) (lf 1044923084010487822) (lf 1941675) (lf 1941675)) (lf 3490125)) (node (node (lf 12550758563) (lf 102258474139678) (lf 12550758563) (lf 12550758563)) (node (lf 126457260597382) (lf 8855473095452583051340) (lf 126457260597382) (lf 126457260597382)) (node (lf 9445818464107210014928) (lf 1153022669743390742) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 94567060045854))))) (node (node (node (node (node (lf 286731) (lf 8925921310) (lf 286731) (lf 286731)) (node (lf 24741897609229) (lf 126450682740766) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973286983) (lf 1080976069211586636) (lf 5973286983) (lf 5973286983)) (node (lf 9445818463007429755056) (lf 855766398747000854) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13624270987) (lf 1080959577006932014) (lf 13624270987) (lf 13624270987)) (node (lf 97318524526761) (lf 94563771793452) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432081) (lf 124807724400708) (lf 14027432081) (lf 14027432081)) (node (lf 141303956185305) (lf 140750106132540) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 47830836371475) (lf 1080966174076698682) (lf 47830836371475) (lf 47830836371475)) (node (lf 8120639543) (lf 837765196658720814) (lf 8120639543) (lf 8120639543)) (node (lf 9003074085041039229092) (lf 792721504743063564) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227927) (lf 7674692308155511570480) (lf 3227927) (lf 3227927))) (node (node (lf 88255274414891845003001860) (lf 1080989262411497479) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 136347495546934) (lf 4228309039) (lf 4228309039)) (node (lf 1859755) (lf 6936768483318561112078) (lf 1859755) (lf 1859755)) (lf 3211601))) (node (node (node (lf 1597587) (lf 138546786844679) (lf 1597587) (lf 1597587)) (node (lf 103915728511117) (lf 1035940071326973982) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638077641) (lf 1080990361923141718) (lf 15638077641) (lf 15638077641)) (node (lf 1859763) (lf 1044923084815794202) (lf 1859763) (lf 1859763))) (node (node (lf 43432789811215) (lf 98964972683316) (lf 43432789811215) (lf 43432789811215)) (node (lf 3959873587) (lf 918828887755554860) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1022435873809694758) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675216444) (lf 1044943975939375174) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10268893333) (lf 1080976069681348684) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 837768490630168628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076870068535266394278) (lf 7969732107153134878732) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260711) (lf 846777891189915704) (lf 3260711) (lf 3260711))) (node (node (lf 88859811120682653817520134) (lf 126452897923174) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819316910) (lf 1135043453861691446) (lf 12819316910) (lf 12819316910)) (node (lf 16175177933) (lf 1153003977911222292) (lf 16175177933) (lf 16175177933)) (lf 3506533))) (node (node (node (lf 1237127) (lf 94566926106668) (lf 1237127) (lf 1237127)) (node (lf 25841409253391) (lf 1035953265466703902) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458639373) (lf 9298276037806919712880) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007269) (lf 855774099891798052) (lf 2007269) (lf 2007269))) (node (node (lf 5435957261) (lf 98964502642693) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593222676) (lf 8855464070661142249516) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16711885001) (lf 1022421581634715708) (lf 16711885001) (lf 16711885001)) (node (lf 141304224751857) (lf 6936768495413189017636) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1812111373) (lf 131948912164869) (lf 1812111373) (lf 1812111373)) (node (lf 4094124077) (lf 9150503893848021368884) (lf 4094124077) (lf 4094124077)) (node (lf 132506789404901) (lf 1153024868095590412) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473719) (lf 140750105575484) (lf 3473719) (lf 3473719))) (node (node (lf 7046832169) (lf 810742494416699422) (lf 7046832169) (lf 7046832169)) (node (lf 13356277955) (lf 1135009369000951866) (lf 13356277955) (lf 13356277955)) (node (lf 8523735119) (lf 6936804515414115024916) (lf 8523735119) (lf 8523735119)) (lf 3482023))) (node (node (node (lf 1253521) (lf 94566926499884) (lf 1253521) (lf 1253521)) (node (lf 7010555477762724118670) (lf 6862972516317008347180) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062963875027648652) (lf 124805308399638) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2039929) (lf 1044931881311469616) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 126452897726518) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 9150395804158429397038) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 827491) (lf 1152999579327774732) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 8560081975002093977638) (lf 3260681) (lf 3260681))) (node (node (lf 1288063580369010710) (lf 126452897726550) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 68723570810925) (lf 9298276004821570879540) (lf 68723570810925) (lf 68723570810925)) (node (lf 9150666052579047833768) (lf 1153003977508569102) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490115) (lf 1153040265150922822) (lf 3490115) (lf 3490115))) (node (node (lf 3959791659) (lf 1135002771930857502) (lf 3959791659) (lf 3959791659)) (node (lf 1630279) (lf 112158642389068) (lf 1630279) (lf 1630279)) (node (lf 132507192074417) (lf 936836693490270230) (lf 132507192074417) (lf 132507192074417)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 5234737157) (lf 1138821) (lf 1138821)) (node (lf 90671650296583557193433100) (lf 8456159262) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028805) (lf 131948912230478) (lf 7047028805) (lf 7047028805)) (node (lf 958515) (lf 1153035863883120662) (lf 958515) (lf 958515))) (node (node (lf 5167521805) (lf 1135002772535476270) (lf 5167521805) (lf 5167521805)) (node (lf 132503030849681) (lf 1116987273641377836) (lf 132503030849681) (lf 132503030849681)) (node (lf 1080978823225868432) (lf 15235022940) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445854497302812360920) (lf 972881983854805054) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 84023517438318590189256710) (lf 1135009369739460666) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120639513) (lf 8486421103894734667822) (lf 8120639513) (lf 8120639513)) (node (lf 1892455) (lf 882793497290637324) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 1153024870511509552) (lf 3391773) (lf 3391773))) (node (node (lf 99517413531813) (lf 1117018059967332359) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 136347495612470) (lf 8523341871) (lf 8523341871)) (node (lf 7584194661) (lf 1153022669206519822) (lf 7584194661) (lf 7584194661)) (lf 3424599))) (node (node (node (lf 172037) (lf 783720902088310828) (lf 172037) (lf 172037)) (node (lf 130304812884109) (lf 112158642372638) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980291) (lf 1135043453861691478) (lf 13758980291) (lf 13758980291)) (node (lf 8121131109) (lf 1153018271965249562) (lf 8121131109) (lf 8121131109))) (node (node (lf 81605370651179753903570950) (lf 1026919677798285319) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12148170915) (lf 9298077842039919706156) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419557713690646) (lf 1022421580829409328) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 141304224719037) (lf 1044949473497514064) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10805780629) (lf 1117004866834595916) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559963) (lf 1026919677798301748) (lf 105016045559963) (lf 105016045559963)) (node (lf 1908841) (lf 6936768482219049484300) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 8560172056890246201400) (lf 3457325) (lf 3457325))) (node (node (lf 8486285992611741450374) (lf 131949851967493) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228358193) (lf 918836584336949306) (lf 4228358193) (lf 4228358193)) (node (lf 15906676909) (lf 792721505279934484) (lf 15906676909) (lf 15906676909)) (lf 3424615))) (node (node (node (lf 598041) (lf 1026915281966759980) (lf 598041) (lf 598041)) (node (lf 105015240155307) (lf 125352782102558) (lf 105015240155307) (lf 105015240155307)) (node (lf 100344827939107644646129676) (lf 124805308317708) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523817079) (lf 828753601639153702) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456911) (lf 112159112134710) (lf 11879456911) (lf 11879456911)) (node (lf 99517816152213) (lf 9150620983040286703660) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389369933) (lf 1044959920737026108) (lf 8389369933) (lf 8389369933)) (node (lf 141304157634800) (lf 1153018272636338212) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 6241345549) (lf 136348368306254) (lf 6241345549) (lf 6241345549)) (node (lf 4094124085) (lf 1080962874132316212) (lf 4094124085) (lf 4094124085)) (node (lf 132506789404873) (lf 1153030365653811212) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359035) (lf 1153035866567475262) (lf 3359035) (lf 3359035))) (node (node (lf 12416524455) (lf 94563771711518) (lf 12416524455) (lf 12416524455)) (node (lf 11953832472922519257092) (lf 1026922978078392378) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175194287) (lf 891794096254402580) (lf 16175194287) (lf 16175194287)) (lf 3424627))) (node (node (node (lf 1646745) (lf 95666437537838) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715618958) (lf 783720901618548780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920481182758518798) (lf 1022421579084578838) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13872496543863466033208) (lf 891813892027105336) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013723795) (lf 136348368306230) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 1026916379263418414) (lf 31339772698647) (lf 31339772698647)) (node (lf 1859779) (lf 8559955859918876213260) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 1153022670817132582) (lf 3244301) (lf 3244301))) (node (node (lf 10805772432) (lf 136347495612421) (lf 10805772432) (lf 10805772432)) (node (lf 139100906021045) (lf 1026922976333217846) (lf 139100906021045) (lf 139100906021045)) (node (lf 892971) (lf 828750301896310798) (lf 892971) (lf 892971)) (node (lf 3342661) (lf 1153049061915164752) (lf 3342661) (lf 3342661))) (node (node (lf 11745468587) (lf 918833285130780702) (lf 11745468587) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 1117004865827684428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057856721) (lf 140748227002390) (lf 132507057856721) (lf 132507057856721)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 126450682544133) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307602444) (lf 1035930175722176542) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490512069) (lf 1080990361923141710) (lf 13490512069) (lf 13490512069)) (node (lf 811059) (lf 792721505682587674) (lf 811059) (lf 811059))) (node (node (lf 112711552835723) (lf 98964972421172) (lf 112711552835723) (lf 112711552835723)) (node (lf 1080961229026328744) (lf 837764094462738476) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16443449493) (lf 1022418281489170468) (lf 16443449493) (lf 16443449493)) (node (lf 9445854497302006923448) (lf 891820489096872004) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10134634630) (lf 112155958018053) (lf 10134634630) (lf 10134634630)) (node (lf 101716906541208) (lf 1026916379263680558) (lf 101716906541208) (lf 101716906541208)) (node (lf 108203214782563297027211302) (lf 87970326216716) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490079) (lf 7969885249331675054128) (lf 3490079) (lf 3490079))) (node (node (lf 6641602578041397330052) (lf 125353386295396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705583) (lf 1117018059967332406) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389501029) (lf 1153025967741452302) (lf 8389501029) (lf 8389501029)) (lf 3277145))) (node (node (node (lf 1220741) (lf 94561624227847) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488486540) (lf 138546787237918) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663115) (lf 9150666049822886068324) (lf 1663115) (lf 1663115)) (node (lf 7852564533) (lf 1153025968546758682) (lf 7852564533) (lf 7852564533))) (node (node (lf 79174434898054) (lf 1080962875541815348) (lf 79174434898054) (lf 79174434898054)) (node (lf 1482805) (lf 1135001672419491884) (lf 1482805) (lf 1482805)) (node (lf 1549287205854838808) (lf 1022420481854636088) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 140754468896956) (lf 140751985180760) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 14563942553) (lf 112159246762060) (lf 14563942553) (lf 14563942553)) (node (lf 105015911211163) (lf 98964502659124) (lf 105015911211163) (lf 105015911211163)) (node (lf 62129454243913) (lf 7010591487311040937996) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440943) (lf 140749837140024) (lf 3440943) (lf 3440943))) (node (node (lf 2751782949) (lf 1135043454465704056) (lf 2751782949) (lf 2751782949)) (node (lf 1441185969646010416) (lf 9150503897146556252218) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1957999) (lf 891800697082265620) (lf 1957999) (lf 1957999)) (lf 3359083))) (node (node (node (lf 1187975) (lf 1035922481221517356) (lf 1187975) (lf 1187975)) (node (lf 131403519221927) (lf 126452293746718) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 140752723214348) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800679) (lf 140748629737510) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 8926183478) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025317) (lf 1080958477025542188) (lf 134702591025317) (lf 134702591025317)) (node (lf 2105553) (lf 140752723623998) (lf 2105553) (lf 2105553)) (node (lf 3449251) (lf 1153024869706203172) (lf 3449251) (lf 3449251))) (node (node (lf 6241624085) (lf 138547525812302) (lf 6241624085) (lf 6241624085)) (node (lf 8389107771) (lf 9150611980239078457396) (lf 8389107771) (lf 8389107771)) (node (lf 136904835899593) (lf 1044912086343974924) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522875) (lf 8560226106682844512324) (lf 3522875) (lf 3522875))) (node (node (lf 15637749925) (lf 1135001672419213342) (lf 15637749925) (lf 15637749925)) (node (lf 13758931139) (lf 1035930177333149754) (lf 13758931139) (lf 13758931139)) (node (lf 62129454063665) (lf 720660612841160726) (lf 62129454063665) (lf 62129454063665)) (lf 3424633))) (node (node (node (lf 1006739467) (lf 95666437734446) (lf 1006739467) (lf 1006739467)) (node (lf 3288719401) (lf 8412526040109193527340) (lf 3288719401) (lf 3288719401)) (node (lf 44535523155985) (lf 1044959918455324698) (lf 44535523155985) (lf 44535523155985)) (node (lf 136905775456473) (lf 1044936279357980728) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10182836929063844724740) (lf 138547525812278) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407757334) (lf 95665967775790) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 107598678076773038304280644) (lf 6936651388628737638412) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326223) (lf 1153025969352065062) (lf 3326223) (lf 3326223))) (node (node (lf 11208532131) (lf 138547391594582) (lf 11208532131) (lf 11208532131)) (node (lf 138551150198964) (lf 112155958018102) (lf 138551150198964) (lf 138551150198964)) (node (lf 1958125) (lf 936836692953399310) (lf 1958125) (lf 1958125)) (lf 3342663)) (node (node (lf 11745452195) (lf 1116991671687872542) (lf 11745452195) (lf 11745452195)) (node (lf 109964519030918) (lf 8855464088253328293964) (lf 109964519030918) (lf 109964519030918)) (node (lf 141303419314353) (lf 7969786155846221561878) (lf 141303419314353) (lf 141303419314353)) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 136347495153669) (lf 1204363) (lf 1204363)) (node (lf 103915460059277) (lf 102263037575198) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399365) (lf 1135043453861691470) (lf 14027399365) (lf 14027399365)) (node (lf 2007267) (lf 891800697484918810) (lf 2007267) (lf 2007267))) (node (node (lf 7527046280383705464964) (lf 918833288956182580) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080961228892078224) (lf 9150422824656682041388) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16376332436) (lf 1022418281623388198) (lf 16376332436) (lf 16376332436)) (node (lf 1007675) (lf 140750643003460) (lf 1007675) (lf 1007675))) (node (node (lf 5972893719) (lf 1026932874152804428) (lf 5972893719) (lf 5972893719)) (node (lf 136351858360472) (lf 1035923580263383086) (lf 136351858360472) (lf 136351858360472)) (node (lf 135805324288167) (lf 6789140486433576091660) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260709) (lf 1153040263674527792) (lf 3260709) (lf 3260709))) (node (node (lf 8412526040113757855876) (lf 1135033558256893957) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216607263) (lf 126452293746742) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389500973) (lf 1153040261392826382) (lf 8389500973) (lf 8389500973)) (lf 3375461))) (node (node (node (lf 188423) (lf 918828890909671468) (lf 188423) (lf 188423)) (node (lf 26941189349391) (lf 131948912230430) (lf 26941189349391) (lf 26941189349391)) (node (lf 51132727140421) (lf 9298240003512342544486) (lf 51132727140421) (lf 51132727140421)) (node (lf 16712114357) (lf 140747823874074) (lf 16712114357) (lf 16712114357))) (node (node (lf 1140973581) (lf 1116991672695062580) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 1080958476085805100) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777865) (lf 1022425979412856888) (lf 1777865) (lf 1777865)) (node (lf 14093884496544902529086) (lf 6789149506826970382372) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3959676955) (lf 125353251864654) (lf 3959676955) (lf 3959676955)) (node (lf 846779546229620890) (lf 9150422829054728552500) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66527500738601) (lf 1153022669072302092) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424565) (lf 891816086486958140) (lf 3424565) (lf 3424565))) (node (node (lf 3288670245) (lf 136348502573176) (lf 3288670245) (lf 3288670245)) (node (lf 175925887434800) (lf 1135009369000886330) (lf 175925887434800) (lf 175925887434800)) (node (lf 7584210991) (lf 1044923084413141012) (lf 7584210991) (lf 7584210991)) (lf 3375473))) (node (node (node (lf 1187973) (lf 1116987274514333740) (lf 1187973) (lf 1187973)) (node (lf 105015105904783) (lf 1135043453861691422) (lf 105015105904783) (lf 105015105904783)) (node (lf 936861435992506508) (lf 1022421578547707918) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986798647) (lf 891809493980594224) (lf 7986798647) (lf 7986798647))) (node (node (lf 7674638256168252850316) (lf 125351036895239) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424759972) (lf 6862999539014284247086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564335777) (lf 127558583386204) (lf 14564335777) (lf 14564335777)) (node (lf 3383707) (lf 140748494962724) (lf 3383707) (lf 3383707))) (node (node (lf 17044242358287) (lf 125351037157381) (lf 17044242358287) (lf 17044242358287)) (node (lf 499757) (lf 1035926878798266420) (lf 499757) (lf 499757)) (node (lf 9150666052579048063176) (lf 1153002877996924942) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440961) (lf 7969930297422576746566) (lf 3440961) (lf 3440961))) (node (node (lf 8560118009301034123428) (lf 918829986595848222) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125907840344261) (lf 1116994970625966138) (lf 125907840344261) (lf 125907840344261)) (node (lf 13577312605488510795824) (lf 828750302433181718) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3187075))) (node (node (node (lf 11476770955) (lf 1026916381478387758) (lf 11476770955) (lf 11476770955)) (node (lf 7583703085) (lf 810742499382820908) (lf 7583703085) (lf 7583703085)) (node (lf 12396716465226405969936) (lf 124806919094328) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303956283577) (lf 936852087324147772) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 810731505810817156) (lf 918836587491065914) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772813353) (lf 8412553062806469427246) (lf 31339772813353) (lf 31339772813353)) (node (lf 130307766132933) (lf 720660612170072076) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277077) (lf 8560118009296671146032) (lf 3277077) (lf 3277077))) (node (node (lf 8338730055520019054755) (lf 1035953265466703877) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228341815) (lf 1135019264605519926) (lf 4228341815) (lf 4228341815)) (node (lf 1958115) (lf 140748226936846) (lf 1958115) (lf 1958115)) (lf 3408207)) (node (node (lf 12550758539) (lf 112155286749214) (lf 12550758539) (lf 12550758539)) (node (lf 126457193447558) (lf 9150621000632472748108) (lf 126457193447558) (lf 126457193447558)) (node (lf 9445818464107210014896) (lf 7010609507207108591638) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 95666571690014))))) (node (node (node (node (node (lf 548875) (lf 9060139038) (lf 548875) (lf 548875)) (node (lf 33538393350181) (lf 131948911968286) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028807) (lf 9298276018015710412876) (lf 7047028807) (lf 7047028807)) (node (lf 974965) (lf 1153025968278323222) (lf 974965) (lf 974965))) (node (node (lf 11476885643) (lf 1116988373152940037) (lf 11476885643) (lf 11476885643)) (node (lf 97318524526737) (lf 1026915279751790636) (lf 97318524526737) (lf 97318524526737)) (node (lf 132505178579089) (lf 124807858618438) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303956185273) (lf 882809991307231294) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 47832446984211) (lf 1116994970222804997) (lf 47832446984211) (lf 47832446984211)) (node (lf 66524279136297) (lf 918829986730311726) (lf 66524279136297) (lf 66524279136297)) (node (lf 8707908163813707907236) (lf 828750301762093068) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277079) (lf 7969840213335401267248) (lf 3277079) (lf 3277079))) (node (node (lf 99517413499043) (lf 1080989263955099748) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228309023) (lf 138546787237942) (lf 4228309023) (lf 4228309023)) (node (lf 1663147) (lf 7674638246268285353998) (lf 1663147) (lf 1663147)) (lf 3244369))) (node (node (node (lf 1597603) (lf 138547525812254) (lf 1597603) (lf 1597603)) (node (lf 130304812916909) (lf 1080976068271767582) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638143177) (lf 1117024657037197398) (lf 15638143177) (lf 15638143177)) (node (lf 135256306630834) (lf 140748227035162) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 43432789794827) (lf 98965106901044) (lf 43432789794827) (lf 43432789794827)) (node (lf 3959840803) (lf 8412634126500250615852) (lf 3959840803) (lf 3959840803)) (node (lf 65426915254295) (lf 140752723427366) (lf 65426915254295) (lf 65426915254295)) (node (lf 14020088513050138345532) (lf 140750777221190) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10805780631) (lf 1080976069815566412) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550600218) (lf 918833285130797108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8781695141208057757862) (lf 738667310877016076) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309863) (lf 8560136028093227171896) (lf 3309863) (lf 3309863))) (node (node (lf 127005338443943) (lf 1135039055815114757) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564846) (lf 136347898544182) (lf 1564846) (lf 1564846)) (node (lf 16175177901) (lf 720660612706942996) (lf 16175177901) (lf 16175177901)) (lf 3539301))) (node (node (node (lf 1368199) (lf 94566926172204) (lf 1368199) (lf 1368199)) (node (lf 91277957943850287122169894) (lf 1080989262411497502) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947140) (lf 1117024657439916144) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547829) (lf 891802896910827556) (lf 16443547829) (lf 16443547829))) (node (node (lf 5436219409) (lf 98964973010996) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 9150611975841031946284) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711884953) (lf 1022425979681292348) (lf 16711884953) (lf 16711884953)) (node (lf 17249050873) (lf 7010555471708161441828) (lf 17249050873) (lf 17249050873))) (node (node (lf 4093861909) (lf 131950321729614) (lf 4093861909) (lf 4093861909)) (node (lf 499771) (lf 918833288486420532) (lf 499771) (lf 499771)) (node (lf 136904835916005) (lf 1153025967607234572) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522871) (lf 1153049060572987452) (lf 3522871) (lf 3522871))) (node (node (lf 7046897705) (lf 94561624227870) (lf 7046897705) (lf 7046897705)) (node (lf 13624729795) (lf 102263037804602) (lf 13624729795) (lf 13624729795)) (node (lf 8523735087) (lf 1153022669609173012) (lf 8523735087) (lf 8523735087)) (lf 3506545))) (node (node (node (lf 1384593) (lf 94567060717612) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651750) (lf 7527055302971760164908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 1022408384944848918) (lf 44535523106831) (lf 44535523106831)) (node (lf 66527500640313) (lf 140749300826160) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403094675) (lf 131948911968261) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 810743598894448686) (lf 31339772796967) (lf 31339772796967)) (node (lf 843875) (lf 720657313635139596) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 1153018272770555942) (lf 3293449) (lf 3293449))) (node (node (lf 1288063580369010702) (lf 131948912230405) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 8389107765) (lf 1116991672091082804) (lf 8389107765) (lf 8389107765)) (node (lf 9150666052578913616040) (lf 720660612304289806) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178821) (lf 140750776664134) (lf 3178821) (lf 3178821))) (node (node (lf 3020251147) (lf 95665967710238) (lf 3020251147) (lf 3020251147)) (node (lf 47834058006599) (lf 1026932871938097228) (lf 47834058006599) (lf 47834058006599)) (node (lf 141303419363505) (lf 972865490509299734) (lf 141303419363505) (lf 141303419363505)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 9060335646) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 918836583665713182) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973352521) (lf 136347495612494) (lf 5973352521) (lf 5973352521)) (node (lf 974947) (lf 140747555438614) (lf 974947) (lf 974947))) (node (node (lf 5167751181) (lf 95666438127662) (lf 5167751181) (lf 5167751181)) (node (lf 132503030833321) (lf 1135001672419295276) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839151171) (lf 127558583844968) (lf 5839151171) (lf 5839151171)) (node (lf 9445854497302812360888) (lf 104464342810686) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84023517546404981246148614) (lf 102263507894330) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94300641405253634983526424) (lf 9150503890549486485550) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 57731273252903) (lf 891800696545394700) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473693) (lf 7231979457584931782704) (lf 3473693) (lf 3473693))) (node (node (lf 125905692598437) (lf 1135032458745249797) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341855) (lf 138546787303478) (lf 8523341855) (lf 8523341855)) (node (lf 8389533805) (lf 7010609502809062080526) (lf 8389533805) (lf 8389533805)) (lf 3178841))) (node (node (node (lf 303109) (lf 810742499852582956) (lf 303109) (lf 303109)) (node (lf 6936768500368374268044) (lf 125351037091870) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679563) (lf 136347898544214) (lf 1679563) (lf 1679563)) (node (lf 8121131061) (lf 1153022670011826202) (lf 8121131061) (lf 8121131061))) (node (node (lf 81605370723237347941498886) (lf 1035926877187244037) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 918828890439909420) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419007622332438) (lf 1044959919931719728) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304224653501) (lf 140751448309840) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12416393365) (lf 1135019264605519877) (lf 12416393365) (lf 12416393365)) (node (lf 103916399648923) (lf 1080962874132054068) (lf 103916399648923) (lf 103916399648923)) (node (lf 62129454243941) (lf 8560081960708442816524) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506477) (lf 1153029269094957112) (lf 3506477) (lf 3506477))) (node (node (lf 1035920284480454790) (lf 131950321844336) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4228325425) (lf 8412634134196832010298) (lf 4228325425) (lf 4228325425)) (node (lf 16980484301) (lf 828750302298963988) (lf 16980484301) (lf 16980484301)) (lf 3457383))) (node (node (node (lf 598057) (lf 1026915279751708679) (lf 598057) (lf 598057)) (node (lf 97318524510351) (lf 1080990361923141662) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082829) (lf 1022418279878557708) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147495) (lf 846768000148668454) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940559) (lf 112159246352438) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447589) (lf 1035922480751755308) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777873) (lf 140750105632828) (lf 1777873) (lf 1777873)) (node (lf 3162371) (lf 6936804524210208047140) (lf 3162371) (lf 3162371))) (node (node (lf 6241624091) (lf 136348502523982) (lf 6241624091) (lf 6241624091)) (node (lf 68723570860085) (lf 1116991671688151092) (lf 68723570860085) (lf 68723570860085)) (node (lf 136905372803301) (lf 8560226075896518934540) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 1153040264614051902) (lf 3391803) (lf 3391803))) (node (node (lf 15637749927) (lf 1026915279751708702) (lf 15637749927) (lf 15637749927)) (node (lf 11953940559313576148996) (lf 8855473085556978401338) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911023) (lf 1153035863748902932) (lf 16040911023) (lf 16040911023)) (lf 3252619))) (node (node (node (lf 1646761) (lf 837765197128482862) (lf 1646761) (lf 1646761)) (node (lf 8781505959233624260750) (lf 810742494550982700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920480632667160590) (lf 140752723296278) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 141303956300009) (lf 936849888300892216) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12013756563) (lf 136348502523958) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1080959575597170734) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859747) (lf 1153002877862707212) (lf 1859747) (lf 1859747)) (node (lf 3162383) (lf 7010609516003201613862) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 136348368306262) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021037) (lf 1080966172666970166) (lf 139100906021037) (lf 139100906021037)) (node (lf 909355) (lf 846764700405825550) (lf 909355) (lf 909355)) (node (lf 3162439) (lf 140751984623704) (lf 3162439) (lf 3162439))) (node (node (lf 11611234467) (lf 98961818288158) (lf 11611234467) (lf 11611234467)) (node (lf 98531217785703672605851654) (lf 1135019264605601868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507057856689) (lf 7305658333195195957270) (lf 132507057856689) (lf 132507057856689)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 126452897726494) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 1080966172666970142) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399367) (lf 1117024657037197390) (lf 14027399367) (lf 14027399367)) (node (lf 679987) (lf 828750302701617178) (lf 679987) (lf 679987))) (node (node (lf 112711552868493) (lf 98959670804487) (lf 112711552868493) (lf 112711552868493)) (node (lf 8855234388183685070992) (lf 8412553061706957799468) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443285653) (lf 1022420480512458788) (lf 16443285653) (lf 16443285653)) (node (lf 9445854496202495295672) (lf 936856485370658884) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1253401) (lf 112159112216652) (lf 1253401) (lf 1253401)) (node (lf 136351858458792) (lf 8486529190285791756334) (lf 136351858458792) (lf 136351858458792)) (node (lf 135805726957799) (lf 1044923083876270092) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522847) (lf 1153030368069730352) (lf 3522847) (lf 3522847))) (node (node (lf 8412490009117514285188) (lf 1080990361923141637) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705567) (lf 1135032458745249846) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315693645) (lf 1153029266276384782) (lf 7315693645) (lf 7315693645)) (lf 3342681))) (node (node (node (lf 1351813) (lf 94567060127788) (lf 1351813) (lf 1351813)) (node (lf 8707709974640019669132) (lf 8456355870) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1080989263351119972) (lf 1679437) (lf 1679437)) (node (lf 16980582645) (lf 1153030366593335322) (lf 16980582645) (lf 16980582645))) (node (node (lf 95667176464518) (lf 1116991671687872517) (lf 95667176464518) (lf 95667176464518)) (node (lf 31339638579237) (lf 94566456344620) (lf 31339638579237) (lf 31339638579237)) (node (lf 12691900403601495359512) (lf 855785090914435128) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 140754468831420) (lf 127554087092316) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 14564139161) (lf 5772001285) (lf 14564139161) (lf 14564139161)) (node (lf 855787295844221098) (lf 7527109350565335220276) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 62129454243881) (lf 7674674273965792755724) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457327) (lf 1153049060304551992) (lf 3457327) (lf 3457327))) (node (node (lf 3288670247) (lf 1135043454599921784) (lf 3288670247) (lf 3288670247)) (node (lf 175926021685304) (lf 9298077849736501100602) (lf 175926021685304) (lf 175926021685304)) (node (lf 7584211047) (lf 936836693356052500) (lf 7584211047) (lf 7584211047)) (lf 3391851))) (node (node (node (lf 1253511) (lf 1080958476085460997) (lf 1253511) (lf 1253511)) (node (lf 105015240155279) (lf 1117024657037197342) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 124805308334094) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523800663) (lf 828759099197292592) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879587985) (lf 9060401206) (lf 11879587985) (lf 11879587985)) (node (lf 103915996881045) (lf 1116987274044571692) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712289) (lf 140752723673156) (lf 1712289) (lf 1712289)) (node (lf 3482023) (lf 1153025969217847332) (lf 3482023) (lf 3482023))) (node (node (lf 6241624077) (lf 8456355845) (lf 6241624077) (lf 6241624077)) (node (lf 4094074925) (lf 1026919679543509044) (lf 4094074925) (lf 4094074925)) (node (lf 136904835899561) (lf 140746884349964) (lf 136904835899561) (lf 136904835899561)) (node (lf 3350935) (lf 1153035866970128452) (lf 3350935) (lf 3350935))) (node (node (lf 12416589993) (lf 94566456066078) (lf 12416589993) (lf 12416589993)) (node (lf 125907840311491) (lf 9150666026733141884986) (lf 125907840311491) (lf 125907840311491)) (node (lf 13577312605488510992464) (lf 1153006177068728342) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3449251))) (node (node (node (lf 1812045835) (lf 95666571952174) (lf 1812045835) (lf 1812045835)) (node (lf 3288719377) (lf 8855247897879028072492) (lf 3288719377) (lf 3288719377)) (node (lf 62127843434513) (lf 124805576917028) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905775456441) (lf 140749837697080) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268876947) (lf 8456159237) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730988573316399126) (lf 7527109347266800336942) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 107598678076773038304280612) (lf 7305586270103599759372) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178773) (lf 1153029267886997542) (lf 3178773) (lf 3178773))) (node (node (lf 11476967587) (lf 138547525812310) (lf 11476967587) (lf 11476967587)) (node (lf 138551150198956) (lf 1026932871938015286) (lf 138551150198956) (lf 138551150198956)) (node (lf 1941731) (lf 972865489972428814) (lf 1941731) (lf 1941731)) (lf 3375437)) (node (node (lf 12550791339) (lf 1135006070465789982) (lf 12550791339) (lf 12550791339)) (node (lf 1035937878814244998) (lf 9150611993433217990732) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789224625) (lf 1153018271696814102) (lf 132506789224625) (lf 132506789224625)) (lf 3506559)))) (node (node (node (node (lf 1335435) (lf 136348502523934) (lf 1335435) (lf 1335435)) (node (lf 103915728511141) (lf 112155421147166) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270277) (lf 136347898544206) (lf 14564270277) (lf 14564270277)) (node (lf 2007219) (lf 936836693758705690) (lf 2007219) (lf 2007219))) (node (node (lf 918828891447050372) (lf 98961281417221) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 9297996777246626889772) (lf 1466419) (lf 1466419)) (node (lf 134154915709076) (lf 1022420480646676518) (lf 134154915709076) (lf 134154915709076)) (node (lf 2072701) (lf 936857584882286662) (lf 2072701) (lf 2072701))) (node (node (lf 3825410069) (lf 1035940071326973957) (lf 3825410069) (lf 3825410069)) (node (lf 1116994424494424216) (lf 1080959576537169966) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 128108608413863) (lf 6936714439023520940044) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 140749300269104) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 1135033558861054054) (lf 1368103) (lf 1368103)) (node (lf 12819316910) (lf 1117024657037197366) (lf 12819316910) (lf 12819316910)) (node (lf 7315497005) (lf 140747018567694) (lf 7315497005) (lf 7315497005)) (lf 3391845))) (node (node (node (lf 319495) (lf 918828887084204039) (lf 319495) (lf 319495)) (node (lf 34637904994343) (lf 136347495612446) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388872717) (lf 1080990362862747750) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980549861) (lf 792723705108496420) (lf 16980549861) (lf 16980549861))) (node (node (lf 3288473615) (lf 1135006070465789957) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 1116987273641639980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2040025) (lf 1022431476971077688) (lf 2040025) (lf 2040025)) (node (lf 1720444884832141374) (lf 7010510435711887654948) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12550627475) (lf 125353386082382) (lf 12550627475) (lf 12550627475)) (node (lf 855786745484361882) (lf 9297996781644673400884) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66528037642313) (lf 7305757406889440149516) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473717) (lf 1153030368875036732) (lf 3473717) (lf 3473717))) (node (node (lf 3825541157) (lf 138546921832453) (lf 3825541157) (lf 3825541157)) (node (lf 1597507) (lf 102263037739066) (lf 1597507) (lf 1597507)) (node (lf 8523735143) (lf 140748226986004) (lf 8523735143) (lf 8523735143)) (lf 3408241))) (node (node (node (lf 1253509) (lf 1135001672419213317) (lf 1253509) (lf 1253509)) (node (lf 105015105872015) (lf 136347898544158) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707800064226900869260) (lf 1044959917650018318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986667575) (lf 936845490254381104) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 125353386082358) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 7527082325669036064814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 17248755873) (lf 17181728860) (lf 17248755873) (lf 17248755873)) (node (lf 3178761) (lf 1153049058962374692) (lf 3178761) (lf 3178761))) (node (node (lf 34636696870935) (lf 125353251864662) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107757) (lf 9150666023434607001652) (lf 8389107757) (lf 8389107757)) (node (lf 9150666052579048063144) (lf 720658413281001486) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473729) (lf 8560226107782356140102) (lf 3473729) (lf 3473729))) (node (node (lf 1400875) (lf 1026916379263352862) (lf 1400875) (lf 1400875)) (node (lf 15369576645) (lf 1135009369135480890) (lf 15369576645) (lf 15369576645)) (node (lf 13577312604388730732592) (lf 846764700942696470) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3219847))) (node (node (node (lf 13624254603) (lf 1026916381612605486) (lf 13624254603) (lf 13624254603)) (node (lf 7583703081) (lf 837764092583657516) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 103364831240252) (lf 14027432137) (lf 14027432137)) (node (lf 136905641238745) (lf 972880884343177276) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1237015) (lf 102263641784378) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 8855274920576303972398) (lf 66524279136309) (lf 66524279136309)) (node (lf 134705812644005) (lf 1153006176397639692) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326229) (lf 1153022671488221232) (lf 3326229) (lf 3326229))) (node (node (lf 1351717) (lf 1035953267547095140) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 112158642372662) (lf 4228341807) (lf 4228341807)) (node (lf 1958091) (lf 1153011674090078222) (lf 1958091) (lf 1958091)) (lf 3440975)) (node (node (lf 6862972516324592599178) (lf 5234933790) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 1035940072937799756) (lf 1646665) (lf 1646665)) (node (lf 8892402629997261095088) (lf 7305757412386998288406) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 98959536406533))))))
set_option maxRecDepth 524288 in
private def p29727 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x417c0b5858b02ca2d9434d85b30b4a29e45af835f0b7240cc80f901c8c23033405a416b8c220d040b586d902ca2d9434d88bd206e1fb436e87e121292b962c184ca917b17145a446d982ca2d9483084ca8dab09c41dc42f782120bda369c3eb0a2105ae30883410da605945b2816b15ca07dc34d88bd117213240a0813f20762d245a784cd0b12171432b8b450b9a173c5af8b5b0b1e423c27383eb0fda1fcc36e86d50fc21eb435185110c5218c42968b5507c2140a369c611068205945b2816b15ca07dc34d88bd117213240a0813f20762d3c2c486570b9a2d7c2c79051211d184684b816516ca18445a284cd0db227d4598839b1c0918460b28b6502d62b940fb869b117a22e436c83370c3e189415882b3208a2cc42c485cd0b9e2d7c5ad8611053e196484784e70fe21b4c3e586190c622d54811c3e108b6133c24c461182ca2d942c7869b0c16184484787ed0dba1f841b086a28db304ec34d837b13ea2cc483587f70db21c547cd8b4e8dcb187c158849907aa00a20b2c9f5071e427c5af81650b6229e41ae86e482cb1a6c84f8b5f0b7240743fb86d90e2a0e3c811816b15ca07dc35c861f067a04ec0b28b3102122d3a84fd02302d62b942e685a303ee1ae430e861f0b12132419e502386820dbc53c89f5071e1b9436b8b5e8dcb1a6c2dc827d0ec2407236bc5a30d92403a368cb310dba1fb483546c18abe09de0eb831e84eb1fbc3ac416b8d821fdc36c87150fea1b5c3c087ed0dba1d640b5834113ea408c2e388bb116e2d245a780a92112059c0b483b9076e04ec080827504ee0c3c3a486d10dca01441f3846f0852132a360d0230b8e41da0b5d0230b8e1a6c84b86c102d62d3a360c7150db21fdc3604e05969e27d445e8b3120ce0424702416b969205ac598509d86be426e13983b8a13310840385097917a22e482350958d4e166c7d18b44a08f1edc19e84cb0562411a849d00500a11ede2c384ca8efb1edc3f2877c8e971e643a550918dba1ca2847c5b90d7542363dc8572a11717341335089821202a40b450878d32195c35f50858da61f8a841c4730bb94206318907f8dba1f84351507d83ee162283dc3e108b5416e82d878ca0f3187c24e50778d361b0283ac1fd02820cf2839d06b166141c62e286c0a0df0ee4836c7e30fca1d6a835c6590d7d41a61cd8b30a0cf03ac08a50658b72418e32c86baa03b407436042998c82127214ac29900ce0a52830c42f20bf13345a250258d4e1a841af863114f240945aa505d8b8e1a6c32c83990d79416e3eb87f2a0b3407c82bc69b0caa41562df86bca0a7139c28a5051a03e1a9a827c1cf03921412826c4eb09de06b2825c6dd0f6a15ca823c2b3086a411a824c089027e411e2198028a08b10c42168028a0870dbc2d88230a083094414d503f84fa176281ed01b0fe540ee27684ef005140ce2d785ab16ca40cc5aa50398cae1aea3bcc7c50ef140de80a86baa06b16bc35b50338c621a8a818c7e30fca1efa817cf7b0f793fb62d98feca05b16e4815c69b0d7940a6274863f0b521412813c1f704d5409627485ad1fd9408e1cc8b30a0430e4c598501fa01a1fb280ec3891661406e3eb87aca03307a41234319863215ca80bc3eb0a29405632c8b30a0270a94191416b827627d4054810902d540465b386bb8d361aea807c6410d6140363f787e08e6f1f1439b500b8e6e1f143fa50098356173c0d75007808e06ac2e78fc0a00b1eec3725003878a0fda172c037039205d40cc42db85b6187c17250018ce60c7204cc033044a02627ffc0e90c4d3ff615583369ff7136426b86009ff33fe475084031d513ab67568eb308223aa2756c413081e3ab27fcc405081e3a7a7fbc035025e01c27fac175032d3fce32482de9fdf01247f74e9786a63e3274ace950806100474b4e959d3e102474a4ff1990e100c6444fef878e0fd27f6c1f10b113f560f68fd49fb3011c7ec4feb808e07340384fe981ce03f27f3c143066a3f9626485889fc7039c09780fc9fc33f0c04d8fdf83da16cc7eec42f0b113f6e26c8d3c9fb306bc01383f89faf04cc0b64fd58b9e09a27e9c049083601c27e8cebb0baa3aba7e7c22505393f361158fc29f970c7418a863d05c53f267e1809b0b6608c27e3c32d02853f16068816c9f8700cc04c4fbf808e3efa7e0c1c9008e05d40d74fbf835e0044038476f8fba1dba7dec47f00e11c4e3a787e50e253eee2d4863f0d653ee634d865907361b0a7dbc42500e13ec634d83971f623e827dac43307ed3ece3f7874c9f633e4435e4faf8856112a7d6c19304653e2627286350b323e227d5c2fb076d3ea615582e29f4f13a42814fa58af61ae27d1c42f09953e8634d8397027a0d440f283268ec31fe41dc86db8db61d827cfc41f0d193e7615586269f3704240b24f9983263e5e27483e10a153e56319859d06ca1a8a7c9c69b1f253e3634d8f8d0dba1f847c2874f0da61fc47c9c6bf0d82181c2b486a29f0b0c943068f849f231fc47c7c7e50e9d3e3634d874d0fda0c9430986be9f170a8c1914f89830213ea7c3c30b076d3e16193856d0d450c663f287b6862f0c6403583169f0718ac2cd86a29f0318bc185866c9eff09cc2e3838d076a1af47bec7591ef71fbc3f64f798b3a0da43534f778c821ae27bac35d011e34227b9c3c707f9157e032806b053915762ae806f0abd) (ReplayFast.packedGroup 6 0x18400881ab006e00e447c888f1326268c1d0890f070a13942e1865d03423bcc75f834903d213cc80b90ad0a250ece0298061002206ac82c8275806a00dc47c888f118e268c1c2863d0556170c0d082e305c20d041b582f910ca07841398247076609d4399507f849a00e48628053002201840d5905920fe4336319835b219a0d6c3198699071a171c864865905f61af4867cf7d076d433643e886d11061654865c3890a29432646d88e30b2a145283fc05300c200440d590590072431475ec05f056a018418a8053002206ac47c888f13261ec64d1838505420bec27285c30cba068475e82f10a5a1d1c28987630f611a9634c86a49f1707a47c5500d865a4032830cddd1ada057470b500d806a00cc80650598a96198477b421984321622828c19f04e2091a806cdbf1a3205147134fbf8a96172c2fe4f538d4640348284f499ea613cc7a447818f8a1e026d5c38d070621ba411d07f0e991cd63f586db0769145634c90590d45093612686250c3a14542968039218a264401a80370e6a1eb443088f310462304170868b093d208e0c090ca8e9f06043a747b985460afa126c24d0ae7017c02e816c849b15cc479824d006e4184722424d807243144c885150a5a1cd43d688610ae623cc86588c121920174030805f0a96018c7df85cd006a00dc12687b910460ddc16d424d807243144c885150a5a1cd43d688610ae623cc86588c1219216642a5899f09ca093401a8033006e0aac171832d1a0236ac0a28e12a1971664272863506ae0a8417d84f70f470afc39fc7a30f8a1cfa864c59909ca18a431e84f711821e8c1ab82a105f61f1439f82bea0ab0de419b45738e6a1eb443085cd0a2a00e48628991006a00dc0c088c10c7a15cc300905505c2188c2678690a0ab21840c088c10c7a208e34580350072127a3dcc05d001a014c0fb80b504d115ce28a854b133e00e486289910e6a1eb44308181118218f4479865d006a00dc41182e105564184485869d19da1d543b187f920aa2702126c7ad10c223cc4858ced0ea61f143dc81e50d3a17341268589085215cc2e0895290470604460863d11e60be433b882320c30e244e048238302230413888f310463e7448581e5068a4184797cec1076533b60f28345202d1eb60198037051207b4119474f8c6a13942cc827303c20d5c27b820f0f421f5c39547358a2a152c4cf888d0b8614b401c90c51322139467688f30cba068428987ab0f5a1ebc3f287d70f8a1d3c39a8745218e23048648f2f10c21b0e13986c2a193223402e8033006e01841388293048e077c0f4823706d6242a863c2a105f60bc2860c5810c013cde3f787329e5f00cc01b82330472077c0f883411216405c4794ee98302325a28ac515006e326c28a8039218a264466b84f319c11bae37580509da7093c12b833e99db0e344e04ceb806a00cc01c8ced09e633aa28ac8f30a2a00e48628ed313213af601b80391d7a3bac2798ee89def172c2924ed38c7a230402f80370072018417d83151e6e3b4c2798f2e8a2b14544e04ec19f661d6228ac51512a51e0e272803700723b0428984f31ded1b0e0f082468a2b171434d8039218a264427287830b9617344cf888d0caa0e3436187f50f8a1ebc28a8975897e1a3228ad0c711e6068428a47838b8a1a6c2fd8471090624c4215897508d21e0c3cd87f7097e1a3432590c10d8525d61f290c70a4625d2863c66112eb267c1f58974a18b13a4862477f8f5a1f5c3bf50c58c72153c28150c386820ee2860c38911e542fe3e287a2a17b16fc28846e38f9e1b8c02850a3a146014285dc6310b2a139417082df02fe0d0427b86a321571e843eb87e6835b09440d647cba1561f2c34850a98f1e1c063ee8700898f131c03847cb826642a230cc7e50f96186285cc467094a24e237cc7df0df11bae37586e0a16f038408650b582560442859c48b00e142c617987f30e871f5c3a14a7b86b20d7453d50af8c6a1f363eb87cd0c311bbe3ee86eea15b40843a947858f0a1bae3ef86eaa15704d4854c0d700e1429e06c8070a14b12ec802c051200a1e52851d0a30dc51e4e3c990a38f9e1e1a38dc7cf0e3526564c9899500e142867be83b4a13f04dc038509783ca0d4c19350958512421e2e6826aa0230f1424c4b318d3a0e4c83542f78cbe0bda3dac4af0f1b1f5c3c6477d8efa059459e477d96622d942d78b450efa10ac5a4477d96622d942d18b5f0b522d542d78b45169211cc2dd858b09ca16c453c81e50d3a15cc3da87ef0f7a175c2978b5b0a5a1ee43e287f50aee15d43be83e50a46192c808477d8b7611cc2b9877d08d141ce3cd8782a0d304dc0eb80db00e140563b1875496632d9c5988a790b5a2d5431885a716be1a742c585b9202a1aec3f687ef0fc20d5435150218f8a1eba598cb6720422cc43f787e103ca0d4c34e858b0d46181c306863106462d543aa85a10ec62d7c3fc85b90d792cc61a9874d1661404e34e839320252cc64fa81e51662418634e82a507220c8a82fc2a5166141463f6874d206f1a6c35e8613064540ce3f787ed0d7540961aa8f8ca03b3ecc3f050178d3a0df48094e0587d633620b2c16516cd22f681d85888dbb139c80b46d9871e421a0b5d06902d51b4632a85bf0d7505ae34d907282cb05945b286d913ea05ac2c585790aea1a6c812838f0da21f8236cc16516ca)) (q (ReplayFast.packedGroup 6 0x140e27485028da7196c36947cf8d3a3e2a3e2c03d216d1f0e27390bc835b011c0d647bb8d3a425a3d4c6991ef11e8634d906a8f3f034c7e743278d3a0c9a27ac4e509e914462738510830b00bc0c24183805e060a1e6c03107990f3e01883ce812300ac048410f807a043a086c03d0219042e01e810a81eb00b407a40ab807602aa057c03b015d02b601d80ac834b00fc0d241a3807e068a1e8c03107a10fbe02083ee87e301041f843ed80820fb21f9c04107e51afe34d86be8a27139c289470d8fca1c323cdc7e50f3d1e263f787a88ed71eec3b547258f761c9238ec7bb0e391bce3dd86f28ee71eec3c447638f761dca391c7cf0e451c163e787048df71f3c37d47478ec61d1a3a0c7630e811cc63b187308e2f1d8c38b47118ec61c421e1c79b07851dee3cd877a8e2b1e6c38a47998f8a42323cbc7c50f851e2e3eb87d48e7b1f5c39e476d8fae1e823abc7570ed91dd63ab87968ed31d5c3c547658eae1dd239cc7990e711c9e3cc87268e3f1e6438f47218fbe1da2005c7dd00151ba63ee872087871d941e140518dd20142373c6e700a11b8637080508dbf1b7c02847558eaa1d8c3fc902aa0e31a6c83843238d3a0c8a192c69d06491a8634c86a08d531a6435446a78d321a9a7c1c6991f0513de27284f689f3139427c44fb89ca13ea7dac0491f6941660219058a16b011485a46118086184277bc4eb1ded09d62d28274a12b07b484a50078392401a804c047201102660698098a09f13a482750038092400a821c1f12085419e0229066a073171481c4f7380923dca7fac1c91fe93f8e01a8fe29fd300d47f441ab808e06aa0d7c047035d06c602381b087fb01241fe43f780920fda1fac04907e90fee02483fa832f00dc0cb409f8066027a04dc033013505f6277817c879313b41e440fd806a03f205cc043017114ae275852a822b011408a4113808a044a05bc043016d02ce02180b2816b010c05a409d80660272050c0330141044602281108a0b13a4282450989d21422294c4eb0a51149e27585268a4b13ac292452389d6148a0cac0370329067601b819c833300dc0cc419b806e066a1f1c03907c53e5634c8f948a0f13a4283450b89d2142a856c043215941362d090c48f5b169c3d646cf808e4132105c20b040e34a2005c6cf00153f467e88e66a19302142c443f987f213b431350ad819e4162848c1ed019e03541348fc10465420630e86210d19416604280b4a01b010c02382689f3f18e42a7868c9ea716640c0820e898718ec26186908d2f36541208ef48a0718e47cf85028d2b1a5430d86969e93138c263c4c5098d3af631d86269347342c6d981531d1d240e7448d7108ce3a2a441ce231bd205746bc48559ef61e72411c1e9100b0e542e387ed8d323d4a3d7c03500721cca3a6d0910e991af6272879d0e7613dc15f852d05f21a3a351c6310b2a15ce34c86a2876713ac82c424d83e208ca029c0530f5a093434c8039218a0ecc3d785730fda240442681e50706236c32c90130eaa1d8c3fc86bd0b8a24f23f6c24d0ae6014c3d683b3007243142ca8631100a1fb41c4838311951fb63d786990b2a18c435187e10fde1d3401b80390a2a3b5c3f6854b1e9120163d687af0d321a8c3f087ef0e9a00e4862837b0a2a1fb427586611d791fb63d789a310aa33b44814573849a014c3d683b30ae51ebe1af8349107115ce34c8039218a243c4c9886511f20d242ca8631104633b21d9c88300a61eb41268039218a00d401b81f70f5e40343f6863d05560b8417c857307661a6401a8033006e236c42683891dae372c6a3820902a60ed48368f7887671eb41d987e387120e3c40243b38d3218c42ca86a30fc61f943ad8033006e00e476b8d470a2a0ed47a482090765415634c85950c621a8c3f187e511631d6c1db47ed849a014c441900d03ee1ebc01c90c51156165431887ed0cc222c486588948fdb09340298883201a07dc3d786990072431445586310b2a1a8c3f087ef0fda1eb4840905500be018430f8895062a0e2434790570a9622c2840c37b20ae22c42758ebca01b00e401a8037118e18f415582e10ae6403433c849ea01b0aac47c863d00be0174414816d070e320c31345739d7e15cc806507f871e1452396c7c50e59220e029805f056a018418a824d06b61eb41bc88829d7b17342a5852504a23efa441c035006e1e0e76a8dc905763ca2399c4bf093509d6019803904e90ece2a5885484eb120c2324053849a00e4862805304ea13ac1cf87331b56335213ac05309d6093401c90c507661e0c13a47af806600dc1a0835f1d7e08dc41743b380a613ac1268039218a433401c90c509d63af2029c24d0072431483f83b30f5e014c00880611b5606ac1d090591dea420443e886f1106165431883490a29420684083491206068446550818b8e1a644d1865903421af44bf87ed0b2a42023d7c3b300724314029801100c206ac82c87838f060e241c6886c8f07014c030801103561e0c43e888310d216543188ebf068214523c1c699006a00dc3c188b111c618f41558ebf0cb20b841a0836b05f23dfc42a47838b8e00d401b865520ae1fb43fa87ef0f8a1d643d787830c7a0aac75f82e106823bce17c83b68f0722ac44a81a10f053afe01a80370c7a3ea24d1c8db0c6243221d9c3b300a6018400881ab20b200e4862873380a6) (ReplayFast.packedGroup 6 0x3e4419142bf85420bec15f5099807242628c3c78b0cd54616324849ea30715a48155181a15613d28bfc613064545f605f8e5ea2f703046b551798b8e07a43f65177825e0b8a8bac06722e91f0e32a9057207a1f0a8bac065063945ce036831ca007105480151718caa415c870916f8f161fca0c1c16f030545b61108196a2d70d7c1a4835b14e145a61ac83b6a1fb0cf487e8338a2cf167435351658c3e0cf28b1c0d1014145860938112a2bf171c815515d82ba35c232fc3870cbd456e19f82b30229456631586a4a2af0a8c1a18324a2ab019414d5151a12645428a9c64d0d7d197e084865f229545463ca84b6a29f16c41b786b28f0b031423e8785012145362cd86a6a2970bec8a4c2a105e509261c581e104911f5e1a487d6a28f193489651458c92189a8a1c4270acd45060c0863509ed44fe1cd87a08f9b0a843e6513d873a1afa89dc34f0f9d44e632186b2a26f07b411a513583da09aa899c181057d448e2cd91229f570d6c7d55131860a19b2897c32f0c4d44b6350901f0d7d14a631c8528898b18cc262512b8b8a3ee288bc2a5222d44a608483eb095d449e0928110a24b064c28251238b3a2aa2890c39117b53dfe2e48f7e9f3319147cc511f8326142a88ec2710491446e1b386330d4944663c5866c849302a42e48248a22f0a8459d5115854a0c92095c12b0225444e2968504917b050409f83351179444624e849b221f19141f1510d84e60ed2885c1330639441e1ea8498a19b04f41924b8b85560b7a5c1c193140f16b42854105820a281c2688b8317162e8c81c87f10ff23e3c38686db219a2e7c8838641093a03cc1c7910b0d720d041db830b165e0db41b88b6f1f422a2a885c5790b5e16c42658b79151604ec1ae808f02b144261b686b8a20f041436690cd97162e8c5c190390fe242143638ba106c218ec88386a3172625d4866510797162e8c5c190390fe2421435286a70c62166c5c9897516f144161a281e5064d440e19683a2a2033e8c0a086e4a1ff07c419b50fd83ee0e9a851d0a308f543ee2ca86310d41020e04180b8a1f307c47fe50f780fa3f0a82dc64d20b514a633085289f17151c7c550f5871e41c2875c59d06be15ca865cf910d7d416e1c786bea09f416c25550238ad21aea708c52d07ca148a294c5470a5104165c18ba3020a38443148b8b20721fc484286450c922e4c59785951e630d9c2b9410597062e8c2e2869b140e04145cf864d0d761fd43fc86db1e622e84844909116f21ad43588b9308560d042c585b109ca1e64545838f03ca2dbc1b68f87165d3cc60828b9f0c562e0c5d185c50c9a1aec3f890851e622e4c2ca90ca9e632e7c31590eb12eb10bc2d590228a53148c29485750b9e413c79881aa8d7b12c4334410597062e8c2e2869b020a13ac3308b8b20721fd47bd8975174242248488b790d6a1ac45c9842b0b2e0d042d884e50f322a2c0f286bd16dd25d65c18ba3171640e43f89085020a25d42a38b9321e7165431890cb86c215ca4bac1050cc225d27b2d01f0ae51af61b68b2f03021af414f8ebc9ec3173c2914f3182ea1412708c64117412e6e1e283f495df15cc80e8324816307e4058826a91d70f8c24c48e79d5e3a9c2338d7c8d533ffc16480fc898b0d9c35443c3879a1d5c02841059e6201b40898b8b020a2e845cd8b830b820f0c5d186d10fea1fcc810878b21950f0e5cd8b830b822e2c0828ba11e62139c2628637174642243688b790fea1ac481085750af6162c2d886d30a5a2bbc34a41718c5a13d2082cf3100da2e2c089810517062e6c2e084bd17461b443fa87f320421e2c708864507be1262082cb9b140e2e2c5d186d10fea40843c087f70b7e3cc4262865b00da044c34c83ff09ce239c4758b8307d61b4c82981bb0c763ad424c8b790796107420a859b08563d947b08e0b0f3211bc23a84a302e2029c1e181048f131e243e850f18b3643be1b086a69d6b0f6c24c45559d6a3a9c2528dec8a07155428143dd8b560f747d350ed85f20b72868c5a921a1439604080b2a12f42143e94f319e620be45cd90e5173e193c5d186d10fe61fc43c5908521c22e4c8488ba10c5619ac84b90eb96f243a62cd84cd0d4143967988b9b17461b443fc86db21ca2e8431b90890d622de42ba857b0b1616c457750e597460be48728a06a1cf076c2b050e5871e438e1b083b6a1c318b4298866a95df2a2c5d18b8b0cb616fc503838f20561fd481087810d36139c5c183eb0856414c23787990d6a067c05180a903ca2bbc5b7826906da157c0eb8314a1bf04bc07e50dd83ee0cda86dc08101713e2e2d58f8aa1b33ffc07e50d79c0e12947a750d587c21262869c10f0e021b7a868c63f1f4d43362668b789e632e6c2738b8b17462e0c1fd85bf0da20fac3fa8f3120421b4c29690bb173e199c7b284d31d4d432e8488e11973e2e6c5c9855d0c5a14c4708507b8b5641ea862c0810c2142f604080b4a17712fc34a50b78b361a8284bc52d0a622e4c7e4c5ab1f9142462d4900ea11b033c05b50898b5e1ac2835c6370d1d3f860ec85609f9f03ac0884fc98c8a3e2e1f08fa69c23196c2888669094a38427c2c0cd016d3dfe0f08798820b0404082800b80161b7a35ec6350d791b9615986e49ef31a6485d47ef870e42223f2c28721211f7e0198fe08fbb00cc7e447d78d323e123eac69b1efd))) (q (q (ReplayFast.packedGroup 6 0x2d6e30e85b10d6213645ad50a9821a42a425a4b5b98fa48dc90d837109d213ac6488c630d8e1b246468153189a08ac11291c318f648ec5ad8b550a5e2d7a91dc4e909d6199c64584db191217545a9853116b148de90d837115ca4864632811b007a00d40e38fe901ce48dc02b81312076313464580810056104c33384bb18ae1e5491cc0bd212548de7f480571b4148d62d8900ea437486c6475219824a486290dc4e909d6324436386c90ab932fe27484ef24351cee7d9873a997732fc65d843f189d48ce2798c84a46304dc18f522f8136007407e522d89d213bc0ea8198a4570754119522989d613b41fb5227883a0f8a912c2ed18c9368601a8da0a44701443ab83d0a4430e0c1c78a16a43f053462643258fe23e3c192521d89d213ac02d80590ac1486e0e98198a38731f463b82bb18c5449614485fc9d83187424e4da181ce01ec81d4d9d89d213ac6ccc06d00d615826cbc63f0d7135fe1be8ced131b3b041dc48bb8b72193481548ad8c8e4492088c03d02223592374d005096912462ba857b04d5044601f8d8318c201046cc898d0a4212443b2921b022112460208d99007e360c4c6851f1b4214848e18c610c3e18ec32286e905ca36346bf88bb1b3a124424a8d97115a35727ecc5ad1f4d263601f8d830082366490e81af00463f6408848bb8c8a18ec4c686671b2e22ec24b82bb1ab948760208d9900de01ac1fb80250221486607280fca387486c8e18649007e360c0208d9918c2486290dc1271af9470e037806d0c92470a4c6c66709e62632456c2bb09e622b290cc111004a1d9429083f6a38700fc6c191c3035e008c08851c3807e360c0208d9918c214848e14fd980da01ac7ec5217839a06ba893c0e5224d48560ba8194a4271904844521181a63f0a907c50b03aa3e9a880cfa300260aac30f910107aa1284906c1311fd1474631691d0a41719cc33e8626a1cb032c872511987121e8418291190fe5482632c902aa06740cc3e8419d83a606728f6c3b31f7e481c0e591eca29f18dc8a752078b96152c2fd4a678b2a14c453352058b46480e1b691388c0b3d9435d46038c0a15d430152018b4a120c2fd46d389ce1b4a8ffcddf1cf2058c6b751fd8f2e40fa8fdd0eb206240fa8fcc129022547de29d8668a3eb1fcc3c58668a3e73dec3684f978c8a3e5a3e9c599061606043e951f18a5e16dc81f51ef874e0cda8f6c0db052547ae815856f064547a633591e78f161f028f2c27d041d1ee618587b8a07f164c81f51e38a8a172c2fd51e1a2de40aa8efc1d50339477621083e2a3b71b2484451298b720e0c307511f8a8e1a4a876c3eb20721fd43c084689f331b2c2d0854f0a0a0b4c34a4e97860a0df47978cec9bff1dec3e34b1983ca0c8a58bc3e120992c562968fc8961f16e4586c64d0d752c2e2d98f98960f10bc575c43307c521ce879887295bf0e6c7cd4a678fea1fcc85f878b09ee19ac0bf90ec90e70d8443949758c460b72439c8730b1e1a9c2b984cd0c52181c315863312ea2b7a4eed1cd0fe925d64ee897515fa2c2c1c18fa302763e324bac1930b5a25d42828af7161e14b42a38383161a2c1c3e183eb1611277634f85d306ee0a5457589dd12ea299a4eec69f0b72174c13e8f0d10fe1b3425f90d513b92bae57e8b0b14d23e8c1c1813b1d2d21ce2c785b910e60d043538573099a18a4303863315be0dac5758a6904fa21fc4ef4aeb86d60d042dc8aeb14ce277413e887e95d70f842d5850b05ae1282570c2d7093521fe1c78761205521ce2c785b921de13341b085730c52182c303862b0c662b7c155887f09d20aac570887110e62c3c823813f097e3af458389dd0932127433083df1736449c5758b09161a0424589c3eb1bfd2b8615583e10b56447c217907508c6116c06a8fc290ff21fc43e8b0b16323e8c09f90751626277c81d86270d762c5433087f315da2c5c3c6912892eb191c4ba4adf95c22b7c8ecc64512e943be2c790eea3af140424f51d5832616b4118479b8f361efa8c3d1870fe5474e29d87d389ee1f4c33551d18a7613d23e9c79b0fa5473e7bd902aa39b1e5c2ec51cb8c660d3c2b951c9a05e1aea8e3c3490d4d44962d69124a38b156c02980708cff19fc33a8626a38704443b2c0ed0c4d1bd63b286f4a383173c13351bf8bda1b7a232c0e101e91176232857908b946f60c491bb8b5a1412374c129039a0c6a2f6c6e9034608ec05944fd8056031436f445389fa114c1f1451b8a360fda2f1c5ed0bc616228dcc5a10ac546de20d851f07ed46d61e083cc8e73019404d42838dce1ce414151b3884a108c037806d063a0c5431e868ca2ab01ac8aa4009821600240d151b188360fea8d7c61b093946b67d991ab8eb20eda85ac0eb216946a620386e2a34f01bc14d4f318b1e18cc79851a58b62190c35c51a3889e115c2c45193837e00bc01e811b212512462488626a31f10bc2304e879d0e464c7454e879d0e463c74651a181de189a166c2cd01f90b660ea80231ffe0b648cfc4ff033146760e481aaa33714042b351998d160c6a8cbc07b01353a1e2058e87080a3a241e283ff07e94656176816f0349464e1ff840308123a245cd8e86a32301d4057518f89b63a4a8c6c079019202d281bcf7b1f6640da30ac75b0eb23e3c7bd90368c1f1a7430787990ea61fd481b460f8c1e18548c5d02b2313) (ReplayFast.packedGroup 6 0x602680e51be60474034808d1e0a039c71580df003a013c00082d90e0204340ae929285b303946f9811d07fe0b62027c04d011a3c141e68f0108423c2c0728df3094a04741ff812d009e1e3c25b84b8879b03946f984a507fe01a400e83c1079a1dbc8cf83ec879b00c40728df3023a0b6601e804b0a421b7a046c04d025a03946f9803d0096005c00782d901b2429c78380711e0204741ff8425082e00c47858f03094a0f040278767011a1b7a027c0230ede013a046c01d079a10dc04d808d1a59013602680eb1c5646646e044b78cca199c18e8ef8809f013c1f843f387ea105c2908f048473442c77c404f8a1a143c946404d9be600f40278f0b25023c1c209804d1b8200b402580230a363c0c2528e59096e3c0411c80bb01a2032c06c91a90dbe34b46c28f050de21dbc233919107e608ec287928e896f4a04783804f1e16104c0268dc1005a0f0425b84ff1d8a119415a82bb1df21c7609983148473370400e871d1e0a08e439cc45501351c760278f0b25023c1c0268dc10826012c38e451b9be6007428d8069082e10547828f01252214849408f071b8200f40278f0b08260134016804b0046424c37086fd0e4211941e882b509e213cc0cc8ec48e3b00f401686e90a4303140608d2d231a36121f7c0cf016901366e081191be603ac715804d028a34b216cc4230a4101366e081211e0e39640268117009e3c2c00e8017004603449318419083e108c7818f011e0a0f048cf91b50ee20f0493483ef25363b8a027ce591b82013c39c8df305b21c7411ccd2d02a63c22117c22f0af608e238ec1191d8a012c06f801d002e008c93180d11f8604cc3ee82011df207b415d80f50dfa1c740c1928e8e73005c0758e2b028a3964696812724c5013e03483ff0836109421384211e063c147838f010242013c39c8df2809f109c78384211e02106c78183c1084a3c141ff8069003a1294027876f2516467e23392928e7300b4025801d01d638ac0a28d2d231a026c6c284370e710b666e082d91be603ac715919982923c2239cc0c124e5148609a80d924f10b6616c8f030836146e01283f485b3370401182d925023c1c25b8f010a024a840cc44b7894a046401e802d0096037c00e8023078213fc23282b5033213c41e787670e421dbc38084b70dc113fe252803d0096037c00e86f70dfa1dbc3809093096f0fb408680bb014a4a4a16cc40525390b1e2688600809f046401e804b003a10942108f051e0213f492e8d2c8097012c77c81c71e1606fc76281b91dc606cc0118cab009e4a6416c404f8096013c1578ff2809f008c0258ef9038e3c2c0df8ec5036606648cf85012502127a025c4b71e16070476280230366012c0ca81990b5a06ec77181ab03da08d47e4801d0e720c52025c1b3004612dc78581bb1dc606bc0e08ec50096037c65582b501f20b1c6e0852101ea3c0c37f8775253a13fc6f9804f0096129425a44b7804606cc0128cab252e370425b8f0308364a5477181b51d8a466428d82c6a33346640cc919f23ad4a5e09780f9252e18ec18d44b7896e0ad40d9919901e60c5c951c63b093912de07984ff1be6013c02581b301be03d437f877525023c1c25284b70cca4a8418d81331cb14a86324849ca53f14042b1529da5023c1a94dc50d035d4a6628e81aea52f04bc7ff86770635466609b9198a52b147c0d7528f83563b8a3b5c137063913fe0d984ff1df204a43b58314a14f005c007841d214d46d621b8fcb81a2026a27fc1c71e1606cc01181b91dc606bc0df8ec5195614743b2864909fd1dae094876b036632ac7e58ee3036a46d47624fcb82524a54785876b01ca03b40d98cab0a3a4a3c7e552958ed606cc65581c1038e3b1477c8129236b0b1c330831c8ed706cc011876b1e1606ec946476b856a03946e0804f009606cc06f801d195646d43b286470c7a1dac2b15293816a36128dac0e501da06cc30d82df025219dc18e476b80d2106c21284211e063c1478080f50dfa1dac8da9291886e10fc04d8d2ca51f008c3b282c7233d4a360d78ee2a517100c1f6528983b601c23a5c74b0e114a1e0e68314a50b153c2d085fca50710641fa528189a23c3293fc0790192026a415c82b105201c293ec4df1e1949ee03d87dca35301048d45279801e005c03842d5801a005403842c785aa0b1c313527781fa18ec7ff52758cc20fda939c04107820f0a938c2d121bd49be1688fe2a4db01f403f8588a4d714041f1521583924852934c3c10a1e0fba933c6410d6949960648fc2a4c700cc06880708ee30f3439087708f9f0d0c1bf87cea4c318ac2b9525f8706079481b51a58cb20e2417d90a12055096e1b891a4849f093c12d8588a4bb0ffc0348767236a10dc04d410d894a043292dc20901210856035806d0a3e1592106c20d0ada08528cdc421233513fe27f82e4830b06d40b78184a4b3076c0e98504973710545cd4fb781b63eda92bc231046e034c04d5255810240ea929c5b908e643b2928cf7b0d7d493e2ea8c88a49b0464070810a97fb14bc5fe524b857a060a924c5f50ab9491e06480790165491601b8033046d2d6e2d8861d16b61ae28b9c4eb09d2076c8b98562a2ef0c5c8bb831ca487005402a809aa4830b4c65f523f83ae0c7291ec419245148ee2fb90e6a46f019c032831e96b72d6c1b892350d8e0c5a90dc4e10d61)) (q (ReplayFast.packedGroup 6 0x1fa23a0c7410fd544361c2910ca6a317341d3534f83c209cc988534d860a4a041da852d04e217fa9a5c1f106f14d261578626a68f0d2409e8aeea68b04f49075343943a0e1c5b952cf89b23a02966c38511f10cee0fb833f06760ac415992cf0afe10d421992cd008e00a29a0d33d1d1d4cfe0a28d14a67b0cb4740533b88e63aaa99cc6610a454cde30f86230d251e66215879885830bec160472583461c94383533584f20ee297fc5b725fd4cce1c390e28a2716dc299864f0a254cc61d78e8ea65f14cc327866aa65b11cc6cb532b86fe07a419353298b3213d2907c37d22290f5e01383d7241d4c9e2dd93208f730d0c3dc420f8a76083a992c3b11d054c8e036806b0acd083e2c984f70f4e1db439887c1041e15bc2ec4f098e5a08423d1c593030214ec8e984f70c261e8a6a1cf0925ea350a990c4730bad4c7e8e8879b0bad4c762af923ea5630ab40f792b09b8309f46e0531b84fa0ee298cd1ad22294c5e0fa81a902f94c5601b8033045d10e621c85dca627008401281429fbb16947ee47cd8ca61f32988c08f0b3e0842987d257030e412445e530d88561132985c59f0f314c260eb8292a60f05440a98e80a60b296413c89e4a6070d644fb530183e20aac1b5833ca1f30dac87c50838b76420a97fc5330bb12cce5998b6505f62e92599c30516654bf67eb806722154bee1ae89d488b3294c50581a113c9114622884590b11474e2c691d2a5f349b404d5257a4ae01ec11b52f78b1a14ec8e8879b0bb14bd606980a0a5e71b6c3ed52f18842159a7d2cfa506794bbe1ae835914f94b969728e62a5db16f42ec52eb8cc21492974c4290b111da6028876908f14b9e034806d02d94b966d681491c294b66296817f0a094b4696c92d115a94b8e9698b6705f62e9a970c0d509714b7e2af92dd81ae05b296dc1d905394b6613e8273163d4b5e73883af1cc14b562998c32a3bf173c0d4817d23be1492044c08900f61182969c30b060a2cd2968c27914d94b3e19784caa59b099c308826ea597008405a52c993ce0e1450652c78b2608428f3d03f23ce4a02599c30b16654b1618e82e0a58709bc066829ca41f142c9078194a58301ec04f45df8a76163485f872d0f2e4744108843f0bbd4afe2d386008e8b07a415281a105e2091c39b8744a0a3172c2ff90511ded25d630d8974a57b14b42ec52bb83ee3ff295cc27913b904968fc8113024a0b7a95bc6591ef63ecc815856f202d4ad62ca863109ed4ace29d9280a3071934315875b0eb242147bd91830ae54a0632992809fdb10bc7f65177a2ee0b72958c18702f93ef62428fbca55f169c0f88230a55b14ec8c3d187117527762dc858d117614ec4ee52ab8b720d5c13e91a4a5530d5c13981e11ea54a9e1a481e90d46407480b52a5869215cc3f08fb30706196480b856f1ec949a63f0856f24d14a7e0f685a70b114a7620d83f4a53715cc94cd01f227d4a5e31a853b25151d9e2e380a90ece40aa8f4d1e90bb14a5600f81ef24ad347e04783631a3d4a4e1cc928b22de22ea948cf530e621faa7b2cf65205542ce24490b2a277472c80e913a96330a8c1a690cc86970a8c1a58b18a5170bfc329866aa38b15648e252738b1e4a2a92fc40124e50b6608d82d8a233193488c47d38c6a1f4a1fcc04907f11d5632c87549e5f0d0c7974f99868a497a25bc64d096d18f631e8f98a1db1714876528d854a4a32904c5b92411496e061925a8a3710cc28d524b836a492a947c11d08c9438632790e0a3af034c8eb519d83aa4672229c42508a53be620d8ef88edf0db43b7518581f246128cdc1d5233549ae210926aa4cb073c94a4183836a060a8e8c58d23a11b4e2e086d2a3c716848f1516d83a245b28bec0c122f945ee063917aa247163c8914f8b8c723e2a809c64521a91f1608c87c4835b072c0d6479f83ae1e7a6c2c6c71b092e0e03c9264822300ec08846478c8e2e0a7dac5af1eed105e20b8fb4a00f05d48034ff5806e3fd23aac3930eaa404a946c1e507260c8a771c34304f23cba157c2af1dc54a2e7b29208a5030c1433547b98c5e1ee2797c37f1e5e1f3a93ec289226d49a67d98322a2730dc489c525d8ad215b48c5509f83ae427a8ebc1d104420a728dac1d90acd1b7e20780c70dbd46a606a80a0a33f191428447b38b5e1ae2390c7210f654676210929ea333125c3135191807a047437150a78c7214127dbc0cf21793e5e2d385fe9e17034c25c4f078aea16041184f0583b23eda781c089010e1622780c64507993be628c83f68e73035439c4ee3855a00a274bc027032d38ae0ba919c9be704fc0144dc1868a3a5a6cbc42b088d361631b90888f2b04b40b6426d893612643248fe884cb09b42c082648ee316a46cb476f9ffa190c7d2471795be1c5c3fc8fb88813102422d47678a42059a3a5c0cb21791a0e0938fcf099519e689f8adf0a431c543fb451b804200940a184ca89ff034425cc07b1f8512de3158604881316cc7e1845c87e7172c29143cd8b42141216cc30f0e96042a11cc5ab1f2d000672c8001021b01ac033816c811b05bc0d1404fa346026a026c0310812424a000ce59009a005c096800124c634b40738e2b029a3c22025c6790d063ffa000c00124fa3c1a000c3ff009a03946f9803d0096009408e80011e06106c20a8f0b1e0200c41f990930f2a12ec33286670471) (ReplayFast.packedGroup 6 0x506e2e68fdca8330e248f954178db64ccaa0ac7e11ef6423aa09c41b03aa159a987c335261d4cce18293328bdf17bc2c453bb8b4a41f28f9c36120d30c148c183b6a05f47cc3f04f8787124eea5eac39b16e12f4e25f863b0d210816102844c97a309e48414bcf81ce2f26040814297830c2c59c4bb187961262281c5a10a9e4a147cf85030bf641a43474b39871e433c8a94a9981ae0a7250acbc9142a2ec45e78bc117a61b1c5ea8bd1071e193445d87f90db62eec54c85b104b63ddc59c83411f0d2eee2dc827d06ba21fa5d8cbd5142a0e3c36b8bd317762ec48384bc9a05e2f4c5e0cbc117aa2eec81c8bb18fe242141b086a3179247645d894118b36503e26686a6a5131094944502f8dae2f3ca07902f0b722f52a07cbc10cae2f52817cbd5201e16c454c921317621b5c5e78bbb0d7640bca05540d861618bc335540b84fa420aa04c657211d501e31b86c521111c8e07982c48e0b0d847b2424b839605ec12581aa80131c143918008a80b01d40555403844a3c2aa00c21f24294ffe31b86b0a7fb107c01c8043019a427a96cc62f0e7a1e2c15f92d925154fde1b793e491930e1c1db45df91922d1c2ef8b69099a19949fb8317060a136473953fb825a3fa29fcc38713f14fde2ef8b691192199418b8b47060a133479a4d378dfa03d22efc8c9168e22c45a08665062e0c142ef836f14fa023c69b8d3d22c639da69bcb4714fa023c36b8b6304fa4fcc5a5847309aa34da9f9c09f01424b0497a9163003a019407e92e48bbf23243328317060a177c9f28b4714fa0d74047827304fa32d46998ae716c6027c2e685a324d9177e4648b470c820c1432986b90ee2162c2d185b116ae2d8c53e862d256614ec1ae87d923d215bc2ef48c9860a23249f98b68a7eb169424185fea7e70d848ec89f916ae0e1c82a48c991622d043328317060a3ed4909836f14fa232436b8b6304fa136472b855f1f463c2c7f48efb9a0e054c6d748c98cca23247e48f3316ae14ec36b8b6291933ed41b78a7d1192231c36b8b6304fa3bec2af8f0503b20a7403480d30ace0f8422e53f1813e4b040fe833ca7db007498cc06501f937061d38ffc95c308e41f08ae091630c141be83210cca22c418b83471b820dd41d18f229b830d1c9f688b1060a16c48078665062e0df419083a309b239aa458d0151b820d1c182931914c218ac182837d27d222c29f7c4cd1459370618290150dae096c98c89d71b82296a9f6c30526320df480a91ad19da275a9f1c5a527c54fa61a493e8a7d72e6c9d553e99f1e421480b856d0ae54e562749394a70b18949c2534f86ba4d3a1ebc5ab07ad4ae61c692b8a203006c88053638b424d8a9b9c65726e5414e32a9052a28316648a051bf807e46fa533c63114cd4f9e0338566a7cb16c47bb53b98a6230da69cc08f1a71029e21584730b7611ac23480a5014e4ee29f1c4830c014f8623884608c87190c84453d980da4f629efc5a926b94f760308037006a017c18e82daa7b7151428353d980ca1232868c3cb0a5a43429ebcf8f27ab07a419150838b22420a9e9c2891f2d40561a39014a7a30f141f14fd98c8a3f62892c5a70b9a44929e7c5b90bad4f3627585cf1fbd4d8e2e593628d7b19147e483e10a5a1af424c50a9823a42a29dfc649093212741ed93bea797127425084bd07c51e662cd8798a7930f2c27d53c78c861ad2945c62f25154f168e891f7079612c424c53c39d1e055c68551f78c5a47da9e0c41f09414efe07d8070a77b18b42cb84f6a27316c489c53bb860a3caa9dcc3e700154ede18282f2a76b07b42e6828904cd3ebe047859f1f5d4ece2e68268a51b14cc369501587260c1495b91aa96634a3480a87f916614dc6152839326e14ec60f68268844715e42bf85fc842f085c1118588a75f10d404d53ad8906180a9d5c5cb0a4d452617f9148a75307c414953a78b9a17ea9d2d25d1ec903b60768114a747169c2fe538f8b964e3a98fc53b263d49ce2dc9272a743163c350539f83ae3fda9cec0390066118a9cdc1e50ea9384621585d71c2211a285bd0b7203e40e29ccd18d1f6e11829c7c5a1271d480e1b68ffd0af6480a34ec69d03ca4c2e215930aa72f14cc288539589d615746704fcb80f63f2a8c5c5c527211cee39d82c2a1970e542e381e923153e861cb90cb1f414e4e7818142a72304f41cb832520550ade27b82b70cd54e3e2a285fca71b160411a4fa78b423e9a9c5c5a7046547ae7bd8fb323d54e262e286baa70f169c11a50538b7e414a402c35303ca1674402515f872a457a9c2c61d09d23fd416e538387063e32995c13d26554e067a18f470cce3ca29bfc09f258201fc265537d9f321ca29b5c30b0c9a4daa9b3c30526cd4dee01b803505c54de62ce92a4a6ef0e348af424984e609229bac7f30f414dce2e2902a9f233e449075371a4ba4a9298cc34706fa04f498c536f8b72163c7b25169861645a29b6c5cd1fbd4dae1ab87d4a6d31d443f991eaa6cf0d743ea507d8b9a41f294fc5cd253d469e03491a6a6974d2c19f5365866216229b1c5450bfd4d861c08326a6bf04f470c47db8fb61b6c1db47a386161e8a976c27925d93b8e1858ee2a6bb00e401b850a8f470d5c3d151318ca644c29adc435013d4d6602a8028a6af199c741417582ea08ca9aac48326a716948c74f098b3a43ac13981e11e12)))) (q (q (q (ReplayFast.packedGroup 6 0xa4c2748ce119ae326c653947509e64204619850f247a3362377d233191d0fde14986210afa13a42bb84eb09da338466b8c9b196613cc4c98c3718664b542ea827d04f2420466d8acb163604dc8d987e51fd6329c28783f719b11a2e2c2857d04ce00d41a0857d0b0616143128577289222f419e429389d213ac0ed91730d161a1c149921d1b3a439ca3c909900c60c546338ca305a618742bb86b3194a3342057cc970b0a15dc050927f040208c462d818305360304233871904761bbc0574ca589d613bc0d785850c4a15dc652829d293208da652c57d0b0a18948c2903b28920cdc19e808104d20e9a651d17303b60a4c6ce921d28f242643994c6783b60a4c6ce8315243a51e484c917305a21cca3e5cc3728d62d8a149d1730d0e0a4c2758049134a256c702897a85270a4c3e5917318ce13ac27781db035e1a1ca538fd698cf319c91d91730d0e1a2c27147cb98ce48ec8b985590d0e1a2c0ed86210c3a223c3e584e28527319c91d91730d161a1c14980d709c50a4e11d8c67247645cc34381db0aee0a4c5ad91c500a604cc7a44c67a2e61564343868b09d613bc0ed81af0afa13a42bb84ed0c024f8c24583e3288652aca5484eb008a23ec4d28891034225ec6528c67094a328aa55c4e909da45cc2ac86870afa4f8c1f181db0aee18042458585201a52a67fb8732a94f15f42c28577051a09a40678600a90352042ec523b89d213ac212923aa94b08fc65954a395ea0e1c4f354a18266324216ac2d51f85527e213949d83b25152a44c4e909d65224565546f89d213bca37549b86163cbaa4ccda1067a5122a4bc57d09d213b403781d727ea0f8aa4ac4e909d6076c2108562a12f16645918b1d16420d7c84b50e18f5a219284bd261212e4382a49cc4d18f6082463b535989de13b402e9358a92317d4661548f80c201741494c4f995232541048c4e89c315f42bb85fd09c217fa65ecc9d0a1e32f2a46c45507c5522e29685770afa521e2fe85ff09d213b430e93f50912521aa44cad70a622b3aa43c4db11d5521639a86a2a46748cc63b4c3b9876060456c548389be323aa40c7c10eda18743188bb1976213d2a3fc5771eee187416884d1093951f65c18268a8f7326c659820918a951e627484eb28ef01a40338560a88713ac2769442a8eb13ac96a853b0a5e310296ac4e909d64b5461c54738c42187425f8692a8e313a4277821f28df07440cb546d819605b2927cc8f249e31eaa35c18115a951a62989394a8cf1a442138fe0a4ab03ac92a54659f4610bc2d2845b08c6121c25c54638af616042fe54619c4e053468c545f9b7e054c68c54598b3a49829a5c38d04f23c4219cd34b0671515e139827d110950de363900ea8430b4418a539d8ab2156c038529587d63d9a8e6c42b21d92c362e28b0c848b091418c51878c56163c2dc864d252a461c1d583ad23d1461e94a862b0b1e16e432688bb230e1fd41d891cca52b163c315943724c145962a59338a0db0d9ca26474186ce446c3a082c29a1b343c8018d0ca04b19641c490c6988f0e348364c458b5a062494a49499292251c0144c35811e3012613c30b21c51d9e1ce8766982f026c05085a724d930062c3857b27392f5e21a84ca973f16c435c412982523f3a1a5c38306951d363e7874d25512d7e1ca8ad18b8e1fb252bc5b106de07c48b286b88d4b311c52b94590d4a31146238c17184e295c9b987f11f1e30d45eb93f7188e309c60b937315a2295c3528c450fe23e3c61a8bd718022d7c1b193730ff21b6c5cf4c018c92096c1b682ab15a24f1c3d993f109b23dd46004c35827a515a382c13d20491a966238c170b8a309c32b8a570d4a30048ec8c350b2a18c41c787048d4b305c52b94210fe2421426683610d4951761b38604a8b70d943024b9f876e0bec5cf545987362e7aa2bd10522ae2b4412d8b5e8d4b1a9c352863316be18c461a859d0b362b445858c00a6d31cf49b446dd8cb61b729a4c6490b0610d49a4545589d613a42b154538fd61fe47c952a58c624a928c4c3830fdb1fb4a29860d2311514e81586070fd951461c08b18a89f0d1c9a2544d8b1e15caa25c38322fd14962958525078e4a728e7c1d5032d427615881fb067d41b62e3909d20da1d6430391cea74b0f6425046dd8b821b72889c6af22261762262c4cd0b361312987c36b261d49a61c1925d274a49a42b95449868e0d845ef54138c9200dc01a82e0a58b19240308037006a017c962537b9fea14aca098524a61f1924155937b261d511e1a3835d139135de6bb81631bcd3a866bb84671d41511629886d28f770d4c3dd901d0d454c3e9879300a82f505c3f5506da1d641b484e53218b764c82a21c41b07ed3dfe2728f7ea4fb169c93e54418b4a120ca1fc42f08b550f610d9210a61f4c3c87c543b9e2613cc76654398db62322a1bc5b90c9a1fa43f387e10f2e1e2c7bd85d90cd60ebc45d53218a764c82896c4cd225950d63f08f7b0f4150ce0478d56977b2ef480a8b86a86340545be4f7f8b323dfaa17d015141550b62d9845aa3fb47f43fa516f8c9a2c3c8b791f6a8570e3483b47a187121e82a14d01f20ed08162b88204a84f1fc484290f2a2ff41dc35f856f22fd3c1e2d38f070c01184e1aa813d1eca184c57754258a5e2942a11d065141150868958b9ea83f16e483b541d8a5e1b4a9b8c65926e1) (ReplayFast.packedGroup 6 0x31940ae8c5685cf16142be84eb1f820b9a377c68b0afa15dca4386cc8d1701cc310857d0aee187434785fd0125197601a84ef09da020407380288bb70cb41ba44e18b1e165461b43f98afa16141338c5119a504de05781ad164613a458d829300e61894277861d07f2176c27082d7239e04dca458f78826f4b4409b8cae89c302bc14983f90bb606b4591834100e6189430e82e10cba0c1459084e1074e32b2270ca6d0d16223c44892d109c21b2ca3d468b89d22c6c2758b1d19221a8c3f4879723e21b2c58f465d94da223c2748b1b112201cc2758ca9189e425c9688c7d09c304b4068939d09c1176e53684e9163601cc277819b0f0a2b9a1fcc3f9015e0a4c039836b15ce0bec1d38cb887f302bc0d68b2309d22c6c2ca863105260d0458282a515de04f44f341ad85262d6c0d6836d18b20fe41d092d1052a32b21fcc3f918b20a4c0d6836d00e618842ed8c3318a21b1c83545db86da2d6c1a080730c4a1874a3882e118b609c45ad80730c4213a430e906b0d26124c26f85db1afe1bbc56545db89d21bbc5e643f998b21a2c14981ad06da2d6c05784e909d615741fc830519a62c8461c8bdd15ae3104352859919da19742db827d0ea632bc810879704ae14442ed8c5f08ce307a62cc6c921cd30ce2be858505cd2d76138857d0b0a314417347db8c3a1ac2345c293035a01cc65c82df86da0e8a0d6cb5b05260d0427482df16ba06b4565863518663164345852d18ba1b1456b87db250131762be85770c3a324490d860098b32d6c2748acb09d62b3c03984ef033632543e5852f198215743638cc298672d6c2748acb09d62b3c03984ef0336325461987cb0a5e316c6604c3380e65244345cb5b00e6188466094890d8a41aa0d6c4e916b601cc277819b05be32540578b5d18ba32e41498785035a30cc63582570d163162635c07316b615f42c18577189e17fc06a84b9099530ce27484ef16b6066c039857d0b0a3144619947d189d30ce03994908d1701cc27483a3149a0cb4639815d18fa1a2c63441ad89d22d6c03984ef033632543e5827d1952316c0398cb909d613bc13e8ca9035a13a461986210c3a330465e9475247a1a4a62ecb1b030229b25aec2df00e62d6c2ef8b6716ba1b146614b5d89d201cc5ab8a7d09d62d745b1852f04fa33046548c5ba8f24b6a16fc2df05f60c145b386c719a90b7e14984eb05be0bec5ae42df8aee18743588b5b0b0613a417d82df065a132a628c4eb09de0ffe0e781ae85bf2d0453e8b5725c633b4362875316c61e5c8f8429385be33140398cb507460bec03982930c4a161419e8cb507fe15f42c18577118e22f2149c625196a13ac30e829287ff011402383fe85bf0b7c621cbff16b64bba5ffc36106b22da226dc5b70bb10b7e30e80730c4a0b7427484ef05be01640cb8b5b19450b7e31280af0b0a0b7c19e84db0d3e512226dc6250b0a02bc16f833d09d6187403982dd1f8215f41a38b0517be2d6ca3782e78746099a16fc3470c4a161416f91ef16090b7e03986252826187416f80e72076020427582dd1f8215f42c2826928de0a1c893879518fa489463c429385ba0b7c7e0912707fd02be27584ef047606c426d83a11942068414980af198a0d241a28c4316b62b3a057c4eb09de08ec0d884db074232840d0807319720c14057829305ce0d049ea87530e5a31446218b5b159e09cc9a78cad17fe501c14a4c5189d613bc11d81b109b60e8465084e9034230cc95382928f0b0bec0c08c9489b713ac277823b03623d2426d823b00e60e9c65c82ed190631b4345c12725b9136e11d84db0d160e9c6418cad21ca090462e468b8476161431283a7067d136e27584ef047606c47a443ff98d60bb464f43f7a8de32ba149ca1503422c1211bcca7294a335209bc4e909d62c7458f852f163502be6208ba703422c82039c2930afa13a427683f700e602bc049920109b6316c03683e2815f12fc840409387f23382039c3f709d213b430e8073062e1a2404983e3093a04bc7f48fa2812701b4037831480e7336414983f722e60c4418986cb0d12024c1fb84e909da0f8c20a841d07fe01a402d82b519b204dc01c8cb30526161431285770c3a127470280f9207601cc0578237053a1e14a24868b23dd1e166668ccb192e32ac6288cc9088608242ea8784815f16143128da1067a51246638c9f015e3322049ccd907ee00e414985830aee18741ed849d1c0a03e48c2848526b2024c230518589d213ac0388995134a26c4651852f199945ce01c84e909da45d436684db292e0c740368057277e0f8a66cccd9062e51fc873c577201d33662bb943698b715f42bb9081247e17f21fcd47509d213ac35293b9187d04de31086250c3a0fdc873841f09d6074c1fc813709de13a40cb8b5b197e0b3c659829319c233446538cd90a1e316a873c13703a60a4c310861d0d1a528418e413783a604dc9208ec09e930e9c6504e05825e508209bc1370d120c72659c4eb09de485a1fbc3f7194b187424c43f787ee0a4c26dc1370afa15dc25f923f0bfa136c2ff4ca386c2270a633c8fb134a06844484c5b86c2310a1fbc3f703a632fc169861d093e1ccc3b543f787ee15dc6338f7707ee187462d86cc98cf1874250849905a21a2418b4c5b8d1212621fbc29309d20fdc61b8ce119ae13cc64d43f787ee13ac27781d7035e)) (q (ReplayFast.packedGroup 6 0x31341f181570886108420a8c81191e321c937846718fa1a4c3338be288bf322464580450092319485c8c8687f3160c274857709da04b41fc83e31f8a11821fcc12d00d205b21fbc4d709aa32421c2c2b524310b9e021865c85bf072c12986ce852703447eb426f82664b7211bccd709b232120d6c1d90bea158209bc1b905da068a057c38910d9024e298852f0d4901ce0d6807318a22da434586ef0d9630ca039c0af06f615f42c28237294609bc1498093026e01cc3128387036220a44fc833f05f6495463482ef19390a4e2be85850086011c1374237826e0e140574093826e02bc1c28093294602ba049c0730c4a504c0d680af06f615f42c284e909d613bc11b8fc104ce09bca378289050a0a1c8b6804321f2024c6198d9d1e0a42642c1857708be04dc057807306fa0a4c5dc83ab197508de09b80af06f608dc87c81b0852713a45e681ad17be18c42ca84eb142a09c41448bdb0a5e16dc2ec9031289908de03986250c3a0b8416e81ad015e0dec2be8585046e011c5b4826b0cba0cfc1bb423780e6189430e82e105ba06b4057837b0afa1614133826f00860b9a0d8c38706fa28720d6cb5b026e02bc0d681b1046e0db41c38a1c846f04dc05793f909de2d6c274819b015e04dc0398387046e1e144eb423789d229320d8c137015e0dec03985850c4a13a42778337179a2a841c28b050362066c3c28b40836315f42c286250c3a4e1416e946f04cd06b6057837d026f08dc16f81b1175202bc1bd857d0b0a06b45b4829315ea09bc47d807318660a24548946f06be04dc2748b9900e6189430e82dd07f104dea3786250c3a04dc31282e78cba3b4c1bb42df89d22e640d88ba90b2a06b413884eb173a14b411b92490bea1a145d185b7290108de0d88ba9015e0dec2be8585035a2da41498af504de23ec2748b9900e6189430e809305122a44a37835f193633440c08b3506ee0b8432e833e836306b45ad81b10bbe18740d68b5b152202bc1bd857d0b0a2da41498af504de2e0c62a808f21122dfa0d8c1b1035a2d6ca378a91015e0dec2be858516d20a4c57a826f11f613a45cc80730c4a187464c8181166a0b8466e8b830cba314c0a68c74836313ac5ce84e9173201cc310861d0a5a14bc2988ba3174e1b1434741ad89d62e742748b99015e01cc0d681b1046e14bc2988ba305be2e9c3628ba885bf06c403980af046e1a7c58f423799820ebc65741b1815e0dec2be858518a2099c1498af4835b02bc1bd84eb09de06b40d8823715e906b603980af06f618842be85850aee18741338c510d1e17f40d64293815e0e2c50640af87ee01cc05782df09b60b9c64884e9173215f431285770c3a2ea4345852d19861a8c3f490bf256a05fc14981ad25c6180417087d381b21e52149c0af09b60b9c16f868b00e6324447d86210c3a1a4409a829328f205b226dc2df015e15dc30e83410d660d845d442e7815e0b9c5d483f78aee0b7c3ed42e789d202bc5cc827116410b7e27580af173a13a45cc82e70a5a0fdc1a082df1752165435187e90f2e1f4c13885f509b62e8a3e9c7d309d202bc5cc82df17520b9c29683f706821a8c3f490bf256a05fc47d85830b0a15dc1198ae71b42132a573c0af09d22e6416f8ba905ce14b41fb83410d461fa485f86310b2a13d41e587eb0db601cc312861d1ef20edc9718685093d1f4e05788fb09d22e6416f8ba905ce14b41fb83410d461fa485f92b502fe01cc312861d1522450459a82e10b0a15f42ef8c510fa609cc57a82690cba2b9c50647d389d202bc5cc82df17520fdc1a08b2085bf0fdc17380af09d22e642778b5b1522473c2ef87d3195a0b7c64947d385ce2d6c0578a9107ee14b42758b9d09d22e6413e827317462bd43628ba70c9e1f4c59a836d16b9177e2fa8c5a87ef02bc2bb861d0d722ea447c88fb0afa160c1b08cc515ca22f41d142e789d602bc5ce84e917320b9c297853117461b2c5d342e7815e13a45cc8cd30bbe2ea45ad8a9107ee0b9c64c82df83020b7c59a42e796b613a4277947103360db417383a087ef01cc66086250c3a333462183b107ee0b722efc0af09d22e6431885950bbe0d0435187e9217e13d41e5861d290612622efc36119990fe67748b34852715f42bb860101b247120d6c4eb173a13a45cc9469174d04de1708378815f02bc039862117a602bc09b8b69052651c403986250c3a330c65392e305da0b848938c6e812701cc27484eb035a157404941ad8c4213a4275861d28ce1a3a057c137052609c40d68341015e01cc2748b1b07f20ed43ad90850bbe30cc6ce8b228bbf01cca388c9509d21b2c2fa82891982522462085df1f2a30ea620d47100e6189430e82e101f62c8e96e8c7c87f313a414981ad026e0fe4138834105f60c141dc875b210a2c8c1b58c410d96312c3518c389883316c6194b6989d613bc0e581ae96472da43518b56963709c41a08b1b16462c8683786a287f304dc057807309d213ac1fc8b0511622c843659473234e3f821fcc137035a13a4275861d07f21b346198fe10d0a108424c4c3398661b321fcc293026e06b41448376826f04dc62083f907460a4c09b8c4107f20cb457245df8bbe2d9a620c1ad163f2c7c2968c3380e651ca58fc52d0ddd2b9e16b912715ce2e0ca498b1d81961e52573c57d0b0a13ac2778269035e019c035816d18e2) (ReplayFast.packedGroup 6 0x1b8c324862907f2003c2cf82010c9a00d401c916b0ae61f9c3f0878b1ef6126c2588f81114a40e4450401380e6188437186490c52187c00787190c9a0fe42cf820100e60da41bc857321ba1f841bd9250801f244438c862107f201cc007800d0022004c0308063092a1eb436685670fa224f44a4818312a51f4621b805d00c6123457a87d10cba257c29d89688fa3264429d89a88cbb40e43f890850dc618a487444958c9a218424a862b0dc6211432485c528ba20ba310c035007218844c58645094118863108719136918861fc859709e210dc03986310c421eb442e896f0cae00d400993cb129a19242e2945b117118864b7862107f201cc009806100c61a942b3894d07ea10ac23990ed1ec2266a1fcc035006600e432e83f9125519763e8865d123a244632286e28fa300d4019803907f201cc3268b1f096224443e887e123ee24943d686d7107a24c47ca86851139244648b80731ef640e44884b1f806a00e424d4b1b807a434a57ac033007235647ad843f1ed92b9e320849e9267192432088c08f270e2418283b480e701cc499865d806a00cc01c83f98936133c22e407380e626bc03087af00c6197417385671376281c1fc82b51376017c019803900c223e418d82ff1e5a34ec2228f3287f31ebc1fc88c68cbb00d401c87930cba231a503c05f00ba00dc01c806100c614b429d919f13291e4e03989af0f5e26ec4e0862b006e00e43c993a10fce1e2c503919f0a5a4a2c47c4a079376270431589af0f264e843f487970b22264c99089588f2710dc4d789bb00ba00d4019803900c2018c25086451326159c4ac848d0a7611cc7aa84451a9d01ce2e680730f26281c499479395ca1e4c4c94ae5806e00e432285a10a15281e6008fdc8f271c644e090e1006a00e42508649118e06040198037099a023c693472589ca42ba38dc3871f351c6601a80390c821282371c03500721282370c58f0d4d1a2e34588b905f623b2345c30506162252342c0350072197632484a08c4300d401c861b0941187670d915d1bc118466dd933f1c4517b631c8a068bbf16cc11945859ba205146ab44ef86da3afa276c90105ce242a26dc8db05ce23ca24ac5950b3a213223cc8f311820bfc4da441f86d63afa1fcc9bb11f24b1445882ab121d0e16272904b0e523d4a1a8c6c527fd0b9e31f93de85bf10549e842cf805600ec91c4237871e0e0458241ad892a189a0c1c53b230d03de03c83cb194903c6392810a81cb076c84c40df881e11e43c984b48113129437440798cba136432e8089046e187462b80f10842039406f80f700f20fe424e40f78d0e525206fc4e909d606b203cc2370cba022462b80e501e2108430e807928aa1a1424e407998fa31ec0e18c89018e318c08f802d09da13a421083e3008600e42c1857709de073c0ea8c79238600fc23080790052037c07a86fd212648a47f840e589d213b4078842107c6010c01c85830aee13bc2498c8b03063224230840f019201e401480e501ee03e46329099245a04740d981db039e076463b8c7d18f231ec01782ed02de031c8df4183991a0b9c63885df243d03c65728c8f059e31dc0e0802f008600e427584ef19121044078849319160b7c63d924f0c42031c1a8871b23223194072903b00f2524c90b8c79070a060a1a8c0c70f0e323423e8437088649fc62642df99120b7c0628c4d00f2184216fc2cf18ee0b7c63c816f019a03c42498c8b05ce323c6448411038200bc02180390b0a189427784ed06a2313403c802901ca319408e91bf05de0bb46418c7d03ae381419e83a286a31a2c63840f189b6318c021803901e204641a88c6481e3010c27684ef007201e40148c631912323c1678c770382107c0638c7b248e095c0788351a4aa31c40a48c8c81e3320c63b82df18f205bc03c80c918c61614312861d18ca03c417794030bda320417183370e320af492583511649107e93f8c8f059e31dc0e0802f1912104420f86e30f0e1b8437c804309da13bc01c80790052037c63184371d8203d48e193fd249e11f220fc041190e105491442cf8b0615dc5728c8d059e318c20f846102aa2e0c1158c808c4331f464786210c3a12c4333869315cd0b3e64682cf18fa323c572862109d213bc30e849319161a4c3338ae722da51c4626815719012b9e2be8577249e17fc35242cf997e49041678c8118c605546464ae587f213a4276841d07c6187424e82e71f451976044865d19211f6e0ed8ff687f3124c1fc8c628cbb08dc630865d28d91e162be84e90aee13ac2ae949d0c011bee2c6931e883f13a4276861d083e0f8a377c5d30ac11b3e06887948d1f165431885148d170534646408981122b9232ec03909d213b4036806b00ae019409a83e3277e18741ed849d025a49e407e45df89d213b420e948c88f7049c7e743f989d213b420e83e3191a115423d408987f2187404484cf0939136e6318c8d08f7054c626408987f2022430e845f89a6127220fc41f093902261fc803b046e160c274857709d613b46318c890182117c20f923d216a0f8c6468ff1190e319421b846101120554233811901c2320404c8c7b09b61e1c23d85d3249e3244342855c89b700b427484ef0df61b8c07a81b3037a0ad40cc8c7688bf3b041fcc23700721884274857709da187424980e707ee0fe46458c8d1912117c81d8da10112))) (q (q (ReplayFast.packedGroup 6 0xdac460831f06163bfa0c1c0af002626a41a982db1322060c4ee42db80ba004c0078061052e02bc4d48353006e00e42d686470a16141c46086290a5a4a4c4794247806e00e49ae85090b164af20ffc0130f5e1b320c1c39911e5014e15190ca8027004c1ae8353071a004c029864d26ee09cc3b0405380a60d4c0098273071a07842e380af03064ddc3fa87f90e6e1b6c12381ff05b622e432e83958682426a16dc0af06a60e3400981e10b8e09cc0c193770fea1cdc12381ff0ff21b6c861841e83ff067c4da83b3133e06844794183815e196447986550cb2004c100800f0b46060c36291ed11c5060e2d182e700a60d4c1c6801303c208042e3800f001a00444c5899b1172166427585cb0cba0db41a0890903fe4ba4307405380260804007948f06a609cc1c681e10b8e02bc34d803706ae4dac029865503060b9c2d182db1316266c2cc874d030213ac2e5838512123b1476384290656162216dc5a305ce0804007948f006e1b148f68ecd030225fa0c1c5d3136a267c24a83b32552067c3948f370d85014e1a9801306ae09cc1c6876126ed004e1a980af0306014c16d85a30cba004c1ca9315248a09c40f88909113219341c6830b26ee1fe436d835907690e560c180af06a6014c16d865d006a00e4417885d0c9a4ddc3f9878b1f0212c45734013830602bc1a9805305b61974009882f10ba0a8c326834d2195004e0c1931506a602bc02982db0cba0e5400988b8872b09c41a98183015e014c16d865d0d163cba16dc861136a4c542d38271248a4f740f888c12936242a029c183015e107c43093150b4e09c402992450bea17e416d81f112150b6e20f83530b8e02bc0078035002200dc0308395093e230416d81ab11e60be41d986590e8a267a24fc35303d20e542e380af05460d0c3e790cb0ea6192c32a873720a2267a20fc5a30c6e127a0c1c3530b8e02bc1a0871910c2169c37189b5030607a43aa88f283070d4c1a085c7015e00cc01b890b03e2107c11988c104e2060a371c5a706820d4c0578033006e1934359890b03e20dac11988c1071a4ddc138830b21411ace326834106a6171c057839503d2432c30a829f0546230477994128d0b4694465465d8b4619249ee849f8d8a1aca1b2c00f00ba01841b8829b26290d4e00780af0e32223213ac00f06ca20b211cc395108902be371863b015e0d4c3f082391ef609d21a9c0610ba6018c31d86450ace19243148035006600dca2693a120da055c0aa892b115509d64b79039129908e63f08f7b161e02be0578969015e08e432e8946815f2b9405782750472003c1a98869105a21f40c0800f105a21a434f8033006e0de468f435384ea02bc1a9884d105e0d9c35187e11ef60d9682e883286a702bc1a989331f2a1f847bd905d11b50d4e1b48239011e1a8c3f08f7b20ba1fa4396823903c2166c1098181112902be13a800f15ca02bc1a9895310590d4e13a823915ca02bc2cd85c706ca213448081e106a62bd21b2c27504722b94057859b0c620d9441c834910450d961b48631100a1a8c3f08f7b20ba232a057c2ab28260be43248035006e3ea41a0800f06ca21f4057905486cb0aaca0982f90c9200d401b8fa9068208e41b2884d0faa023c3038f0886cb0e342e382ab28260be43248035006e3ea41a082390b3618c4a428f6504e6195c4234275806a00dc13a864906ca0dac7d4436584ea00e432385a70472166c0078365093e21bc48085c7071a18c47b286591195127e01c86470472166c0078dab108a21f4952886c86cb192434f8035006e00e41a082db27ba014c344849e84eb08e42cd87e304ea0d94342834922f11a162d38685068249140f8835b11311a161b282750b8e1f8c11c859b1eca195c32c88d486cb18c4319893284eb1f8c007886915ca21f41ad86a30fc23dec13a8875205509d6007865710f108e600783650d0a08e4488827510e2227441e838d15ca24742ca800f10e2171c0198037227623f40f8823306b609c48d288cc910b172c8b242398d0a0d9401b8925116a216411c85b313061654442893d12bf195c4b44885801e22141cc88e8927b18cc00788850b8e44ec7b28905068207c4922484583d22b421b2c00f006a00dc1b28649127a22144928239130618c440289051f520aac1a0941304e60e34422493d95ca1924100800f006a00dc4af8fa905560d04a0982f9127a21c448e8273071a52124afc20112be24f447e495f8b3a0d4c0f28b5f12bd2bd61ca87ec92bf003c6d587ed10eb171443a495390fa21bc436863126f125261a987ec927b00e4a324365927a003c572836510d222ac2e3835f071a50a4351436595ca003c3198365129221f487581810fce1cf415f886c9293171c7ca87e11ef650aa49ec00f006e221449288b503c208e41ad8f9504e64a444c1493395ca22aa48bc5a1122d24ae6758ce8922f00dc01c93da922316942d3883c914b0a8439248a1a11e407c9d0484585f252123e8c38904fa428483245ab806e00e42d5850a8f5b16e42ec43518b460d42310c5b9207d17b601b80390bd9125601c8991209a26a223cc6610a961a32007c7af001d0fe631d84bf0d961a3218dc5a10a0d060e8d288f280e73dec5864013a02a2252007c00f0dc6004c49986450e3226440c0864907f2023c02f8033006e018418d84791a39004e00980730c42) (ReplayFast.packedGroup 6 0x347f547a3801a3f4a014c00d005101c6006807081130474044479980ae05b20d0c1a10efd127e08d849e8eff1b7481e93728ec750a4a26474f9afa058c6f6474d8236042a06fc11d094a119c06f42bd857a38aa3a2c58d264108162b6820485b7194c9db4087810e0b6a031c47300c51c662ca92a483630e240d845258afe1492379c347265513be31684ee80bf19bc02f46e386be5162046c1b501191b0e05e94048d6719245c5468b8c923e7216ec64905b90b8e32482e28d0b04bc09886948cbb192453345ed9e063f9a0fac1f523bd083e316820e824b192409245bd8d321e622d5c6571f41153631787a28a23164c8f245098c5e1f32283c62d23a5140e9988e6289df193495644ed8c5a4aca26dc389256d127e018925e892b1644996446385ae5002110c2211e1510ee8428f8f0546472c2b68322883f0d549a243ed8cae49a21d0c4cb02761c5c08243959c1e05746cf4385961e21548e843658092010c0228d5f08ce378a009c30b00250d4e0b18de4869b4054404431b86da1dc2173c42b08ea029423542e188420f842b142db801a07ec6f942bd801a17347e086610a96449490a8ff50c92140a13ac37706f20cbc139c64905c1093683987c6815b003494440078de61d8c056800707d906962c6858f172d05be0b781850a620692123c9a70b62215a0ffc06900ce15920f0c5110efe11a20ccc5bb0f2e1e042398e1080c710ac2dd846880c33a4c1d78e7680bf178428b855c80bb18dc296852f0d1a198450a403983ee099a01bc5b1045e08d40bb819880671b2c9d640139cde35b42338e6c802316842a790a6801f15342fd400d801a00cc00886490026003c01b8039111e243c1a4837f00ba219413981e113262b9428489af0a5a16f412391fb0f7e18349eb405d8026004402f805d007201840318647132a0786019800d0026243c007888f254e23e201ac7e90d4d00360098959001a017400780b30022223c3248035006e3ea41b5886504e6523c02f882902da02a46b540338e32004c4e04011802600444d7803303c21f9c3c58719002627043198013006a00e43d7849b137625e42588a070ca219a20f0c013002226bc38c89c11e6200ca0d5c1631bb500ce00988c68023004c46387190026003c02f805d00c2018c008831f111e27044dd830b06b6078429681ff132a06ac35188650fc2169c7d987cf121e00cc13892cd2909078600989bb049a264c48b81e103fd093638c801313820d6c31986a30fce1e2c94088f8806700cc01b824c83ff00dc01c831a83c301840318ae50ac506ae0078037040209cc0c0948f1d85004601c904d0026003c02f805d0022018403181ab062a0ecc0f088f90f6226520f0c013001e223a057c6b10b620dca029c6352265004e007805d00c2004c14d83530b8e0e34029827903c207a405793150682060e30a83b8815f0784190835300a609e41c6800f00ba0184009829b03060b9c2e380af006e00e41d08ec71e1e07fc3de8275109a0a5c26d42758b1a13cc97641ff83c20d4c2e38f7b1f3209d20f0c35300a609e41c681ff001e017403080130536060c2e380af006e00e40f084ef06ca13b441c83a111963b1c787905d09e647f20f0c35300a609e4007805d00c2004c14d81830b8e00dc0f0931520860d0434282da83c307841a9805304f2171c4178359234a20ca0f0c35d00a60d4c13c81ff001e017403080130536060c0f086c71e1907861a9805304f207fc007805d00c2004c14d8183015e00d401982db03c20af427642db86a6014c13c81ff001e017403080130536060c01a803311320af63638dc31a620b6c9a541e180a60d4c1c692a90e523deca0f405383fe003c02e806100260a6c0c182e706a6171c34d8033006e00e44c18053120a13bc82188b510b20d5c0f085990e9e0604a2b943b1a363b2476283850d5e10ec21484631249014e0098353057a22d41a1895f00a50af60c1801306a6171c1b2885911d20a5e1a2939a83ff060c0098353057a193420f87f90db60e3414b834d03fe0d949ee839510b10d3614b82bd001e017403080130536060c1a98037208621649b5834d11690a5e15e800f00ba0184009829b03060b9c1a980af006e4ae414b84ed208621349b5834d11550a5e1a982bd25720e34326841f0ff21b6c0c182e700263b8c455836527ba0a5c426441fa6ee0d4a15ec353057a417447642bd83060b9c4c5800f00ba0184009829b06a600dc3fa872d057a2424821885d255222e41a6c36d27b90af600986a506a6060c3fc86db0fe23e3c1c687cf11720d949ee885d052f0d0498d41ff8c9a004c1a98905116a0d3402941838306004c007805d006e018414b829b03fe3b3214bc0af002626a413c8352830702bc00989a906a609e40ff80af002626a41a9800f00ba00d401b803900c2060c14d838d1b86107c4608297057a0aec43083b50bda1d7c4c887970b1a50ec3d6441f8066003c02e806100260a6c69880351b860d4c05789a9269600dc32483a11f520b6e19681451c590a5e0c181ff015e004c4d483530b8e1a6c007805d006600e4030820103c2164c0c0829713223c4c6988cb10c72091c2d587bf126210ec18c418383fe02bc4da818305b6218432680af002626a41a985c725724dac9bb899111821fd43248797048d0b6e05789b500be018498a86b31216)) (q (ReplayFast.packedGroup 6 0x19418a460f8c5a1db43c584f70cd605fc17c82dc86c70d8c21b82011c86458c68f44398b72079413e8383068a3e64287860f0f7a10e2397c3890cb20d2415284db24ba1f848e3472986be07948c4470f9fea18247e046f183aa076c13946098a8a3e9a21dd3c10939013e936804e81e30e2486787a081570d3c21d400989d218e431340058b5a429a001c1b700121bc40558003000a03c22dec1d105b9143e0f285b904fa4df496344f98a3a3f02216c3d901f200a21ccc0e700f63fa402b80650052465c21683c8858718cc3a042bf9a9634ac2878d548427153c456415b86223fda01ac15b04260d8401a4247885e120c2d284610d9e138a01ac4bf254618ec24c9003006a0afc0f487d7048e12fc951802b005e260449d86cb07d60b0c76d82d71e7d091e25f92a30c7612648018035057e00ac8ec82470d9618f41614247a0061a7c0f4802b128a248c1f584cd048e352a161c4bf2546486431d84990b7a1b3c271873900f62f5a15fc96706c21b2c3eb895d0022153c31e868505861a5201ac58f057e24dc1b087d712ba476448a84cd006a182215fc1e9057e12fc951863b0932400c89381e90b6e00c403c84f90d160e64397813b0e520fac387472f9f46132c980935a8e531b3c2e9802f02821ce4271866f1c8e3a7c75291d70baa39721ccc2ab200607a4015803107320b5c87e813b0b7a136438783eb1a191c3e4ab880d0e2e23422deccfb1aa612946a644f9897e4a8c89380f901f600ac2de8fa30b3e0e6427c82d305ae4b7426c8d3d1a8a0ec469845bd8a3612fc95191270c7612642de86cf073249ac16984d90d2916f628d84bf2546449c07c863b093213e4921859f099615e421a88290e72027c04d802909c601a40c3866f0a0a2c1a2cfc07b028513e601583a19a1e33c42528d12873300ac0178d231a4a1294679434b883a123215fc3610fae0afa161c1d306290afe15f88a911461ffc44f88c51126476489583eb11361fd43c08062857f163c01786331e621f9c39e82bf11ee41fc401424783d200bc01683eb20063b646e68f3d04560b5c1bc415b8426056c494836123b21f5c4c4415b86c200ac016859b099a056c3878779105e252a109c1e90732084c36b86a5137219544a585b7048e216c2d893f704b63ddc48388b706820a8c9c8881c848f00ac017827d06960d74161820d1252091c397434b8b4616a435285bd13110b0e4dc85bf0caa00c403c842f06960d04161890706da22dc40e838f17761a9481586c920fa1fd484888870e5a4aa44c442c3805e079416188b70c92476c3528f990e5214421a5c96d137240d43b886c91312024c2d5894a848f1dec304421384261b1c6c286d7201e42442d88247109620ec1a587a50ef61824421421386ba0d4439d859f097e1b1c31b802b005e1a9c3a88981201e499c2bc84f90f4e1cc4109856f135a259c1d0881889f300bc0188f8909f222cc296868d0d2a0b448d74751805600bc13e820d0e561cbc3b6877b0696182449d473b8d8e3614015802f12460d7413e820d21221cac48d876d06951c462e692848d4f1b1c8484399936612fc1cc89b28b7b0d2c3cd91f0869716341a5439983d225442de839912e623c4388898f0a5e269c36586950e22263c0158031137e0684353888b0fea173489290bf0ef2480442f892f0b323e242158449117e11c418984e325ba180a388c3eb0b823f2449789bf08560684353888b0fea1de43c0860908d2269c23886cb0b424e9a353c38926e5182601580310b9310ac2c88473089116f62968399873223c22d5c6d3207a40e21ccc95103d220841c389bf0f860fac4b9437f8212413c7dc41a1873206821b8c35526550d2e01780310a5e13e20f4c1e9133a26841a589990d8e0d449ff89970b62214c4b18657177620521a5c34b06e2247a1a5c9a10c9a07a44ce802f069607a44ce877112fa258c3168031005e165c27d879d1ef6268481c894086e307a44ce85af1eee268432681e9133a00bc1a5c34106960dc41b788af142a0a8c3dc838326d10d2e1a089a103d226741a58a1506da22bc5e088148697214c4b189a10b562052161c1e5054600ac017802d06960e0c3a987510e5a1cf410982c30c0e49720f4c1e910a60da43eb897d0b3a25044b189a120721fc484286a7099a0dfa0f4c3610fae25f40f4837fa3b2247a0f4c1e9142a1f5c4be82e1115e18cc4a0859b0ae61fa43bc84cd105d0b862d681f106d64c040c98b0b24ad07a64a08711110217241a481e906fe1f5c4be873b115e0b84304860d06461d4c58585bd123d0b861a4871111021cec457837f03d225042e482e10fc240dc4d042e18fae25f40c98647115a51342b989970b3600442a982e1123d1cee1a4802f005a18cc3e782a30e751c464198a150e2220523ebc5950d4642ac416471187020d24015802d027a056438587111f661fac3eb4833928200ac0168833115e4c0440a813b134243d43f8870d06c20562419c02f0c660d6c41987e70e7a0afc470483386b618cc01880790ae651342cd899726da247a417c02b00624c3201ac779006920b601780310c6213ea006c00d273920a60069348904700349df433b801a0cea404c00d1f79201600690b2855f003415747e3801a427a3e6c00d1179131e00684c68dcb003437247c7801a411a3dfc00d20911ec600690448f5f) (q (ReplayFast.packedGroup 6 0x37aa4a2c6370d6925066cd8e3902ba38321cac3951c79095e12b8f8490cb2194733493d9a22055c73e490992123aaa49dc84b1d09052e0a58e80926f34c46ac85d51aa124ce6e18dd30baa373a498cf6b1e3e17547b84909921236da497c22525e924ae70a8d6b02ba376a494d45f1d7124966f28d7502ba387a491cde902c635e248fce591a0a055c73148ab8baa22aa001c11b0005247615593f09237053c0ab8cfc922f066c12f80dc922b0d1c1b0835d153d160e2bb858308b521361d78e588f631ec4426829492231d24187490f865a0dda485c1471c4524260a48e1e920f0abc7f949059a1234141d88d0680070bb400149019cc63a041d88e72808300f40204219844e0862459c8b31d5523860d682cb11c11f0e0ec87c2829734540a58e2291fb34440a98eaa91f337a4747815f1c45233673188cd1b59142e16b823286733fa419c8374859b19142748493059a142a47bd3af0995086e10d82290b110b360988fff059a06b2479cd171d06055c75b44098812026a478ce831b7a055475b48ed8aea4e32474c8e911da339c0ab8dba91db05549838d1491d334249838db091c714ec2998bf2883310641fd48e18262436246dc2fb170923560f680829153087422888a891a316cc2304085810a02e2466c1531a09232e0a98d16918f06c44fd8383141909e613e8278918b19149d28028918319148dd485b84fa29e41828a6e852b0f2401441d183a24b0c14a40418082216a445c88b1b46046c6d740c5818a031c0618d10917f35ec45f8dea916f22dc5248533148922fe0b18e90917b368c6d981631ab522e617582ef1c9922de29d9424916b057c70c48b39cc6175475b48afa42a3f641724899807a2262455ce5f1cde0ec473e489b807a226a30ec5bb25ed111630e84451ace058c6ea489d913a36da43ac2e91bb12186430887491530f2c03c822b045a08742828aeb0b11228e0de81c31c8121860638860913f06fc0e38eca840f13cc1038246913b36b42ea8dbc881b00bc279840d2445226e020803f1bdd226601f803b1ac1223601e888c912b011c0e58070911f362c716815d1bed1d3e3a78e92910f221c6d3488d8076357a445c11f023237723e1c0430f85221e6d1815d1ab5031668280c51cbd22066b580bd1a0921f6440887c86a70d4c6ba4881818a0304671487d9a2202f46ba48799c4e35f40ae8dec86a70d4c74540c9808603240384875a2fa45ec6c3487183a2075c139486f8d4618c48c0427984f229aa436caab08e62aca432c8651d0921a66fd8e2f02ba3632432c3b11ced07e60fc90c904d1218605f8d7488ab1154935440388063d8a20ac049082a01c242fc02f10bb06f4852452f8a7614bc566485b8076358a42cc0bf0186338a42bc0e1021d022601e80888243048408c8de6878700c41e1485590aa215c0e281b71dd5215e42a8ee103763bf242ac1b9038e070c77248539dda06dc77f437f8cae0dfa428c08f13a5111630e816102be357a001c2410005097612e808280ef01dc03a8d66887f111421f8d57087a352221fc43f08863d62222cf571aa211147b5484f9b16119c78b47d1860a1f42426c3d50051212e75c81571a31211e75c81491b7d21162c887970ef2111c86885d690871b2c7df40ad82660364056483d89d216b42c4483983ca252215cc11b01c20ae407a483383a2087c14e482f8c3e1262416c121024636ba414c5011d2e49aa40ec0cb25960fd21f6c2a3068618cc1f648198c92442240ad0ed0baa16aa0e7c1cf02f910ee03680fd087520363cd900e8fff2c9c1528b368faf18dc25f84988977103c25d47c3819a01c20cdc047039e01c20bcc17903351ee6330856080a7014c39fc73f1f111d46018802f00563482178c65905e11cee12e90ad0b11091e123813b1596273c55c8679150d14fe32482ab06da3e92123c53f152e21447d184cb0f8e273c55385790682091c39d84cd15911cee1a0853f152e2b2c1b6943714ea2f0456342479596091c1bd8ab120e21fc4842914d15921b5c8078ac509aa136499d4619865a3e8a2a0c633069e4dc229fc3210746091a1a4c433086a00a219dc6410931091e5658a8707120cec562824714ea0d24564835b0a820de429f454186922b245658a8706762b141238a7506b60bec1c4831706f23c8a1a4ca8706762b141238a7505f60d645658351139e2ce4563424786922b2c1c48247158e0c1439d8ac906c2460c46489ce848f1b2c1a88ac91ea212fc36584cd154e091c951434995960e2454b9015158e0d44564834906ee14fe3658f3886772a1c29f8ac9139e2b2c32c8389205a1fc420f8a970b720d8443f827914d20cec55c813b0e2d107e7c7841e8a7f14fc5638acb150e19641c4902d0fe23e3c3f986c7139e150453a9203289e2a5a2a0c9cf0e862b2c54383890cb21d4455c453f8a7e174c5438acb202a2a5c3dc83050cca19641c4902d0fe2421456486cd1e6249cc7958a7506824c7415590dd269629a229fcacb150e19641c4902d0fe61e2c80a8a970f724a0429f854122620c1433287f90db61d0c3f8869b1096213c3b78a75062e0a848a58cb70c32047425186e905020eea3dcc62b0c5e2b243b78a748f4f458470347a59f2241923cec34727051e6e2bc84ca86470a8c1a183228ef710cc41447518212452a3a0c1c50dd11cee3649204862b) (ReplayFast.packedGroup 6 0x5d60bd817483830704206422d9b8a34cc0a98f24809f0354027421d843a08b42c4427984f21a924ddc1ed105a08ca48dcadb06162bc20a5c14b123626ea639cd13029a3882632ce1b029236ca46dc5b10b5e4b02148cc730522236a590cc651cb904860908b21023a368a10ac2150a3e07fa416d135200e099208fc82d023d320e069825925f1320620790a4823f39c408f8db898fb38ac8039026913f475c44f817c98ef31dc7914c7b87121964858906294f70d8453d4c7990ea377263bcd8f1bfa000c7774b3f86b22cfa63acb2b060a2d3a639c2911691255e227895698e304b486c431580ce0c52637c12d24ed31b674f84a51bc931ae1858b7a971b0bec1858b8c967f0d1c1b08b3e98ab193418582a3070647ac8d5441988323152450c64d0c562282634d16308b6211a632ce89075e39b2631ce1b029a342a22dc09f27da0282218cb9b08b610c47f780691f85318670a8e63029a341262cce7318b2385a62fce171ce605246d74c5d9df639ca62dcb470a9a2fe262cc14d1a0d315e308832d13452fce32b8bf298ab40441fe4c5386c24562628c4830b4a1182627c3612821313614485cd27c5310e8b39159229a2aaa620c63b097e4352120c5c507d61dfc120846e9877173c99c426b8b9e09aa619c929241a25fa600c5a30d921ac24a2caab202a2a02192c32526e518de31b89448f131e249974bfda2521774045842927c12fce3268659171905466ab8f4502a237425efcd471ea2054c6e54bc186c251325dec4d91cf12e8e586901f22b12e7631e92268e4b2ef460e42b78f1618bc2c6853b056e1c925c5c6230d212e160eb8e0496d3153c34a41998b9e16440cc41e187d607825afc52d0b55251605789448c731a8c2b9859d048d12561e5849488af198431c911e80ff02847e1845708a2169403f845a96bb07dc9d44b5b8b9a0a2495f4b4186de2e7a59ac383064a41da158d40301a63ed48cb41fb83f60ac40be4003817e000a058d009016119762bc857f0bf50b9632e82e51da206f477e4b239bba376c1d78de0964304846dc441b8372070c7734215883608540cd42e5838a0b9258fc30b05f6282257ace731b760aec724418f85be063c20a4aef89d219148d045518aa615440384ae78af215fc2ff4ae583ba231a568c6810cee189a565c57b0b0217fa426ce271afa058474943ab875639e44268e6895930bac3a64ac78fe61e2c3fa90bf2789248e4918e8e958b18ac94d4ab9823a2ae222bc0d508ae46a255cc1231bb92ac67d1937e954f03e41a4496992d23ae254fc5af231d101e91084068cf719ec3378626952f03548cb4a8780d24f9a292c6610a490e4654883911541101e082912114b50afe2038f5c83d300ac15f81e894eb046c6f346978b3a1a5a538cbb72862301a534c62b228d299e2bd8268940f1934819866a9343268452e49cf86b22f024e0cde91d46129475847298b1e16e439449bf8b2a18124cbc63b0931121e2ce872886270c4c4cb415b82b6437a240c487090201c24ddce19029a34220f7c1ef005126e60739392875726e41d683ab1cad26e673583b11cb526d631d91069367055c48249afa5ae3a324d6c5c5135318c430249a78af215fc30049a1a85e286a4cfc30501e11ec63528bdb11622e8a04ac0950f6126762818e728f0b15f42bb87850bf5030e73180c31a29266e21384230c050a46182830b16510a3e147829100e126661c1838d13b5265e1888070932b0bec07846978b2a091a127d059049d08fe34b823f0486360a200c401132a057c0b08d64932b35a40b18dd688033654703815d1c690fc65778aa087830f0420083f08f8b35cc6f1815d1c39001e3e280070e0d0b960e081c710aa0b947614993a24e24a24afcf511c1e058c6cf47638b721d8a312c61f0c49227e0e5904090df165443744398b2210e215ec047057906d60da919488cb0464232485781de257a414c11910ad19760e1889e8aaf075441440058aae0012309c63f222517061cb8612846f193c32e416f837605ba0f0c5c103c106ae72d81ab1ad507761c5823682ef05ec0bb81dc80c30184733499199e2054c6d1498f99c6054c6ad48e19a160824722449f9cee399c6f68ea71d3a070c24f46258c4a23824c5c9311266054c49b48a3914638fc0df8e5692fb2a844588a9091c7238c4be454985be152480142678aea15ec133496d9c2a38942ea8e1e831f063c460495981ba25b24a9c287050a01c2485c953121636ec0a78da69217254c4ac890a92a736c44ac8e80927b23f448f85d511e523f649e8eaa919b0ccc1d1445788ae254a1a4c3490995184630888cd19fa054c6d348cd829a052467348cb91fa36da459c8cd11961754459889d02a634424abc95725c100160c78004931347242ee49838b1a164c123497fa8c23ae24becbfd17ed25e61bb8375045609ca4b4c9691b7d031e06080c71b15232e75b88cb1b7914be297824692df02bc3208374910300941f140af815e0dd242cc859110116162c28e3c92db48ac038496982aa3a124b3c25f21b5258e158802892bf01ec197814292bb39dc6f682ed1ca925660aa81491c31255e2d9821d0b11254e9368fc2908f211c7134145828a051c6a249518b6608d24a6c34706b20d74538494b9ed6373c0a48e3892930bbc1768f2a85d3381c6f882e91bf5251e6bd8e2502ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2e5ba828b175a0a9432c8a2106aa462c5f0428b94420a2c3f08f7b21ea2f82145c36114422dd41ad8b430516107c5f5839b0d462f9c1708479154a460c6238bed16121b2c388447986c21a8c5f38a2121c64ccc17c8bed097e1b2c5b4435b87361964319835b05f64a642b9856920560a36a1c87f88517107c5f58a2116ea0e6c13888db16120a24552835f05162d0c7ca82fb0e690a2e138841f17d6236c5848289154a2b942df8be9051a0a2c51089190c92323c5f686cb098e11e2572c35f14422dd432c887e91b709c45ba823b0b8e0e9c6238aa521f22d0c1ad91a4883f28845ba8c550fe2421420f8f311685107e5108b7518aa1fc48428659083e2eb41b08bbb0d46236c552441f94422dd462a841f0fe118560f286152635239e1c48b7491b70b845f34751810602120c3c2ad030d1ad61328ae48b6316742b9449f8712271a057c64109a21ad4057836d0d62484c24f85b111b631a224fc64109a21ad4057836d09a630ca057c64109a21ac42d885790d6a484c84886d7097a130425f80af09964dfc28d93cb09a6133c9418fcf07c649bc16b8bcf00821d4443e843f1d5e37b44738e95093e39dc08d8769236a3212288c5110c2705fc30941f38fe644fa0f7c1f303dd33ce206826899db04245b94bd58c9245da1c9c393072e2f5450c4ceb96b633a666190ad2129061e0c382dc99cf14b49934ce18ca645224a2c9451525337e4588a8a99170d1c9af465b9a124bd472c450b86ea142c1bb41e18cb607825d1c36117451cee84682630e7501e603c8c8a8bc701e42f142eb80f20baa027c079009d021603c8084937301e44dc4cdd80f24d9210ec079043931be03c8c6e98e301e46384cdb80f2436203fc07900fd2b4603c8ad099b301e4a0d467b80f219ea10dc0790435335e03c920a99ab01e49c94cd380f244ba10cc0790431255e03c8956915301e44544cd180f23f920fcc07903f11cee03c873a88a301e42284ccd80f24eea10bc079042d06b603c81ac982f01e460b4ccb80f241f2664c07926d9331e03c8fde998b01e47ee4cc380f24a7a660c0791fd932fe03c91988d1701e43454cbd80f249da025c079009532ee03c91448ecb01e43b2467f80f219fa65cc079234532de03c8ebc996b01e47ff47df80f21f7a2f6c0790bd9162603c85888c4f01e43134917922e0412659c2e1183d32be3528b0d1461314e82d901f18a5323e1b0838f23060ee2644c5b90b7e30f23dac3eb0f6915ee2bd85810bf5320e08a8113003a019405a4c75943a22c450646078b9a4f4a2bec57d14b517061aa85c10c0e18349c84c55873648223a0c5a718a919ae33587410cd9315687c9351261d307e1b092fa8a17169c0f682890a1649f25bcd0670e9d137e26f8a608f1303ec09c464f96f240545d945b78f12193c2db46a980f204bc3548ad097f701e434590d8849f3e1403c80cd049d2fd6196874e977f440c3a74b8d8cb228022dbc5b7272d2e2e51f90391465245e18286a4803f028497a8067003d238e83289fe8aef01e42bb483d981211cc60f483993f2297c17f8a0c816328a42398a32803f49fc04f80a104ca007c058439394320e4c50447e38b9e20f23c2cbbf08e62ee22c1c64d0cae28fa2beca2d08e628da2bbd2f50452320a287c38f283d13ae30f8b8a89d30d8498144df946a29044f28a0b0342294a26ec3a30889109e5c68c7487ef0d0c62a412581da0492163c3450a1d03de128891681bf030406f4089880a0222049c59d107101e604982c700f20f2c21340938fc60b1c03c857d0aee03dc26f84dd07ee17ec6598092884f135c2c143f7995e13ac274855d058e137c26e84270f090b1e1fb82c6812732bc0499394858f0b1c3f180790796160c07b857d0aee323c644843d012613442fd4093995e13ac27488e317ea024c5fd42c781ee32bc2be84e90aee13aca4f82c70ab91f8e07b84d119bd108e06d84230fc532ce21e8cda9963075416e4caf897e03da4bec8db0d7103ae075859e8bdf0c7443245e580563402240d3c31cf10bbe4be8ad682ef351c76b82091e21006620e8027003205dc24083e285d717942f742e985d20bac1774cad8b423fd24dcc5810af626e2429cfb508b5106e20d88528c4b188c3124ca5926205544994875994a0bac43a4ca5994a3782042c0850b112c7e58f89e9060a27d2655c11b0246379a0afcddd02be385a654cca90ca6196452f4ca99412193450649918abe01824c7c98f1346058c4c88922931f263c6bc48b59cf222d46ef4ca79cd632961768e5098cb319474749499dea252470348eba42623aa639cc731d61328e49b81571261180630191b90c01302e6c78dfd02ba38c20cac01f032929c65388c0a9943180430185cb0ac5327e7518db502a6343a55cd1110842126a201c411081e100a475c641212223aa53acab914ea39c264ec01f0046326e98c809a9933019c035922e992f039c2cf485190a228a264ac9c913ae271c80a89d29927283c80a89fc99231a940828a5b202a285a646c64d23c219b2645c26720f900de7dd8036990b06fc0e38ede95e30cb41b942ef85de3bb20a8cf351b8e054c69e414f82a232140ab815519dd051e5788147029e05546d44c8783e243da642cd4502a63722578ce331b9205247a241479ba238f40a38f44937712444dd4adb8292359a206c57b2181) (ReplayFast.packedGroup 6 0x120c4ad8143105610bc4bd918f199a0b544488cc10152172c4d283eb18ce3602145c04300ae016402a805b10560e7c49a84cd008a248c1098017002a050c1cf8935099a0d34196886706d23a02109c39f00ae0154021804500b2016c109882b0516152449a428b8086011402b805900aa016c109882b11f600cc4de831d060a4182109c39f00860114109844506f60a2c3a8803311de454c3f89085074e1c4c37188368ea30a2c021804504260e7c4678549899a220a145cfa3073e010c022821311061334222854900aa012400a809b0516244c1a6814b07d621041a087510b3a2214562892c869b1c4c1d34213873e201c10984cd1f46202a109c39f04261feca1a87a884270e7c10087130ffa41743f89085223643ec400821326020d3440f42139026200410987fa8ea33e8c490473590164764409439f8dae005c00a8043008a1cd448686b70286209c2228c8b06ee1c4c1cf473580ae01540b686d70e6a04ec413895512ee270c2e2871711e91cd636b882700860114222837b10f21b5c36589b71386416c3fc86db22d2230c980886306ba267c47a472b8b722622389c1ed05121734806470b80861cd20c7c11b031d1bfe0848e028dfb3d342338f4a8def173467946e78092011c29685312756250a1b2c04506ca379235bc05700aa05b22a4c049008601143e244878b8a121a28cc64505bd03be0778963028513f632691f511750936054824c894f0c1417d8164872f1324661424d97a20934192c5bb085611cc23542cf83da0a2493e918d210d05ae2f488ec82cb1df4167816b16ca1adc1a08165167a27d409e8b6716920e5c5a7905f0649029e23993cf2106018c0e283e9014d05ae1b08b6702d61f843518b5523b250445a243458ea61fd48bf42cf93ea1df45b3816b0e161d643f0834516ca3ddc320834109a21b245a4829909321a940799127173643d41c787f10fee0ee41db8f8f0e2a09f413f8a7927ee2cf409e934509b213540ac816719563fe41678910868b0d1487d8b5523b243c45a24345899a2d148ec90f316a90b1e2dc859304fa07947cc8345058e1ef45fe416b9ef605ac4fa4359871e0e045dc421193ae174c10886a7094e2932108ca5f14b6275c2538a4d04fa164c4fc830b0c5e08447e48a43146e14b432885bb23d1084652d89d7145a023c4fc862f094e29342d4863f04fa164c1ac80af09fa05fc814852d0a3208442b791e71419146639592d9141913f6047862f061609f41ac820d0e561cf416280f30939129e13e859313f20d6431a854d0302297c6c28a2d011e083439587d70eda4f2223eca0913ea4aac4e9441b9162041220ac38f16e510261d18e7883f31d440fc80b487a30d1c09e93450e261c6a1e3ccdd19a90c1e2ca836124c1085630d849883830ec40034195881e13f20c7c1b905da2c6a063c40f02461b9a028c519236100c61658626800f001c6fb8031224e370a018cf1f029238b4733800708f637da003ce6709ae001c78f84d31e3a06546e180311e32103c71680e301fe42a4447918d00a100c678c8e2d006201460a68d308063129478b812d01a246340638031086e10f4050818f1e2500c62528f17094e103c08e812d007a2e6c78982150f463c840e08ecd0062071c0dd8eff1dce0b4c4574031807a04740e08031081e464402890a50f0e1d5c333847d0a0e0f4215cc021078e102210ac06f03660fd41df83c2832b001c71681491e3d063e20a8549031d001e10a8f1f032a001c6e141959e3e08546c581951e26135c78c84931e3a1b3c698844301be2e6c78b42158196463469887951b86054c78f4195832a370c3a58f1f000f054c69880071f8906561e593fb0c92134c24c4007800e135c78c400780d6049c6fb81351e3a04b46e18133022e03446c580c7081e065478b884f094a001c4478fcb086e037a0cacf1d1b86103c063802d1dfe37dc08882bb1d9a065437b86fd0dfe085438090930eea10dc25d9197060e223c926419588ca0ae415a8f0d1f9a08ac0ca4215881e3bfc37e86ff0ee6424c3ba847d0836071c25d85d31e42199410a42bb81c2464c15d8d368ecb4cf44414675874e4d4413440338066120c36587650cea138c9aa80330eca19d430d80d10f320034096849c8f334d5406887988ecb12fc01986cb0c762f4c354849c8e6b011443c40338e6a00cc36584830cba314406984bf1fae1a5239ac6cb090617e625f84e2853717e414d452f84fa14ba388c10919c118de3b28114851b0a3483245698c625132288c72d0f2e1442263c591264d0dfe3b88b9f048d0c0e13e8aaf05fe0c0c13e8a93139609f455190390fe20d1c1c18f8f027a4454540430384fa272c1c78aa320721fe436d87f70e2a1fc484287f30f1a1d0c32b85b9107620fc140827f1502042432f8adf14e604ec15590fd06820db44cf83b7155a0c0ca26860b06fe12bc1f390a488f30c2c42d42ff97e2107c5f782ff0d8e2fb432686c917d628845dd838f154a22ec3fc86db22d2096c5a142ff883e2fbc17f8b4322722a943248bf117c217149e38c0106820db45f588e70c2a2eb20c1c1e503050bfe5f8841f17de2dd423c8bed05fe131c5f58a21073613bc8488be6898f107c36b8bee88f32dd45f8841f17de11e45d6914f154a4aac1a88bea88f30c8420f8bef056a18da20fc28b17e10d6e315864d26dd)) (q (ReplayFast.packedGroup 6 0xe942db8b030da600cc3658af7099a3d42369caf920e21fc4842887315fd195632a85c28d6f27ac80a89e88cab0dbc7da45c38c82484c057849d1f46135464b8a9e8b6f07744cc45b5814609aa2b4c13d26c20e044c64555871e22ec7be91688aa34f6427145498152170c1f586d308da11bc29684710ae24474301400f8b961224007452586160e048d6945089eb163c315928d07d61eac80d85b7210a1f04a2683b125fd137620784131ebd12362a5866107f110b67d181412202004a077c649158d004e00980ee83df004c0f7442380261d0220fc013084502b600980ac873f004c5534365802615421a4c013273d056e009815a812b004c04a431380260c4a147c013051d0c7e0098952863b004c1a442d580262562157c013120d0a5600982948517004c462426d802610b2072c01301c9021e0098086846f004c3ed400d80260032109c0130ef50566009930e8287004c41140718026202202dc0131009016600982ae80af004c931405580264262024c0130f99011e00986e4808b004c3e3404380261efa014c0131fed006e0098028802f004c0384015802a22e4653401598f23782009c0130426015c02a805900b6206c408882b002a209ca0487f1210a0d843708569099a1cd200ac043002e00540a1805700aa05b4009801b101e084c40d8057002e0b5454f880b08e6232c47e836d01f9010e009805700aa016402d882b0026203c00988110426206c021881f161e1fd48108797251a205c00982131036012402384cb1f4615fc40585270b22339a021c0131022084c40d804709963e8c21485251016494c40b401b8516004c0ac87fd09aa006c0238043047e01120acc01b008e010c1328271008b004c02b805900aa016c41588110cae0114413858f08e21caa022c0130426206a00dc6b70036015c00b801502860cb426a84cf12761ce4136401b8426015402d8fa30919004e00b80150086011435b8159046e134426a80130d6e015c00b801b00b60b541cf8a9f01fa190424c831b07c50b5602b805500b2016c9fb82d4846f004c057801b00b623aa0acc14309b9004e35b8017002a010c022801309a205640a1887882b30564921805b00ae015402c82d50b66004c26784d10d6e08dc4b48493287d08de00984d10d6e010c0228bf50026134435b870a82b3004c26886b7002e0054021804510f21d3c7e3893a80270c7426a80130d6e05644ad823706c9056600986b7009201144e0831d0026195c18f85b90d761fc438682130d9a1adc02b8055002e005400d805900b6107c04d839f01e603f431d899707c613d40a1815917f60b841a081570ce60a7448244f580ae005c35b839f01fa010c02284450996052c1d1857906520b5c33d90a682b3005c00a813b02861c5c0ac82e1119e023c41b439f802e0054308839f0285107e18e80130cae0c7c2dc86bb0fea408410986cd0b72004c02b8017002a4a8c7d191d901fa04ec0a1868b0e2e198446f88d3283a239218fc0130d6e084c0248045136226ac36c83610fe2270484284cd0d46249c8ec8986863b004c35b8049008a1552009c6b70086011418f8883063e1adc1098055002e0054021804500b6050c491832d063a25dc00984d5206a123218ec017002a050c35b831d063f005c00a831f083e050a18fc31f12ee13347d182fe883f13d418f82130d1625ec4b589770c9616e4266841f0d761fc48ec908521e6258227ac31f042625ec4b588a712ee0d9c319858f2536235a1cfc043008a0d3630888e9065a263a18fc6b700ae015400b80150516004c18f8a570a7e3f0c07e8610863f0a2c009831f1b0a1adc0228043088a0dec109897b12d625c447f85b90c9a2c3c7d887f110923e3c12d8b19114d0c7e35b821300ae015400b80150136184407e853f04b625ec4b5891911fe10e442440138d6e084c02a8017002a010c0228143127225ac009809b123211cc1a9832d11f9004e49c8017002a050c35b80570092010c02c85af1b0a20644b8831f0026229a145c21300aa016c26a92130919084e35b8212846f042447d42138426015c02a8017002a006c0218045028608dc14580330d96026c1a68923065a23a407e863b097e138c5ce8498869b0124442880f10224a5440b428b85160e7c1a6880f1746207a1a6c017042600540a1839f063b010c022892306c21d9211bc017042600540a184c905160e7c18e834d199a51041e58237101e253c43b862b0c9a44f48ec87f5127e42fc2ca86e709e908de00b8213002a050c02a84c9063a0d346288c87288211442e5805b00ae016416a8ccd073e0a2c2da881112ca25c443d86550a9244f48ec82ab06d608dc4b045b5802e084c00a814300aa132418e834d18a2321ca2084510b960a2c2da8817103e476440985310b5516d600b8213002a050c02a84c9063a0d346288c87288211442e585b50cc61a2a2dac28b0cae005c10980150286132418e834d199a04ec2a487671111152600b8213002a050c02a84c9069a3144643944108a216d4666839f051604ec35d87f90db60e3c613876710d50d361cf84cd0516202c20f89130b8a0e7c266828b042604ec38b88ce863b0e7c2668017002a015c02a80490036016c44280330136248420f891307d612fc31d8c9f093203f431e83e28517084c02b80550092011c00b80150086016402d828b0b4a) (ReplayFast.packedGroup 6 0x3425f86cb006606ce0d9860283f3003425f86cb0066138c0d9c48b091206cc0ad41e99d663a940448dea836718ec2d08f9f24b200a48d7415b862618ec24e812f197a056c4408214801b1b2c5e984bf235e42ec2ad81b300b604b489387890ab200cc2a7821515d6178c006886500c20cac4b741b3801a123436590bb17a6153c01984bf042a477401383ff004a156457583cb235e449c296864b06a217e4206812d02da03f406586f7074e132c28d813b1ffa0d040f484df009606ca0f4c3a7224e012c003886f047e2bb2006c4bf0d962f4c8d790bb0bee17e406b812d001906de7e5843e836b0cb443c41b397522e1c3b38af2831b16644d440978c92441c324809703de03e424e40978b6608c411a818d012e050a0d6d1af093a126c28c8522832b10b465b418f9d1a37842528e88830b034447b416fa46a05ba0bdc06b00da1ee43424173815e138a0b7c80d02de203408d81731fc63fa4320926712de1ac419685a3132105ce21b880d2582517c4068eb902df046c0a3d3fb028b02bc14c4137823603f401288ea82374f1c1b6851b0c86192484880af093223ac91392e709c504660f28568821f2f3c494410b827a0c9a07ac3430a49038e3b98e8e806f44e401b40e198ae23a2026c6450099033e30f87648187101426e401980322b2a059c76d056d0236069889e809b0f7c1b28fa680970ba44a4403f878a0ae200ec01d1f4649fa00ec01d021e388a00ec0e1021e052c8938de9003a04bc16890df01d20c5c0258ad10c7632f424c8b851c0a198406181b3250e3ac45cd8ea303d2022200ec79b003a1cec0878c59003a03848938eab007e3ac42078de904ae030c12e83a704be098c72981f90b1201a40468fef009902360158d14809b038c4e0818e807f043c268897e803b0384893803f003a0384087808d1d6202cc0268d1481670734702408d81ea007401f80e10c4a06b4338808d05a20734918408d803a043c4ce82531f090136070801d007e03d40878c59009a37a407188f91d1e2b24380811b007a065475580cf011a072c129829a811b043c4ce404d837e070c724846318c100fe0708b1d029500760708b1d01c200740a582d118b20b5c72481bf1ca60ad407a912711f237a443a80e30e9a0b6438486650a061c9c38f81b5030a05bc28684f124923ada00ec0e12432043c47c8de9003a01b4098812f1d62316443a8b1f0c76280425287991d4500760709219021e37a40718e53007e23e407a80fd01d2007405d80cf019a3aac63081b7011a316408d88750216200c3838701009a1b7c75884931d35023666b9236803b0384074801d021e486407a80f3016608ec0468cd7062d02366f480e311f2394c0a58c5910ea1d344f487090e4e023409b8e4902e60b0c5058b1f0a061b14419410f963a038207ac0e1163a25fa070c61109b2161203fc0d300fd02b618a816c80073a1400180f51b22030426b8f40800702b407080031d0a03d63c38dc9231a1d2c0a240e18f3e3d0c3bd8e01094a3cfc205877c800702b43cf877b1d0a36447a18e01094a3cfc3c38dc9023200b401e80e11e520aec76a800302ba38cc0a78fcb044210dc00381c31736429479d938107860efc94e40038f0e37243bd8e01023202b46c8879f1d0a038479482bb1daa3d0c2528f3f005a00f426b8147029e034411080070386000c5cd90a51de20ae48db938081c31e1c149814e815b1e7c7a1877b1c021e1c6e480e1023202b4087817b036612d43c886f901ea0ad438e8e8482f702b43cf8f430ef638043c38dc9023200b401e86e8821f02b43cf8f430ef638043c38dc9023200b401e86e91e521e7c7a1877b1c021e1c6e48119096a1e3c3c887010df220a417e928e815b1e7c7a1877b1c021e1c6e480e10232103c2058413080a114c7a08f3b1e8e3cfc4b480ad1e5205ec08787030df20bb43c1846485db11540a7417b8ef63804176817b1de11e7e26989690f0f3a143c387d31e811e1e3cf8e331d0a1e8c06887871a891e7e3cf87a38f2a3a123cfce851e8a4fec3248069019603446c88d450886134c3bd8e011e86037c79f8799a0220fd23c3c14d1e891df65cd8f3a828b0514719477b8ef611ec742477ba24e051a3bac3af000d147e780922688a710142058f3f078a3cea1a5c5d30695105e63f84d9199d05ee1e28ef908a6499428f817b082e16220ecc1d900a91dce6d981551cf10a76438829c837306fc72281c30372396c2318e508ecb188c1658cda8b6f16dc37147578c923e9c136c18b04d91d4e18f81ed0b6625441188097031a005a3a8c4bf132d1d0634583a28e6b0b2465b472b996a437a124d0f52016092203fc22521ee1e7c98485cd00fd056666081588e27050400d470d84a24baa385c28903da4e2a31bc6370256449c8d746e784b20e9a372c36d0556183a369c2df25e23d82353c62b282e43a208ad12702560454089849d09360094036910e8b6f407c82d405d8da62bfc36b8b030b6e017437286a713b51b9602e862b21d6299418390e915fa2c2c57b46d38b6e017457d865113b62c1482d8bbb0fe22994842825b10e62c0a353c7eb0db64ccc57445b7960a017456e8afb15f22c343f989db0e86197c574405d96022c142db83a515f21b4c58286c71b0a2bdc1a88aff283e11cc2c887f51e9a1e5c26793270d4e017457e46d3960a))) (q (q (ReplayFast.packedGroup 6 0x1a843f3878b0fd21de42769131149a12c43228a37092a12620b7c0930c56163c09b86a10fce1e2c506928109da14b47e48a4c826f283465480930c564fbc1b08137289a27e43f487e723b2192485f878b278a293209bcf310fce47643c59297149902c60588093230e14ec3158361099a51341ad87e107120a6c8ec89fc81632284049c0b114be05bc52e80930b5e206432a847c8163024c0b78a5d14521644057864127ee12644e98851146602c41e5842b281637fc2244093812605bc52e8a5f0b7228641c98347026e28a42c8843913a602bc320825b093228cc0588165079610ac1518345166a1de40a68448826f05bc52e8a5f0b5e195416389d2812705bc52e8093145216bc52f865513a60b1c50c8819026e0592049ca5f284610dc0b78a5d14be16e43fa87f10f2e3e3c049825b27ee059450c83930f9e0c8c8ab89e303be15c409d801d146602c42639083108a22dc13883a304d5024e3cb872d0b2210dc049816f14ba297c2dc89d310a208141ae827d149208343098d42840b1e5c3968239086e297c2dc89d310a20d7413e903f041a4c4427982048473297c161877682df174c049869f0d99024e049816f02ca297c2dc811b14ba0d84001836b13a608e487787e105873deca114239899a28a48ec8583031a2922049ca1914be05bc0b2811b14ba08e4266851b012628a211cc72f1411024e52f85b902de059408d8a5d0b1e28641aa809307261fb42b8823913c6331c9e68a3f14660ff452883eb102a3d2c12c80068127297c2dc816f02ca046c52e8a1913a60e4c049416f858605bc9098a288587297452f8f3105771f847bd8b8a8573436c6b8832d1add099648a8264856f2b5c1828a9085330e241828c8c817f02fc1414297a0ce04e20afc15f1cd508fe0328fce846f32e454b4221881e4642103c5cd0bfe3e5c656823e8063192401841a5976a2dec14b89448203280c0528b93040e2e62052cb99020216e45018221172e06942e080a48443280c2e98221046d040659682990fe2421450181011e622e5a080c2210aaa2e52052cb6d1712195c2dc88d911ba0adc5cb8a0328121fd43f987f10f021e348428b810d162f04305862b172a19845c883eb0b5614dc29a84a9095e04048528477014a11b215bc25b048e2e2432b8bbb14050a6e7bd82998a1e280a11bcb95173219345c9825b1776091a110cd8516ee1b1c0b7420784422e540198b7706a22e5c103838f046d08861108b970d92046c4e78b2c840f2e041038b77099a2e2414c8b950c5642da14cc5a7040e2ddc2668b890b361b2c14d937305321fc40458f8f210a131459682b715da17346618b5b05121c2c85693b110863f0215bc37108462db214dc37b073a33ac57642998856169c9b987f50ef21cdc3c09021089611c45ad920715da15245c84237899a166c5348b951712091c0478b8126e610ac3fa8779089a0f2c3a84221840e2ddc2668c52840f00cc5ca862b26aa51048c68b8917022e6c58687f50fe21cdc3c090211f1e42141038cc915da0e74054837116da33040f885cb17221dfc1f58549033e364c2f38674840f091c1b4863883fb17842f5858883b70b740ed8bd481b7192410380db01f6127206dc2ab01b2036c301822103fa17ba110c06f00ce088437842078556036406d86031336081c098822100ce07f43b580db10c9088600b82371961081e15580d901b6180c3788ff303fa1daa06dc0db03fb03642fc40db8556036c980833d029607f490840db8556075c49d822117a9036615580d90bd217cc06d8cd10679036606c84d505561924432829928c63ff419e829b05a64abc1e682b70006001c75d8e4b040e3a7215bc12f083a122c7db87af0ce90a6e17194631f6e4d441d385fd274632b4134429989aa0364432829905a625a214cc4d501b2219421282ab05c6122c11b40d981b23f5c3e986b2832f065c5ea40db8556036c0eb8b5c8527076c65841c9839a072416e41d783ae16f2132c3770005095e6cc86610985094e8c6887882a70ec40014145a24e211a09bd2ab141104ce14792be81d3133485b40ad996613a202bc133015900de36580110d290006000814500021364973810d00ae02b496e81510046001c0a785db04a5008e0118585029a052467740239b5233fc0a985848003136400092e7021a015c05693fb004600dc58f8d3d029a3cd201bcb1f1c5d008e97384d901fa009490c93fb02da032c05d810d00ae02b496e8023000e375c7178cff038600ac2698e3b01120fd471b40238046057490c8395029a3392011d2191c1e053467d400182da032c973810d00ae02b496e84d304ca4fec90c80fd01d218ec011800118de19840d780370672095c1d340378d8e04da000c02321fa0e8c01b8001052606bc330862685271ad46058c76806f2cfc4a686c7006d099626992a284af0dd41bc81f1019626ec13485db0afe132a129c3af17bd08fe2ba8a66846b463413241d387623cd20d9d3571cfd056e93a8690812f37a426c8e0e80b704b496e93fb09fe3f2c269809680234a8c3658033025e06cc271848b0912016c0e9801102b506ce137863b03661aa41fc41b38d9600cc33b81b283f31b2c0fc82350bf107e60fc800d097e122c2448349254508d6006826f03f108c667a8d3f094a35020fcc00d097e18ec0fc82310cee127439a8c708463) (ReplayFast.packedGroup 6 0xc2c1b18179033a4fc469940ef803e1b249fb8ad51f6a3014047835d0c8202bc48e849d09322e6c89382311855031e36486c70d4a024c00f8641018e2d0456b827d01e203bc0858b8327e613647d18af1056212e411f81aa82171b1c364801f0c82031c5a080f101de1abc0858c0909aa463a085c6a515ae09f404784d91a0a157c13b92e31a0d03be56b835d0d4a09f47da8c0927e603ba078c64116822b5c1ae86a504fa0db429f8fb512fa3024077c08f1eea4b7c69640c78d8e007c5ee86c90d4a024c06380a715ad031e364801f0d8e02bc3208499093a1a9412d92190b8630bc5cd84d909aa20f4021cc6d1d51007e36486c7003e1a9404986c90d8e007c35280c700862eec32c80f0818f031c077834100861b1c00f8a9d06da05944ca8a8c818f03bc1a080430d921b1c00f86a50b72042c0b786c9003e010c363811904f21a94077810b0d5e077c2b88ab3018e10bc2c48abf0b9e205456640c7803e1b1c36486a501de031c085804315660e0c19086ad06822aac1a28797098e14b4814837305ae081208cc6c70d92007c35280ef018e042c1a080430b72046409b816f8eaa2a3209bc5b90ada04dc3de8b150bb1046636386c9003e1a94077810b0682010c08c813789b62a3208ccaab0b2216e43de886d0bb9042e1c183410b721852063c38301de0d0436486c7003e1a942dc80c70306031c02186c90d8e007c352898301de0d042dc8a8d09b61e943de813b0bba3e8c43640c78086007c36386c90d4a09f413c80ef0d5e0d042dc8a8d0eaa2afc0ef85711566205456685cf0b1210bc06340ef9f6a03ba078ca8d17e62eea077c0430d921b1c00f86a5018e024c5f98bbb151a2a7455f8045027619e2063c5b906420d1c0d28439151a196415293910125029e1a3827d0231010e363801f0d92096c0b286a517e64f941a0836f01260e4c81687f10ff23e3c36d8b19076e129c5b8401f80864f9400f80a70d92010c0638771048e2a2c0778a7704720a841c4862d0c9a1a6c3a1878b114a0b6c89884a3157903be54d8a8b0a7e04ec4e886791579031e364801f19be029e02193e500861dc400f82470d8e029c02e80f0814f010c3b8801f048e193402e80ef1175010e00f83410d5e010c12d8819014e267c53f40a780861b2412d801f11622a2c1c188b100861abc40c825b0682007c32686c70b7222ec3f887f70ff23e3c38a86db106a20c4063823b192a0e8c866813d10fe183415383b7064e09c4140827f03be15b40538a890b6a059a063c38311761fe436d88b1266a298a053c8bb0fea1e5c81085330a26031c27e40438682010c09b80a7021605bc2aa89fa82df0c2c8328389219d042e59286b7060a0a32053c043026e16e41a0801f0c9a22c41c188bb0fea1fc43fc87810f2e3e3c36d83f70d6e29bc4498897021615b40f593910caa2cac1db87ff05522ca418680a6826f1b240d1841b139e285a021c6af0d5a0d0400f86c90d8e2d0409b804300ba03c4123413794ee273c4e840f193ba11e4277405d871e127a021c04300ba29bc2aa89c680bb0c1483287f30ff24b6436d88c91389010e53b810513a2245c96c875d1191007e36486c703a2007c1a08105122e03c200fc01f03a21b2402186490f6614fc833805d0c5a19240829119096204dc5138a3d0ee20804960849905be0d740478230826f1dbc1bd91530ff21b6c0828053860a014a02ec7710202291c3d083050ff21b6c029c35d1191010e364877103a21934363831700ba0494021855d026e0c2c1ab8f27020a0a8402989851302291c61885bf20ae14e48d2829918f61fcc13d811d02121e2c335405385420d5c1858053079602bc19d4137965e2d4c5ac830522e10496316862f16a501761c4810480871b240e8804300ba0d5c9b5816e80bb1934597936715c5010e3b8801f040207dc2e7805d0c36187c35581f5067a010c2c4405d8d92074408287b30d8e02bc35c85750ee2017419d82df0da6069c295405d860a193410a82df22a61fcc3a1878b250214b4293819f204a0bd45a6810913e5007e0e8813704021b243638b6f060a0e2400f84f122e228541358125062e2cec88b835726d60604029805d1d9e0f2c2e7937b0c3602bc24c4125826e1b240e88a170d920744135813716de0e241d18bc3024a04241ae8dfc84d704dc36481d116de0c141a080f0803f04dc36481d116de2f2c2d4863f0ee20d0400f8b3b25b208e63f987a0803f04dc32686c903a22dbc1828bcb0ee20d043ea805d0c7e0e2410080af15c2193c047820505a20e8c00f8d3483a307441ae87d083a308e41bd838f05360744080854d04d5074614d8239071a0e3c0e881f713b10a6e14d823884d71dbc4f441d184d61f6411c838d071e0dec100864d0d921b1c14d831b163e27644f4862f281a4cbc2968a05205248540e8429b871e231a135c239071a0e3c2c9827d0b721cb43cb85d925fe14b429d81010ee240a41a0817f041a09ac46341d18b9e07448e0426ba05218fc100831b242a023c50289d913fa173c29383dd07ae0fd211cc27d117627743fc81010db6430c3b8413791620e0c0f282390b7209f445d89dd0fea040409b8770847322c43648104840b02bc24e41a388362cea0b7cae306162ce44f040c7a79e068c39380c6826f164c1a08510816302c4506813702de28b4049862b0b1e)) (q (ReplayFast.packedGroup 6 0x15cc351862b175e2ed42a38661097e0b021cecbb9072b40e417f439384d20d845dc8bab0b8a196413483930a8a2ebc31889be87272ee45d582690b8a0e4c5da82ff2072283c25b87f3073604242ca859d0e8633845d78a93115a2cda1c9c885006e146c941438386c209a21c0c5cb1dee149c5cd821485831a4c106868c85430a84160437f803a0dbc308437985a2015a0c2c023030a211a10fc21f10590dde25f92a2810707dc0414375a0b242f42654373843e07921b8d12712450dbe8938882868f0d841a382d885930e8c66683a6841b0834344867d0ce602b665b82c90939007e00f80ac86db007c60f4369803e2cca1b2c01f0a150d8e00f872486af007c6444351803e2ffa1a4c01f14e10d1600f8a7a8687007c59f433d803e268219dc01f12f10ce600f890e8657007c2ed4275803e09d2193c01f26090c8e00f88248637007c4104315803e1b32187c01f06ed0c3600f8b8e8607007c52042fd803e25ca17cc01f18210bd600f8a3485df007c4f242ed803e282a174c01f180d0b8e00f8c1c85bf007c61642db803e297216cc01f17890b1e00f8b60858b007c53042c3803e2e1a15fc01f14350ade00f8a528567007c5d242b1803e312a154c01f14b10a9e00f8c288547007c5d0429b803e306214cc01f18910a3600f8ad88503007c5ec427f803e30f213ec01f13ed09ee00f8c0284f3007c5884277803e28aa135c01f16f909a600f8bb684cb007c556425b803e2b0212bc01f156908fe00f89d48473007c5694231803e292a108c01f06e9083e3db909d09960cfc21984350566006a106c6730cfa1a24395849c840b104420982be813b3364661809c8287019403584c1028501f6206807d287907d600f845883d737540a68cf083cb007c1bc41db9ace053467140cf95b6356a05bd18d016e436c041814b0c220194067833e83af1d2c00e41d1803a220a0d8cfb70e96138a07ac38d01e9069600e8394834733ec0ae8cfe833b36940ae8d5c8307007c5478183150a0d842668a8123b22a4434b81011506195c4d641839506007c5478a91138e43d43f8908506c2459c87d9159229a1b841238a8d15022c5c5454181894e246a0bcc01f04c905ce084830e82df384c680814d1c91051e3b086be826f07b41348fc10466326464e81ae825f0e8c632412588ce3c5208dcc3515a9046666b8ff2821706c44638381082903d61c592c881e30e3c1c08bdc81df0d7408080c784fa41941c48760815f37746b681631cd5029e1818aa88143129c080405f825e095c34240438262154200fc01f023602bc36b86412426203424e81471fd24f640b9401f8d8e1b2400f805f0f62007c050805f018e02bc32080a701de19540218a1d178e12743c2921909b213546768de48087007c063805f0142029c07786550c8202bc4588a0d01ea2d1c24e8499169648645cd84d909aa2d44239804281df2a844eb80f514f9029e00f80a100be1b1c12d82ee814303bc050877104fa0d7402f801f015e2b840538bb9026e1d7c9a183b8814f09f41ae80a703ca28b498887310f92420c51b40a1803e017c0638c7501de192413e801f00be031c36486c7014e2f34057853b01e202842e18bb88143080421b808f0216046449780a1150e399208cc201086e023c0858d051a2e157c54381d90931042e973810d25be458c2b38d2e81e3007c02f80a704fa0d741008fb51772023c26c865a81df09f4100801f00be031c1b987711f6a316c9f984d91ee9017e00f80ef06da0dbc3568341018e1b2405780f100be2d8c185862f16c62b548ec8c370f96046202fc0f1015e007c077836d06de1abc35680c70422017c13e849d1f4610bc90c84d909aa4e64578814108c202640d5405f893a126421691d91f4610bc90c8cbf048e13649cc8af10662334402f853b117d03c600f80ef06da0dbc35786ad0682031c085812502de29f4185821101e21d7496c8a9082df007c077836d024a042c05786ad018e05bc5a3808f09322d2c1e5940b1bfe17220b7c27d0d5e1ab41a0830b077a1d7c3ae92d916fe04de3cb872d0b260d040479311041a15bc3094125815e007c077836d06de1ab43648ad5180a023c24e84992432116c5cd8c2b09b20e82085c0af003e03bc1b6836f0d5a0d0406386c9021630dc56a8b630f9604941858119893a126407983cb0e7e0b12085c0af003e03bc1b6836f0d5a031c36486c7021609f462d93f3011e04645ab830b09b2341c3608d04823309f42a6849902322d2a085c01f01de0dbc05786ad018e2abc1238499156e0f2c2dd84730df503c64648a9081df007c06386c70ee203bc7da80f10c92096c3b7891d13060dec085837f0a7604dc0b782ab056e2a44329860f0eba0eea0b7c53b05560ec454886530a0e05fc16e81db25fa23ca09bc2b71522275c27692f3119104661e5861c8217007c06386c90ee203bc7da80f104b60aac3b7837b130624741ae827d02162fe40478d2d03ae2a64684410b84fa0aac29d820f02fe0b7417c83b50eba1b943258cba81e3007c36380ef1f6a1b243b880c7015e19049fb8f770aea03c4311882f20f2336c969831705be214c638855f2646395c47985230a5d03c69fb86410ee23e949f8814711d23f8c7f4855f264603c44d9890081e306cc73440ef8d921dc400f80c727ee3ed456a8c0506ba023c0778b630f96) (ReplayFast.packedGroup 6 0x4a3415b8797012a14b407782310b1a0292077cb0b0c4208fa059c09500c60b141818199016608c47e48f8b0a5a16ac15b40b3a0721fd481084bf0c921634a0e82b70cc20bcc052d0390fea1e5c2dd903f25da08fc9e682ee812b018c1628303033209f404a90390fea408405282b70b5650742968fc90461029681c87f5217e12fc31d86611f1608c417986350b1a2ec204ac27d086e0c0c32b869b0646174c049862f161a1fd43f990bf0f2e1e2c04a82310b1a14ec1c2916f01664f3c3d684f7081612cc2478477037a0f0a04ac27d0c5e1af2031c095015a018c0cc80a501de1f847bd9039028d03be8798fa3027602c4063879d142502968ec8062812b02b403180951476476451c902f21e5025603191d9015a066481c87f1210a1fd4810806321e629142d583eb20a622dc0cf863b097e26d420c8f3113e23e8c9518eb50286039c05281a110e602540778246812b07bc95880950ea60c7c16b85de815b02b452180630332066c8ec8a4c833718c40cd8a55283a1eac8428bc0833702c4063c661032902b60318a1d06aa47647d18a4d02761a8c3f08fb3241e2832031c063145a174c2be8199099a163c2dd85d3015a1fa43bc87971f5e365c2eb89d7079614b47ec8a4d0a761d4404940ad9e621b8487d87a913f20d5452689d705c22872031c19b033240e43f890851e62018c4f68649018e16ac51280b1097e19844cb80ad0d160b0422b851b23b9031e81c87f1210a3cc403189ed0a5a071451188ad1396031c4fe41c5a84e40e2031d0390fe242143fa87970f021de42c78473239a018c84184c7099a43a41f383e9038a365c87d862b079e1c842a1419b8b1e06642dd8a4305fe13340cd89ef03c21b843d490fb06aa273451c82e114210786239842b0fd21f843bc87810f2e3dec6cb844b064a018c84190710da2090c36186f50781066e2c7863306ce2e343024199946e066451889ff05ea0d8447183890fe249cc1ad90850c6228cc6278a2f097e404c50f4199946e066451b819b143e0bd40fc8a3306c21fc484287f30f16193417a862b0d461af4517419b946e07e451982f50b3618ac1b085730fc23dec0ccc7a113fd051e8328a00814f0d841ae828c8013003402580a70012066c1b08003033204ec967838f1f1a0c54266814715662afc5558a9d0cae10bc2d28ccb0ece29aa0a3c00d00960e3c1264009801a012c053838f06c2066c00181990d9604ec7c68377048e002425f882f25462e6c1ec912709b239ec0098ddf1cfe05042528a94814f003405383610006066409d814700960e3c32581e083333e8c9bf84d90295051e0068361014e000c025838f033204ec02283a31779029e325800d00960e3c1b0824b0d7e051c3f89085053e0d84006804b071e192c35f87f1210a1a8c1238fa303ca12fc8d7863d2246503c053429f9f46313c555824da3e6060a125c00d0096192c1c78361027606640f0c1e10d7e1fc484286a323b2091a0f0c00d00960e3c0f086790305078616f82ff0c56166c8964199801a012c1c783610cc2060c33c8abb0d1e415c12387f11882421462782fe809700340cc8ad500962abc1b081f903c10666006804b155e2b0c55b84730332186c12584bf0cc212645679003030604541f581091c161354704424b801a012c557836103c32b5c7c187eb0db60d7a0ccc00d156e012c5578ac3049a29b4239842b06c2078456b8f8309ea1fa40cc8ace83c32b0c55b863b097e126416083cb173614b443781e1048e14a4567404b801a2b0c55b836123b23e8c34b8247027618c435187e90fce42fc810878b04962b54a0e8acf0722012c65b8195053e0bec1f843918c36192c33093c515ad092e1b091d9048e1a8c3f490211f462b0c55b80332882169456b83cb173651144378acf0a5a172c9d593f5049633421afc35f03050dde1c783610c621a8c3b187e1157a3dec36c435fa6662b5a17dc38f0721066e0cd830e80970c54001804b03371a2c0f2404b862a05e2006c18313ae0d841c4835f001a1b2c4e8906524e61fc431883d6801b275c17d8361000600341688376801b275c1b0800305f60e2400687a10fe242146278fa313950036833910300963d4432484cd001a272c5e984bf028642ec8ec86611d6a51dc0cd435f93ae0e241b0906913a50bee4e6838906c21a644e281e50c66150417d8417000649cc4e489d1008a1b2c833831713a637e41af9119094614221ebc247210a310462789ca878b0794001402f805e17921dfc2890b9a2d6c3378f96877b04243d3434f8746381a055c0ab0fe20d3c8bf901d1f250eee7ca816485bf0b7c1b08c2f181e28fc16f90f50fe242143518c4f1846476417f409381261a92102c41f093a126420e80288187100c10280c31ed10ede19680db1fd10ed65bc884c87433cac6c681631bf50e768b0840087273cac8fc8e068107020c86d833e809f17342d381ed16b6013c3854383821610221afc64d0fce1fcc811926085e714b4160426984d22daa063c35f018d09a6134836117722eac17f90390fe61e343a18bb90cb22eac1c18a1507262ecc17f83eb0b56283c296839b021212bc256861709620bcc01b866717690e4e5dc8659282a2eac134858f070628542b9862908320bfc08a83eb141e042c1d186fe87072eac1c98bb304d2163c1ce87f1210a3cc459b86490706)))) (q (q (q (ReplayFast.packedGroup 6 0xe8c203810902b20e8c203817109b237820b8d12702564a8a0acc109077a381c64183b4828f03cc6028bdb0b364d1a0a1c5c50b7e305209ec00901e70a8c15482990286192407982a7021204f4345866104fe0d5c38b813b26023e8c11c827b097e023c4cb863715620a6c5cd83eb19ed04f609e82a682870a9c163865f0e8607ca079c39b054e1a940a182c70e221d0c3f980f282871a9415381090c920c5418286371bf64bf46f6413d87a20a02083c21509361a2c07e410385560b7207ad0d71e9503cea0f91530d4903c63a790b5109903be18a800681d303147db885880bb03a41d5800300ba083418b405d81d2120472c8d09075623a4169822f1c860824004805d051903a624083ad123d02fe26c80e909a20c5452f82b106c20b7c5d38387021203bc18b92e3017e39ac21782c881df1924155868b0c6e12743318ddf1bc20b5c19683a7262e0e7a074c31505622f741aa84d914be04f407884d109aa0b7c07484cd181247647d19353288230e40758b9b0f76063c56b8cc9074903a67408e231d1e0c3c1cb83a4817f05941588c09099a297c1b08e812682079400e837f03a20dbc11591f915e901ce26c8002803f1994007c00f03f20d845c587f1210a313c3518a2914921694039400f83f2297a005c6650016007c162800f0b16166c2ca8a2d00e62932059c6e30011007e332800b003e003c2c5859b0b2a50644fe810100e7120c1f0943e803f066433282ed161a0e2418287f30e86007c314860d0c5e18b4178827d0462067c34586630a8a4fac304401f83322c343fc86db0fe61d0c3fa9021217e0bb418283030b8a1a6c88c8a07096214b400f823109ca511415b8381033e409413e864909320f2c039858b0b4a169c27d827706da08fc98582030f2501ce332800b05da0c140cc85c5140e14b488c84b106062c343fa90210fe6007c1189445056e0e043a1819f204a09f41c485cb0ff21b6c3c5815906da13549a6401f8b42007c32283cd25b21274059827c801f0d8431585730fce1e2c039800f0b421914506913125024b64258852d13f2127478080b383160e7c0a08756801f066400787e70f161cf43f490210c560d845218651288a29542e58a0d060a44c494084b10a5a0e040cf80b313ce07dc0d381a9198a28b40d684d501e6181c15089d713f20aac1cf92c1032e49bc2668d38816728343f586db0fce1d0c1b0823b01ea4434863800d13f2169c0ac407386c218ac2b987e11ef62c340cc400f8fc23dec52685c520c60402005c1990166002c052862b001e43a403987e0809718ac074400f948631d4328842b0b3618ac1b080030ae61fa43f387790f16003c23884cd1f5e112c223804b01160f2c1b588390cda3cd42588057093649bc4bf400f98ea19442cd862b06c215cc3f3878b000610dc266800f09623e044fc836b13ae4dfca19400f9ed610dc27181d725ce367c2338f671fde2e6c0db84ca801702cc0528303058a1a6c18d8323086e066421585c520721fd43f890bf001e15e42c585a70b4208fc1188f7f09ca0bbc18c869d03ce078c15f82ed0996002c26b8fb7258217cc248832d1275002e0cc843709960454960843f011e0f2c5cd8d4d1aa233ec0b883e707d211d408181070a7a002a007c0ef0b960c0c162819920721fcc3c587f50f021fc42e2842b0c9a1a6c21b800f028608c427285970c5a0c640ef858908662bac1fa80bf0bf614b433484b11572138c367843e817f0b142e2869b09ca40e43f8842b0b2e0c643f9878b0fea1e0485f831b064611c4245846908d60f9c0a3862d0c9a174c29685f7140e19a49de8007038612cc101823d017d051e11183f327560854260889482870b142e291e3271e1514238848b08d20f941f993ab0c36072c1e682ed1c5608141288f8681df0c0c162819920721fd481087810fe21714215869b056e139c2d591cd07d614c436e852d08e211bc118857b0cba16842c48645083217347b382ef08820912059c0a5016609dc2d28483085e463ca1f83030796066407791d9046103be16290390fea408485f862d288a0adc2e5920127c6086c2969329047d02ce05280b301de1694241842f231e50fc1e583610006050ca0184ca8287120c301852d10de41ec52640ef945a02ce059819901de1f847bd839481df02cc31583610b62272c3518a230332193417f90390fe61cf43c58c930c8a0b844f6830b281a3e0429684b1118212740bf8722816706642e2864d0b4a120c217918f0d761fd43f88781210a41ec1b086e324c2003400186a30ad6313410e82251472277c2e58007071a090452240a585b602cc5148483085e297c0528b8b0fe24214351907b149102ce16d8a5f0576313a052c36105b502562fb855b0ab2153c01985f901ae2d743ca82eb15d61cca031c1990ba6018c1628303012a09dc23980a504fa02cc0498b0d0fea1fcc3bc87970e8a08c407784d1099e134c75740ef8c8a11cc2c884990796365c2e48157011e08fc2d692d905d902ce0cc8063012a09dc16283030c7602ca052c2c50c920294059c4bf08e640e48e687f5056e1e5c33082f3098d029616285d301262c343fa8797098e1d142968231115a502c11f409580c60b1418181990ba602cc0498b0d0fea408494682b7012a3f24118858d0a76029204ac0630ba602cc049830303320b1458687f52042) (ReplayFast.packedGroup 6 0x4a9c0cc89e68343010c1b0810126e229320cfc063003d003e021862b001d0666031828703c60aec109400f8086018c007408b86c21f847d990170ada13343f586db0fc23ecc3f4877906fa405c0ef8571089a022c36a8232815b010c0cc872901590666021801f009622c40cc84871419010e021806303f2002c16d417f874e0964386404380c60bb415f82c50712067c26d875907720b141768659057e0a940cf90cb05de010c1d1827102fe0adc2df939b0eaa00340ef8137040606847e0918d046505fe1628659054a432c177817f035a2cc411f41ad850e0aa20cfc2ed057e0a9402183a3058a0e241a09447033e0ec40f982f10e864dd20cfd44706820e8c15e8043057e0bb416283890cb20bbc2e3915f0fea1cdc80c819f035907ce0cf8271046a07cc0d6c1ad03e908d61338235226d029601a900481430da497180a50522109c81c87f1210a43a416491d921e60282164c4a718d62c9a002d3b30009002e0058004801f003c0024095812a0012077c5d301dd007e00f8004858f0e0400242c19e02001215ec2cf0009013e027800485770efc00242b1876e001204ec09d00090aa6303800480fb01f4002405f8ba6017a103c20700090a9e650800481b3036400241fd83fa0012151c67500090046008800483f307e400240db81b6001201bc037000904ce0998004804f009c002429d8ba60a72150c51f0009015602a8004853f174c96f429ba71600120b5c16b000900ce019800485330d94002428f99d60012144d08b00090a1e674800485072d6c002428198a2001203cc079000909fe2f1800484fb4d4c002427b8c02001200cc019000909de2068004811b174c046426da70e0012126cae70009092e5658004848f33640024245934e0012121c5d3150d09068438004847b0a3c00242398ba6450a118c5d3106508be387800484470af4002421fa6a200120ffc5d303fd086e60b800484133c1c0024205a6c60012101d3b5000907ce2e9832683cf331400241e3998600120f0d2af0009075e7cb80048397174c8cd41c58ba645520d6c3b30009068684a800483373fec00241978ba615920cac545000906362a980048303174c18a417f8a9600120bdc6cb000905c62fa800482b317c400241478bce00120a1c5cd000904f62e58004826f169c002411b8b4a001208bc28900090416241800481e7174c2b340b98916001205ac603000902a61488181163e0e9c1c580b5015202e486d8bd681530d0c05482111b1d02d658f818125c60a441d38bf3041e04ec3b340a58c5618cc0b240938dc60eea02ac7571e0100563408014809b0d8428a404b814a024a021c33d05890036006823e804f01b402640158cee1aa2002c0f3000a1a9400a8199147a296c0258caf144e1fc48ec9085060e291a00ac01501e6001435281052832001418a86a5020a03cc615810906c20c141c386a700060e4c30c8c04802b010c0028c91080e009c00281051922005408484070d4a405489f87f30e86338459d86490c6e0d3a021c0050629009e08280f3000a1a943158bdb054a051c9a391d909c1005600286a5020a2f0c80a8c2a800b056400a820f008a0ca465b8661099610cc2bf857902360e9c7d184bf132e4a8c0f28027016a001470290bb00862c743ca8287026d010e02184e30fca015205acaeb244e4b9c2fc402782b20054022811b03ca19941078329196e198401a8171020a0e9c11d84cb086a15fc2bc8fa3097e265c5cd863b0c6e083426c84d50cf606b453a80c30212009c5758069016a026c830804110fa0c048528de6804f030c53a820107be141445483731f82031444d8855214a0a0c6fa4015897e265c951863b020a05c431b811b02b203cc09f81411fd24fec08b8043035a042401386610cde00541ec801b237a07941b08dde804f18ec0798cb719a60ccc0a140158236056408b84bf25463fa49fd8997173618ec082863700d604fc21d83e3004e3f8c09d81af032e440c00a41178c7604140b88637097e265c5cd92a3023605647f48065217a010408b806b027e10ec9fd8fe30282199421791d9032a031c0bf856102f6192c01a84d5018604f41008cc111a2174411d818d2206087c04c81ab10c20b94141418d82b2031c31d8637097e265c5cd91d90276065a09ec0f3027a0d840c6414386c20e1c73c411b82b205c434581050cc2192c31d80f3097e18dc951899701f2066c1a082d706d604f42ce81a123b20f649bf81ad021206dc0fd819f0286301408d84cd19f1050e079839b0286514c7b287470c1a0bda0dbc713063906b60b8810501e630ac17f9299189d06860b8815903360dac09e83410c761a2c3308419020a18dc325817f031b03cc2ce81a1187e30c40a1818c834304240d08c1b07d6382c26c8de283430e1c08480f3028644fc7b2868f0fe6182c3da8c12833712fc95180f3033608341b087868337056434582ab21fa04ec83a84bf132e4a8c31d8661083218dc16e826d032f05c408280f302fe04240cb913f187e306c1b08b12832f1fdc38a871a82ff04140798c2b184a30841b083870d1d05c608280f306c2296c3d087f1210a1a8c52391d9189e289a0acc10501e6056451e8a5b142e12fc4cb836107da066438c8b9b166227cc5238529027a22b45af8a4e82b304140798159178630ac15283610cb2462c6064159820a)) (q (ReplayFast.packedGroup 6 0x6441604027835a192424c817700420dd400c801707460aac58384cb065a0cd40e482a280330dd401383a3004205ec26c809d26fe006409f80f9004b07940a54019804a05ec26c809d09aa041c07e81b708420aac00c824d09960cb416e8ff50545009601283d3020d00860bd80bf09b201b40358065033a0dec01091270052072a010d1110042146c04d80e083971e240078351013a4dfc0f2814b1cfe39a426483350cce07f4479419d80ca0dd4035806d001604542229197131e00a407d92e3015d05de0d6800b033a05dc271814501722a5c85e89930e9d0036324800c82ef072c7e5847b035a135c0fc80cb033a002c0cb8649093a126409692dd04ee02d400381cf013e3ff42ab81a306f205dc1d783a0839f146c0bc926b0535072e065819d073a002a0cec1cb09ae06742658185048a04b496e419d839e072c26b8fcb033a1e540a741cf8396135c0d6806501ae0344000874104ee091405a8007042a132c0ce826d0006068c2ab820a8197032c1ba41cb835a138c005814509922a5c494893b065a146c00789b90c920b5c13f82a1093106b625f84cf09a6134400581ad0286072c078918d028a42f4862806900ce09dc05a828904f614746198929006224ea0e5c4d1099e06b414184d3001605140d7c19702f20ce406d41ad899e134c268800b035e09140dc81ad01e106e686d84ca835b134426784d3001606b40cb41af80163e140cb80f1035b0e9409580db033a21e20d1c00905190686466867a833f07540e74197832e003a0cec339065a0a0c1d2419997e6059c29086be809f068c6724005826e07b4027811705060a3c39d80050746088c04f4145828a094c4bf41958af2093c0ca4197813e00320cad0ad0489064e0c0874e830f11c4481416b9aee3a3205ec0af14ea0104685802b131e06e46b88e871d1a063c05e9150824f215c31340ad82f6027e093809d0086000409684d709b20c5c050809f03e20e9c12c8151015a08a4099c451287d049e02180a1062e0274000812d09b204cc8b083a10015027e04e80430002049c09683170142002c26c84d70266027c4344133a31a054204fc043062e0284005809f05060e9c080409f80860c5c050800b03e2027c19583a0813b010c18b80a1001607c409981611ce605ac057832d1cd2055c0aa8d071b5e01ec7f484c900ca0e9c04e81811ced05ae8c68efb1fd201941ba4161801641848c68c58826748648338c5e813f000c4b4814f09ae03447e5927b0b66027ca1f40998132398a080cd8d1e560e840b08e2f08f639da079c13703e20cb46688a9702d5033e0a4819c815b00040968065030a465c196814e808707c41b58ffd0086060406c80cf04da07848c680f303ae02b43a084f9000903ce0f8836b043e3ff2067c0430302045c056c1f106d63702021c36b015a010c058c26f25ba04b4359404386d602b408692e705c2135c0218137054d010e001810d25ce03cc498815502ae010c3678936815b0dac0f88ffd05564c041d380ad050a09645ea84c9042d02b61b580ad06d607c47fe80b10cc61d02058c36b01b6001c0f88ffd074e0aac17085cf1faa072405882391d7617542678eae81630dac0f8930109c608dc49d40ada31a24ea04cce5902aa36b2046c01309b201ec8c6804d0cca265c95181f9041a2e6c89380e7192e29d4020807d008e0ccc1d3867b1876030c01a808d00ce019405d80d31fd2061c0d78855214a398445581e8811b030c0208a7500f61f7c12c826110c22154852808b11563982045ce75264a3c6a023c1f1066e43e40238c9a80fb01ec005809910ae440c33d805b86a606ac2ea88be8027013427180d100261e54951401380fa0134271807b09923f2ca1683d500260344341918d0116016c001849d0c92003c09f81f121fe006c04687dd013f072c652408b81a2002c1158fd70f2a440c13980a1074101f602684e31f961324a1683db0b6641ec03d81f900fa026408682a680fb01342718fcb00fa079c264942d00f60f54009805b093a1924007821f21fd013626884bd097e130404f804d011602b4099823d016a082409e858100a207542b1919d23aa19140c48399094102b604f804d0992022c26984d1009250b42498968813f134c26880ad013e24ea056c4d109a625fa04fc08b09a6130425f84bd09a2132404f80ab06ea436c86288d51fa2019c0cb87e3048502ae031800a813f04cc09b81e3047a02d42c090db05a9022e26984d1001646340268063a16a2efa024d18d09a2002c26980f1009a3abc03d84c9097e027c04d80d3000e175475d824303fe440c2d68c4500c6145c02483a280c72bbc166828a809b463426984d1001604ac43c404b8016463464b8444808724cc05a400f801e08441a18382803f033c6bc400f842213641a18002801b0d141e2400b80c6003c021800d0016286450e941913f5003e00f80428017002c0cf80428017010c02580b100150036026837d0086003c9f4875b06c24dc40068fab13f101360068321008627a408580ab1419003600780ad001a010c1b081010b5a191c0c983cb009a4dc40ca808b189d06565858a2c809b010c056800d02022c2c4fe859b115a003c190810b141a013450281950a8e02c2080c1990202010c1b086a30fc23ecc7bd944b1419066600780ad001a0c84021836126e20e8c0d088b114be) (ReplayFast.packedGroup 6 0x14626b8fb709aa0142029c92900a30144005401b801613547db84d700360146893874e803713547db84cf09ae014c54b895725c201ec39c844f01aa215c082847f0b02015402f813f00d61a5402883c90036067c14b807080d7002c094874e80bf003c189833a80ab002c0c9809f01d5014e26a84d71251009e88184d512d10066029802702f602d4466801880a717e40bd802500a6068449e4053811a4b02013c96907460ccc00c8cd711e222ac04c4025804a009c64b833300323f4464b8333004a0cd4893804d09a2335c53a801910c2199421b8997018e11445cd83a7006a09840208ead10aa42940458ea90baa1da40928d88809b46347db8027927a068449d4025804a009c021c48509aa00e449d402781de009c02181811d75010e2ea81811d5d009e01280270072060449d4039992e027c25c4027a3b2090a012c18112d1006633d867f09c5004e02f8fe8801b09f40104009801a134c0048021001e146c324849d093205e4973812d0d9e03e41f18137047a07bc7d6400d801a0024010800b028a006454b801326fd0066005893b1252264c3a78299074900360048021231a0654065810f099500260108019001600341c78008801b134c267804d001a000c06d8344801b134c005800d065a04ac26581950051003626784d30016051407890c5004a02d2004c00900420064005803909ae07e45f9809f0d7e1fdc38a800d0f2a019c06b8197048a02d432484cb093204ec5cd855702ce010c19680270dfa0be2021c2ab17a900360fc809f0042003424e40398042138c05c8375022a008400588790e9e07e407981ae8013008400c81f906c2000c005838f17e6027c35f80090fe61fc42db859d0f1a421416f8573012618a430580270962134c26784ab01fe00a41ba8025019a02d2014c1b501e1009e005849d0932449c07d8b9b01ea0cb426585790afe065443c92dd0335009625e84cf009a130425f84d3032a0dd43e181b90996019c0a1827b032e06bc345851d00710086010801902f62fcc26c84d500160e3c1b086bf0fe2421435180250b8a009c04e80090166024c3458c4f10fe2fdc13882050cc5009e1c786bf0fe242140134025803205ec5f9800b071e1afc3f8908500421364012809d004f0e3c627870504d1009600c817b17e6002c1c786bf0fe2421401083610166310c2668be28043008400c817b06c6002c0bd82e320b61fe436d84d9013a095c00580530585008602a800b003205ec1c780290032002c010824902f62fcc9c487f70e2a1364012809d04b61fbc0c1402580321714005817b17e64e243fa878100aa11bc1f2802104761fc47c784d109b20e94012811501520c5c0af90db015d0096005838f0c92127489386f3031e0b62010c0210032010c01282d9202a0c32012c17b004200642e2800b17e64e243fa878100aa1fc47c7838f004e11bc1a483e50fee1c5426884d909aa04540124027885210ac265827904d204ec0f1910504c900860058019071e0154021817b17e64e243fa87810b8a134426c84d5013a009c324849d09324dfc8938b9b004211bc014c429099604ec0cc4021801617149c487f50f021fdc38a838f00520bfc17e825b05ce0084047816910fe2ce468981c3011100a6005838f27121fdc38a802504ca0d744cf826a804b002c0b489c1094a0092013c17b09b2015426880a1062e35b41ba8065004e00a202ec0a3030e0d4a02ac0430032002c1c784d109b205ec02a800f013a07941a280451cf22ce40d984c9066a07f202ac0a309a213640bd84d50c9212645cd89030e82192424e80fb074e198c02a851d04a206a40d38207073e4004881897480ab0e9c1d181f7054605c41634043801600640bd8bf327121fcc3a184d109b20b7c0218029224e015432484991736378c08482b280ab059432f82b28087006426a817b09b213445f982e900860b7c252805508ce04546f2405580160e3c9c487f70e2a05a2021ceb1004b3aa4221843d1a263a648c68b9b1d4100861ae8347013a096a00cc17702f602fc26c81ad001600840149127004e192407c84990032051c0ac8171049e00943a085ed099610d402a8b07128e01a4037821b200231cc3338160804b002c22284c919aa0f1c04e80a723fd00660d6817702f613640148019004900a624e8649001e02749bf81e511d10096010817b09b213540059127004e00940148375088a06ac8cb83af00ba49bc05740298c9212645cd80f9224e002c05d8029231a010c86d8bc9257649bc16b804b964626bc451802f01122c82021c20f02960a640ee402582f6136401080270c9212645cd80f9224e1354005802500d200a48c693c30086083c265831d116a0c3c2bc8587160e0624156817502f9010e26c918d1cb6132486d8bc92576078c16b88e1034500a600580dd088a4b04021804a804b449c005837506e20d4c22291971a16110c4818be4803306b40bb802102f6136426a837b004a009c3248741093200a41ba8019200203940e6824b054500a61d1806902f61364013874109aa02749bf80dd04ba00a4264896703fa0b1c331402984ba03e4265831d008a15e42bf824d05ae021407b81fa804f003c7f4809d03ca0112012c49d0c92003c04e937f01c100660d68177004205ec26c83a3013a4dfc00c8fe9004900660d681770042006400b8027031a))) (q (q (ReplayFast.packedGroup 6 0x1c7d1401789b2000200ac00109b2001c0a5918d0006449c0058445008a0e8a003c00109b200040c0800301ce001c00a859f0026005c1d380190aee09646608f0a802f0004001801509a2039c2cf807b000e005c0238f0a802f00040038181041a0eaa00ac007000206040018015002e431402690bd016e019495d8fe8802f001c8338017012e33c40ab8dde802f001c0009067002623f400b802111e610440c0801902fe0e9c128889910fa1344332801f006a419c44c8eb10046394a00fc001030219940bf803511fa23cc20883a704a221f400f81571cfe393c011c11d0376429200fc87d003e344a010c0010342060200fc11d000223f420783a704a2340c0c0866511e605fc0dd80352149005e0059067000612048ff837102ae015200ac0070746042c24040078006005464b8006802b005400091030006039c93881810016419c197801309a219ec02d90bd00ca3fa431d849905ae2e6c8c6800109a2419c074804a802b500c003832f0002440c00180e724e20604332800b20ce132400984d1218a19ec1a98a7502d621f405788bf081e071c00a8fe903ca32dc03784bb0cc222640524015a18a1994324868b0cc2106401a80412149001e00091030006039c93881810cca002c833800f179e042c98986490596134405e806b0c4d000e00084d900020604000820d0002005483384d10026000c09c8007002e007c25c9197190e500c114943f08a20764373933721fd007e00b801520ce002c00188e9069a08c4127822704e9005e00a83a3003d001e00a8017000e007e085808f1345001e000801520ce004c0058007003e01f41a6401f802a000c85e4007802a419c009800b11d2463400340178026440c00c40158016000c000890b0c22134426a8909002a007c01d80c1030202243328c87002e0ca404692e5004207444438121029201c44b681c30d0e0582010c00109aa2424001890b0c2200540448c87002e0ca404692e50baa0604332801f018200ec26891f90cf6317c08f8eb7038601c444e40178042002a00ad18d0c21000e00184d50001000e00084d90006019400086111f9e002c47481812206263c4d18081019a042c1978042800702ec032806700d2000406880d30192000c48492e50016007c268803b022604840e88887029206044b686650d0e01c40e18c5e800701a403380650192034c068800100163f3c0018007065a01f40c940078002060400c8923117a05548ff400380ca3f3c03d806900ce03240688001001e4c4c02c800302320602001c00100fa0602000c08b0016000400184e3000e25a4494918d00c5001e045800309c60004833800b002a001c64b918d01a6012407880290049001e00a808b0006138c000920d20ce002c49d82d1000e05e4014832d019a018200ac08b0006138c00084bd241a04c424985f901ce419c0058039002e24ec21f845d05a200c4331801506ea00a200ac84b20ce04ec0058bc904d20d641a480531f1a0ea45bf81a712b9001e055836b179d000e01f812d02da1b3c96e800700024fec011811109a6419c04580152206000c0278e0f1ed63dbc6ab811d081e00ac0e980bb05a645d476e866510b9013e00080152206000c01f812d02da02ec36792dd000e4fec011811109a6419c04581571aa6354467d840f023a013c7ed82d322ea34a4332885e809f00fc00080152206000c09692dd0381005601f812d02da4b740038023001600548ba810102a600fc09692dd000e008c005816d002a45d408081c30002419c4af80bb0d9e4fec08884d301160b5c0278f4f1e9a351c6ca8ed7081e048c015807508860212027c023001600fc096816d002a45d408092dd0ee90056000800b004600fc09692dd000e4fec027810b002a0b441d78100802b000401f93fb05561b3c973812d25ba022c00180151945013e00090670016008c4af803f0d9e4b9c9fd864909a6022c7a78f4d1c0e351c6ca81570886037c0018f4b05a240440ad403f89a6000401f80d109fe3f5c027808f80f6003c989805906760aba01fc4d3007e015e950800e807f134c01f829f009f4a8c04f403f8002053c1968bdf0116001c4c5803f075e054201fc0571fae45d433b868a8047134c0d880018016022c0a284d322c24b9c0008b1d103a023a000c00b028a4b9c8b081a509a604444a0804f1bae38ec6b4811d081e0004011808f01a200fc1fa4001818204b436792dd000233fc003802b02ae01d4221800305ae38a40de8084809f002c067814d0d9e013a047c00b034a06144a58023086e46340678dd71c7638dc06f8d68811b034c112829d03c9022e26b800b00260512044c10b025d0216375925a80ff0a040044071805a05246408e2080df071412a821880db19dc03f80b480d719841fe4043808619ec494405fa0ce456a021d18d07de22ca013c1f9013d008619f80ed0889006e12380208027006c881801b09aa133c26b8043004e004c34286951fd20c440388a971275004e267804309ae006c01384c900a2017c212806b0666004c00ac29301ce132483a80150d16040c33083fb0dde062c28082948027135c26a801b0086009c26784c900a2017c7f48013132e0194809834a80d70e8c00d405f84fe00da028c3351371010e26a84d712d2135426b80031096010c54b401b89aa135c00d805112d10156678816319c5) (ReplayFast.packedGroup 4 0xcc419c8019003b000c00982ab00021324345800d218a020c33180b50a3a01e200cc00b00be0d3200bc00f013e0054359800304ea0ce400b833106820004a018b83258212e49708c7d10c2090421b811b00ca002c7e7888b03560d4c45e8899075e070c01682b91d0e10c402e90a2802f000c62e8b8309720194001800b1f9e02ba00ac317014207941a28e68801f003c324800300020e8c085801301c6268c264830f011e049c10e8015027a198a00ac0010ce601b2003c11b0265000e7d180090003006400f927f000e000400e8017002a000c89384d509a231cc01083a707460ca40c08ed304be098c33280c503d600f408e820d0cf6215497584cb1ee600d406190a48043001c00c801f24fe007400b820f0216318a00fc00109aa005c00380030016449c22283a30002060400b80070006449c0058445124a005401081e50652007c112892b0baa19ec00b80070006449c4a3800a803f00540f282010002001c0c084d10006449c00b800b124a074400c8c7310fa007c0ed815d19fa083401580770886418404882ff0dda04241108309164d008600a836b00060b4416b82b5000206043328017000e002c893892520c213446558ab118e621f400f888d02de00bc20781bf232645443a48172803f005c0038003224e002c0f581d08033)) (q (ReplayFast.packedGroup 3 0x13ac19b802703c9003e00680090006002c04f84ff001e07941a280a10459003e004864908bd00362698001021a0044885400980060004004400b800e134c00180070002015c004c4c90d9e01fa003c003001e039c0008015000e325c5e48013001a014a003c0150006003c0038009231a004c0d885f9003a4832004c007001600541da4007801e000c009800102f602b40a0800d00123f0c08d943f00ca125c1ea8bfb010e198c09e8006802b0e8c007800300a2000400a801b074d00560018001056204c400984e2801f00040fc800f0006027c00a9175097223a419c8331217a006200ac00f002e000c04f80150d66) (q (ReplayFast.packedGroup 2 0xe9c0568004801f002c001800900020e9c19680b100e6045c1a2400980160024008809f0026003c32492dd026a1272009c1e5068a01ca008c00f09b2002c00092dd026a025401b400f801a135c26c80090016000405a800f0066004415590f904e6155c26989968023000400784d909ae09dc006800b09a6) (ReplayFast.packedGroup 1 0x3800b00060004004832d06660cd400683a7001e001400986490d6603640818b1d040e0a8c27c8cbf045d001600580090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29727 : (runProg 6 (evenMask 217) (s29727,get4 s29727 0) p29727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h64 h78 h79 h91 h96 h106 h109 h111 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u109 (R u106 Z2375 106) 109) 112)
  have u47 := (R u111 Z2401 111)
  have u107 := (R u112 (R u111 (R u109 Z2428 109) 111) 112)
  have u103 := (R u112 (R u111 (R u109 Z2429 109) 111) 112)
  have u127 := (R u112 (R u111 (R u109 Z2430 109) 111) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s29727 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4060 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,(R (R (R Z4957 u79 79) u91 91) u107 107),Z1076,Z1076⟩,⟨(R u4 Z1822 4),Z5702,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2909,(R Z7256 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z212 65),Z4233,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1202 32),(R Z5090 u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2068,(R Z6310 u16 16),Z2068,Z2068⟩,⟨Z3093,(R (R Z7449 u16 16) u110 110),Z3093,Z3093⟩⟩,⟨⟨Z500,Z4398,Z500,Z500⟩,⟨(R u32 Z1399 32),Z5232,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2602,(R Z6779 u16 16),Z2602,Z2602⟩,⟨Z3422,Z7644,Z3422,Z3422⟩⟩,⟨⟨Z882,Z4677,Z882,Z882⟩,⟨(R u32 Z1556 32),(R (R Z5458 u91 91) u103 103),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u117 Z2745 117),Z6964,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4113 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R (R Z4993 u79 79) u107 107),Z1114,Z1114⟩,⟨(R u68 Z1860 68),(R Z5803 u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2936 121),(R Z7302 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4270 u103 103),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1239 57),(R Z5114 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),Z6414,(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨(R Z3179 u64 64),(R Z7469 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4496,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,(R Z5311 u127 127),Z1447,Z1447⟩,⟨Z2659,Z6798,Z2659,Z2659⟩,⟨Z3498,(R Z7687 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z935,(R Z4705 u127 127),Z935,Z935⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5504 u91 91),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u117 Z2780 117),(R Z7036 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4144,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R (R Z5027 u79 79) u107 107),Z1135,Z1135⟩,⟨Z1938,(R Z5867 u127 127),Z1938,Z1938⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7400 u16 16),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4306,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1311,(R Z5163 u107 107),Z1311,Z1311⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6526,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7500 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4533 u103 103),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1500,(R Z5339 u127 127),Z1500,Z1500⟩,⟨Z2684,Z6843,Z2684,Z2684⟩,⟨Z3570,(R Z7758 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u4 Z986 4),(R Z4730 u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u1 Z1663 1),(R Z5554 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2818 53),Z7108,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4182,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1173,(R (R Z5056 u79 79) u127 127),Z1173,Z1173⟩,⟨(R Z1974 u110 110),(R Z6098 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3027 121),(R Z7429 u16 16),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4349 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1338,Z5202,Z1338,Z1338⟩,⟨(R u112 Z2500 112),(R Z6710 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3352,Z7567,Z3352,Z3352⟩⟩,⟨⟨Z719,(R Z4600 u107 107),Z719,Z719⟩,⟨(R u32 (R u14 Z1516 14) 32),Z5413,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2715,Z6904,Z2715,Z2715⟩,⟨Z3619,(R Z7822 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u53 Z1027 53),(R Z4933 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z1755 106),(R (R Z5654 u103 103) u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2890,(R Z7193 u16 16),Z2890,Z2890⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4068 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R (R Z4963 u79 79) u91 91),Z1088,Z1088⟩,⟨(R u4 Z1831 4),(R Z5706 u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2916 57),Z7272,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4244,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1212,(R Z5097 u91 91),Z1212,Z1212⟩,⟨(R u112 Z2073 112),(R Z6326 u16 16),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3097,(R Z7454 u16 16),Z3097,Z3097⟩⟩,⟨⟨Z512,Z4410,Z512,Z512⟩,⟨(R u32 Z1405 32),(R Z5249 u107 107),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2610,(R Z6783 u16 16),Z2610,Z2610⟩,⟨Z3428,(R Z7648 u110 110),Z3428,Z3428⟩⟩,⟨⟨Z897,Z4681,Z897,Z897⟩,⟨(R u32 Z1560 32),(R (R Z5475 u91 91) u107 107),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6977,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4118 u79 79) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1118,(R Z4999 u79 79),Z1118,Z1118⟩,⟨Z1871,(R Z5812 u107 107),Z1871,Z1871⟩,⟨Z2946,(R Z7319 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z301,Z4289,Z301,Z301⟩,⟨(R u57 Z1254 57),Z5134,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2210 u47 47),Z6450,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3183,(R Z7474 u16 16),Z3183,Z3183⟩⟩,⟨⟨(R u68 Z580 68),Z4501,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1474,(R (R Z5316 u91 91) u103 103),Z1474,Z1474⟩,⟨Z2663,(R Z6805 u64 64),Z2663,Z2663⟩,⟨Z3527,(R Z7696 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z956,Z4714,Z956,Z956⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R Z5508 u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R u117 Z2784 117),(R Z7067 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4156 u107 107),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1153,(R Z5044 u79 79),Z1153,Z1153⟩,⟨Z1947,(R Z5871 u127 127),Z1947,Z1947⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7407 u16 16) u110 110),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4312 u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1317,Z5181,Z1317,Z1317⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6546,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R u112 Z3304 112),Z7504,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4540 u103 103),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u32 Z1504 32),(R Z5370 u103 103),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2696,(R Z6862 u64 64),Z2696,Z2696⟩,⟨Z3585,(R Z7775 u64 64),Z3585,Z3585⟩⟩,⟨⟨(R u68 Z999 68),(R Z4907 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1706 u105 105),Z5572,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u53 Z2822 53),(R Z7136 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4190,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1178,Z5067,Z1178,Z1178⟩,⟨(R Z1998 u47 47),Z6190,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z3073 u64 64),(R Z7434 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4354 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1346,(R Z5208 u91 91),Z1346,Z1346⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6734,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3359,Z7580,Z3359,Z3359⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z4606 u107 107),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨(R u14 Z1520 14),(R Z5417 u127 127),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u53 Z2721 53),(R Z6931 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3633,Z7835,Z3633,Z3633⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z4937 u79 79) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1776,(R Z5675 u107 107),Z1776,Z1776⟩,⟨Z2895,(R (R Z7198 u16 16) u110 110),Z2895,Z2895⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4088 u79 79) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1100,(R (R Z4970 u79 79) u107 107),Z1100,Z1100⟩,⟨(R u4 Z1837 4),(R (R Z5723 u103 103) u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2921 57),(R Z7292 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z251,(R Z4252 u127 127),Z251,Z251⟩,⟨Z1224,(R (R Z5101 u91 91) u127 127),Z1224,Z1224⟩,⟨(R u106 Z2176 106),(R (R Z6346 u16 16) u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3101,(R Z7459 u16 16),Z3101,Z3101⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4470 u103 103),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1435,Z5256,Z1435,Z1435⟩,⟨Z2634,(R Z6787 u16 16),Z2634,Z2634⟩,⟨Z3458,(R Z7659 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z905,Z4686,Z905,Z905⟩,⟨Z1565,(R Z5494 u91 91),Z1565,Z1565⟩,⟨(R u53 Z2756 53),(R Z7000 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4129 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1124,(R (R Z5008 u79 79) u103 103),Z1124,Z1124⟩,⟨(R u117 Z1907 117),Z5853,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2951 57),Z7353,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z310,Z4294,Z310,Z310⟩,⟨(R u121 Z1279 121),(R Z5142 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R Z6489 u64 64),Z2242,Z2242⟩,⟨(R (R Z3205 u110 110) u125 125),(R (R Z7479 u16 16) u110 110),(R (R Z3205 u110 110) u125 125),(R (R Z3205 u110 110) u125 125)⟩⟩,⟨⟨(R u68 Z587 68),Z4506,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1481,(R Z5324 u91 91),Z1481,Z1481⟩,⟨Z2668,(R Z6828 u64 64),Z2668,Z2668⟩,⟨Z3534,(R Z7717 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R Z969 u91 91),(R Z4720 u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u32 Z1617 32),Z5527,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u117 Z2788 117),(R Z7072 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4168,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1160,(R Z5048 u79 79),Z1160,Z1160⟩,⟨Z1957,Z5990,Z1957,Z1957⟩,⟨(R u57 Z3002 57),(R Z7414 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4325 u91 91) u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1326,Z5187,Z1326,Z1326⟩,⟨(R u112 (R u111 Z2486 111) 112),(R Z6566 u64 64),(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,⟨Z3324,Z7520,Z3324,Z3324⟩⟩,⟨⟨(R u14 Z669 14),(R Z4545 u103 103),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u14 Z1508 14),(R (R Z5389 u107 107) u127 127),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2704,(R Z6873 u64 64),Z2704,Z2704⟩,⟨Z3593,(R (R Z7793 u64 64) u110 110),Z3593,Z3593⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4917 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1738 u42 42),Z5578,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2857 u103 103) u127 127),(R (R Z7169 u64 64) u110 110),(R (R Z2857 u103 103) u127 127),(R (R Z2857 u103 103) u127 127)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4206,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,Z5074,Z1182,Z1182⟩,⟨Z2030,(R Z6234 u16 16),Z2030,Z2030⟩,⟨Z3084,(R Z7439 u16 16),Z3084,Z3084⟩⟩,⟨⟨(R Z436 u105 105),(R Z4361 u91 91),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1363,(R Z5219 u91 91),Z1363,Z1363⟩,⟨Z2560,(R Z6749 u16 16),Z2560,Z2560⟩,⟨Z3385,(R Z7596 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z823 1),(R Z4612 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1544,(R Z5428 u91 91),Z1544,Z1544⟩,⟨(R u53 Z2735 53),(R Z6937 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3644,(R (R Z7851 u64 64) u110 110),Z3644,Z3644⟩⟩,⟨⟨(R u117 Z1058 117),(R Z4946 u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1789,(R (R Z5679 u107 107) u127 127),Z1789,Z1789⟩,⟨Z2900,(R Z7226 u64 64),Z2900,Z2900⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4105 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1104,(R Z4976 u79 79),Z1104,Z1104⟩,⟨(R u68 Z1853 68),(R Z5748 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2929 57),(R Z7297 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4258,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1232 u96 96),Z5110,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),Z6394,(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7463 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4480 u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1443 u91 91) u96 96),Z5300,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2645,(R (R Z6792 u16 16) u64 64),Z2645,Z2645⟩,⟨Z3488,(R Z7677 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z914,Z4697,Z914,Z914⟩,⟨Z1571,(R (R Z5498 u91 91) u127 127),Z1571,Z1571⟩,⟨(R u53 Z2760 53),(R Z7021 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4134,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1128,(R (R Z5023 u79 79) u107 107),Z1128,Z1128⟩,⟨Z1928,(R Z5861 u127 127),Z1928,Z1928⟩,⟨(R u121 Z2974 121),(R Z7387 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4302,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1300,(R Z5159 u107 107),Z1300,Z1300⟩,⟨(R Z2267 u48 48),Z6498,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R Z3209 u110 110) u125 125),(R (R (R Z7485 u16 16) u64 64) u110 110),(R (R Z3209 u110 110) u125 125),(R (R Z3209 u110 110) u125 125)⟩⟩,⟨⟨Z595,(R (R Z4520 u103 103) u107 107),Z595,Z595⟩,⟨(R Z1496 u125 125),Z5335,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2674,(R Z6835 u110 110),Z2674,Z2674⟩,⟨Z3550,(R Z7740 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z978 4),(R Z4725 u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5531 u127 127),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u53 Z2808 53),(R Z7077 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4174,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1164,(R Z5052 u79 79),Z1164,Z1164⟩,⟨Z1969,Z6058,Z1969,Z1969⟩,⟨(R u57 Z3012 57),(R Z7424 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4345 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1334,(R Z5192 u127 127),Z1334,Z1334⟩,⟨(R u112 (R u111 Z2490 111) 112),(R Z6650 u64 64),(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,⟨Z3337,(R Z7548 u110 110),Z3337,Z3337⟩⟩,⟨⟨(R (R u14 Z673 14) u16 16),(R (R Z4550 u103 103) u127 127),(R (R u14 Z673 14) u16 16),(R (R u14 Z673 14) u16 16)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5408,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2709,(R Z6883 u64 64),Z2709,Z2709⟩,⟨Z3614,(R (R Z7814 u64 64) u110 110),Z3614,Z3614⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z4922 u79 79) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z1746 106),Z5582,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2881 u64 64),(R Z7189 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4218 u107 107),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1191 32),Z5085,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2052 u48 48),(R Z6298 u16 16),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3088,(R Z7444 u16 16),Z3088,Z3088⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4366 u91 91) u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1394,(R Z5224 u103 103),Z1394,Z1394⟩,⟨Z2583,(R Z6760 u110 110),Z2583,Z2583⟩,⟨Z3413,Z7633,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4618 u107 107) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5450 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u117 Z2740 117),(R (R Z6942 u16 16) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3675⟩,⟨⟨(R u117 Z1065 117),(R (R Z4951 u79 79) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1815 u107 107),(R Z5697 u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2905,Z7238,Z2905,Z2905⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4061 u79 79) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1077,(R (R Z4960 u79 79) u91 91),Z1077,Z1077⟩,⟨(R u4 Z1825 4),Z5703,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2910,Z7258,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z213 65),Z4234,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1205,(R (R Z5091 u91 91) u103 103),Z1205,Z1205⟩,⟨(R u112 Z2070 112),(R Z6314 u16 16),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3094,(R Z7451 u16 16),Z3094,Z3094⟩⟩,⟨⟨Z503,Z4402,Z503,Z503⟩,⟨(R u32 Z1400 32),Z5233,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2607,(R Z6780 u16 16),Z2607,Z2607⟩,⟨Z3424,Z7645,Z3424,Z3424⟩⟩,⟨⟨Z885,Z4678,Z885,Z885⟩,⟨(R u32 Z1557 32),(R (R Z5460 u91 91) u103 103),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u117 Z2747 117),(R Z6970 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4114 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,(R Z4996 u79 79),Z1115,Z1115⟩,⟨(R u68 Z1862 68),(R Z5804 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2938 121),(R (R Z7303 u16 16) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z281,(R Z4277 u107 107),Z281,Z281⟩,⟨(R u57 Z1242 57),(R Z5127 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2193,Z6422,Z2193,Z2193⟩,⟨(R Z3180 u64 64),(R (R Z7470 u16 16) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4497,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1469,(R Z5312 u127 127),Z1469,Z1469⟩,⟨Z2660,Z6799,Z2660,Z2660⟩,⟨Z3501,Z7688,Z3501,Z3501⟩⟩,⟨⟨Z938,(R Z4706 u127 127),Z938,Z938⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R (R Z5505 u91 91) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127)⟩,⟨(R u117 Z2781 117),(R Z7038 u16 16),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4145 u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1137,(R (R (R Z5028 u79 79) u107 107) u127 127),Z1137,Z1137⟩,⟨Z1939,(R Z5868 u127 127),Z1939,Z1939⟩,⟨(R u121 Z2979 121),(R Z7401 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4308,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1313,(R (R Z5164 u107 107) u127 127),Z1313,Z1313⟩,⟨(R u106 Z2284 106),(R Z6530 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3237 u47 47),Z7501,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4536 u103 103),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1501 32),(R Z5354 u107 107),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2690,(R Z6844 u110 110),Z2690,Z2690⟩,⟨Z3575,(R Z7762 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u4 Z987 4),(R Z4732 u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1680,(R Z5555 u107 107),Z1680,Z1680⟩,⟨(R u53 Z2819 53),(R Z7117 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4184,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1175,(R Z5058 u91 91),Z1175,Z1175⟩,⟨(R Z1975 u110 110),(R Z6110 u16 16),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z3050 u91 91) u107 107) u127 127),(R (R Z7430 u16 16) u110 110),(R (R (R Z3050 u91 91) u107 107) u127 127),(R (R (R Z3050 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4350 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1339,Z5204,Z1339,Z1339⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z6716 u16 16),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3353,Z7568,Z3353,Z3353⟩⟩,⟨⟨Z722,(R Z4601 u107 107),Z722,Z722⟩,⟨(R u14 Z1517 14),(R Z5414 u127 127),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2716,Z6910,Z2716,Z2716⟩,⟨Z3620,Z7825,Z3620,Z3620⟩⟩,⟨⟨(R u53 Z1030 53),(R Z4934 u79 79),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1761,(R Z5660 u103 103),Z1761,Z1761⟩,⟨Z2891,(R Z7195 u16 16),Z2891,Z2891⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4076 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1090,(R (R Z4964 u79 79) u91 91),Z1090,Z1090⟩,⟨(R u4 Z1833 4),(R Z5707 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2917 57),(R Z7277 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z228,Z4245,Z228,Z228⟩,⟨Z1215,(R Z5098 u91 91),Z1215,Z1215⟩,⟨(R u112 Z2076 112),(R Z6330 u16 16),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3098,(R Z7455 u16 16),Z3098,Z3098⟩⟩,⟨⟨Z514,Z4414,Z514,Z514⟩,⟨(R u32 Z1407 32),Z5252,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2611,(R Z6784 u16 16),Z2611,Z2611⟩,⟨Z3451,Z7650,Z3451,Z3451⟩⟩,⟨⟨Z899,Z4682,Z899,Z899⟩,⟨(R u32 Z1561 32),(R (R Z5477 u91 91) u107 107),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2753,(R Z6981 u64 64),Z2753,Z2753⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4120 u79 79) u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1119,(R Z5000 u79 79),Z1119,Z1119⟩,⟨(R u53 Z1874 53),(R (R Z5813 u107 107) u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2947 57),Z7333,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z302,Z4290,Z302,Z302⟩,⟨(R u121 Z1268 121),Z5135,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2212 u47 47),Z6454,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3195,(R (R Z7475 u16 16) u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u68 Z581 68),Z4502,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1475,(R (R Z5318 u91 91) u107 107),Z1475,Z1475⟩,⟨Z2665,(R Z6814 u110 110),Z2665,Z2665⟩,⟨Z3530,(R Z7704 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R Z964 u91 91),Z4716,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u32 Z1607 32),(R Z5521 u103 103),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u117 Z2785 117),(R Z7068 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4165,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1156,(R Z5045 u79 79),Z1156,Z1156⟩,⟨Z1948,(R Z5872 u127 127),Z1948,Z1948⟩,⟨Z2999,(R (R Z7410 u16 16) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z365 68),(R Z4314 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1320,(R Z5182 u127 127),Z1320,Z1320⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z6554 u110 110),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨(R u112 Z3307 112),Z7510,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4541 u103 103),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1505,(R (R Z5372 u103 103) u127 127),Z1505,Z1505⟩,⟨Z2697,(R Z6865 u110 110),Z2697,Z2697⟩,⟨Z3586,(R Z7781 u64 64),Z3586,Z3586⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4909 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1712,Z5573,Z1712,Z1712⟩,⟨(R u117 Z2833 117),(R Z7144 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4192,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1179,Z5070,Z1179,Z1179⟩,⟨(R Z2001 u47 47),Z6194,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z3074 u64 64),(R Z7435 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4355 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,(R Z5210 u91 91),Z1347,Z1347⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6740,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,Z7586,Z3373,Z3373⟩⟩,⟨⟨(R Z731 u47 47),(R Z4608 u107 107),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1531,(R Z5419 u91 91),Z1531,Z1531⟩,⟨(R u53 Z2724 53),(R Z6934 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3637,(R (R Z7839 u64 64) u110 110),Z3637,Z3637⟩⟩,⟨⟨(R u53 Z1041 53),(R Z4938 u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1782,(R Z5676 u107 107),Z1782,Z1782⟩,⟨Z2896,(R Z7200 u16 16),Z2896,Z2896⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4100 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,(R Z4973 u79 79),Z1101,Z1101⟩,⟨(R u4 Z1838 4),(R Z5739 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2922 57),(R Z7293 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z258,(R Z4253 u91 91),Z258,Z258⟩,⟨(R Z1229 u96 96),Z5103,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2177 106),Z6354,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3102,(R (R Z7460 u16 16) u64 64),Z3102,Z3102⟩⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R Z4472 u103 103),(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨Z1436,(R Z5262 u103 103),Z1436,Z1436⟩,⟨Z2635,(R Z6788 u16 16),Z2635,Z2635⟩,⟨Z3462,(R Z7666 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z908,(R Z4690 u127 127),Z908,Z908⟩,⟨Z1566,(R Z5495 u91 91),Z1566,Z1566⟩,⟨(R u53 Z2757 53),Z7002,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4130 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1125,(R (R Z5009 u79 79) u103 103),Z1125,Z1125⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5856 u127 127),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u57 Z2953 57),(R Z7361 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4297,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1280 121),(R Z5145 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2252,(R Z6490 u64 64),Z2252,Z2252⟩,⟨(R Z3206 u125 125),(R Z7481 u16 16),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4510 u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1485,(R Z5325 u91 91),Z1485,Z1485⟩,⟨Z2671,Z6829,Z2671,Z2671⟩,⟨Z3536,(R Z7728 u110 110),Z3536,Z3536⟩⟩,⟨⟨Z970,Z4721,Z970,Z970⟩,⟨(R u32 (R Z1627 u16 16) 32),Z5528,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R u117 Z2789 117),(R Z7073 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4169,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1161,(R Z5049 u79 79),Z1161,Z1161⟩,⟨Z1962,Z6022,Z1962,Z1962⟩,⟨(R u57 Z3003 57),(R (R Z7419 u16 16) u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4328 u91 91) u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1328,Z5188,Z1328,Z1328⟩,⟨(R u112 (R u111 Z2487 111) 112),Z6594,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3331,(R Z7521 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u14 Z670 14),(R Z4546 u103 103),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1509,Z5404,Z1509,Z1509⟩,⟨Z2705,(R Z6877 u64 64),Z2705,Z2705⟩,⟨Z3594,(R Z7796 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4918 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z1740 106),Z5579,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2859,(R Z7172 u64 64),Z2859,Z2859⟩,Z3859⟩⟩,⟨⟨⟨Z175,Z4208,Z175,Z175⟩,⟨(R u32 Z1184 32),Z5076,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2033,Z6250,Z2033,Z2033⟩,⟨Z3085,(R (R Z7440 u16 16) u110 110),Z3085,Z3085⟩⟩,⟨⟨Z440,(R Z4362 u91 91),Z440,Z440⟩,⟨Z1364,(R Z5220 u91 91),Z1364,Z1364⟩,⟨Z2576,Z6750,Z2576,Z2576⟩,⟨Z3386,Z7597,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z825 1),(R Z4613 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5430 u91 91) u127 127),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u53 Z2736 53),(R Z6939 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3647⟩,⟨⟨(R u117 Z1059 117),(R Z4948 u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1790,Z5693,Z1790,Z1790⟩,⟨Z2901,Z7228,Z2901,Z2901⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4108 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R Z4977 u79 79),Z1105,Z1105⟩,⟨(R u68 Z1854 68),(R (R Z5749 u103 103) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2930 121),(R Z7298 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4265,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1233 u96 96),Z5111,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),(R Z6398 u64 64),(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7464 u16 16) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4489,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1444 u91 91),(R Z5302 u127 127),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2647,Z6794,Z2647,Z2647⟩,⟨Z3491,Z7680,Z3491,Z3491⟩⟩,⟨⟨Z915,Z4698,Z915,Z915⟩,⟨Z1572,(R Z5499 u91 91),Z1572,Z1572⟩,⟨(R u53 Z2761 53),(R Z7026 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4141,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,(R (R Z5024 u79 79) u107 107),Z1129,Z1129⟩,⟨Z1931,(R Z5862 u127 127),Z1931,Z1931⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7391 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z334,Z4303,Z334,Z334⟩,⟨Z1302,(R Z5160 u107 107),Z1302,Z1302⟩,⟨(R (R Z2268 u42 42) u48 48),Z6502,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7488 u16 16) u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z599,(R Z4529 u103 103),Z599,Z599⟩,⟨(R Z1497 u125 125),Z5336,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2677,Z6837,Z2677,Z2677⟩,⟨Z3563,(R Z7747 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u4 Z980 4),(R Z4726 u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5537 u103 103),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u53 Z2809 53),(R (R Z7078 u16 16) u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4177,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1165,(R (R Z5053 u79 79) u127 127),Z1165,Z1165⟩,⟨(R Z1971 u110 110),Z6062,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3013 57),(R Z7425 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4346 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1335,(R Z5193 u91 91),Z1335,Z1335⟩,⟨(R u112 Z2497 112),(R Z6670 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3339,(R Z7551 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R u14 Z678 14) u16 16),(R (R Z4552 u103 103) u127 127),(R (R u14 Z678 14) u16 16),(R (R u14 Z678 14) u16 16)⟩,⟨(R u32 Z1513 32),Z5409,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2710,(R Z6886 u16 16),Z2710,Z2710⟩,⟨Z3615,(R Z7817 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4923 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z1749 106),(R Z5583 u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2882,(R Z7190 u16 16),Z2882,Z2882⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4220 u107 107),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1196 32),Z5086,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2053,(R Z6302 u16 16),Z2053,Z2053⟩,⟨Z3089,(R Z7446 u16 16),Z3089,Z3089⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4368 u91 91) u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u32 Z1395 32),(R Z5226 u107 107),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2585,(R Z6763 u64 64),Z2585,Z2585⟩,⟨Z3415,(R Z7639 u110 110),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4620 u107 107) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1553,(R Z5451 u91 91),Z1553,Z1553⟩,⟨(R u117 Z2741 117),(R Z6944 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3677⟩,⟨⟨(R u117 Z1067 117),(R (R Z4952 u79 79) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1816 u103 103) u107 107),Z5698,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2906,(R Z7247 u64 64),Z2906,Z2906⟩,(R Z4052 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4062 u79 79) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1082,(R (R Z4961 u79 79) u91 91),Z1082,Z1082⟩,⟨(R u4 Z1827 4),(R Z5704 u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2911,(R Z7261 u110 110),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z214 65),Z4238,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1209,(R (R Z5093 u91 91) u107 107),Z1209,Z1209⟩,⟨(R u112 Z2071 112),(R Z6318 u16 16),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3095,(R (R Z7452 u16 16) u64 64),Z3095,Z3095⟩⟩,⟨⟨Z506,Z4406,Z506,Z506⟩,⟨(R u32 Z1401 32),(R Z5234 u127 127),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2608,(R Z6781 u16 16),Z2608,Z2608⟩,⟨Z3425,Z7646,Z3425,Z3425⟩⟩,⟨⟨Z888,Z4679,Z888,Z888⟩,⟨(R u32 Z1558 32),(R (R Z5461 u91 91) u103 103),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u117 Z2748 117),Z6972,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4115 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1116,(R Z4997 u79 79),Z1116,Z1116⟩,⟨(R u68 Z1863 68),(R Z5807 u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2943 121),(R Z7305 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z290,(R Z4278 u107 107),Z290,Z290⟩,⟨(R u57 Z1248 57),(R Z5129 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z6430,Z2198,Z2198⟩,⟨(R Z3181 u64 64),(R Z7472 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4498,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1470,(R Z5313 u91 91),Z1470,Z1470⟩,⟨Z2661,Z6801,Z2661,Z2661⟩,⟨Z3503,(R Z7693 u110 110),Z3503,Z3503⟩⟩,⟨⟨Z941,(R Z4708 u127 127),Z941,Z941⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5506 u91 91),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u117 Z2782 117),(R Z7052 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4146 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1141,(R Z5042 u79 79),Z1141,Z1141⟩,⟨Z1942,Z5869,Z1942,Z1942⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7402 u16 16),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4309 u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1314,Z5179,Z1314,Z1314⟩,⟨(R u112 Z2285 112),Z6534,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3301,Z7502,Z3301,Z3301⟩⟩,⟨⟨(R u14 Z657 14),(R Z4537 u103 103),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u32 Z1502 32),Z5360,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2693,(R Z6847 u64 64),Z2693,Z2693⟩,⟨Z3577,(R (R Z7765 u64 64) u110 110),Z3577,Z3577⟩⟩,⟨⟨(R u4 Z989 4),(R Z4905 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1689 65),(R Z5557 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2820 53),Z7118,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4186 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1176,Z5059,Z1176,Z1176⟩,⟨(R Z1976 u110 110),(R Z6174 u16 16),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3052,(R Z7432 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z415 65),(R Z4352 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1340,Z5205,Z1340,Z1340⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6730 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,Z7576,Z3355,Z3355⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z4604 u107 107),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨Z1518,Z5415,Z1518,Z1518⟩,⟨Z2717,(R Z6916 u64 64),Z2717,Z2717⟩,⟨Z3629,(R Z7826 u64 64),Z3629,Z3629⟩⟩,⟨⟨(R u53 Z1032 53),(R Z4935 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1765,(R (R Z5662 u103 103) u127 127),Z1765,Z1765⟩,⟨Z2892,(R Z7196 u16 16),Z2892,Z2892⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4077 u79 79) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1097,(R (R (R Z4965 u79 79) u91 91) u127 127),Z1097,Z1097⟩,⟨(R u4 Z1834 4),(R (R Z5721 u103 103) u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2918 57),(R Z7282 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z243 14),Z4246,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1218,(R Z5099 u91 91),Z1218,Z1218⟩,⟨(R Z2079 u103 103),(R (R Z6334 u16 16) u110 110),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3099,(R Z7456 u16 16),Z3099,Z3099⟩⟩,⟨⟨Z515,Z4416,Z515,Z515⟩,⟨(R u32 Z1413 32),Z5253,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2613,(R Z6785 u16 16),Z2613,Z2613⟩,⟨Z3452,(R Z7651 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z901,Z4683,Z901,Z901⟩,⟨(R u32 Z1562 32),(R (R Z5478 u91 91) u107 107),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u53 Z2754 53),(R Z6991 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4122,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1122,(R (R Z5001 u79 79) u127 127),Z1122,Z1122⟩,⟨(R u117 Z1903 117),(R Z5814 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2948 57),(R Z7342 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z303,Z4291,Z303,Z303⟩,⟨(R u121 Z1270 121),Z5136,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2214 u47 47),Z6458,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3197,(R Z7477 u16 16),Z3197,Z3197⟩⟩,⟨⟨(R u68 Z583 68),Z4504,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1476,(R Z5321 u91 91),Z1476,Z1476⟩,⟨Z2666,Z6819,Z2666,Z2666⟩,⟨Z3531,Z7710,Z3531,Z3531⟩⟩,⟨⟨Z966,(R Z4717 u127 127),Z966,Z966⟩,⟨(R u32 Z1608 32),(R Z5523 u107 107),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u117 Z2786 117),(R Z7070 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4166,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1157,(R (R Z5046 u79 79) u127 127),Z1157,Z1157⟩,⟨Z1949,(R Z5970 u16 16),Z1949,Z1949⟩,⟨(R u57 Z3000 57),(R Z7412 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4322 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1322,Z5184,Z1322,Z1322⟩,⟨(R u14 Z2368 14),Z6562,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R (R Z3312 u96 96) u127 127),(R Z7511 u64 64),(R (R Z3312 u96 96) u127 127),(R (R Z3312 u96 96) u127 127)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4542 u103 103),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u14 Z1506 14),(R Z5386 u107 107),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2698,(R Z6868 u64 64),Z2698,Z2698⟩,⟨Z3589,(R Z7786 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4912 u79 79) u107 107),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1734 u42 42),(R Z5576 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2836 117),(R Z7154 u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4194 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1180,(R Z5072 u127 127),Z1180,Z1180⟩,⟨(R Z2002 u47 47),Z6198,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z3075 u64 64),(R Z7437 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4358 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,(R Z5216 u91 91),Z1349,Z1349⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6746,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,(R Z7587 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4609 u107 107),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1533,(R Z5425 u91 91),Z1533,Z1533⟩,⟨(R u53 Z2725 53),(R Z6935 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3641,(R Z7842 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R u117 Z1053 117),(R Z4940 u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1787,(R Z5677 u107 107),Z1787,Z1787⟩,⟨Z2897,(R (R Z7201 u16 16) u64 64),Z2897,Z2897⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4101 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,(R Z4974 u79 79),Z1102,Z1102⟩,⟨(R u68 Z1848 68),(R Z5743 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2927 57),(R Z7295 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z264,(R Z4254 u91 91),Z264,Z264⟩,⟨(R Z1230 u96 96),(R Z5106 u107 107),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u106 Z2178 106),Z6358,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3103,(R Z7461 u16 16),Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R Z4477 u107 107),(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5279 u107 107),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2639,(R (R Z6789 u16 16) u110 110),Z2639,Z2639⟩,⟨Z3465,Z7668,Z3465,Z3465⟩⟩,⟨⟨Z911,(R Z4692 u127 127),Z911,Z911⟩,⟨Z1568,(R Z5496 u91 91),Z1568,Z1568⟩,⟨(R u53 Z2758 53),(R Z7008 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4131 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1126,(R (R Z5010 u79 79) u103 103),Z1126,Z1126⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5857,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u57 Z2955 57),(R Z7369 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4298,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1288,(R Z5146 u103 103),Z1288,Z1288⟩,⟨(R (R Z2264 u42 42) u48 48),Z6494,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R (R Z3207 u110 110) u125 125),(R (R Z7482 u16 16) u64 64),(R (R Z3207 u110 110) u125 125),(R (R Z3207 u110 110) u125 125)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4512 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1487,(R (R Z5326 u91 91) u127 127),Z1487,Z1487⟩,⟨Z2672,Z6830,Z2672,Z2672⟩,⟨Z3539,(R (R Z7729 u64 64) u110 110),Z3539,Z3539⟩⟩,⟨⟨(R u4 Z973 4),Z4722,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5529,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2806,(R Z7075 u16 16),Z2806,Z2806⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4170,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1162,(R (R Z5050 u79 79) u127 127),Z1162,Z1162⟩,⟨Z1963,(R Z6026 u64 64),Z1963,Z1963⟩,⟨(R u57 Z3010 57),(R (R Z7422 u16 16) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4334 u91 91) u107 107),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1329,(R Z5189 u127 127),Z1329,Z1329⟩,⟨(R u112 (R u111 Z2488 111) 112),(R Z6598 u64 64),(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,⟨Z3333,(R Z7530 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u14 Z671 14),(R Z4548 u103 103),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u14 Z1510 14),Z5405,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2706,(R Z6879 u110 110),Z2706,Z2706⟩,⟨Z3596,Z7806,Z3596,Z3596⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4919 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z1743 106),(R Z5580 u127 127),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2878,(R Z7173 u16 16),Z2878,Z2878⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4210 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1187 32),Z5082,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2034,Z6286,Z2034,Z2034⟩,⟨Z3086,(R Z7442 u16 16),Z3086,Z3086⟩⟩,⟨⟨(R Z464 u42 42),(R Z4364 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1366,(R (R Z5221 u91 91) u127 127),Z1366,Z1366⟩,⟨Z2581,Z6754,Z2581,Z2581⟩,⟨Z3390,(R Z7604 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z840 65),(R Z4614 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5445 u91 91) u107 107),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u117 Z2737 117),(R Z6940 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3651⟩,⟨⟨(R u117 Z1062 117),(R Z4949 u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5694,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2903,Z7233,Z2903,Z2903⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4109 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1110,(R (R Z4978 u79 79) u127 127),Z1110,Z1110⟩,⟨(R u68 Z1857 68),(R Z5750 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2932 121),(R Z7300 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z277,Z4266,Z277,Z277⟩,⟨(R Z1234 u96 96),Z5112,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),Z6406,(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7467 u16 16) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4490,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5306 u127 127),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2648,Z6795,Z2648,Z2648⟩,⟨Z3493,(R Z7681 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z916,Z4701,Z916,Z916⟩,⟨Z1573,(R (R Z5502 u91 91) u127 127),Z1573,Z1573⟩,⟨(R u53 Z2762 53),(R Z7030 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4142,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1132,(R (R Z5025 u79 79) u107 107),Z1132,Z1132⟩,⟨Z1935,Z5864,Z1935,Z1935⟩,⟨(R u121 Z2976 121),(R (R Z7394 u64 64) u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4304,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1305,(R Z5161 u107 107),Z1305,Z1305⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6506,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R Z3233 u64 64),Z7490,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4530 u103 103),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R Z1498 u125 125),Z5337,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2681,(R Z6838 u64 64),Z2681,Z2681⟩,⟨Z3566,(R Z7750 u110 110),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z982 4),(R Z4728 u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5540 u103 103),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R u53 Z2810 53),(R Z7080 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4178,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1169,(R Z5054 u79 79),Z1169,Z1169⟩,⟨(R Z1972 u110 110),Z6066,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3014 57),(R Z7427 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z384,(R Z4347 u91 91),Z384,Z384⟩,⟨Z1336,Z5194,Z1336,Z1336⟩,⟨(R u112 Z2498 112),(R Z6694 u110 110),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3341,(R (R Z7563 u64 64) u110 110),Z3341,Z3341⟩⟩,⟨⟨Z716,(R Z4597 u107 107),Z716,Z716⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z5411 u127 127),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2713,(R Z6900 u64 64),Z2713,Z2713⟩,⟨Z3616,Z7818,Z3616,Z3616⟩⟩,⟨⟨Z1018,(R Z4925 u79 79),Z1018,Z1018⟩,⟨Z1750,(R Z5585 u127 127),Z1750,Z1750⟩,⟨(R Z2883 u64 64),(R Z7191 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4230,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1197 32),(R Z5087 u127 127),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2056 u48 48),(R Z6306 u16 16),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3091,(R Z7447 u16 16),Z3091,Z3091⟩⟩,⟨⟨(R Z487 u78 78),Z4374,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1396,Z5229,Z1396,Z1396⟩,⟨Z2598,(R Z6764 u16 16),Z2598,Z2598⟩,⟨Z3417,Z7641,Z3417,Z3417⟩⟩,⟨⟨Z859,Z4673,Z859,Z859⟩,⟨(R u32 Z1554 32),(R Z5452 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u117 Z2742 117),(R (R Z6945 u16 16) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3682⟩,⟨⟨(R u117 Z1069 117),(R (R Z4954 u79 79) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5699,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2907,Z7248,Z2907,Z2907⟩,(R Z4056 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4064 u79 79) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1087,(R (R Z4962 u79 79) u91 91),Z1087,Z1087⟩,⟨(R u4 Z1828 4),Z5705,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2914 57),(R Z7264 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4241,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1211,(R Z5096 u91 91),Z1211,Z1211⟩,⟨Z2072,(R Z6322 u16 16),Z2072,Z2072⟩,⟨Z3096,(R Z7453 u16 16),Z3096,Z3096⟩⟩,⟨⟨Z509,Z4409,Z509,Z509⟩,⟨Z1403,(R Z5247 u103 103),Z1403,Z1403⟩,⟨Z2609,(R Z6782 u16 16),Z2609,Z2609⟩,⟨Z3427,Z7647,Z3427,Z3427⟩⟩,⟨⟨Z895,Z4680,Z895,Z895⟩,⟨(R u32 Z1559 32),(R (R Z5462 u91 91) u103 103),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u117 Z2751 117),Z6976,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4116 u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1117,(R Z4998 u79 79),Z1117,Z1117⟩,⟨(R u68 Z1864 68),(R Z5811 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R Z7306 u16 16) u64 64),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨Z296,(R Z4280 u107 107),Z296,Z296⟩,⟨(R u57 Z1253 57),Z5132,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2199,(R Z6446 u64 64),Z2199,Z2199⟩,⟨(R Z3182 u64 64),(R (R Z7473 u16 16) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4500,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1471,(R Z5315 u91 91),Z1471,Z1471⟩,⟨Z2662,(R Z6802 u110 110),Z2662,Z2662⟩,⟨Z3505,Z7695,Z3505,Z3505⟩⟩,⟨⟨Z950,Z4713,Z950,Z950⟩,⟨(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R (R Z5507 u91 91) u127 127),(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127)⟩,⟨(R u117 Z2783 117),(R Z7053 u16 16),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4154 u107 107),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1151,(R Z5043 u79 79),Z1151,Z1151⟩,⟨Z1945,(R Z5870 u127 127),Z1945,Z1945⟩,⟨(R u121 Z2981 121),(R Z7404 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4310 u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1316,Z5180,Z1316,Z1316⟩,⟨(R u112 Z2287 112),Z6542,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 Z3302 112),Z7503,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4538 u103 103),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5362 u127 127),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2694,(R Z6855 u64 64),Z2694,Z2694⟩,⟨Z3579,(R Z7768 u64 64),Z3579,Z3579⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4906 u79 79) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1698 65),(R (R Z5558 u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2821 53),(R Z7127 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4188 u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1177,Z5061,Z1177,Z1177⟩,⟨Z1984,Z6182,Z1984,Z1984⟩,⟨Z3072,(R (R Z7433 u16 16) u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z418 65),(R Z4353 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1343,(R Z5207 u127 127),Z1343,Z1343⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6733 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,(R Z7577 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R Z4605 u107 107),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨(R u14 Z1519 14),(R Z5416 u127 127),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2718,(R Z6917 u16 16),Z2718,Z2718⟩,⟨Z3632,(R (R Z7829 u64 64) u110 110),Z3632,Z3632⟩⟩,⟨⟨(R u53 Z1033 53),(R (R Z4936 u79 79) u127 127),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1770,(R Z5674 u107 107),Z1770,Z1770⟩,⟨Z2894,(R Z7197 u16 16),Z2894,Z2894⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4080 u79 79) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1098,(R Z4967 u79 79),Z1098,Z1098⟩,⟨(R u4 Z1836 4),(R (R Z5722 u103 103) u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2920 57),(R (R Z7289 u64 64) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4250 u127 127),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1221,(R Z5100 u91 91),Z1221,Z1221⟩,⟨(R u57 Z2097 57),(R Z6342 u16 16),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3100,(R (R Z7457 u16 16) u110 110),Z3100,Z3100⟩⟩,⟨⟨Z517,(R Z4418 u127 127),Z517,Z517⟩,⟨Z1418,Z5255,Z1418,Z1418⟩,⟨Z2623,(R Z6786 u16 16),Z2623,Z2623⟩,⟨Z3455,Z7652,Z3455,Z3455⟩⟩,⟨⟨Z903,Z4685,Z903,Z903⟩,⟨(R u32 Z1563 32),(R (R Z5479 u91 91) u107 107),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u53 Z2755 53),Z6992,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4126,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1123,(R (R Z5006 u79 79) u103 103),Z1123,Z1123⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5815 u107 107) u127 127),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u57 Z2950 57),(R Z7352 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z304,Z4293,Z304,Z304⟩,⟨(R u121 Z1271 121),(R Z5137 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2215 u47 47),Z6486,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3199,(R (R Z7478 u16 16) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z586 68),Z4505,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1479,(R Z5323 u91 91),Z1479,Z1479⟩,⟨Z2667,Z6827,Z2667,Z2667⟩,⟨Z3533,(R Z7711 u64 64),Z3533,Z3533⟩⟩,⟨⟨(R Z967 u91 91),(R Z4718 u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u32 Z1611 32),Z5526,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2787 117),(R Z7071 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4167,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1158,(R Z5047 u79 79),Z1158,Z1158⟩,⟨Z1954,Z5986,Z1954,Z1954⟩,⟨(R u57 Z3001 57),(R Z7413 u16 16),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4324 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1325,(R Z5186 u127 127),Z1325,Z1325⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z6565 u64 64),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3317,Z7512,Z3317,Z3317⟩⟩,⟨⟨(R u14 Z662 14),(R Z4544 u103 103),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1507,(R Z5387 u107 107),Z1507,Z1507⟩,⟨Z2703,Z6872,Z2703,Z2703⟩,⟨Z3591,(R Z7790 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4915 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1736 u42 42),Z5577,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2845 117),(R Z7162 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4198,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1181,(R Z5073 u91 91),Z1181,Z1181⟩,⟨(R Z2003 u47 47),(R Z6230 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z3083,(R Z7438 u16 16),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z430 65),(R Z4360 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5218 u91 91),Z1358,Z1358⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6747 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3382,Z7588,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),(R Z4610 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1535,(R Z5427 u91 91),Z1535,Z1535⟩,⟨(R u53 Z2729 53),(R Z6936 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3642,(R (R Z7845 u64 64) u110 110),Z3642,Z3642⟩⟩,⟨⟨(R u117 Z1056 117),(R (R Z4943 u79 79) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1788,(R Z5678 u107 107),Z1788,Z1788⟩,⟨Z2898,Z7220,Z2898,Z2898⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4104 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,(R Z4975 u79 79),Z1103,Z1103⟩,⟨(R u68 Z1851 68),(R Z5747 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2928 57),(R Z7296 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z270,(R Z4255 u91 91),Z270,Z270⟩,⟨Z1231,Z5109,Z1231,Z1231⟩,⟨(R u106 Z2182 106),Z6362,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3104,(R Z7462 u16 16),Z3104,Z3104⟩⟩,⟨⟨Z546,(R Z4478 u107 107),Z546,Z546⟩,⟨(R (R Z1442 u91 91) u96 96),Z5298,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2644,(R Z6791 u16 16),Z2644,Z2644⟩,⟨Z3467,(R Z7672 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z913,Z4693,Z913,Z913⟩,⟨Z1569,(R Z5497 u91 91),Z1569,Z1569⟩,⟨(R u53 Z2759 53),(R Z7015 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4132 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1127,(R (R (R Z5011 u79 79) u103 103) u127 127),Z1127,Z1127⟩,⟨Z1924,(R Z5859 u127 127),Z1924,Z1924⟩,⟨(R u121 Z2973 121),(R Z7382 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4301,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1290,(R (R Z5147 u103 103) u127 127),Z1290,Z1290⟩,⟨(R Z2266 u42 42),Z6497,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3208 u110 110) u125 125),(R (R Z7484 u16 16) u110 110),(R (R Z3208 u110 110) u125 125),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4517 u103 103) u107 107),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1495 u125 125),Z5328,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2673,Z6833,Z2673,Z2673⟩,⟨Z3540,(R Z7732 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z976 4),Z4724,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5530,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u53 Z2807 53),(R Z7076 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4173,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1163,(R Z5051 u79 79),Z1163,Z1163⟩,⟨Z1966,(R Z6042 u16 16),Z1966,Z1966⟩,⟨(R u57 Z3011 57),(R Z7423 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4336 u91 91) u107 107),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1331,(R Z5191 u127 127),Z1331,Z1331⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z6626 u64 64),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3335,(R Z7538 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z4549 u103 103) u127 127),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u32 Z1511 32),(R Z5407 u127 127),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2707,(R (R Z6880 u64 64) u110 110),Z2707,Z2707⟩,⟨Z3613,(R Z7807 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4920 u79 79) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1744,Z5581,Z1744,Z1744⟩,⟨(R Z2880 u64 64),(R Z7187 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4212 u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1190 32),Z5084,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2040,(R Z6294 u16 16),Z2040,Z2040⟩,⟨Z3087,(R (R Z7443 u16 16) u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4365 u91 91) u127 127),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1367,Z5223,Z1367,Z1367⟩,⟨Z2582,Z6757,Z2582,Z2582⟩,⟨Z3412,(R Z7611 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z843 65),(R Z4616 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5448 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u117 Z2738 117),(R Z6941 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3671⟩,⟨⟨(R u117 Z1064 117),(R Z4950 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1814 u103 103),Z5695,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2904,(R Z7237 u64 64),Z2904,Z2904⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4112 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1113,(R (R Z4991 u79 79) u103 103),Z1113,Z1113⟩,⟨(R u68 Z1859 68),(R (R Z5751 u103 103) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2934 121),(R Z7301 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4269 u103 103),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1235,Z5113,Z1235,Z1235⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6410,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨Z3158,(R Z7468 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z560 4),Z4493,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1446 u96 96),(R Z5309 u127 127),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2649,Z6796,Z2649,Z2649⟩,⟨Z3495,(R (R Z7684 u64 64) u110 110),Z3495,Z3495⟩⟩,⟨⟨Z917,Z4702,Z917,Z917⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5503 u91 91),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2763 53),(R (R Z7033 u64 64) u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4143,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1134,(R (R Z5026 u79 79) u107 107),Z1134,Z1134⟩,⟨Z1937,(R Z5865 u127 127),Z1937,Z1937⟩,⟨(R u121 Z2977 121),(R Z7399 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4305,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1310,(R Z5162 u107 107),Z1310,Z1310⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6510,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7492,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4532 u103 103),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1499 u125 125),Z5338,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2683,Z6841,Z2683,Z2683⟩,⟨Z3568,(R Z7753 u64 64),Z3568,Z3568⟩⟩,⟨⟨(R u4 Z984 4),(R Z4729 u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1659,(R (R Z5541 u103 103) u127 127),Z1659,Z1659⟩,⟨(R u53 Z2817 53),(R (R Z7081 u16 16) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4181,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1172,(R (R Z5055 u79 79) u127 127),Z1172,Z1172⟩,⟨Z1973,Z6094,Z1973,Z1973⟩,⟨(R u57 Z3015 57),(R Z7428 u16 16),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z387,(R Z4348 u91 91),Z387,Z387⟩,⟨Z1337,Z5196,Z1337,Z1337⟩,⟨(R u112 Z2499 112),(R (R Z6698 u64 64) u110 110),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3351,(R Z7566 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z717,(R Z4598 u107 107),Z717,Z717⟩,⟨(R u32 Z1515 32),Z5412,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2714,(R Z6902 u16 16),Z2714,Z2714⟩,⟨Z3617,Z7821,Z3617,Z3617⟩⟩,⟨⟨Z1023,(R Z4931 u79 79),Z1023,Z1023⟩,⟨(R u106 Z1752 106),(R Z5586 u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2885 u64 64),(R Z7192 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4232,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1200 32),(R Z5088 u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 Z2067 112),(R Z6309 u16 16),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3092,(R Z7448 u16 16),Z3092,Z3092⟩⟩,⟨⟨Z493,(R Z4388 u107 107),Z493,Z493⟩,⟨Z1398,Z5231,Z1398,Z1398⟩,⟨Z2601,(R Z6778 u64 64),Z2601,Z2601⟩,⟨Z3420,(R Z7642 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z864,Z4674,Z864,Z864⟩,⟨(R u32 Z1555 32),(R (R Z5453 u91 91) u127 127),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u117 Z2744 117),(R Z6958 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3683⟩,⟨⟨Z1070,(R (R (R Z4955 u79 79) u91 91) u103 103),Z1070,Z1070⟩,⟨Z1818,(R Z5701 u127 127),Z1818,Z1818⟩,⟨Z2908,Z7250,Z2908,Z2908⟩,(R Z4057 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29727 ok29727)
