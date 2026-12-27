import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s31968 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211609) (lf 6936804518712649908250) (lf 90117)) (node (lf 4228128799) (lf 8456732677) (lf 4228128799) (lf 4228128799)) (node (lf 69823216607263) (lf 95665028628526) (lf 69823216607263) (lf 69823216607263)) (node (lf 108203214782563847118798918) (lf 1022413882771505178) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1253521) (lf 9060515845) (lf 1253521) (lf 1253521)) (node (lf 11745419427) (lf 1035941170838618140) (lf 11745419427) (lf 11745419427)) (node (lf 14564270279) (lf 102262903619642) (lf 14564270279) (lf 14564270279)) (node (lf 15906472108) (lf 1022420481317765168) (lf 15906472108) (lf 15906472108))) (node (node (lf 3288473613) (lf 86869740339205) (lf 3288473613) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 810734802801426462) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418185) (lf 117656200626262) (lf 62127843418185) (lf 62127843418185)) (node (lf 66527500640313) (lf 5903624713299868942348) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972959257) (lf 963883578881130574) (lf 5972959257) (lf 5972959257)) (node (lf 101716973625493) (lf 837764096744439852) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 1022438071088152588) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195173) (lf 8117459183229922230286) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138823) (lf 3391845) (lf 8560262112390119358490) (lf 1138823)) (node (lf 720663361889681550) (lf 86869874556956) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4765294659) (lf 918833288486420532) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642343) (lf 1130524463084568602) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 113258757996572) (lf 13624254603) (lf 13624254603)) (node (lf 11342766245) (lf 8322236444) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 927853681746493516) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510992464) (lf 1022431476971077688) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 963865983540641797) (lf 1204243) (lf 1204243)) (node (lf 96218744414351) (lf 7896134291938117009438) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761491) (lf 7517012058) (lf 1761491) (lf 1761491)) (node (lf 8523735103) (lf 6936669403027247153164) (lf 8523735103) (lf 8523735103))) (node (node (lf 50029725442059) (lf 1035945571099918422) (lf 50029725442059) (lf 50029725442059)) (node (lf 135252279607446) (lf 963864885774172204) (lf 135252279607446) (lf 135252279607446)) (node (lf 6107586635) (lf 1022425976594284558) (lf 6107586635) (lf 6107586635)) (node (lf 3457327) (lf 6936696429023057936404) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1155205) (lf 3375473) (lf 8117414157129253093408) (lf 1155205)) (node (lf 1319057) (lf 95665028186140) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 98964100300852) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 1130517866417356832) (lf 892971) (lf 892971))) (node (node (lf 81000834017453136196747268) (lf 8053293061) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3959775267) (lf 8456732700) (lf 3959775267) (lf 3959775267)) (node (lf 112713566560397) (lf 1035940072937799756) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 1022438074309378108) (lf 2007267) (lf 2007267))) (node (node (lf 83417800140907063963435012) (lf 1035926879268028468) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914660876304) (lf 1035914782559649822) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16443449493) (lf 126452293746788) (lf 16443449493) (lf 16443449493)) (node (lf 3178765) (lf 7674638245168773726220) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 8926462042) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638710399003) (lf 94566456721452) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523538511) (lf 1022420479438716948) (lf 8523538511) (lf 8523538511)) (node (lf 3506491) (lf 8560136008302017871892) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204805) (lf 3187075) (lf 7231970450385677025328) (lf 204805)) (node (lf 99517413499043) (lf 102261292744732) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 7896134307331279798330) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859755) (lf 1022435873675477028) (lf 1859755) (lf 1859755))) (node (node (lf 113811198713999) (lf 963857187447488517) (lf 113811198713999) (lf 113811198713999)) (node (lf 90671650296583557193433100) (lf 7895990176750040891422) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523106831) (lf 113257751461966) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121131109) (lf 1022431477910601798) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671562903) (lf 927853682484691020) (lf 10671562903) (lf 10671562903)) (node (lf 1466515) (lf 86869875228702) (lf 1466515) (lf 1466515)) (node (lf 5973401623) (lf 1022395190134030348) (lf 5973401623) (lf 5973401623)) (node (lf 3326229) (lf 675618013592076302) (lf 3326229) (lf 3326229))) (node (node (lf 51129237020685) (lf 9060728932) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504349) (lf 7896134300734210031662) (lf 33539064504349) (lf 33539064504349)) (node (lf 120960776274080) (lf 1022413882503069718) (lf 120960776274080) (lf 120960776274080)) (node (lf 3211591) (lf 6051252716781923729434) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155655) (lf 3342681) (lf 7674692296060883664922) (lf 155655)) (node (lf 34636696870927) (lf 774706000279355420) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685090993) (lf 1035923579860729902) (lf 12685090993) (lf 12685090993)) (node (lf 135805324288199) (lf 846761398985261082) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1646745) (lf 86863432089605) (lf 1646745) (lf 1646745)) (node (lf 8486285992611741450374) (lf 113258154016796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 1035930177333149754) (lf 15638012101) (lf 15638012101)) (node (lf 7584210991) (lf 1022431476434206768) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436219409) (lf 86870345105438) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 8486340030305348829214) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540187664) (lf 117656200708182) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 113643491687329514818043960) (lf 666609714825691148) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12416393367) (lf 113258758094926) (lf 12416393367) (lf 12416393367)) (node (lf 9002839869819446395028) (lf 918828889500385324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549304248486510664) (lf 1022399588314824718) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326245) (lf 8117243013746342936596) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1204363) (lf 3359079) (lf 8117306070738196004896) (lf 1204363)) (node (lf 87421510402190) (lf 963864884028997660) (lf 87421510402190) (lf 87421510402190)) (node (lf 13624729795) (lf 927840487338524724) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642313) (lf 1022408385615937568) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 117656804573212) (lf 11476885643) (lf 11476885643)) (node (lf 11879653541) (lf 8053882908) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 963882478765523020) (lf 1679437) (lf 1679437)) (node (lf 974965) (lf 103360737296444) (lf 974965) (lf 974965))) (node (node (lf 10134659219) (lf 95666437832750) (lf 10134659219) (lf 10134659219)) (node (lf 8781442908838841073806) (lf 927828392173748254) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 126451354222682) (lf 14430134419) (lf 14430134419)) (node (lf 3227907) (lf 8117261023746805940236) (lf 3227907) (lf 3227907))) (node (node (lf 50031738707979) (lf 117655797940231) (lf 50031738707979) (lf 50031738707979)) (node (lf 66524279119897) (lf 94564711612460) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605901) (lf 1130524462279262222) (lf 68725718605901) (lf 68725718605901)) (node (lf 3309873) (lf 8117288049742616723476) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3482023) (lf 8117459193125526880288) (lf 1105927)) (node (lf 12013838499) (lf 927840484519739420) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 98963563511860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811051) (lf 1130524463487221792) (lf 811051) (lf 811051))) (node (node (lf 918813498284261508) (lf 8926494748) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550774955) (lf 7895981169550786134046) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 112158642733132) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 124807723647038) (lf 2023651) (lf 2023651))) (node (node (lf 10268876947) (lf 98964972994612) (lf 10268876947) (lf 10268876947)) (node (lf 11879702673) (lf 86869875048478) (lf 11879702673) (lf 11879702673)) (node (lf 1098999269854691524) (lf 8456700004) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 3326221) (lf 8117414146134136815628) (lf 3326221) (lf 3326221))) (node (node (lf 33537051025429) (lf 8456454149) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550600218) (lf 810743598894448686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1576309353374924830) (lf 1022431474555158548) (lf 1576309353374924830) (lf 1576309353374924830)) (node (lf 3244351) (lf 5903651740395191353366) (lf 3244351) (lf 3244351)))) (node (node (node (lf 335897) (lf 3416479) (lf 990895278289043516) (lf 335897)) (node (lf 810740302977712260) (lf 102263037575196) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 4899528773) (lf 927843786276061242) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 1022418281623388198) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 113811198828687) (lf 86867458637829) (lf 113811198828687) (lf 113811198828687)) (node (lf 90673421238057828838834188) (lf 783713204634501150) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300559) (lf 113257751543886) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852564533) (lf 1022435876628267088) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429642899) (lf 112159112331340) (lf 14429642899) (lf 14429642899)) (node (lf 31339638579237) (lf 6641611587432091074604) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839052823) (lf 1022405085738827788) (lf 5839052823) (lf 5839052823)) (node (lf 3277079) (lf 6936669404126758780942) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663781805736280084) (lf 126452763705446) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 8486466139891008454702) (lf 68723570860061) (lf 68723570860061)) (node (lf 811075) (lf 137998776123414) (lf 811075) (lf 811075)) (node (lf 3342663) (lf 720660606935629850) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 882790193923866650) (lf 548875)) (node (lf 2080563215) (lf 927828389891653660) (lf 2080563215) (lf 2080563215)) (node (lf 1548465) (lf 95665834098734) (lf 1548465) (lf 1548465)) (node (lf 9076870068535266394278) (lf 137999044558874) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1006739467) (lf 95666571690012) (lf 1006739467) (lf 1006739467)) (node (lf 3825541159) (lf 117655261069340) (lf 3825541159) (lf 3825541159)) (node (lf 8560262142083443769540) (lf 102263038083130) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735119) (lf 1130524464560963632) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940559) (lf 94566926204972) (lf 14026940559) (lf 14026940559)) (node (lf 26941189316623) (lf 837756400565698590) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448521) (lf 1035945570495938646) (lf 14027448521) (lf 14027448521)) (node (lf 1007675) (lf 8559955859918876213260) (lf 1007675) (lf 1007675))) (node (node (lf 14563877013) (lf 113258154016775) (lf 14563877013) (lf 14563877013)) (node (lf 16577405095) (lf 7896134299634698403884) (lf 16577405095) (lf 16577405095)) (node (lf 12691900403601495359512) (lf 1022407284896333838) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3260711) (lf 6936669407425293664276) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3211625) (lf 792721499508572192) (lf 1597587)) (node (lf 10625473221738958618640) (lf 94566053412892) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55530505150531) (lf 8486466143189543338036) (lf 55530505150531) (lf 55530505150531)) (node (lf 15638249672) (lf 846764697520144416) (lf 15638249672) (lf 15638249672))) (node (node (lf 24740957888523) (lf 8926298140) (lf 24740957888523) (lf 24740957888523)) (node (lf 15637815465) (lf 126451891093532) (lf 15637815465) (lf 15637815465)) (node (lf 42336231399437) (lf 112158508269644) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 1022424880169648188) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 95666438111278) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 963857187716382750) (lf 1450033) (lf 1450033)) (node (lf 14832787653) (lf 8053981274) (lf 14832787653) (lf 14832787653)) (node (lf 3514795) (lf 6936696424625011425292) (lf 3514795) (lf 3514795))) (node (node (lf 102815008776339) (lf 117656066375687) (lf 102815008776339) (lf 102815008776339)) (node (lf 1405189058262794264) (lf 94566322225196) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1567303803656044572) (lf 720657310883774484) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3211577) (lf 6936768486617095995412) (lf 3211577) (lf 3211577)))) (node (node (node (lf 581639) (lf 3424627) (lf 8560280130087163756576) (lf 581639)) (node (lf 29140078370853) (lf 1035926877187244060) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007083520195) (lf 1035926878395613236) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941731) (lf 1022413883442593828) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 8455946247) (lf 1171471) (lf 1171471)) (node (lf 11745452171) (lf 774706004842872862) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 8486466157483194499150) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056403) (lf 124809334456382) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 102263507599418) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 86869740912670) (lf 1466419) (lf 1466419)) (node (lf 1098999269451923604) (lf 126452159676518) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3260687) (lf 8560280119092047478796) (lf 3260687) (lf 3260687))) (node (node (lf 51131384569883) (lf 126452763508836) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916399583387) (lf 837765194242801710) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832836769) (lf 1130524462681915412) (lf 14832836769) (lf 14832836769)) (node (lf 3547567) (lf 6936696430122569564182) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187975) (lf 3539325) (lf 7969930296323065118788) (lf 1187975)) (node (lf 10846892702916925472774) (lf 112156897542172) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436416069) (lf 963872582355566650) (lf 5436416069) (lf 5436416069)) (node (lf 7584194605) (lf 1022424878693253158) (lf 7584194605) (lf 7584194605))) (node (node (lf 7600842271574581174406) (lf 86868129726469) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103915728511141) (lf 7527082316872943042590) (lf 103915728511141) (lf 103915728511141)) (node (lf 936862535504150670) (lf 113258154295374) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121147479) (lf 1044959922616074328) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910037) (lf 112159112429644) (lf 1677910037) (lf 1677910037)) (node (lf 33538661720085) (lf 6862999537914772619308) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 1022418279878557708) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277083) (lf 6936696425724523053070) (lf 3277083) (lf 3277083))) (node (node (lf 18144022454287) (lf 8926511216) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570745373) (lf 963865986225324078) (lf 68723570745373) (lf 68723570745373)) (node (lf 1859747) (lf 1022435872735952918) (lf 1859747) (lf 1859747)) (node (lf 3457359) (lf 8117288053041151606810) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 8560172040397571784730) (lf 1138821)) (node (lf 88521357615247) (lf 1035914782559158300) (lf 88521357615247) (lf 88521357615247)) (node (lf 1515681) (lf 837768492777685044) (lf 1515681) (lf 1515681)) (node (lf 62129454243941) (lf 1130517866014703642) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5033385995) (lf 102258473926661) (lf 5033385995) (lf 5033385995)) (node (lf 7046766629) (lf 6711623708) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 927853680135880780) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 124806918291512) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 94566926483500) (lf 11879587985) (lf 11879587985)) (node (lf 91277957880799342247591950) (lf 918821192918990878) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1728595) (lf 117656066654294) (lf 1728595) (lf 1728595)) (node (lf 14020088513050675216444) (lf 8117243009348296425484) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269787) (lf 117656804606038) (lf 1269787) (lf 1269787)) (node (lf 101167016493206) (lf 927836089694666796) (lf 101167016493206) (lf 101167016493206)) (node (lf 14564384921) (lf 846754801915494414) (lf 14564384921) (lf 14564384921)) (node (lf 3391789) (lf 8117261028144852451348) (lf 3391789) (lf 3391789)))) (node (node (node (lf 106501) (lf 3391851) (lf 8117396142730743578656) (lf 106501)) (node (lf 1297054836503805968) (lf 963865983540641820) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13490495683) (lf 963869284760207412) (lf 13490495683) (lf 13490495683)) (node (lf 128108541313192) (lf 137999447212064) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 42334217805837) (lf 126450682527751) (lf 42334217805837) (lf 42334217805837)) (node (lf 3020251171) (lf 8322416668) (lf 3020251171) (lf 3020251171)) (node (lf 51132458639373) (lf 112158239916108) (lf 51132458639373) (lf 51132458639373)) (node (lf 811059) (lf 1022431477239513148) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 927840488345157684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215841098488869093392) (lf 963857189729648670) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443482329) (lf 8456699994) (lf 16443482329) (lf 16443482329)) (node (lf 3227913) (lf 8117288045344570212364) (lf 3227913) (lf 3227913))) (node (node (lf 102265185853578) (lf 117656804900950) (lf 102265185853578) (lf 102265185853578)) (node (lf 1515689) (lf 94566322405420) (lf 1515689) (lf 1515689)) (node (lf 6107619359) (lf 1022413882368851988) (lf 6107619359) (lf 6107619359)) (node (lf 3326265) (lf 846758097967349780) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1630343) (lf 3408249) (lf 8117396144929766834212) (lf 1630343)) (node (lf 88255274378863047984037892) (lf 98964502642716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 98964503134260) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056431) (lf 124805576114212) (lf 2056431) (lf 2056431))) (node (node (lf 81605370723245044590043142) (lf 810734803271188510) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 33538393350181) (lf 6641611579735509680158) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898083468) (lf 963883578411368526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 1022431477776384068) (lf 1728691) (lf 1728691))) (node (node (lf 10256777027746147745798) (lf 102262634921989) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1482931) (lf 1035914784036143134) (lf 1482931) (lf 1482931)) (node (lf 48934106587207) (lf 8456732784) (lf 48934106587207) (lf 48934106587207)) (node (lf 3195157) (lf 8117234003248553295886) (lf 3195157) (lf 3195157))) (node (node (lf 33537319477261) (lf 8053882885) (lf 33537319477261) (lf 33537319477261)) (node (lf 9224218816401005428890) (lf 837765196524503086) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777873) (lf 1130488178931875862) (lf 1777873) (lf 1777873)) (node (lf 3260741) (lf 846759197478977558) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1187973) (lf 3441023) (lf 8560262142076933308496) (lf 1187973)) (node (lf 10847144907794593103878) (lf 112158642372636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047094345) (lf 102261293006906) (lf 7047094345) (lf 7047094345)) (node (lf 8389501005) (lf 1022438072832983078) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731791) (lf 86870344990750) (lf 2214731791) (lf 2214731791)) (node (lf 103915460010125) (lf 8486313008707584557086) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071970524325265550) (lf 1035945568885227606) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577781975) (lf 639588117061419020) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797333) (lf 112158642372613) (lf 2214797333) (lf 2214797333)) (node (lf 103915996995733) (lf 810742498443296812) (lf 103915996995733) (lf 103915996995733)) (node (lf 972895731106496662) (lf 1022424876948422668) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3244321) (lf 7969741115451901263886) (lf 3244321) (lf 3244321))) (node (node (lf 34636831121431) (lf 8926494840) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916332548268) (lf 95665565417518) (lf 103916332548268) (lf 103916332548268)) (node (lf 107598678076773038304280612) (lf 1022405086678351898) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260753) (lf 8117315074638915878938) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 8117396139432208695322) (lf 155653)) (node (lf 17044242358287) (lf 8926511228) (lf 17044242358287) (lf 17044242358287)) (node (lf 1432179320012783646) (lf 95665565499438) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 108203214782563847118798886) (lf 1130500273828397082) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1384593) (lf 126452897726469) (lf 1384593) (lf 1384593)) (node (lf 127005338427555) (lf 113257214492700) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 102263037837370) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 124806381420592) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 86870345089054) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486540) (lf 7600896314765679738910) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418129) (lf 1035945568885309526) (lf 62127843418129) (lf 62127843418129)) (node (lf 13872496543863466164312) (lf 6493920523659648335884) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5973155865) (lf 963883575726948359) (lf 5973155865) (lf 5973155865)) (node (lf 103915996881045) (lf 837764097012875308) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 1130524462145044492) (lf 1777753) (lf 1777753)) (node (lf 3227941) (lf 8117504219226196017166) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204359) (lf 3424613) (lf 8560280126788628873242) (lf 1204359)) (node (lf 87971601793174) (lf 810742494416699420) (lf 87971601793174) (lf 87971601793174)) (node (lf 5570617411) (lf 7896134304032744914996) (lf 5570617411) (lf 5570617411)) (node (lf 66527500754985) (lf 1044959918455324698) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403045515) (lf 117653515763717) (lf 10403045515) (lf 10403045515)) (node (lf 11879653543) (lf 8456454172) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 927853681880711244) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992432) (lf 1022435875017654328) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1543675923) (lf 963865986695086126) (lf 1543675923) (lf 1543675923)) (node (lf 131403384938639) (lf 927828390697353246) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 8053882970) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529086) (lf 693631312589963276) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738724379) (lf 117656670568534) (lf 50031738724379) (lf 50031738724379)) (node (lf 135251876954262) (lf 963864886311043116) (lf 135251876954262) (lf 135251876954262)) (node (lf 6107521051) (lf 1022431474152505358) (lf 6107521051) (lf 6107521051)) (node (lf 3178801) (lf 720657308400746516) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1220741) (lf 3408241) (lf 8560136014899087638560) (lf 1220741)) (node (lf 2617548835) (lf 95665565057052) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 98964368736308) (lf 56630151028807) (lf 56630151028807)) (node (lf 909387) (lf 972865487086747680) (lf 909387) (lf 909387))) (node (node (lf 81000834017453136398098436) (lf 8926461980) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3959775243) (lf 6641602572536254922782) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301381) (lf 112158508449868) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007251) (lf 1130524465366270012) (lf 2007251) (lf 2007251))) (node (node (lf 10182728842672787832836) (lf 98964972896308) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 97318524526761) (lf 86868935524382) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443482309) (lf 8322416740) (lf 16443482309) (lf 16443482309)) (node (lf 3195149) (lf 8117360102938608271372) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477275) (lf 8322236421) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638576115739) (lf 7896017207143898185774) (lf 34638576115739) (lf 34638576115739)) (node (lf 5839118367) (lf 124804502372372) (lf 5839118367) (lf 5839118367)) (node (lf 3522875) (lf 990873288056487956) (lf 3522875) (lf 3522875)))) (node (node (node (lf 204817) (lf 3219847) (lf 8117414165925346115632) (lf 204817)) (node (lf 99517413531813) (lf 102262098051100) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 927843783860142138) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056395) (lf 1022438072698765348) (lf 2056395) (lf 2056395))) (node (node (lf 96217938911371) (lf 963857190602063902) (lf 96217938911371) (lf 96217938911371)) (node (lf 90673421238059478307651620) (lf 783713202621235230) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465167) (lf 113258019897422) (lf 5436465167) (lf 5436465167)) (node (lf 8121131061) (lf 1022435875957178438) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429659287) (lf 963882479369502796) (lf 14429659287) (lf 14429659287)) (node (lf 12550824099) (lf 86869741076510) (lf 12550824099) (lf 12550824099)) (node (lf 65426915254343) (lf 1022398488668962828) (lf 65426915254343) (lf 65426915254343)) (node (lf 3162391) (lf 8117243010447808053262) (lf 3162391) (lf 3162391))) (node (node (lf 51131384569877) (lf 126451354222599) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 927837186790375470) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859683) (lf 1022418280549646358) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 6493974574551758274586) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548871) (lf 3359067) (lf 7969840201240773361690) (lf 548871)) (node (lf 2080595983) (lf 783713199668314140) (lf 2080595983) (lf 2080595983)) (node (lf 12685090977) (lf 1035923580129165358) (lf 12685090977) (lf 12685090977)) (node (lf 128108608413863) (lf 1022420479841370138) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646761) (lf 86863432089607) (lf 1646761) (lf 1646761)) (node (lf 1384489) (lf 117653784674332) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 102262903799866) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 1022435874480783408) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956877) (lf 86869874556935) (lf 9731956877) (lf 9731956877)) (node (lf 26941189349415) (lf 837756399626174494) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396716465226405969936) (lf 1035945569556414550) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1024123) (lf 7674512144379207122956) (lf 1024123) (lf 1024123))) (node (node (lf 14563877015) (lf 113256409186309) (lf 14563877015) (lf 14563877015)) (node (lf 9002857884217955877012) (lf 918828890037256236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549287205854838808) (lf 1022401787338113038) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3162407) (lf 5903651739295679725588) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3408231) (lf 8560027928508030550048) (lf 1335435)) (node (lf 1318945) (lf 94564040146972) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 927840487606960180) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642281) (lf 1022413883174158368) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624369291) (lf 8926216220) (lf 13624369291) (lf 13624369291)) (node (lf 12416524453) (lf 8322318364) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921925) (lf 963882478899740748) (lf 44535388921925) (lf 44535388921925)) (node (lf 958563) (lf 124807186726972) (lf 958563) (lf 958563))) (node (node (lf 10403094675) (lf 1035923580867362862) (lf 10403094675) (lf 10403094675)) (node (lf 1071953480082866318) (lf 927828392710619166) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14832836819) (lf 126451891093594) (lf 14832836819) (lf 14832836819)) (node (lf 3260675) (lf 8559982881516640485388) (lf 3260675) (lf 3260675))) (node (node (lf 85232590831888008332066826) (lf 117656804851798) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1405154423310975000) (lf 1035922479141044268) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 51133398229021) (lf 1044959917650018318) (lf 51133398229021) (lf 51133398229021)) (node (lf 3424565) (lf 8560009907512451268628) (lf 3424565) (lf 3424565)))) (node (node (node (lf 122887) (lf 3506545) (lf 8117504229121800667168) (lf 122887)) (node (lf 1351717) (lf 963869282075574300) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 98964100382772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 614443) (lf 1044959918857977888) (lf 614443) (lf 614443))) (node (node (lf 7527046280383705464964) (lf 8321728519) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611234443) (lf 774706003366477854) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 112158642765900) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 124808529051710) (lf 2023635) (lf 2023635))) (node (node (lf 12147925139) (lf 98964973010996) (lf 12147925139) (lf 12147925139)) (node (lf 11879686313) (lf 1035914782559731742) (lf 11879686313) (lf 11879686313)) (node (lf 990910679371776148) (lf 8456732772) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 3162383) (lf 990868890009976844) (lf 3162383) (lf 3162383))) (node (node (lf 51129237069845) (lf 8926511194) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178115550791936065562) (lf 7527109347266800336942) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1576329144584224798) (lf 1130517865612050452) (lf 1576329144584224798) (lf 1576329144584224798)) (node (lf 3277119) (lf 6936669408524805292054) (lf 3277119) (lf 3277119)))) (node (node (node (lf 598041) (lf 3441021) (lf 8117504244514963456060) (lf 598041)) (node (lf 810742502000967812) (lf 927853678659469340) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436416071) (lf 963872580879171642) (lf 5436416071) (lf 5436416071)) (node (lf 7584194661) (lf 846767996055027750) (lf 7584194661) (lf 7584194661))) (node (node (lf 6420178585566483398790) (lf 86870344810526) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 90673421238059478307602444) (lf 783713204902936606) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858267791) (lf 113258019979342) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007221) (lf 1022438075651555408) (lf 2007221) (lf 2007221))) (node (node (lf 14429708439) (lf 112159246549068) (lf 14429708439) (lf 14429708439)) (node (lf 33538930286629) (lf 783720899202629676) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 1022407284762116108) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293463) (lf 693632412101591054) (lf 3293463) (lf 3293463))) (node (node (lf 85837127663781805736280076) (lf 126452293746695) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33538661785629) (lf 963865985285799982) (lf 33538661785629) (lf 33538661785629)) (node (lf 811043) (lf 1022424877619511318) (lf 811043) (lf 811043)) (node (lf 3375437) (lf 7231844337501482516506) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 936833390257618970) (lf 286739)) (node (lf 4228112407) (lf 963857187447488540) (lf 4228112407) (lf 4228112407)) (node (lf 1548449) (lf 95665968316462) (lf 1548449) (lf 1548449)) (node (lf 9076843046387410583718) (lf 1022424877887946778) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812045835) (lf 98964972404764) (lf 1812045835) (lf 1812045835)) (node (lf 7046766631) (lf 117655797940252) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 102263038115898) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 1044959919931719728) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715085) (lf 94566926385196) (lf 10805715085) (lf 10805715085)) (node (lf 34637904994319) (lf 7896125284738862252062) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448465) (lf 117655798153302) (lf 14027448465) (lf 14027448465)) (node (lf 2056379) (lf 5682272791614206427148) (lf 2056379) (lf 2056379))) (node (node (lf 12416458905) (lf 113258758389838) (lf 12416458905) (lf 12416458905)) (node (lf 16577405079) (lf 927836087278747692) (lf 16577405079) (lf 16577405079)) (node (lf 1549304248486395928) (lf 1022408384407977998) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3309863) (lf 693635710636474388) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3309929) (lf 7674638256163890004000) (lf 1597603)) (node (lf 1297054836638056472) (lf 94566321848348) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 55530505183301) (lf 963869283820683316) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638249640) (lf 1022420480244023328) (lf 15638249640) (lf 15638249640))) (node (node (lf 42333143932939) (lf 6711115783) (lf 42333143932939) (lf 42333143932939)) (node (lf 15637881001) (lf 126452159528988) (lf 15637881001) (lf 15637881001)) (node (lf 51132727140421) (lf 112158642487372) (lf 51132727140421) (lf 51132727140421)) (node (lf 974931) (lf 891816086956720188) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 95665967710213) (lf 12013723795) (lf 12013723795)) (node (lf 62125695688749) (lf 963857188387471390) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832787605) (lf 8322416730) (lf 14832787605) (lf 14832787605)) (node (lf 3383707) (lf 720652910354235404) (lf 3383707) (lf 3383707))) (node (node (lf 102815008776331) (lf 117656200593413) (lf 102815008776331) (lf 102815008776331)) (node (lf 11511308765289616048152) (lf 94566456442924) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1810637) (lf 1022405086275698708) (lf 1810637) (lf 1810637)) (node (lf 3227961) (lf 8117360107336654782484) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1171591) (lf 3473779) (lf 8560081973902582349860) (lf 1171591)) (node (lf 55528894308389) (lf 98963563118620) (lf 55528894308389) (lf 55528894308389)) (node (lf 118211393167559) (lf 1035926878798266420) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941707) (lf 1022418281489170468) (lf 1941707) (lf 1941707))) (node (node (lf 81604190059559036492267526) (lf 9060728860) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550758563) (lf 774706005379743774) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 963883577471844430) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056371) (lf 138003473989694) (lf 2056371) (lf 2056371))) (node (node (lf 47830836371475) (lf 1035930177802911802) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959857203) (lf 86869875130398) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269854576788) (lf 126452293894246) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3293455) (lf 5903624714399380570126) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 126452897726564) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126003273486450858) (lf 837765194913890350) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1810641) (lf 1044959918052671508) (lf 1810641) (lf 1810641)) (node (lf 3178821) (lf 720658407912374294) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253511) (lf 3359103) (lf 8560226106682844512324) (lf 1253511)) (node (lf 88859811084653856798556166) (lf 1035940071326973980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 963872582892437562) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 1022425978204897318) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600842271574514024582) (lf 86870344892446) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318390243469) (lf 7600869293167915466782) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781587041621250719886) (lf 113258154360910) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800679) (lf 1044959922884509788) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797335) (lf 112159112495180) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 7600869300864496861228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 846753702403866636) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490077) (lf 720654009865863182) (lf 3490077) (lf 3490077))) (node (node (lf 34636831121435) (lf 8456634375) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685107381) (lf 95664223240238) (lf 12685107381) (lf 12685107381)) (node (lf 57731139018789) (lf 1022438071759241238) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178833) (lf 8560009910810986151962) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 8117459189826991996954) (lf 1204357)) (node (lf 88521357582479) (lf 86868935032860) (lf 88521357582479) (lf 88521357582479)) (node (lf 1450145) (lf 837768494254080052) (lf 1450145) (lf 1450145)) (node (lf 66527500755045) (lf 1022435873004388378) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9597722763) (lf 102263507337244) (lf 9597722763) (lf 9597722763)) (node (lf 3825606697) (lf 126450683035676) (lf 3825606697) (lf 3825606697)) (node (lf 6107521091) (lf 8486430127586663841868) (lf 6107521091) (lf 6107521091)) (node (lf 16040714415) (lf 138001057824824) (lf 16040714415) (lf 16040714415))) (node (node (lf 14027071633) (lf 94566926499884) (lf 14027071633) (lf 14027071633)) (node (lf 91277957943850287122169870) (lf 918821193455861790) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107619411) (lf 117656200872022) (lf 6107619411) (lf 6107619411)) (node (lf 14020088513050138345532) (lf 5903651734897633214476) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 32437673631771) (lf 117656670470230) (lf 32437673631771) (lf 32437673631771)) (node (lf 135252279705766) (lf 963864884297777196) (lf 135252279705766) (lf 135252279705766)) (node (lf 1777865) (lf 1022420479036063758) (lf 1777865) (lf 1777865)) (node (lf 3440941) (lf 8559982885914686996500) (lf 3440941) (lf 3440941)))) (node (node (node (lf 172037) (lf 3457387) (lf 846764695037116448) (lf 172037)) (node (lf 10805829785) (lf 95663551791132) (lf 10805829785) (lf 10805829785)) (node (lf 13758931139) (lf 98962758123572) (lf 13758931139) (lf 13758931139)) (node (lf 15638003880) (lf 1022424878290599968) (lf 15638003880) (lf 15638003880))) (node (node (lf 80999653353768227677749252) (lf 126452897726492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959791659) (lf 8456634396) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114947140) (lf 112158508351564) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 679987) (lf 972880880249536572) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 963869285229969460) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 963857189998084126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832836757) (lf 8456732762) (lf 14832836757) (lf 14832836757)) (node (lf 3260681) (lf 8560009903114404757516) (lf 3260681) (lf 3260681))) (node (node (lf 102264984453258) (lf 8926298202) (lf 102264984453258) (lf 102264984453258)) (node (lf 1515673) (lf 94566456623148) (lf 1515673) (lf 1515673)) (node (lf 8523571279) (lf 1130500273425743892) (lf 8523571279) (lf 8523571279)) (node (lf 3359035) (lf 7674692292762348781588) (lf 3359035) (lf 3359035)))) (node (node (node (lf 139271) (lf 3424633) (lf 8117414159328276348964) (lf 139271)) (node (lf 88255274414891845003001860) (lf 927843783054671900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 98964503199796) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958091) (lf 1022424878559035428) (lf 1958091) (lf 1958091))) (node (node (lf 96216999387275) (lf 837756401035460638) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941055082509) (lf 6862972508620426952734) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 113256409284686) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 1022435875822960708) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256777031044749778950) (lf 102263507877946) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12550840499) (lf 1035914784170360862) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587159) (lf 8456732792) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227925) (lf 5682272792713718054926) (lf 3227925) (lf 3227925))) (node (node (lf 51129505521677) (lf 8053882887) (lf 51129505521677) (lf 51129505521677)) (node (lf 1126002723126591642) (lf 837765196658720814) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564335777) (lf 1022405086409916438) (lf 14564335777) (lf 14564335777)) (node (lf 3293509) (lf 8117414151631694954518) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1253509) (lf 3473791) (lf 8560280156475442823248) (lf 1253509)) (node (lf 11342766243) (lf 963883575726948380) (lf 11342766243) (lf 11342766243)) (node (lf 7047159881) (lf 1035930175722438714) (lf 7047159881) (lf 7047159881)) (node (lf 8389500973) (lf 1044959919260631078) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473615) (lf 86869471903749) (lf 3288473615) (lf 3288473615)) (node (lf 130304812884133) (lf 810734801861902366) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 117655261102166) (lf 1712209) (lf 1712209)) (node (lf 2023655) (lf 7674485122781442850828) (lf 2023655) (lf 2023655))) (node (node (lf 3825410069) (lf 112159112544332) (lf 3825410069) (lf 3825410069)) (node (lf 99517816152213) (lf 810742499248603180) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270019068054) (lf 1022425976460066828) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3277089) (lf 792711603903922190) (lf 3277089) (lf 3277089))) (node (node (lf 2214846487) (lf 8456699909) (lf 2214846487) (lf 2214846487)) (node (lf 34638576082975) (lf 95665833852974) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076771388835266596) (lf 1130491477735243802) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293521) (lf 6936768489915630878746) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 548869) (lf 3277145) (lf 846761396502233114) (lf 548869)) (node (lf 34636696870935) (lf 8456732679) (lf 34636696870935) (lf 34636696870935)) (node (lf 1432213954964701230) (lf 95665968152622) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 108203214782563297027211302) (lf 1022418280818081818) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1646737) (lf 9060614149) (lf 1646737) (lf 1646737)) (node (lf 15503515811) (lf 113257751363612) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 102262635266106) (lf 14027399365) (lf 14027399365)) (node (lf 8523751535) (lf 1022424879364341808) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288604689) (lf 86869740339207) (lf 3288604689) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 7896044219945569435678) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396576851988690042896) (lf 117655261184086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13872496543863466164280) (lf 6789068428839538032652) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268893333) (lf 963883579015348302) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424759972) (lf 837764097147093036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882121) (lf 1044959917515800588) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260709) (lf 5903633724897170210836) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335431) (lf 3457381) (lf 6493992592248802672672) (lf 1335431)) (node (lf 87971601793166) (lf 837764092583575580) (lf 87971601793166) (lf 87971601793166)) (node (lf 13356277955) (lf 927840485325258804) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 1130531060154433562) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476787339) (lf 117656670355484) (lf 11476787339) (lf 11476787339)) (node (lf 12416524455) (lf 126450683117596) (lf 12416524455) (lf 12416524455)) (node (lf 13893198019) (lf 963882476483821644) (lf 13893198019) (lf 13893198019)) (node (lf 111225344864161882050265136) (lf 1022438074040942648) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1812111379) (lf 963865983540641799) (lf 1812111379) (lf 1812111379)) (node (lf 792729753094504590) (lf 927828391368441886) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1728659) (lf 8322318426) (lf 1728659) (lf 1728659)) (node (lf 3162371) (lf 7674539165976971395084) (lf 3162371) (lf 3162371))) (node (node (lf 50031738740763) (lf 117655797940229) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515577) (lf 963864886579478572) (lf 1515577) (lf 1515577)) (node (lf 104576584816600607743361050) (lf 1022435872199081998) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211569) (lf 7674566191972782178324) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1351813) (lf 3441009) (lf 990879885126254624) (lf 1351813)) (node (lf 11208532131) (lf 95665967710236) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 98964502954036) (lf 56630687899719) (lf 56630687899719)) (node (lf 909355) (lf 1022435873407041568) (lf 909355) (lf 909355))) (node (node (lf 95117487743115) (lf 8053293063) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745468587) (lf 6862963501421172195358) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 112158642667596) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007219) (lf 1044938474623098940) (lf 2007219) (lf 2007219))) (node (node (lf 10182836929063844724740) (lf 98964099989509) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879702701) (lf 86869472395294) (lf 11879702701) (lf 11879702701)) (node (lf 14832672917) (lf 8456634468) (lf 14832672917) (lf 14832672917)) (node (lf 3244301) (lf 8117396131735627300876) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521691) (lf 8926494810) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550665770) (lf 810743596478529582) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523538463) (lf 1022424877485293588) (lf 8523538463) (lf 8523538463)) (node (lf 3162431) (lf 8117504222524730900500) (lf 3162431) (lf 3162431)))) (node (node (node (lf 335889) (lf 3375485) (lf 8117414170323392626744) (lf 335889)) (node (lf 6641602578041397330052) (lf 102262634922012) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489704943750) (lf 927843784531230778) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056363) (lf 1044959919126413348) (lf 2056363) (lf 2056363))) (node (node (lf 113810124955787) (lf 963857187447488519) (lf 113810124955787) (lf 113810124955787)) (node (lf 90673421184014633310388236) (lf 8486285987109820284958) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5302181903) (lf 113258154115150) (lf 5302181903) (lf 5302181903)) (node (lf 8389566565) (lf 1022438074980466758) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546515) (lf 112159112249420) (lf 10671546515) (lf 10671546515)) (node (lf 12550824083) (lf 86869875294238) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 1022399588180606988) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 5903651735997144842254) (lf 3211543) (lf 3211543))) (node (node (lf 51131384569869) (lf 126451891093509) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 927837189206294574) (lf 33539064438813) (lf 33539064438813)) (node (lf 827491) (lf 846759199962005526) (lf 827491) (lf 827491)) (node (lf 3260743) (lf 6789122479731647971354) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 8117414153830718210074) (lf 155659)) (node (lf 4228112411) (lf 837756396002066460) (lf 4228112411) (lf 4228112411)) (node (lf 1548473) (lf 1035923580263383086) (lf 1548473) (lf 1548473)) (node (lf 131407143297191) (lf 1130506870898262042) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7379454317793767374980) (lf 86870478536732) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 2751782949) (lf 117654455762972) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 102263038017594) (lf 15638077641) (lf 15638077641)) (node (lf 7449927759) (lf 990888681689284656) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715087) (lf 86870479323166) (lf 10805715087) (lf 10805715087)) (node (lf 34637904994347) (lf 837756400163045406) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027448525) (lf 1035945570093285462) (lf 14027448525) (lf 14027448525)) (node (lf 1040507) (lf 7969660049559096819724) (lf 1040507) (lf 1040507))) (node (node (lf 10805780629) (lf 113258154016773) (lf 10805780629) (lf 10805780629)) (node (lf 12416606359) (lf 918828890305691692) (lf 12416606359) (lf 12416606359)) (node (lf 1549304248486510616) (lf 1130488178395004942) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3211559) (lf 6493947549655459119124) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3424615) (lf 6789194540624220913696) (lf 1597579)) (node (lf 18144022470673) (lf 1035922479140667420) (lf 18144022470673) (lf 18144022470673)) (node (lf 8338874188302428700867) (lf 927840487741177908) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807456308923179341512744) (lf 1130500274231050272) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7453250302387237781643) (lf 9060433948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637749925) (lf 8456536092) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140427) (lf 112157702963276) (lf 51132727140427) (lf 51132727140427)) (node (lf 958547) (lf 138001326260284) (lf 958547) (lf 958547))) (node (node (lf 12013707411) (lf 95666438012974) (lf 12013707411) (lf 12013707411)) (node (lf 1071953480082833550) (lf 927828392979054622) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14564352197) (lf 126452159529050) (lf 14564352197) (lf 14564352197)) (node (lf 3326211) (lf 6493974566855176880140) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957989897477251090) (lf 117656066375685) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 1405189058262892568) (lf 94565516918828) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 68725718605853) (lf 1022399588717477908) (lf 68725718605853) (lf 68725718605853)) (node (lf 3473717) (lf 6936714443421567451156) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3539313) (lf 8560226086891635212320) (lf 188423)) (node (lf 29140078338083) (lf 98962086723612) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821732469624815622) (lf 98964503035956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 1130531060557086752) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918828891447050372) (lf 8455946245) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11745452195) (lf 774706004037566494) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 963883575995449422) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 124809065988158) (lf 2023603) (lf 2023603))) (node (node (lf 12147957909) (lf 963872583764852794) (lf 12147957909) (lf 12147957909)) (node (lf 11879686289) (lf 86868935606302) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269854691476) (lf 126452159610982) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 3211535) (lf 8117504218126684389388) (lf 3211535) (lf 3211535))) (node (node (lf 33537051025421) (lf 8456454151) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124557991190806554) (lf 7600896323561772761134) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832836817) (lf 1022435872601735188) (lf 14832836817) (lf 14832836817)) (node (lf 3309887) (lf 693636810148102166) (lf 3309887) (lf 3309887)))) (node (node (node (lf 598057) (lf 3473789) (lf 8117540273311982485564) (lf 598057)) (node (lf 810742502202318980) (lf 963882476215304220) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5973286983) (lf 963872581550260282) (lf 5973286983) (lf 5973286983)) (node (lf 8389533805) (lf 1022420480646676518) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600770206283894702214) (lf 86867458637831) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318390292645) (lf 783713205037154334) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967695) (lf 113258154197070) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523817079) (lf 1044959922079203408) (lf 8523817079) (lf 8523817079))) (node (node (lf 7895918115861830975622) (lf 1035940073407561804) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286613) (lf 783720901484331052) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 1022408384273760268) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326231) (lf 8117261024846317568014) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 8926494832) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 963865985822670894) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892579) (lf 1022425977131155478) (lf 1892579) (lf 1892579)) (node (lf 3457357) (lf 7674566195271317061658) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 990876586591371290) (lf 548883)) (node (lf 4228112399) (lf 86867458637852) (lf 4228112399) (lf 4228112399)) (node (lf 12416589985) (lf 95665968349230) (lf 12416589985) (lf 12416589985)) (node (lf 9076870067985174806694) (lf 1022425977399590938) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812062219) (lf 98959536390151) (lf 1812062219) (lf 1812062219)) (node (lf 3288670245) (lf 117656066375708) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 7896134317226884448332) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 846777891659677752) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456909) (lf 94565516541959) (lf 11879456909) (lf 11879456909)) (node (lf 34637770711055) (lf 918821191442595870) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432081) (lf 117656066588758) (lf 14027432081) (lf 14027432081)) (node (lf 14020088513050675347548) (lf 5903633720499123699724) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14563942553) (lf 117653784674309) (lf 14563942553) (lf 14563942553)) (node (lf 12013854871) (lf 927836087949836332) (lf 12013854871) (lf 12013854871)) (node (lf 1777879) (lf 1022413881966198798) (lf 1777879) (lf 1777879)) (node (lf 3326247) (lf 7674539170375017906196) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 8117360113933724549152) (lf 7158066364012550996100)) (node (lf 1297054836638056464) (lf 94566456066076) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 11953832472922519257092) (lf 963869284357554228) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108541313192) (lf 1130506871300915232) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 24740957921293) (lf 9060515868) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400875) (lf 126452293746716) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1035940071327170636) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 1022425979681292348) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 95666438127662) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672361) (lf 8486466131094915432478) (lf 62125695672361) (lf 62125695672361)) (node (lf 14161584277) (lf 8456634458) (lf 14161584277) (lf 14161584277)) (node (lf 3178761) (lf 7674566187574735667212) (lf 3178761) (lf 3178761))) (node (node (lf 86871821664394) (lf 117656670683222) (lf 86871821664394) (lf 86871821664394)) (node (lf 1515701) (lf 94566456524844) (lf 1515701) (lf 1515701)) (node (lf 6107619407) (lf 1022407285298987028) (lf 6107619407) (lf 6107619407)) (node (lf 3277113) (lf 7969822183543728963604) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1237127) (lf 3252619) (lf 6936804524210208047140) (lf 1237127)) (node (lf 55528894341157) (lf 98964099989532) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 98964100481076) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941675) (lf 846766896543399972) (lf 1941675) (lf 1941675))) (node (node (lf 81605370651179753903570950) (lf 783713199668314117) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550758539) (lf 774706005648179230) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 963883578008715342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 127558583386174) (lf 1859795) (lf 1859795))) (node (node (lf 10256524826167014998022) (lf 1035930177937129530) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557187619) (lf 1035914783230836766) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 126452293927014) (lf 1761367) (lf 1761367)) (node (lf 3326223) (lf 6936642382528994508814) (lf 3326223) (lf 3326223))) (node (node (lf 33537319477269) (lf 8926396516) (lf 33537319477269) (lf 33537319477269)) (node (lf 1126003273486450842) (lf 837765195719196718) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14832771233) (lf 1130531059751780372) (lf 14832771233) (lf 14832771233)) (node (lf 3195205) (lf 8117288050842128351254) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384583) (lf 3383707) (lf 8560262135479863541828) (lf 1384583)) (node (lf 10847144904496058220550) (lf 112157702848540) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047028805) (lf 963872583160873018) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 1022431475763118118) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 86868129726471) (lf 1187857) (lf 1187857)) (node (lf 130304007577765) (lf 7896017198347805163550) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416656526) (lf 113258154393678) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523800663) (lf 5460875833932270125068) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410071) (lf 112159246712908) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025198314593337364) (lf 7896017206044386557996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 1022420478901846028) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178785) (lf 7674566188674247294990) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 9060728944) (lf 2214846491) (lf 2214846491)) (node (lf 12685107373) (lf 1035923578652672046) (lf 12685107373) (lf 12685107373)) (node (lf 64328208785445) (lf 1130524462816133142) (lf 64328208785445) (lf 64328208785445)) (node (lf 3211601) (lf 8117306067439661121562) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 8117504225823265783834) (lf 1335429)) (node (lf 87421577519247) (lf 86869471903772) (lf 87421577519247) (lf 87421577519247)) (node (lf 103366442483872) (lf 837768495059386420) (lf 103366442483872) (lf 103366442483872)) (node (lf 57731273498697) (lf 1130522264061280282) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403029131) (lf 112159112134684) (lf 10403029131) (lf 10403029131)) (node (lf 7046832169) (lf 7516930076) (lf 7046832169) (lf 7046832169)) (node (lf 6107521035) (lf 927853680941187148) (lf 6107521035) (lf 6107521035)) (node (lf 131407076245678) (lf 1022424879901212728) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14027202705) (lf 810743599364210734) (lf 14027202705) (lf 14027202705)) (node (lf 97318524510351) (lf 918821193724297246) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107586627) (lf 117656200904790) (lf 6107586627) (lf 6107586627)) (node (lf 114852565098911132447113276) (lf 6493947545257412608012) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 50029859676187) (lf 117656804687958) (lf 50029859676187) (lf 50029859676187)) (node (lf 135252279705750) (lf 963864884968865836) (lf 135252279705750) (lf 135252279705750)) (node (lf 1777817) (lf 124804099719182) (lf 1777817) (lf 1777817)) (node (lf 3457325) (lf 6493974571253223391252) (lf 3457325) (lf 3457325)))) (node (node (node (lf 303109) (lf 3539307) (lf 7674692299359418548256) (lf 303109)) (node (lf 1319071) (lf 95664222879772) (lf 1319071) (lf 1319071)) (node (lf 13758963909) (lf 1035926877187555380) (lf 13758963909) (lf 13758963909)) (node (lf 909421) (lf 1022425977802244128) (lf 909421) (lf 909421))) (node (node (lf 81000833945388945089052676) (lf 8926396444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3020251147) (lf 8322482204) (lf 3020251147) (lf 3020251147)) (node (lf 100344827939109294114947084) (lf 1035940071998275660) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 111830139851395718072385586) (lf 1022435875286089788) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29139004465171) (lf 98964972716084) (lf 29139004465171) (lf 29139004465171)) (node (lf 11216124826914795126800) (lf 963857190132301854) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16443449541) (lf 126451891093604) (lf 16443449541) (lf 16443449541)) (node (lf 3293449) (lf 8117306059743079727116) (lf 3293449) (lf 3293449))) (node (node (lf 837756402512576650) (lf 126452763508826) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1531963) (lf 94566322470956) (lf 1531963) (lf 1531963)) (node (lf 6107553823) (lf 1022418280415428628) (lf 6107553823) (lf 6107553823)) (node (lf 3391803) (lf 7969840197942238478356) (lf 3391803) (lf 3391803)))) (node (node (node (lf 204807) (lf 3449251) (lf 1044925280483262500) (lf 204807)) (node (lf 88255274414894044227608580) (lf 963872580610506780) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023109831) (lf 98964503232564) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958059) (lf 1022425978070679588) (lf 1958059) (lf 1958059))) (node (node (lf 96217938927759) (lf 927828393583034398) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538393350157) (lf 7527055295275178770462) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523139655) (lf 1035941170838716494) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 1022438074846249028) (lf 2007157) (lf 2007157))) (node (node (lf 10256777031044682629126) (lf 102263507894330) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1532083) (lf 86869472575518) (lf 1532083) (lf 1532083)) (node (lf 5973401671) (lf 138001326563388) (lf 5973401671) (lf 5973401671)) (node (lf 3277077) (lf 5903633721598635327502) (lf 3277077) (lf 3277077))) (node (node (lf 51131384602653) (lf 8926494820) (lf 51131384602653) (lf 51131384602653)) (node (lf 1548349) (lf 918829987535618094) (lf 1548349) (lf 1548349)) (node (lf 1777825) (lf 1022407285433204758) (lf 1777825) (lf 1777825)) (node (lf 3342661) (lf 972859988790198294) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384581) (lf 95666437472263) (lf 1384581) (lf 1384581)) (node (lf 11745435815) (lf 113255738097692) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 102262098313274) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 1022418282294476848) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957263) (lf 86870345056286) (lf 5435957263) (lf 5435957263)) (node (lf 6936768500368374268044) (lf 810734802398773278) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434573) (lf 117655797973078) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023639) (lf 8117206980551277395980) (lf 2023639) (lf 2023639))) (node (node (lf 5972893717) (lf 112158642372615) (lf 5972893717) (lf 5972893717)) (node (lf 103916265447589) (lf 810742499382820908) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 1022431474018287628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326241) (lf 846754799432466446) (lf 3326241) (lf 3326241))) (node (node (lf 34636831121423) (lf 8926511224) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216705583) (lf 95665968070702) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 1022407285701640218) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 7969786158045244817434) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 90119) (lf 3293529) (lf 7231970438291049119770) (lf 90119)) (node (lf 2080595991) (lf 9060728956) (lf 2080595991) (lf 2080595991)) (node (lf 1432213954964701214) (lf 1035923579323858990) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 131407277777095) (lf 1130504671874973722) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1384601) (lf 8926511111) (lf 1384601) (lf 1384601)) (node (lf 15503581351) (lf 113258019799068) (lf 15503581351) (lf 15503581351)) (node (lf 14564270277) (lf 102263037919290) (lf 14564270277) (lf 14564270277)) (node (lf 7584211023) (lf 1022425978875985968) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 86869874556933) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488437388) (lf 837756398149779486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901283135817486237712) (lf 117655798054998) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13872496543863466033208) (lf 6936642381429482881036) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805780631) (lf 113258623877198) (lf 10805780631) (lf 10805780631)) (node (lf 9002857885867424759956) (lf 918828888023990316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882073) (lf 1022398488803180558) (lf 66526426882073) (lf 66526426882073)) (node (lf 3309861) (lf 675621312126959636) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597575) (lf 3539301) (lf 6789140497428692369440) (lf 1597575)) (node (lf 87971601760398) (lf 918828887084204060) (lf 87971601760398) (lf 87971601760398)) (node (lf 13624713411) (lf 8486430114392524308532) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738601) (lf 1022407286104293408) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624270987) (lf 117653515763719) (lf 13624270987) (lf 13624270987)) (node (lf 15637749927) (lf 7517011996) (lf 15637749927) (lf 15637749927)) (node (lf 13893197963) (lf 963882477960216652) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510795824) (lf 1044959920468590648) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812127763) (lf 95663551791109) (lf 1812127763) (lf 1812127763)) (node (lf 1071953480082866342) (lf 8486430102297896402974) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14430134467) (lf 8456536154) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 7969687071156861091852) (lf 3195139) (lf 3195139))) (node (node (lf 50031738707987) (lf 117656670634070) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279119913) (lf 963864886713696300) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810525) (lf 1022438071222370318) (lf 1810525) (lf 1810525)) (node (lf 3260721) (lf 7969714097152671875092) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1613957) (lf 3457393) (lf 8117450185926272122912) (lf 1613957)) (node (lf 11476967587) (lf 837768490630152220) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 1035926877187637300) (lf 56630687948871) (lf 56630687948871)) (node (lf 811083) (lf 1022438072430329888) (lf 811083) (lf 811083))) (node (node (lf 774698310208405636) (lf 8321728517) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11611234467) (lf 7600833264370896437278) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 112158508515404) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056439) (lf 1044959920737026108) (lf 2056439) (lf 2056439))) (node (node (lf 10182836931263069331460) (lf 98964972961844) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11879702697) (lf 86869740830750) (lf 11879702697) (lf 11879702697)) (node (lf 16443285653) (lf 8322482276) (lf 16443285653) (lf 16443285653)) (node (lf 3260685) (lf 846753699920838668) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 8322236423) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665754) (lf 810743598760230958) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523472927) (lf 1022425976996937748) (lf 8523472927) (lf 8523472927)) (node (lf 3211583) (lf 8560280123490093989908) (lf 3211583) (lf 3211583)))) (node (node (node (lf 598033) (lf 3391869) (lf 8560280143281303289912) (lf 598033)) (node (lf 774711505958748292) (lf 102262903357468) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1646665) (lf 8486430117691059191866) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 1022413883576811558) (lf 1663147) (lf 1663147))) (node (node (lf 113811198697611) (lf 963857190736281630) (lf 113811198697611) (lf 113811198697611)) (node (lf 90673421238059478307651596) (lf 783713204097630238) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364581849158054887438) (lf 113257214672974) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389566517) (lf 1044959921408114758) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532435) (lf 112156897542149) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482805) (lf 86869875327006) (lf 1482805) (lf 1482805)) (node (lf 5839151175) (lf 1022401787203895308) (lf 5839151175) (lf 5839151175)) (node (lf 3227927) (lf 6493947546356924235790) (lf 3227927) (lf 3227927))) (node (node (lf 85835946946058649289785356) (lf 126451891093511) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570860077) (lf 963865983809404974) (lf 68723570860077) (lf 68723570860077)) (node (lf 843875) (lf 1022420479572934678) (lf 843875) (lf 843875)) (node (lf 3293511) (lf 6936696432321592819738) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 8560136011600552755226) (lf 286731)) (node (lf 34636696838159) (lf 918821190502694940) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685025441) (lf 95665968250926) (lf 12685025441) (lf 12685025441)) (node (lf 9076870068535266394310) (lf 124804905025562) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 95666437472284) (lf 1138699) (lf 1138699)) (node (lf 3288670247) (lf 1035945568885194780) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 102262903865402) (lf 15638143177) (lf 15638143177)) (node (lf 7449927727) (lf 1022438073504071728) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456911) (lf 963864887183458348) (lf 11879456911) (lf 11879456911)) (node (lf 34637904994343) (lf 837756400431480862) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858316945) (lf 1035945570361720918) (lf 114912858316945) (lf 114912858316945)) (node (lf 1007707) (lf 8117234002149041668108) (lf 1007707) (lf 1007707))) (node (node (lf 12416393365) (lf 113258624172110) (lf 12416393365) (lf 12416393365)) (node (lf 12416508055) (lf 918828890439909420) (lf 12416508055) (lf 12416508055)) (node (lf 12691900403601495359512) (lf 1022405085873045518) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3227943) (lf 6789095454835348815892) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3457383) (lf 6936768493214165762080) (lf 1335443)) (node (lf 10625473221738958618640) (lf 94565516541980) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1613893) (lf 963869282344288308) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 1022418281220735008) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1155085) (lf 6711115781) (lf 1155085) (lf 1155085)) (node (lf 12416589993) (lf 126451354222620) (lf 12416589993) (lf 12416589993)) (node (lf 44535388921869) (lf 112158239834188) (lf 44535388921869) (lf 44535388921869)) (node (lf 958515) (lf 882808887701962812) (lf 958515) (lf 958515))) (node (node (lf 14161191059) (lf 95665565057029) (lf 14161191059) (lf 14161191059)) (node (lf 1071952929991475342) (lf 927828393113272350) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564352149) (lf 126452293746778) (lf 14564352149) (lf 14564352149)) (node (lf 3416479) (lf 6789122472035066576908) (lf 3416479) (lf 3416479))) (node (node (lf 85232590957989897477251082) (lf 117656670666838) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11511308765289616048152) (lf 94566053789740) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725718491165) (lf 1022401787740766228) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178809) (lf 8117306064141126238228) (lf 3178809) (lf 3178809)))) (node (node (node (lf 319495) (lf 3359091) (lf 8117540257918819696672) (lf 319495)) (node (lf 55528894275619) (lf 98962757812252) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768226848774) (lf 1035926877858742324) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958125) (lf 1022408385884373028) (lf 1958125) (lf 1958125))) (node (node (lf 918828891648401540) (lf 8926511132) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550791339) (lf 8486276979910565527582) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 963883576666538062) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056419) (lf 138003205521470) (lf 2056419) (lf 2056419))) (node (node (lf 810731505810817156) (lf 963872583899070522) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 797232803100295312) (lf 86869472477214) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1098997070428668052) (lf 126452293828710) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3244303) (lf 8117540246923703418892) (lf 3244303) (lf 3244303))) (node (node (lf 51129237069837) (lf 9060728922) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399648923) (lf 7896044228741662457902) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810649) (lf 1022438071625023508) (lf 1810649) (lf 1810649)) (node (lf 3350935) (lf 8117261029244364079126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869320014184452) (lf 3506557) (lf 1044956066809086014) (lf 79791760605869320014184452)) (node (lf 1368103) (lf 112156226453532) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 8486466146488078221370) (lf 7047028807) (lf 7047028807)) (node (lf 7584194637) (lf 124805710331942) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600842263877932630150) (lf 86870479028254) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915460059301) (lf 6862999530218191224862) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071971074416656582) (lf 1035941172449427534) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8121147495) (lf 1022438076188426328) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 1035940073541779532) (lf 1253401) (lf 1253401)) (node (lf 31339638464533) (lf 783720901618548780) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 1022413881831981068) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162395) (lf 6493974567954688507918) (lf 3162395) (lf 3162395))) (node (node (lf 18144022454295) (lf 8456634373) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570810909) (lf 963865986091106350) (lf 68723570810909) (lf 68723570810909)) (node (lf 1859779) (lf 1022431474689376278) (lf 1859779) (lf 1859779)) (node (lf 3490125) (lf 7969714100451206758426) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342685) (lf 8117450182627737239578) (lf 77978150488493595035746308)) (node (lf 88521357615255) (lf 86868129726492) (lf 88521357615255) (lf 88521357615255)) (node (lf 1515697) (lf 7896044232040197341236) (lf 1515697) (lf 1515697)) (node (lf 1908841) (lf 1022431474957811738) (lf 1908841) (lf 1908841))) (node (node (lf 2885902347) (lf 98965106622492) (lf 2885902347) (lf 2885902347)) (node (lf 3825541157) (lf 117656200593436) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 927853679464792140) (lf 6107537483) (lf 6107537483)) (node (lf 16040911055) (lf 1022420481854636088) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 94566053412869) (lf 14026940557) (lf 14026940557)) (node (lf 91277957943850287122169894) (lf 8486421095098641645598) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 941365585509941392) (lf 117656200806486) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 14020088513050675347516) (lf 675616914080448524) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14564139161) (lf 117656670388310) (lf 14564139161) (lf 14564139161)) (node (lf 16577257623) (lf 927836089560449068) (lf 16577257623) (lf 16577257623)) (node (lf 14564384921) (lf 1022418280012775438) (lf 14564384921) (lf 14564384921)) (node (lf 3375405) (lf 7969687075554907602964) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3359083) (lf 7969822190140798730272) (lf 1089541)) (node (lf 1297054836638023696) (lf 927837185984806940) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 11953940559313576148996) (lf 963869284625989684) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108541313192) (lf 124805307678752) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 42333143965709) (lf 126452763508764) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154485291) (lf 8053981212) (lf 3154485291) (lf 3154485291)) (node (lf 51132727140365) (lf 112157703045196) (lf 51132727140365) (lf 51132727140365)) (node (lf 811091) (lf 936852083230507068) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 95665967710215) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672337) (lf 963857189192777758) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832836805) (lf 8322482266) (lf 14832836805) (lf 14832836805)) (node (lf 3211529) (lf 7969714092754625363980) (lf 3211529) (lf 3211529))) (node (node (lf 102265185853586) (lf 117656200593415) (lf 102265185853586) (lf 102265185853586)) (node (lf 12416622761) (lf 1035922480751755308) (lf 12416622761) (lf 12416622761)) (node (lf 8523571287) (lf 1022408384810631188) (lf 8523571287) (lf 8523571287)) (node (lf 3309881) (lf 8117396136133673811988) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1368199) (lf 3375481) (lf 828752495550857252) (lf 1368199)) (node (lf 88253503491431971867082756) (lf 98964368424988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 98964368916532) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958115) (lf 1022420480512458788) (lf 1958115) (lf 1958115))) (node (node (lf 81605370723237347941498886) (lf 783713205506916382) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1417261) (lf 774706005782396958) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 963883578277150798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 1022425980218163268) (lf 1859763) (lf 1859763))) (node (node (lf 84023517438318590189256710) (lf 102263507779642) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187603) (lf 1035914783767707678) (lf 3557187603) (lf 3557187603)) (node (lf 5973401683) (lf 8456700016) (lf 5973401683) (lf 5973401683)) (node (lf 3178773) (lf 666610814337318926) (lf 3178773) (lf 3178773))) (node (node (lf 51129505521685) (lf 7517011975) (lf 51129505521685) (lf 51129505521685)) (node (lf 1126003273486385306) (lf 837765196256067630) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1810593) (lf 1022401787874983958) (lf 1810593) (lf 1810593)) (node (lf 3227973) (lf 828744798969462806) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646727) (lf 3408255) (lf 8117504250012521594950) (lf 1646727)) (node (lf 10847144907794660253702) (lf 112158239719452) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973352521) (lf 963872583295090746) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 1022435873809694758) (lf 7315693613) (lf 7315693613))) (node (node (lf 1140973581) (lf 1035914784640122910) (lf 1140973581) (lf 1140973581)) (node (lf 103915728511117) (lf 810734800385507358) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071971074416623758) (lf 117654455795798) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7986798679) (lf 5903597691702104670220) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 112159112527948) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025196665124454420) (lf 810742496966901804) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108004270019068102) (lf 124803965501452) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3211553) (lf 8117288046444081840142) (lf 3211553) (lf 3211553))) (node (node (lf 18144022421519) (lf 8322482181) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685058221) (lf 95665028546606) (lf 12685058221) (lf 12685058221)) (node (lf 107598678076773038304280644) (lf 1044959918186889238) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244369) (lf 8560027925209495666714) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 8117540254620284813338) (lf 1597573)) (node (lf 720663361889681550) (lf 86869740339228) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1597507) (lf 837768495193604148) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 1022438072027676698) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476770955) (lf 113254932381701) (lf 11476770955) (lf 11476770955)) (node (lf 7046897705) (lf 8053800988) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 927853681478058060) (lf 13893214411) (lf 13893214411)) (node (lf 62129454063665) (lf 1022425979412856888) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7674638256168252850316) (lf 837765192095219717) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318524477583) (lf 918821193858514974) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586579) (lf 126450683117658) (lf 6107586579) (lf 6107586579)) (node (lf 8523800639) (lf 6789095450437302304780) (lf 8523800639) (lf 8523800639))) (node (node (lf 32437539397643) (lf 1035945570965700694) (lf 32437539397643) (lf 32437539397643)) (node (lf 1107986675349635222) (lf 8486466138791496826924) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6241869851) (lf 1022424877082640398) (lf 6241869851) (lf 6241869851)) (node (lf 3522861) (lf 6789122476433113088020) (lf 3522861) (lf 3522861)))) (node (node (node (lf 565253) (lf 3285391) (lf 7969840204539308245024) (lf 565253)) (node (lf 1319065) (lf 1035923578652311580) (lf 1319065) (lf 1319065)) (node (lf 918844288368394372) (lf 98963563429940) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893003) (lf 1022431475360464928) (lf 893003) (lf 893003))) (node (node (lf 81000834017446539126980612) (lf 7516422151) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959808043) (lf 8456699932) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939107644646129676) (lf 1035940072535146572) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023669) (lf 990895278759051324) (lf 2023669) (lf 2023669))) (node (node (lf 29139004497941) (lf 98964972798004) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795094032) (lf 86868130218014) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564237461) (lf 126452159529060) (lf 14564237461) (lf 14564237461)) (node (lf 3326217) (lf 6936768482219049484300) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 8926396506) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638710399027) (lf 94566456688684) (lf 34638710399027) (lf 34638710399027)) (node (lf 8523571231) (lf 846758100450377748) (lf 8523571231) (lf 8523571231)) (node (lf 3473723) (lf 8117414150532183326740) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598023) (lf 3473785) (lf 8560118009296671146032) (lf 598023)) (node (lf 99517145063587) (lf 102260621656092) (lf 99517145063587) (lf 99517145063587)) (node (lf 7896134315035445444742) (lf 918836584605384762) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859787) (lf 1022431475628900388) (lf 1859787) (lf 1859787))) (node (node (lf 113810124972175) (lf 927828393717252126) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538124849165) (lf 7600842271570151194654) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465223) (lf 113257214591054) (lf 5436465223) (lf 5436465223)) (node (lf 8389599349) (lf 1044959921273897028) (lf 8389599349) (lf 8389599349))) (node (node (lf 118207768879251) (lf 927853682350473292) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466531) (lf 86869741010974) (lf 1466531) (lf 1466531)) (node (lf 7986683991) (lf 127558583541864) (lf 7986683991) (lf 7986683991)) (node (lf 3293461) (lf 6936651389728249266190) (lf 3293461) (lf 3293461))) (node (node (lf 33537050976269) (lf 8926511204) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 918829989951537198) (lf 33539064504365) (lf 33539064504365)) (node (lf 1712289) (lf 1022408384944848918) (lf 1712289) (lf 1712289)) (node (lf 3162439) (lf 990874387568115734) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646725) (lf 113258757996549) (lf 1646725) (lf 1646725)) (node (lf 15503532199) (lf 113256409186332) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 102262635184186) (lf 14027399367) (lf 14027399367)) (node (lf 15906480301) (lf 846773493613166640) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 86869471903751) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486564) (lf 810734802667208734) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434513) (lf 117656066408534) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306077785) (lf 5682263784414951669772) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3825475609) (lf 963883575726948357) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447573) (lf 837764094731173932) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270018969750) (lf 1022435872064864268) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3178789) (lf 990869989521604622) (lf 3178789) (lf 3178789))) (node (node (lf 2214846479) (lf 8456699911) (lf 2214846479) (lf 2214846479)) (node (lf 69823216705567) (lf 1035923578652753966) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731273252903) (lf 1022408385213284378) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178841) (lf 8117360110635189665818) (lf 3178841) (lf 3178841)))))))
set_option maxRecDepth 524288 in
private def p31968 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf2e38883ca8e2b1c2c38a471d8e161c7238dc70b0e35169638785a48bf317942fc45fb8bca17ea89dc0532275433e02a90ce818f045406350db80b2436a87ac69b21e9434638990d0a18b0a8486250b5808642d285cc043217142c60c790b0a3630acc856428980ae0a22231c05908c5119602c846488c30164230445f80b2117a133c04504cd033602080cc81930104064442d8bde10b20a7c043029d03be02980ee81e7014c07946158bda18520b6c05502d903c602980f081d7014c07540ed80a603b2065c0410195033e02080ce8c2717b430946118bda1842307c5ed0c1d0996022826484db01141364269808a09a2135c04504d510fe023843e87a71c4c1e943d58e260f521ebc71307ad0f6638983d8a11f1c2c84751a38e16468a8cec70b233900960228024a223015c88847258e4a005a8d7c0eb014a029c33451ad88c617bc21586daa3571b6c09c91a6a353149c2948034a34f198432f80ad221146963458602a3471c3c3888c80a34319dc12a82e2a33f0d7488c519d8e1e1c3469d519b8de61bd46874c0b8d261a2c60551998a42153a7e1cf4b1f86074c8225197837e074c794402580ea009413451959e663e8c0f09044a3273fc47ea82031eed1cce3858732a323010c02385a70aa1463e15f918d87fa1a4c391c70b0e45227644e85a91155462e37286730e2f1c2c38b479d90921e728c4c1c71bf143867f18f9d038e3cb238cc70b0e31421e15f90868e471c5c87087228fe321243f851878f763cc40e38fe68f7706fc0e98f208e671ccc3dd482584de0c9a3d6c373104a21243d6518584aa395a8b6c28d1cf50f6e8b6806e863b0c741ed518380de45b40615181909220928bfc68b0c011ce642a873900dd45f63fe82310f9e1df28bdc50922934524037515380de454c12b5179904621744355177831202328bac7ff0ec721843b15159832645628b9c23122c345843b3517190021d664318758a2df2df41f18b84a2db457439b4803900621548b5c77904711d0e0918156835f06bc3a1516980aa015c1d151678dd2214642e88510d79459642a8802a2c71dd43a5c8610e95458642a8778a28b45848a28cfea2c316dc8afc5c119c545764318742a2b706548acc1190119455e02a8057073d455608d808ca2a71e0439b51518b261cee037873b1009453e037850b2293452439c514d88ee06042c9850b2297200c8a4c8550fed1e0e42a878293c3277c4f0808ca28f044404641b9832e02320dbc1b9005206da8a2c5bb19ad450e1d1839b026206240b64553852a095a2a5c54b0d86154a8a0c42b084a1522854c11d011921ce38881a30b5642a23e1c7d10f8520be424882e8e4721cc3dd870d0e461ad41e2513fa146219289ec6a306620c9a89dc10f01d944e61679106a26f111c30051358d8a0d8c2a4843b006943961ae90e4a267127c2675131891202323b7c8610edd44be39d806ea25b1de43d9c8550f6544ae40387b790361eda891c5952245219e3058636907720ec326472f8e5e219a894c4fd0d4d449e1ae90f08e671ccc4328716a24b03a427a51238a4215ea890c6c50db21532405c8751015437622e8632a10b1c4c84243b380de43741d9511f85aa06cc883511d874a0cc420e507f8e2641fa292c5230a4a00d288dc71307b5446637e816b074515fe0b585798afe1b2c2bc5117894e129401a51158e1a1c5487791138e1a1bcc34587228c0b179c30251118bda17c414448378e6620dc32648138c9a219443a88368e631cc4409480d90d22032251c2c92119128625184a10069443e01881b4a21b1864301510b905a21e2884c5ef0be200d2883c71306ba0f6a882d101220721b43f6c8490fd9440633884fd092a02e425e50ff8d4643f643388691085415e14f829920ad43ee83e8840a1f31a1487bc70d0e4543d607490f3859e0caa878c6fd02d60e72877d0e110e543b636c8580905b217441650eb857e0c5a874c2b706660c5a41cc8390c99439e3268811109220ea872c65d0cb20f4a871c80b21c321d443247a190921e8286fc3b100de43763da873b907e1cea86dc42508c1436602282a1048a09a2063c04105ee031a86bc179024a050411990d58eb206be4318776835b06bc00681aca1a703fc117412f825e04b436d50d186b60f4a867c6fd02d943361ac839ca197010c1ac8361029d18ce37d8632a1931b3436c8576a09b11ec23b904ca18f010c0c7808c8c1b17b43068668a18b091413350c38dd60e1a214c0590852127c22f50c19c7a11ac71f50bf88fa11fc26750bd853a0a6481250bb80ae0a9404650b98256053a85bc29b075542d6095818f029d42ce02c8483011942c602090ae826f04dc0da50af82560e040a750ad891a18e2855c041018d1e0643187808003003c00082570cee096a3efc8610fbd42a61e586bb0b49429e246808ca14b1a6c27c50a390ea1eea850c35f077209ec1cd423b84760584113509f82d608a284ec71305920fd41eb50898cfa422284dc16b0af542661ad838aa12f1bf436d50958e1a0ffc0cd83e505760f22849c35d0db54246131808ca11f1b9c33d83ed0e2d4236389835d07a5422e43b87bd90d21ef2844c0b905d1421e1a983c4a10b0d7416783d2a107122431c50818e9621843f9507f86ba0f5241cc869107141f643a88728c6717b434c82870c2918c6318808b0c65) (ReplayFast.packedGroup 6 0x1edc3af52c38bfe09ca960c1070ef21fdc118850503da136c93d52bf8ec61cfc0aa827103da0c2407552bd8072040c39644c5898a10fa304c6090ada118a95dc0ff0072013409187350eb24ada95cc1d301854ade0e98142a56b04940df8142900701b403480651006162a3b6c7e90ed94ace210843489ef04ec2a744f189e213da19dc7370f520cea958c155002609c2957c6bf0d961532956c64f0cb6135290ec67f243943fe33690fea55711bc39c50ed8dfa05ac876911887431bec34c82870c210e661d086cd07314aa60be81230aca0562953c24300c601943c987b70f0e09d41d7861b04b54a96296853d0db54a8e3b38158a54316548ea529f8246050a94ec143248e1d0a94dc3590db54a661bd814ea52f0ab431d52958282003405d529387260e3436d5291a472050a947c125038e050a946c425087d4a2e305839aa51302740645287815206d2942c09101aa02f48ae874ca50705049238156a5030d8401a527f8122035a93ec79304ed49ee04d810b01d949e636b86c9073d49de87b9275a1160f12939c2a904d143fe87f8714a4e30aac1335131808e44c200ad12f00de1da43f48159002a1122937c8230e0949b637585250a9d49ae8bc85f6a4d3049c0aa526781f603e48195265812a0352931c6fb0c29498623b8eeca4bf090c13a525d9dc639dc2ff8ef0a4b746a42bd510b8de6444c885883ca4b31b642bd508788fa421a92bc82310f149561218256a4a70bcc13352519ba60dc4732524f8cf61c6a84bc71306ba425a926c2c907ad492e08680f0a4931a5c1428614a48f1d643b252458d2e19a2921c09d0369490605181b4a47f042c06743758f560dd291ec299225d48ee36f8718a4731d1c3ae5237859e446a91ac497097d48ce14383a2a46319e438d522f826205b2916c6eb0db548ae12585f8a4531a5c37c845d0c1d489e12a86e90bf148961da90c386b2430a41fc3e3107d47c61fa91f0a4471bbc4285221858a0c0a90fc2c5065548761628668a43706941e5521988320e725c4c6791711485e1f48abaa42b14348f0c49f0d2e4782907c6e70cf6483a909c693180d473637391cca42319ec1f882e2971319ec5c4520f87da1c72906c2d507ad482e30b8610a4130b3c8ef4c8b87de1b9c38c4c578e7a219260dc6b710692ee65dc8c5707c2322a5dcc3ef07d2306a5bccb7907de0fac5dc4b7998ae0fc45bc5207810a10fa902c43f0a95480e290854ca40310ec2a451ff88b200d28fec19b078d47ee1ad8386a3f312d40f551f786a60f2a8fac2bb079147ce34d8668a3e30b241e951ef86b61b6a8f6c6730dca1c528f5c0a501e547a616491dea3cf0b4c16a8524a3cb027c85551e390de1dcc0f551e188ba13ba8efc3f321a147763e887f6a3b746042fb51d98b061c0a877d0ef0e2d09261248264a3af1a0433451d5884a117a8e9c717227e0f1a8e8c5210a91036e16880db0655473e09890cea39b0fbc38e51cb886a1f7403751c98e06215e3fc8856a38f0b3c19751c5874a0e128e1c0a301d547063978858a37f1b8430d87048c730acc31c51bd8f521cda8ddc18f029d46e616783d2a36f04bc0a751b58e6e1ea419f51b3853e0a4442751af8e4e1d328d2c7630e59465e05180eca307143424f84eea2ff0d241a3808c879b0d4c1e651598cf21c528a6d13f0791450e08880f0a26f0a6c86f5135869a0d2c04650e98e6e1ea41a050d7857e0f32857c2b10c71426e08780f089e3196c2785087884a118a43ac7250e5921ce1b2913490d300e48c1486380a646ba430c49710e521768b4914290b706fc86b4855820e4532429c6f7226d213e2f391a490931bf484d484783ae465a18ec71306391eee0ea87ba907f1c448434743809a1d0a41ec5e722fd20ee15791588aa700f42a948298d1243a2410c18f215d04de04e813687931c441e445f78bca17da0a0c03b028118062f3860084b300f412c425b807a096a12bc03d04ad10d601f8434886f00fc21b40bf807202fa060c039018102ee01c80ba817b00e405e40c38072030a0acc04d02b1055e026815682bb01340ae415b809a056a0aac04d02a9051601d814481a7012c06940d78096035a06ac04b01a9036602580d884e7013c1394275809e09d2138c04f04e109e60278278828f00ec0a3425d807a097213bc04f04ed050e01d814288970144225444d80a21132224c0510891113e028844e8c07179c301479990d21e6240fc86910411cf643a873c8ff321d4414472b907e1caa3ecc83f0fb11e4641f87908f0b20fc3c24747907e1d1a3d3c83f0f4d1d4641f87508fcb20fc3fc47e3907e1f92394c8550e511f5e42a87d68f1f21543c7476790aa1d9a3adc8550eb51f4642a87e28f3f1f443cf47ef903e1fba3b9c81f0ee520d6424883a90672124423482390ba216a3d5c85d0f55207642e88228f9f1f3c40e48178f9e205a3eec7cf0fb9206e3e7883490131f3c40447fd8f9e1ff23f4c7cf0fd11f5640d88328f9b206c3e647a990361ea23c9c81b0f251e1e40d87868e4f218c39347c590c61f52392c8610e491e2e43087c48e7f21843c546bd90a61af239ec84f0d79193641e864c80df1cfc03747378e7a01ba39ac73700dd1cb639a806e802f1cb400b472b8e56005a394c729002d1c9e3938016a21b1a0c2f3910c878b1c441e243cd8e220f321e3c711078d)) (q (ReplayFast.packedGroup 6 0x4a568ae9294884f109c21f540f8d2e184295ac179256950361bf90b4a81700ec11c87770ef21d6439c80090285502627181ff01a9501e18a80d2a6470a84991540589c20352a01c20324c94ef601d93bca803086c90e4a6194c2293c1f18aaaa7ff10842ff844aa7fb284450a85bb14414fee08590aaa7f314842c044ed8082044c04644e989d213b433453f78f8a1f829fac6df0e2d4fce2b28156a7e304941b7814085d70b6c05f42e185c2190417553ef891218ea9f6c04f27d71cdc9f4c7b707554f9e027846f0bfe1cdc9f2c79304e948f601e8177009a11ec91e53e382e6049c0f7917302a945c60be814322e2162a9f0c29707554f7e144802b01d54f76146824304b54a760b88123040e072c94e53dba48e050a9ecc7e3225e00142245347820a4d1a9ebc1d721ab08c486a8142a14f047485353d5807e11cc89753d3812a034a3ddc7bb1dfe070c78353d1944228341fe8a0aa7734ee40ec81c31acd4f3e2b28df6903f207c41552b981fe4ae29e6c0a322114cde9cf9336a79319849e453afa75e394c74b83711b794f2e07c8da2a7930c149398302a78f1a7c71f53c58daa1b04217854e984f17fc61353a982e2312e09181549893186465f4c478bda311c625862118914e969d28edf08e23bb28b6d3a922da39929e1c01304ad4f061b89254a77f06040bc8dcca77b44bc3ae8142a777042c04d80eaa773382c0e08d74876707646c28d791afe358423d829f07654ede74b81d91ae10ece01f8701009603e41d953b18cc21b5c2f886c106060bfc99c93b0a76b024c05d53b38f6642da939c5f124e54ec61c38268a6f31b5c364839aa5f70d1497d4c558bda1c049bc4c5198aa31429d7d3af1b820dac6da53af86da0dbc72b53ad8222026c9d5c4c901914ea614c82931c9d4e9e01f803d1cb54e9623c84751db1454e1219152a7474e8c0ea81c31b5d4e8e6e081bf1c154e8607f81071af94a563ac9294a7274e4c6ba81d31b814e4e0ea9392a73f008403880c8a73b2adc711539b87024dc29ccc3b526e14e5e027804b1b254e5604d80eea72707646b153918fee141219dc69f06754e3e9c78e93051e39ea9c7c29d0526399a9c6ce3b037e384a9c5c3111b554e2677593878d3e3a3a9c2c1d71be52ade2f68ab6a70705cc0bc8df1266237329c0c6570cbe13ec2778ded09be15746668dd726ff167c6f9537d842e0e729adc15722eb45d42c54ab7956e4d6c9bdc6210c4a2a929bccc511896315630c8c54a6ef20142c95375a17201cc99c5331830a4cc29b9c74b01a54dc62f89340a6df3a943808eeea6db3a8474e84b51ae14dae7028dfd06de36ba9b4c4eb08c14d9e2f98e3aa6cb05cc0ab53638fb21da29b0c051009a37b29afc029029d4d7636486d50af54d6e2f68aa7955e186c553535981be13d244bc5f111270ab4134433b86220cea448c893112e0232447c88f11220232261c4c326af121421f51578d921b5c8ab533980864ce29aac6c90dae0e729a9ce651ba60dbc7534ab78bda2aa65548ab70c322ac29a8c5ed14a6294430c8a4ea69f21dc3de83c6a69b17b403b80750c694d2e7798e4b038a075c99d8e231ba601cc85c5349a69236040e98dcea693075c0ed8d62a6773bcc0e2933aa68f1ce499251bda37a0ce29a1c197011a0abc9a15345a1b20c9a9a1c2ab06014d061558268a67f38bc713836f1b654cf61518288a677388c77981d703b6374c6c2933982564cde04e9108a2571a1437690f690cf120c433458f8e76162a1d8c3b12256163a99ac7370f6e42da999c7e310094cc6094814ea65f0fcc83f4867854e219a996c7010be6276a02fc00b00ba017c2c5843726571f6440253298ae615d436d53278eee1d640a053258ef208da991c24504c94c8608a90aa8c270a8c1588612a63f0d8c16983d2a63b19fc182531b832242e296fc6e125bd4c6608691c2a62f01540298228a62b148484b53138a9e132c2a6522d8a4248b2988c7dd002d214e2f38852a61f061c0b650e3a1c61692986c71523821c0a985c6010e0611042c18576a60b4c1452247f98ff22192984c86d10661a82982ca3b260a4c1e2db8a38a60b14842ca930488bb117437c8576a60b16dc51c85bf1092282a8b5c73922d54c0e3128702a1271c4c849530190f2208c38152ff85920fd484652fd87ee0e1297dc28907354b7696e85f88f4b45743d252f9a5ba1c0a42bc70310ae180297bd0f70c8a0f1297ac70510462112979c6f90c1d4bc641b879684db0ab413652ef891210fa976c52110914bae15d83c4a5d3185c19886a2a5cb1bec36d51338a1a44ca5b5c66d25ca462c37283f107de0fa438a85ad17a22f148f48b6aa38b21ec43c9181104617e4382824b23894b9e3668384a5af4b5c43d52e5a5ca16b45f952e58cda1c5436f8c02a5c7207c421526fa4de21e2970c6250bf24b7438252df8c4a17da96ec81f10b1476e8ed885ea457460491552db8f3e2132165c307060609841658034a5b318642fb52d790661a8a96ac6e707c61c5a922c36f04ad10a6231845f08524912099c13502661b6a90ec09b021642ac064927b01d6127c34d921ca5a706140a786eb219e432c36d52d185064b3e34c8326a59b00ac086821b050203aa965d2bf0e5913660c5856f02d9134626c865309a145f6083917d0a094b261b182d307b14b1e0a092c58756) (ReplayFast.packedGroup 6 0x169432583c8aa231a1ca83550b8c4a542aa60c3a1298218caa87d2db0d4d54360839428aa1719c42fc8827103a1e7c42282e30c8a1a8aa84c67104aa189497085f90d6a1eb2a83c4fd0d41541696f92e3a5c61a82a81c5a50c8e2142a80c1a3169153fe37b8850a41709bc90554fd84de0e941cd52c18e724b02a75c49f29d553ee022804105f953e60cd81a5154112be25786a6a9ef07fc7bd54f5890e1782a79c50d093e1352a78c0b90cfa0b9aa77cf7704223f52894c687225153b631086a2a9d7143427a4d4d859e0f5a6a1cd430c3635326a8c6251aa140e6801903903823d12970c66b25c153a624b85a4a9cf19ac31292df25c61a8aa72c49f1021538e08a80cea9c3193c32d84cea9bf10bc96f54dd8d121a8a887c02d221d536e03791958ffa14127e1cfc3232a075c0ed8f08a9b3016422d8034a1cf439c2d254d7831605b2967c287259d48ce37d9232a9ab18846a054d38156027426a54d18606507490f54cf80aa014c11354cd9a7233cc2da8d1aa99716d468b54c9864e44ec197436386c652e488d54c785020c92a62c4d109aa011c250512581d20892408c69b2249193624b864d106a1f0c4088860a9870274066522b8c4a1b84335879722560cc443d922b05fd530615984830c754b9e35f92e6a97f0a1c37d83a10736185c1d28704a5d31a6419392e90c2152f6094816ca5af19cc37285f8a4df19ac312918110664b7c25986a0a11349bc89547978d0a19ac895862525ad19d633a85e504aa0adc1f588370f2e422289ec69907420a1c30b913c8c7b2194322863ca97718cc1d0848308bd52e6015802f03694bc619982b725e20b9a97ad2f50d45495e92b912aa96f0fb415b8333211e46868d094b58f3e21c2877d0ef21ed52ce96a913f107d47f61a983e123f94bae1a983df25d5502e0bc940a8763060c1d854b18b064f12439c6d910e500562368014a65711cc99554a7852e4fa286ac17921a9507e0b9941ea7cf0a4c9f353b18ca24ec29ecc05127b14f5e0bc93d6a58f05ec96351ad80b246b2a49c4772925524623d9490a853049ca1453e182e64f8213bc29304ed512e07e944aa5cb444497252a988da4aa2a20c17328814aee0b992baa5a704a496952a1890a4a8242dc03b10b552660bb94a6a91b11eca46548182f652028aac05522a94bf61da92fca7e305ec9f8544d81fa5132175c10105d5501607e9404a81303f4a0453ff88ea4ffa9f9c17727e54f0614693c0a70706049c1533780824cda95bc179256d4a1607b9284a5870a4c9615245852e49128dfc6ef237d4fbe2419498898b1234262401b8296006a9e4c2ad27dd49561469254a5bf19ac96f48538ca24f22346c68d10a518262478608a4931bec924527f81ee49fa929c2a924a5499e07e9266a3671bcc8d94b898cda2e22427c6f3109d1d0e0b88742907b1bcc41e482180862082a52c10b29494fee04d93faa72b042c9ca51d588fa475286dc47d21b5431602290c4a95f1a6c074832ea95b09bc1cd463da1460f122c6c63d0c8249da0dcc2af037116262c4806b0b1952ae23b81090e5952a608b80ce8a6b14d42a386daa94f15940938158a94b026c93d869b01d5528e10e94a10d36470aa50c21d232d527e2ae949f26674ccc2c5549f8aba137c224401580a2159400a93d90006514aa4ec04d02ee1ce2a4dc24304b152663058460a92f138c10880d88ca7194c27a54958396050aa49c4e30a09524614f948f83061ce2a46c1830e02164a005c03f0fae1ce40058434a9170454a315489821e470aa43c0f70122138ca049485a1021412a41c65d0cce13e2a40c36f028d51fe0d78238a8fb045c2649288a8f707c49e94027804e10faa3cc7a70ef5032e08b80caa14f0ac48535443822e510a25dc679092e16a425d5155830e4552995d32b086947be38991eea8ef043c4315475892a12eaa39d0fd0d4d4bf61ac92fca8e317bc2f686d50d9215dca37c47f08c10cb61968b3d165e51b62da8b48865b0cb466c85bd1a010cb62e185b919c90c96196865d064951ae2f38683106d4b6633592d8a8d304348cb5467876a4332a32c11328c7027485554618cda4b52625c12318955066238842109be5062a2fc171253d164689788050b21517635f854e8197131c065527da4fa1f9aa2dc2d704d5516622f940f08c5515e25b81e128ab0244a2a4277862a09daa2ac0f7017917262cf85c8a8a71da40ac5451848609c2a27c4810119513604a9404a8970824a02544980a245aaa23c47f09d6117aa22c7e900dd510e26380c8a757045c9d542778bfe09daa20c1bf03de08c2936c36f27c10c1e3b4815485fb0bf432a8306803700a4011801b005e49b2a1fc76d08994d8e37d8636a55310849549363086d50f60ca84eca5cb00bc144836125c950ee10c921ca6574cac2c55327a64e08c28b0d161046d50e626580c8a86f044c0645435822642aaa19c6bf07260e1aa18c103096a02f2a17c093017950b60bc81fb283d50ae2358448a85305cc0f7917302ad509e159808ca7b71edc3b54c4b82e24f6c625522f842e48baa12c09101ee0352099c13302d9508e0cb90baa8431ddc11c541f82464f5aa0ec09b02160322a0dc421283315a42245417855a42ca486c52f0a824a4a484c90d12120232a0ac0512555504e00d80230119006600c80210119504623584df0a09))) (q (q (ReplayFast.packedGroup 6 0x1842905c359284d20a6344866d0e2a21b43d083331052482c87f46958bca1a544209506a37f0e948df55078d0e541ab05c48308c11a563888694ac13020c075560783360f2a985c6ef261558161f981b6ac070fcc1ec5469843251a28e0d1c127e958063128689066643fa92bc6ed24ad322664486a2abff1104afec61b107957ee1fe8aeaa4af495c98148578c36215aafcd5f5075555d63499574aa0f1894a8355f785d2040417155f58c4e57ce14b92d6abe3042408182e6a7d305549f4876aabdf05fc11c912da25a0eaaaf6c67f099d4cd60849334a5e74bcc57055eb8dea2a4aaf4c3fb0791548615f9520abcf1e143da55e587d2066c87786b523a5578e30c8b56abbb577488651ff8d2e0a1427a84ef01ca47faa7ec86b104621b441786ef0dba1b1435f860329fa1c1294bc483252d578616792ceabbf0144027955eabbb0c3c87f55db905e1802ab6c6ef0cda188498654ad8cda54643fc8714a84f0ed487853f98c42442a88ccaeb06662b526a3c6870d122f92644c1092aa531eea56951898df2114416951898cf188430c8d46961312042314955885e15220dec131014606f213dcc8904f62c242df8c7a92a71234a13427b84f632220b0c16107760e72408c0e910224294288846284f731ec13d85b718dd09ee644827b0b7631ea13dcc6702d6254c4aa827b21da446422b836106be55b213dc16b0dfa254c4aa93f9054a09ec87886d906c2160422b956d806a039411e8226a7f325544a9857f02d61bf4144802b005e0d7c9fc86fd02d60e744aa895308a655b411380df07760232ab6c6fd02d60e740c9808d021a06ec114457f82d61bf434d80e9213e089cab695db050209f4aee925b0afe15ec05484530db20cac41d839cabbb06540468481091613c2aedd0ed223252bc22b82d1250155b6074869b02360464ab652ed8b2a4bb2aecc02b005e06ea8a9c28d22a54ac63b3878f2561575e04880d2abab0bdca4555d385e24c8aa20c487008e014c08781b8a7a707dc07c944122c64f4a8edd1bf0c36476aae8c4970cfa02e425e84712469573e0c690b8ab9b00a4040814ea93f11b4a4f51f3859e47caae5d2d722f247b291ac5ab246957269ad80030b1d571e09193bcab8b125c41a55618cee5582aa4c6d72a910d8e1698362a92703f4a49549781fa525aa25c0952895557e379955eaa671984a9952278cee489a965c04f25950ece0bf83b2a38b1b848e253ed807a4fb2ad1c3452b45537e041863a8f5b19dc91382550f5920568c094de901f203c40a88510f8619241e555c38112570a321c1050c8512563438494ab87020428b55c18c4a2ab2adfcb590c422d7a941c123250556f68bc8714ab77037c08f55b98d0a1a82adbc66f17191e963d28338ab6b48a4599535b82ee4d6aad2c6eb0a92153421e95a4ab6715342a8859b087d56c61228892ab5f1c4434982bf106956b628085030b1d56ae0cd8b42ab534b7c981842f0b061522981c6e12605569e2438550ab4b053404655a3858a0bfaad0c0e9068a487e34d921eab3f171467f559d847a4492acdcc4307ee2ec2accc57b0df2436aacbc5210b2a15e42bd86bf0df2436c2a755958c421a32ac9c5212b23165422e558f8d6e1692ac6c1a329d316aca7455038346540aa95c6f90d3218429b9cd292452337a979cadf24522b92894cb0324522c223d1c7030d42160ca954495892a13f488091290d4212f414e8617016e02cc979833908821e8c9b984e6a23b1a0c88e558b8c4220f2ac4c3eb2b0f0adc19994f0ab0b163487742e5856e0ccc17252f38d324bca89fc3c5227e1c72a82c6252a09560ea6c8614ab0319b438a557f855e431aabec081069d0dd622b842c846b0dd443542338466018c11a52e9859a4ba234ac2bf0d294be631292f925bd55ee3108600aa5b1beca965437813a50da1bbc35306ed55e61fe912aaaef46a42be5575880243da975c3ff25d549de1fe8693057e49da9a7c19b07fe4d3c87b55738bf20da438255718fca1412ab7c0e90d3655b64088667065555ae1ac83b507351a5634a8495106d548624c9520aad303a411355678e561deaab2c65d0605558e140839aa5ef219483e90a325ed558630d9226aabf1a2c302518d87ce0aec33d918caabb0ff4aa3555ba10a4c7c144514da29a1c62aacc73f2955555e1a99555857e0f2aaa9c29b2669554615a913ca23b1884a8a911d0d45315e1a98c5725a9553e1628345259d55363358834a9670feca59554b821a03b2aa4c6c1218a0e12940c35f25013ef60df8fbca97b0614a5e42d5819a530c16a9106aa8f1a4c87b5545a0fa44aaaa1c2a105115506342866d21dd54fe1138223014603baa9ec09101ee02faa9dc26f2a3154e60ef8f1aaa6f04344315327837e4c9a294c1690a5204e2a9ac6fb0735488e2f39222aa671b241ae9107036645a40d891088b2311ec2c855318a1a1782a97cbfd050e34baa96c6970c1d54ae27d85e0aa5306940cd8aa28abf157c42852e985064ba23fac7c50fe9549e1ed9454aa4b071c79c55238d3613d2a72c50d29c9548634a8834aa3f185c1d0551d80ae016430a479184e21e443b454ed8d0653b2a8dd08709dd546634186210dde180a321c50301fe1a9c32184bcaa2f458c1185327824a05e499355158c421bbc38254ff8bce53faa3ac4fd28e9544e37786008c97) (ReplayFast.packedGroup 6 0x16cc9a5495592aa374c2a291bb1de6504c2d785ad087a32ca4aac6d50d8204ec4aa85b30a99476e33685ed157e2ad455686df23b52556ade8e23251236140ef81d312a956f60e481bf12ab3b1c2058e4a829b05341cf842f0b06572406e86d50bda17c42f786c10c6257d42a695bd0b66255413455f58d921b5cb0655bd8cda1b5436093530a9a31342d386e513d756f42fb414d873e160c36a86d70be217bc360963d029a0e241c3854d07ee16cc1338955811610fa0a6c14d073e15142c195c90bda18c4753836722ae011c06e86c90daa1b5c36089eb070a25547258241047a52f41cd8577054211f404649558cda17b499d8ab5155a1a0c4aa86a10d46041c14d95ee93d70d9c208841307063a4c7258e65052a4cec08295ee873f160cae480dd0cda1b5436b85ed0d820e7c1b383b52c6e1b94b1d86311dbe3a9c0c185490b4e174c2eb87151dda392c4368107230217e4afa95f904961ed41c293d507ba45bc4f5563d876a4d52b1dc39f076a0d9cae482351dbe3a9c2398183075a1ee44048592ac731a0c3438ceeac6f0e7c1da80dd0bda3504556963722de3522b1bc66107ba0fa48468c86a2df1b7c36486d72c2621b44178c7a873f57248b785830d921b5436b86c126e243641cf93310a9d572699e80dca2df198432885ed0c623994ae4840d082e42347638e9305fe0b648b755c99dbe11cc73285830daa1b047538183052e15242a785d30bae4cc47768e4b1bee041c0fd804d0ac25722b05cee11dae12d46bd495590861cbc422881d0daa1b0437291ed0bee169c4aa5577821602329c3d3871de553561539110a78f02140418634a71317b42f7960aa67b17b499e86250c32354a99ec5ed29aa352293cc6c90dae0c7c1cd52178252469a178c5f105e246161548266a1bf4e247794e819c964f1c71549f5a18a49e23d6d2ed1a2d1c2636a86c10697121c2a64341801a4ada06ecd450bda353c33086510be2485c06e908d191a08d41a5834107720ed438482692aed0d066a289ef13e617b46a783411d2e38cc7408ec7053e05fc082861b0c3a437a1a0c34118b20f8c6ac43419a8a17b46a783410c362d721a0c3671c963a9c749817f0536041485b87b50f4e0d041f28aba86970d2c33080dd211a32346a285ed1a9e1b5c2f886c1068e0d141338bbb0e120e1462c83df23090d2e33080dd211a32346a285ed1a9e1b2436b85f106962eec384933d07351c261d283b516ba3164370861b07be0d4c3d6434b846a198406e908d191a35142f68d4f0d920d2c6ac91112ad631645ae83e30c363b1a11ac5ed0c6103762f6863107ba485c6a289ef13e627c42f68d4f0dae03741d283b52c6e10245ae937118b21bbc370861b1cca094c7498255020a2eec8f88c8d157635641a9934b0ce6169c38e823510da21ac09f9181104643a42fb84730e110376b1d80dd0116120424584872c7a2d8490b8d4513ea27c42f68d4f0d921b5c1ce8b5d0c36392cb1c8ed4ac7b35144fa89f10bda353c36486570cbe198436b90f126aa0e6c68b816522224424071832b09e60d1467890c5088e397477385f31dad58ee90b8d4513de27d44f989f10bda353c36486d716ba186c7538e4b1de210440bf839d1daa3a4c14d963916c243c468b8585268d58e60fe81f31b56388c9e6c131279903764fa89f10d92195c33086d70be217bcb1c937922220e740c5808d22fe036c195803501ba03840b48b6119e2170c68b56398b0635142f68d4f0d921b5c1cd826f04fa303c3478b5d23931bbc370861b2392180a90bc41316ba19848468c8d1a8a17b46a7861b0c623b1c90b8d58ac6f35142f68d4f0cc219441da863116ba4dc462c861b1cca392c12a840b082a55de17f8bbaa7174e2c73d555b87da0f8c51a92ff14d153661b6836f20b54c562469274a33f2ad455f8621157545a607f817903a608ba893d11f06ba449c8b4840d07a945a600e9533233e556c14286fd06ba45a48d4909702d6449c0d8931529b200d429e842d0cce103484651478916451aaadd127233e0a94206955aa62b1bf414294d92aed194e3278652803b0074842840d224d0076893801d233e0a94144816b0dfa4c54361963710ce1602b1bd22900f21064a9f5315a33e449c1529111262908d611a871cac6b19e436f862126124562ab6c6df2ad958ce37e85212c5558c6240848b09dd58be1f79612a82f0114a0b562d828a004c12d562b80aa01642c056298a1a13428d7c0b9198903568d780d4ac4f19fc899544f896e47d627192849aaf0164a274d3187ca47d2689c3f3244a41fc846812b250d2d766ab8d1316ba16fc6985625893e1434279562387ce0aec1fe96218d261c8a689cd571a624bb42db8d12ac3f16a48ac53f7a7ee1132b0ec1d31e8d586e07591c324195866432880b29d1548e24f9522aa1f19bc34483332a1e53c2b0bc47f08c544fe1a986e7227d58561f487bf10da581c3578716a3ef0f840d191f6aa9b1794aa648138bca19cc409918a8e671ccc1e555e9857e57a293ac5ed0c6d1c8e39196150d5e49d2b0ad0f70d521c8ab09c66d0e2d58461568266ac1f0d7437583b507e60e128f1d1e3241d5836998839ca39b16bc33c91cca84f027401a463d864e45fc0b183bb073116362c695850c7a1c5a9acc2230146089a94bc6eb008a010c1c4450f8a1e4d6230ac615252e)) (q (ReplayFast.packedGroup 6 0x8be06c8e9d02f6102c11747a7a8fa1542205c0d91d3a1de43bd87a70816396cb31836724d9598e06c8e9d027659ac742829b02f600ec2f685f10bde225c13590d904d23b7c16b8e710116505419c8ed7062211842758d9ea4db036474e813b0816396cb358e8505361de43d9817b0755102e3bc87b302b305ec93640d98bda03642058e85083238ec0bc81592cce1de4b3191b11dbd599e082822f845e0804764566388163a1414e84191c7604140bc967300761d9c39c963b2d054e6614e94148817102cb42815982b203640e981d71af251f476e440b82b24e643ac85f1081635e4020809d24a6575472d8eb106e2105471d817902820484091910900aa37aa205d39922ba598c2058d9f012202ec16b95bd2cce396a205d66308164e64b3e8e5b082a38ec0bc92952ccf0b7cb40566381fe5a12205c36726e2396c1b8968082b3056471d939922ba384c2058d79038e598c20a8e84acc70404b3393b48817384cb3184151d0a102cb43812527321d640e4814106ce0dc49b88e5a8817064c06c811700824e643c0817d02e23b6c6f5848b2176455473882ab1cb6102c75882d92781598e71d81599c264e643ac92b481b34e643c0803b1db2056406c8e712712598c74284191c7605e4764828f009e0c3cb3f91b4ad13072c0f08e13251235e2b43c40b1d61599e2f882d705b649c472d5663ad0a599c6cf96871af202449cc878101b239c49c4804f02b2457401d81792cc6074c72d828d0e721de411881fd1d915a1e20485f124a6396c06c8e7127321e043ac8eb106e24f0416b9321013a384c09281c9028205e4b42c4151c75599e9cc878101b239c49c4875900a659f472d84151c7605e4b3380410136442409096651d620dc40ea8140accf036473893990f024e24b3e8e5b1af2599cb40c4091d6159f602982af273245742f8804526e2099c929837d06ce0b5c6bc8eb103be4a549da81711c264f346f5566785be4f029c4ced90be2042407e81031d0a367c6bc966524a6599c7588e5b05ae4f0206cc1591db20a9488880d9021203f4742831f1b3d0566233968081b303641c78deb02e23b24b39803b225e1da49d481f9083238ea06cc2a522220c24764838f1bd617c40ac87690ea259f4742831f1b3e083caeb80d91af2136c27092531dae396c9c482991dbd59f62f6829d2cf94e663b2939902b30e3c0ac56839bd617b42f784672d024c5476f846f1dae118423184eb0aaa367c1088742a62b0acc98a56818bda18e49d2567f8bda1a7cb3ec6311dbd4e66738878d046a3b7c149967d04e2090c9cc8e5aacfb3b2418784171d0959ee10e91c2acf3041c11841599bd605c409181592cef15542f685ef0ac215a476d8b091dad59d602782930e6959ce027804d1ce20e3c6f55671883638eab37c61b1dbd58ee233963b08de59b67278ed6acd71b5c36082f1070e49cab34c7af0755599e04d9320accb026c063566385e256f475882d703b202eab30c0f9020a3652b2fc2a72629597630d861916b9596e0fb8d8aaca7594cb2cc1ef03e236226f0cde1025236e2b2bc6a321fa584ab2ac6570cc21b5c3609549070a56f419356539bb6080c6c75529808617c42f780a3025600d2a80d5292a022882b28c1d31ad5485e36b85f10d824a5c1c2838724a6485ab27d64d18ba307c1f48a58ac9b59341f783e11925593656083e314d14ede6ef8df70bfe37b274bce971c5e07549db93391b79592e99c807128c5592633086d708220f4aafad5f51469591e9989122ac8b58fc770563dac7a38f2b21c4db21b54986930847b08f23ba2930d2611de15906237846d1de1130e2f784c2ac7f3bb42ff8e74ac7b38a42ff8e4aac7711d423d8edaac6f3b5c2f98e5c829b0534725560d836206cc88455f5abea324c1f88a68abeb0f9c1f28ac0a31346240e981c11b5d57261589274ab7b17c48c2555b9cbe35ac25a8e5aa76335e425b8ed8a6cf17b41599082a67b4c4c21f533b9aea3ac425a8eb8a5f735a471582db1c4d4946133837d060547068e08704a3b7317452c85ad188947266eb8d8b03ee37e28c8c2a7051146268c48db2a16b0a5c14d8e50818b011436b86c1070e04a40625091898e10fa727c5ed0bde15bc2314b859c9e17cc73842cb93d2186c4fe40c5a21219442f782cb018a4242503c5b3087d05369b38e2681bb037499e8a07046a05341b386c90dae0e741cd90d926624d4a0a6c235170a053406e86570cc231741fb8bc108223a4c1998c15064e0cac86293fb1cca0b6c6c24b85940e053436486d70bda17c43608c5d070a2e1413192fb029a19848468c931d8e281c8ab93b123212e1650386d70d9255241cd4a07829a0ed462e840d0bda18c406e933d076a4dc4732814d0cc242347639251140e105c85a8ed51d26388c16c83c11709281e76386610ca20c145038c932672464676a83c11c4545be1b792c692ab1bdc301439f81ca13d20a6c39f22ae053406e85ed0c624cf477889550daa1b042ee85cf1c963bcc8c8933a92ab037499e814d0bda18c4778839f1d4e2afc55a8aad0d0645bc8e485dd0bb2556c1488e4b1dda041caf7439f829a03742f683b50c624cf4778839f14b2556c2068ec6873f4cf420c8e4b081a173c76381dd1de5053606e85ed0b0657241cf842f029a0e941dc83b5077618c48ed80470bde25540428241087e) (q (ReplayFast.packedGroup 6 0x1d447688c61292e384e1fe80dc9bd7004c32f86d50ca217bc36085d70e1210fc2a685db09a9371637289eb8ce627aa6cfcd9f0aba15846f64d9f9dc615a46f845f7830e48ba283c0d90096034400986c90cae197c36a85ed1b6600ec30e84f51c7e436c07e84e31c7a430428385a70a6e39142bb817d0aba333c6688cd70ce61b948f6886d230217dc30c861f22f535e62f7809d0996481ca1c45078bda436c71e8db30c3a391c0f081e31ad238ccaea8ca11bb615a4a7a85ed21b6430471e85071b65328602a8131112918762f78485098610fc72384c703c235a2283c12302e217bc21f84a928a638fc2f687e527b2141c14586371d01102e36a85ef0d82122499e43af831a42e4095865f0ca21354a69964b23d206ea06cc0130a8a036472385df0cbe151406886570bda13d486d808b0a7e1b5436485ed21b615dc09580470ca217bc7778ee50aba333c66889852212534c21f84891de6186c66a40d980261b2432b865f0daa036499c809d00b258aca2184ef011626144c4839f8b6e037206cc5a7002614fc32885ed0bde0364242843f29e6436ca3885df1c8a38f4272833b8aba33342d68cd681b3197c2d3801301a2195c32885ed09ea135486d80250117138c2728ee0804b009464b85af19c500962d585ad1941004e04580130bba38ea009c08b0bb20cec70980251dba35e406c8d9f03fe004c6e2812b0cbe194476c84cf289e3b7a19dc08b0bb2009476e833b1c76071406c8d9f0b3e197c32b8ed909ea138c53e433b8bba022a06cc33b004a194432f80d9099e014c0098dc52a52384c76e81cf0c390cee0128edd00a6004c6e295291c26167c328865f01b2133ca0e93b114dd03662ec808b9cb6009619d80250ba63b62012c08b004a384a045c0d9075e3b6c1cf85b30ba601540098dc5008604a4884808f03ea3b64045840b020e162c3ff91650e961de4a0482311b3e070430e439f83ea03646f5839f0ec61dd42e98ed9020e08da06cc01301b23712856c6c90daa015402c857c9d63039c1954d79802637140ee81db1d6235e4a06915726713b7e99b8d789daf48f49bb4ec98252442274ec36726613a1636486d7243139c672785489cb71b54360854894a3014ca944a4f8bda17bcb0b43af802614ec6e2439f824e59dc0ab422f876a4cc206cc1810a763b6a045c0131b8a010c32b865f0bda17bc2aa96770aba37ac76b8055297a11941cf9108804b041c0098dc50a763b6c0c08477011608dc3bc87b322ca03641b380251d3a59cc9cd8e5b274e1ce42c5828d053215747388edf10ce3b5a06cc0131b8a4cc46f596770b15022e0098dc5008607ec0ff8deb1b3e01549e6402583020eac14f82351dbd004e06c8e9d02f6022c1178e85075e35e401280131c7604147648201225a08da429c23727661de2009c3af1af2044c04580130cbe19442eb85df1dba133cb4443af8116004c0f08edd03a60cee2eb8e3a845f022c009822f1af2074c0ef8e3b081e3ac2117c41b0116004c71d938d03aa5754758408b81b23a7409d829b052e3a14b358e5a802703640099354804b036474e85f106ce0dbc1b68e5b1d620be41354013804a3b6406c8e9d02f604ec01d86d70bda1b04205822f0f6a1d74429808b1b3e012c39a87810676396c1c4836f0282004c12d8a51075e08d4b3748958be217bc02094268677009476c88530076102c06c8e9d02f6022c6cf804b0e6a4574117875d00aa04ec32b86610be217bc022966b1d0a0cec1b381410242003409280351c2602746bc80bb05ae58448628edf1ce20ca434f831114810cee06c813b2cd63a140258e9d02f600ec2f890d9112e09ac7388edf05ae0cea045c0251db2214c117875d0816015406c8e9d02f600ec2f888951d0a293c72d8045279a384c092814106ce0db486c889704d63ac47388edf05ae0be4b3a8d7922ba022a527c22f0eba225474280251db2214c205805501b23a740bd803b06de4fc40a08e130012004c9e6873500821e046bc82db04ad225606c8e9d027659ac72d93f11c26087493c948890a7042408396711d0908be0128ed90f0a08bc08480fd27123a146cf8e710f4f0a8c367c31f222108be01d80251db2102c06c8e9d02f608bc897461da83a35e2117c04f1ce2002406c8e9d045e436472d836f1129102e233847708d659b476d422f86ce4b1a012c22f1c26049406c8e9d004a0d9c20592c6804b08bc709812501b23a740bd802502821d7c3db840b0755022e0498101017500961178e1301b23a74205817b027600ec36486d50dae1b3c2f685f10bde1b041b7836d1cb63ac4022966b04d2225c012826b21b20be4742808b1dbe0b5c7388d790202013c9da87450e725054b1d8ed726d246aa117c0d91d3a08bc71d861d06da104c758461d81b204ec36b86c10f4e35e430e8e5b0712293c758885305be288a527c0d902761b5c360861d07121e9c1178e3b081e396c6bc86610ca23a1418082db144518761178e3b0f4e35e485680d91d3a102c0bd803b0bda17c4936889704d6436476f82d71ce24a54027873514a21874527526d845e38ec06c86c90dae4df406c86d702761b04b028386a15b040420d8e848f4f04ec36a86c10f4d08be06c8e9d02f604ec117810501fe03e47428d791b3e59ac02095d500a64f349d78deb2cee07ec941440b8bda0a2c14f90ad1dbd) (ReplayFast.packedGroup 6 0x4ef40bd8d7121760aac6b68d6b0622090c06b92c30b131e4c3a942d98882122416c80f701f6162428395c91add0b662f78489087e12a422082d90e8a51542ef85898bde122421f80d10cae197c2798d7d09961f3c45084ed05620a9c2c48e89062239d244ad45f024e358c9f9889e85b3110406882d9112a27ac04885df0b1127ae0688441112a0b642f78489087e12a402580d70e9a457405e85890a0e1d6c24485ed0c6a18e414582ad1ae235ac01e9481073e358c44fc53f1afd16262f78489087e195c32f866109e635f426588a10f9e28dc2c484ec912b1224ae442d98912572416c830929aa399c1898e6e85b30c4418a82d8873f11b4a4742d9891217b48578e8284ef17b42f78e3f090a130c283843f1ad212a401c809101ee02f43a287410e96035c184827729aa38a418890af1c5509de3ad804b1c9611bc13b8e450a7e36cca2f8ddb05b238bc0bd829f0e710b661c78e29062a38da13bc46f0f1e012c36a86c10b0652442a68e2f2736389c14c949d1bb60e3c71b82771c5104fe22080d901a2195c32f84fb09e604fc16c8a7f073e185c6e28a86873f17b45408a7f0676392a16cc13f0cbe110432b80d109f613cc06c85d705b20e7c2ca8a7a873f0e7c53e42d988821b2436a82d91ddd20ee36486d50aee17dc3a4cd9f14f51726372965d13d50b662bb855d14f504fe220846b01b2004c09f82d90b910d2e36a85ef0d820d2c21f42d98b4e197c220865701a213ec27980130ca217b42f78a7f15020b6426a843f14d6122425b8d850677186454142d98026169c32f84410cae034427d84f308d603f4025874914fa0cec3e788a1087a13b414584a9113e17b45408a7f0a0a1fdc39c82d91b5e05ec7028a8526ce186c71142d98a7e0b6470d433b867629aa16cc113008e12a421e850509da1fdc14587830e7252740c18dd71c0a4cc49cd883b21760d9c1bf8dfd1c0237fc70582d924a91d2632f84410cae034427988a10b4e1b5436093390c3f17742a645c98cbe195c06884fb09e603f402585ed1bf217246508ddb14fe2a044509339112a36cc09081710e92121c9de828b0c3e18d472547498b4e3ad22e4c0fd1ad2024425b80bd232a1d222c4c2a7065104fe32f84410cae034427d84f3027e29f419dc5a9150d04fe32f81990882195c06884fb09e611ac07e86610dae14143f9874b289a512c09f83dd07b2296c0d28a7c827f3aac2098e3681b3004c06c813f1bf20cec2838e3f0b12391c2e484a91c763b6471e4e3b81a21c2632b865f0bda37aa2e4c5071c7e034432b865f0bde10fc23e84f30b9238f22c4c5071c7e03f402585ef0a6e15142658e45081636cc21f904d02fa392c01d81c9010a38cc06782d705f20bdc71590bd1d0243a219dcdf91ad246240e785451c8d04fe06c8013027e0cec2a2858908261c240e481c71ae91c266b181cd1b8116266b38013067615146d781df0826382a19dc0d1008e17b471d90db0b1201dc2338485090e1c248d381210252367c76f8e151c2e138419d4edfa102073c7778edf1be542066b28d7f1dbf080c9ad4edd8aca4d6a2e4c4e10049162632f86510bde10fc26a85db0bda38ec86d86d50096034402386c10a9a162403a828b234e048409485c91c36359c70a8dd708da00e407b8edb82ee253e2b2858e8b9317240e78d651af635fc101856508da4d6a2e4c04b1dca36047778df3007203dc236820302ee46949f945898daa1b042a686510cbe17bc21f84d502361f3c2f68e3b21b6011c8aa85c9011a4d7476d8edd1dca3bbc6f985650b1226640d1894e9dbb07440e78d7506fe455a76dc04b1c36359c70a8e1f1bae11b401c80f703ca05dc2b28e0b06fe0e0c7028dfd052e163a3e7c0470daa17bc044808700e602040ca87cf087d38ee32f865701a213e432f86510bde11f421f850d09a904fe06880130cae197c2f68507027e37ae27a90da827f036409f47cfab4a172636a86c1087a15340c69413029d162633086d72c0504fe32f80130a0e195c06884f31bd61b2436a813f0a7e15142bb833b1c7612a476e8edb002617bc21f8489041651343a7875522ca1f3c2c480251ddd16262f6855d0b92333c66885890c363bca76ec0251dc938ee36a86c90aee197c32b80d109e63b747708ee31c764204a494edd9db23b6e7748eeb0aba167c6664ed9841603f4a2687550ffa504219dc6d50d9215dc32f865701a213cc70d8e150676387a09fc0130a0e37ac089804b0bde175c75a8487087e12a476c8e151c2e36bc70f80fd08d6078c2828e0b0fee1fcc3fe87830e9604fca0282151c1d04fe01d808f001e42ac06382d705f238046fe82950aa604fc0374ed99db2373c0e484131d813b6610581cb1b92371c07e846b290a513275ac6c10daa153271dc0fd24ca500c0f694bd270137ae2838deb1c2e104c75c81c903a237242a28eea9bd717b426d90db09c2385471d84cb1dca07446f54e3b822617bc21f80cf019202240148e3b0a8a053c77281d107ee3ad271dcdc7039237ae2098eb48a0f17bc242909081b3034400986570cbe17b406c85071bd60274a2184f521b6022c3648deb19421b542f680130cae197c068809d288613d486d85811af2011c71d85ed0026436c2ee8d9e9da33b942b48df29c77195c32f80d109ea26146668cd70b5a373c7758df304221d0c59087692c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1944367830125f6392c2f68895090a130c7238111008e14fc52880c11bf238bc0c790bb2c7a167c5d542579c961b3c7138299007a014c0238e3f08f2095c29f8e45074638ac7408c51021224543c1949d1bb604a4884809b25f60e3c7148e9d24a9245608487f70a8a391c28584a9096e50746b443a384ae38fc02980470be217bc1d181031ad2026c01a8129113f105c9aa43a38d9e389c3d38e290486043c12b853f1c8a29447258e3f08f20a6401e8053008e17c42f783a31ad2026c01a81210252376c0bb92ca874738a4027853f1c8a392c71f84791c4e0a6401e83a3225e201444f948d1c5d227e7258e271c5200f41d18243055e431c23e93e71c790e8e29f8e45030638bc15790c708fa58f421e8df90bda151472384b7039e29ca12bce4b1c7e11e46d982571ad2040c1d1889f02f605f471794411c89227e3678e270f4e38a4121804f1c960a6401e80470e6a1d6444f928f1bf1227e3d38e29021e014c2f885ef01464f3401a8ddb02424b2a1d1ce3f04ae35a40818db31c9611e43678e27053200f402980470cc219447158e8125f60c0448a83a3279a376c0b890e8874735a48c48a2e84af36cc02980470be217bc085809b006a048412b817b02e205f47178ddb1c8a4f3424394411bf210fc7158e8113c6227a12bc0530bde17c4023809b006a04840858db31c7e392c3678e2705321b5436089d7021238ac3d38e2904860e8c184813f279a37e44f18a7f02821d5c3ae873f0f0a4b0c12b8e3d05ae11f47279313247d29fe20b933e93c7072ca1c8e46827f1e9c09f43a38f4e014c2f785f1008e026c01a810b0d921b5c9ca80eb0746195c32f85ed02ce546a4ebd41d1c961b3c7138299007a38fc23c89d70e721fdc39a875900a617bc2f88047013600d40908db30952132c75a8145267e5104740850a93af1b542f786c100a2013471e8ddb08fa393c99e46cf9c96014c023865f0ca217b42f885ef14fe38fc23c86cf1c5e0a7c6758e471b8636ccb35834b02f638ac74084d50212026c01a81211bd64ef44f1965d13ad37ae0f193fb05f238ca628ce2f1c961c046284dc399d6391c3678e2f1c9629fc71f865f0ca217c429f8e450e02314492982f11ad2135471981e5096e29da675ce4b0d9e38bc53f85371c8a1c046288c658a8a59aa628ce8116b91b3e7258a7f1c7e17c415593712736099c1b3837d1b662abc722817d1d6a1b3c5cac4cb28391b3e01d8e3305ae11e433086511ad20c0c08181df252a59d43678e28955f014c023865f0ca217bc2438537032e10fcabb84d494ff014c02386d50bde12142618111087e29fc1559371011a065cad24a7f8bda225471e846f0a0e35a401c85f11c5e29fc16b95bd04d6431471583671c52040416e8e33070636cc30e817b028e1d64b3a4a7f9c5e0a7c2f688951c7a11bc02885ef090a10fc25485071ad2030429f8db32cd618740bd8e2b14d7040443440c18bde121421f84a90a0e35a42618e470daa1b04722854d14a237e40e7809301821d148b2948c8e8f14fc6d985ef087e12a46b4804714d61d743a3878501860304080800f1c564914a208e2e94d736cc02986610ca217b4a2f94811bb638bc727818b268642ecb1e8a2c946f0acc8634a078706225a4f5c507090a57244508d691c5604042f7843f095214fc98a8db31c5e18740bd80c30e8a1d6c0a38367112e4cfa450c5f105ae584497d489f895238fc72584790bda042428587f70eb6050ca2f816f02f6376c0468e2f1c9e0a94b1e8aae912b13ac86d483b8bda3144623474988fa281a06cc21b2979035e00980d70e9203623a9c66b2a091d262f6801309b6436c2ef808a86773bb42708ee6827f1b2436b83a281b317b426d90db09ca38f206bc0d90026035c09f8e3d067638ea1cfc6570cbe13d219dc5ef1c7a11f421f84a90a0e35a494282151c6d04fe2ef813e85b317b428690da827f034400986570cbe17b46f5865f0cae03442798013027e12242f6863701a2195c33082b1054e3a1c7398329062228da09fc0d10cae197c38484f3027e3b9a13bcceb172a0f9c632413f8bda0cea06bc0d901a2004c32b865f0bda110409f827705b2035c2798eed06772a0419d8a7e81af1b5436084c3112a035c2f78485087e12a4a2a87410e9649fc942839f080203721cfc753073e3a6420a8e82873f14fc06b85ef090a10fc25494550e8a03dc01c8441008e0e7c8aa8748873f012c145839f1d991d4e06b85ef090a10fc25494550e821d2c93f83090e8a1d6c8ae80f70072012c06885ed0be20c4c188875327160a2415282a105163a9c732839f29023bc429f8dd28ea7130c22086d50d8211bc14e8735113e141c0238753107601548d381291b8520ee450853f0e9312149ae85ef087e141c261865129e61d223a9c5ef090a10fc28384c30ca21d4c450853f29e620ea450c5ed0be236dc6d68289054a05d46de47539b8617dc36486d513d5035e28384c30882012c06886c90daa3614237841b1ade03ec14e80d70ea617dc4508d6313d714fc2bb48a18daa1b0444fc13b112b176c2a647538a0e35943a98d630ecf05c4ae347538a0e359422086570cbe14fc6bf935d0aca13e453d40d781f6121428380471ace035c6b2820328061d3c3ad87671129035e6b38095053a03ec237811b0096034402a9155030e469c09081291ac6) (ReplayFast.packedGroup 6 0x3a2c049829d017a1dec3a29331054a569242ac0ff007217b42f894550e8a1d043a582a505120c24aeb87cf83fa3b32152c28b054a2454a0a47478bde004c242843f095203042f690db112a136c6d2873b83fe4a12313c627018118d66b5939b1ae1189e11585e0829315742c740d78182004c023850701ae03d408381050e123bac7448053013644240638eb903ba0524283840b956e3bb20a4c40b0562052489840d78daa1b0406b854c875f07c431a4307860e387c0df8dce860f07140eb8dae85f33bac0eb8dc881af08d400985070182195c32f80d714a2328499c8059215a4e7c27984a905f20c1c6d5836d06762612183c059194227ac9308307075e188c3fe88090a163ba47708def0aca162a311c0490c4e186c311888100dd189e02485ed13a6220c313806e875f17b4312862113a50c1e02c8ca113d6498418387fd1012164c7748da51dc6138428243078cbe195c02c84f300ae012465089eb24c217b4183938f00de21fc442888313c65912183cca113d617c492995d522da311c03781dd007a395a17cd0ad00b2015c2f688bb116a22a492e964506da186c30c885481af313c0098507046a035c9cd82f92662053c0908c5101824e0c930822b0026011c9a583af038a3bbc7318df3247a07bc18343af8bda386c6fe8dd7007a0a64026858f0aaa15948438e1485f3035c060837f05f232fc0e281c31d810be611a939d01ae4e6c11a8ab705f10e1e02a8ec885f3004c28392610182011c2f885ef1de20ebc0c0805502521f3c01a809b1b55035e0098507046a498406080470bda17c42f7891501ae314455b80550252388c01a809b1b561d1c3e7830924a63a4caa1938a81af03040098507046a0be40e281c31dd63bcc760841101ad0be617c80c1122a08d4009850724c2388c70d8e171c3e38141c381dd053e2d74705869f070638046fe80c7007a026c6c5804b0e76523217cc0c1122a08d4009850724c217c49988c511562315413582f9197f387c0ee8e0a98a331449ce4c55818224540098507046a49842f88ab1038a070c13582f91d81314655b83af8182004c2f68df7075e50a42aa9086989f004c283823524c2011c36a85f10bde1b04044808700e602040b7843f2b4a15340a4933123764dd4134803501362ac455b8e230f9e36aa558c0c10456004c023934b1562311c0e28e1b1bfa3b5c6eb4c479dde398c76b8df295630e1c0e2936e94ff11dc282914b0b15253e0f8944c907751e419c40db818203e42f6801326ba421c51789eb26c2141c41d80db1b0a35fc6b28d7b1ad6159414c858e81b7004c283883b018203e42f78485087e12a402386570be251543a28739051645b43c18057006a023408e80da855f17b4009848526ba421c51793610bde10fc25486d50d82153428380c1008e17c49cd883b129e014c0888a51006a431c047828b055e1dec535c10501fe35ba3bdc9eb0ef528beb208ee308f63b9a4f5c18102e637c23bdd12f0e6a1dec8ae8231017a35940f78d66929f20ec9b08dab1b4a36446b08d891b4211ec0c0829901fe253a4f1c69f1b2a138474349d780a2013c7394915830222860bf8ea2907700f401c8d6a8f9f012c06080130bda07c43a3823106121dd43bd874b24ca136c86d8783225e00f472f944d1cb91e0e145911122d91d1e0f8951728f51c2608393ca8d9f361c6e38dc90c6b13848be461f807600f46da461d8cae197c2779394875f388c7768df72a1a0db677893cf1dcd035e9b7938716b903162f68cbd197e189465a40c18026030406b836d01890e8e6fb846f1bd903162ee84130f9e043402986c90cae197c36a86d70ca217b42f786c10746177c20d8419075e13bc23e9087087e15ec2a684d52c8e4fec0628384875f197c330865124f603c407684d506065954014814f06950e8e10d8e84870f386c71187011c090db62eb80c084af17b4623883b2cba189462740d7846a030406b801304ae0e8c29b8da51b0e36ac36b86c1082610646cd83871b2e0db462a43a384ae1b54360861e84af17b429f8da50746421c6d0855d04ad0e8e29f83a30bbe1c221d1c6c90daa15da12bc5ed210e36842a28da70cae17bc1d1843f075e362c2ef962504ae368a1d7c5df075d0e8e2f690871b42195c32f8077090a10f46d184f304ae362c99c8d61096e29b465485ad1949095e2cf84df1999030606b80130daa1b046c780c10912095cae493670746130c4f5854c8747004c06b8d8f04ae030424492751c5e38fc6d9817b0bde122421f8053008e197c32885f1054e0ab47148e27267e0e8c722853709aa026c01a8121028a529c3af43a3809e38ac0848db30076160c23b840b1142454a12bc5ef0182122421f8053008e197c32885f10a7e151472282571c7e135423b810b013600d409081290292052c6ed9131112e05dc14582a70562389c7148e2b007a090c08492ca84af17bc06085451c8e29446fc853f1c8a122421f84a90bda141c44a91b12b9235a431a8e3d1c5e38ac45081cf05160144236818314d503060298257090a044406083a32afe141c6b484c31c8e29446fc81cf0a7e39142f6889501821e9cb1e8e4b1c5e1c0455843a38d9e095c0608e4b09861b5436b86c11b66153430e9441267e0e249a840c1890a044428384c30d9e389c36a86c125f603046d9854d0c3a1d1a060c5070cc2)) (q (ReplayFast.packedGroup 6 0x130c9308269054a001406286350a8a371a31ac4c30a8a137c6e440c581ae004c2619261017609a415283db0182060401d806f0e721ff43bc86350e8e132c2c791510e82142c31080c48e8f004c2618d7d0a161a7c20b8d6e8c6b03040e982388c4f0704a174623807600f401c86351ac50f6e4eb838f26c1001606081810026130c02383db0c4e1d0428287f70ffa1d6c8b285930c4600142a28dc700764ad40378e1500964d849e68da0800b1f44a0a80050896186c2d989668e83004c261855d1dc11cee0df87468c4f004c26180c1089f03d438493a1013650e21edc1810b161ffc3ef83db020e04143848ee11d12113c3d3963e87b7162c4028a7f27b23b82152c013054a035a134c0c10302004c06b84c30bda17bc776810704d2436c23e908709b610fc2aa84a914fd09a606081810026035c26182691b0a0f6c776810724c23b9c02880390e721de411881ed0e6a1d6405d85450b1e374c2aa836d256e0624090816c84d33b9c02880c10026035c2618eed020e060493085451ba600ec39d40bb8026035c2619261018217bc48a8627017609a47788eed1b0a041c2a284cb1ba610fc01d847d1dce014439dc58f0e6a0db43ac8ca1256a388a134c01301ae189c05d80c1122a130c93085ef0a8a09a47518ea11ae236f408384cb007610fc23e8e9f00a2163c39a85650eb2378c95a8ca11c0909a600980d70986151413486270176030448a92610e821cea3a3c12527791cee06b80130a8a130c060873b020e1c242d9941d1af909a62f6803b1b9a1c0413447418026035c31380bb0bda012c3a0870113b659744f347419afe2e546d2473b81ae0304009873500de1d64404948d1b9a35fc95a8d791c35189e313829d053e0a6473e8c651ca5189e753829b052e3a4c6328e648177030407f801301ae130c93080bb07b61514a058dd287b7030400981d30a8a374a05dc0d70182004c05d83db03a615146de43db8026035c26180bb018203fc01c891524c20a94a248e9e8177030448a801301ae130c93080bb07b615146e643db818203fc01c80130bde1c043a4854522a201446e340bb818203fc01c89150026035c261926103a60a9405d8701118a45aa05dc0bb1dc50a962f7874881770a7c06081d301fe00e42f88051282a1cd43a28759256e051ca40800d06ce3984a2d80ba81b7004c2a280d781b61b54360854d0182035c01c80ff03b607040ec8eef1c3e3b040c08a51281a369c752804b054a3bcc23d82af8e020a7c8a842a58182036c0ed86d50d82004c31384850a9a070470f8a511b4e02440ec8ec1281a3a9407f85ef087e12a4ae4965f140e3a3c73c90b51cc60c4416d87a505d5035e06d86d50d82153406b80c11afe36040c081c503ba359c6ba8a51281a358402580f9046a35c46bf85ed1b0a11ec380829f22a209a64f2965d13b106be0d780c281b71b5436080130c4e12142a685ef087e035c06080470d921b5c3a3874101b6145444280ff04d20a9415190c7011a06141ce42a5956e3a4a134c013008e189c24285ef087e1d1c13480db01820a940c080d70bda221401c82af112a2204434873b07b50abe06080d70c4e17bc0098485087e0a943a3804701b6221401c8269030228bc4eb88550e721d1443440db8e8e1b5436086270a9a0154011807322ae0abc9cd80da90d31d1c06082a5030217bc0098627090a10fc25480d7008e17b44428869017a421c047935d02d24422134c6d50d8215342f8828b22da4e3c9cd826926aa015408e95a490d300e405e9455001e36ac6c993e71b4121563a380c1054a06042f780130c4e121421f84a90daa1b042a680d7008e17c40298111110a03fc43f828b22da569413447418e8e030415281810bde004c3138485087e12a436a86c10a9a035c02385ed020a21543a08111112a28bc43489d7110a21fe52880390e721cb43a280bd011e00340078093070e37fc95f8dd690d31d1c2f680130c4e1d0444a8a2f0daa1b04242854d14a221540608105054a06042f7843f0952035c442886900a222cc45c88c50c363b9a434c03910d21ce416b82db0e8a4314a178dfc8e831b5436080130c4e12142a6874710aa030408282a5030217bc21f84a901ae1d0444088850e7621fa442cab71b09220e32894f2910317b402588b3117236ac30c88be8e7711ec39d8daa90ff00e439c88690e8a0b5c16d9455218a364242ac29d052a0a6c732939b1d4d1cee2f78013090a10fc25480c10bda28bc86d84db0e751d06060810506621d1c15281810bde004c3138485087e12a406b938f272e215401c87411cf6364c23d95268e83030406b86270bde004c242843f054a1d1c42a8039272e0cc49c78105030212a43a08dab08f645aa3a0c0390bda515418887450e821ce43a58a2f2c8649fa42ac6610cae0cc419485ed1b0a35846b68311147a28fc30c8a408e8f004c3a386268ef707fc1184747acbe1b2436b936707350a9611a82a485bf0acc89842a58daa1b040098627090a15342f7843f0952035c6bf80c101fe1dec8ae874700723bc41528a2f24ba39dc16f96748ef702f4a2a80931b4a294470d42df9afe198432885ed270624541bf939b060a3af473082df14590a9631380d71afe1d1c5178ef11dc6014406080ff007217bc0098485087e12a436a86c10a9a011c02b88551b4a044452887a71c36) (ReplayFast.packedGroup 6 0x57246e9811d019212a402394410372361c02a804900b251546d68dc70e8a05cc955413980260014243853f01ae572406086d70d8204e407f80f91b0a3584a20966b071235c46b5836f04ad04e60648139018205e4a3f42318026001432885370a7e0d2c32f80d705b2135209cc013000a14dc29f834b01ae17b41a082a5027235ec44190da82730d041528269018205e41188013000a121c32885370a7e0d2c32f80d709aa572406484a9008e04e4a2a80bd011e001c00693bd285a0db402a8e4f221204c470a436d8bda0e8c44a8d88868308c40098005090e14dc29f834b01ae572406484a90182011c6c2813928aa388c6d58053279a0c1ea168df6854b014406081790076194400980050a6e14fc1a5865f01ae135408e80c90952121c023846f04d21d9c39a93bd0eb200340a380bd06ce359493980551ad606e4a408d7084d3194400980050a6e14fc1a5865f01ae135408e8487008e0a7c14c829304d235c4a118d6c84d3004c00284870a6e14fc1a595c9019212a4060945525720b5cade916d0f4e3642118c013000a121c29b853f0696035cae480c9095203046e78d811de608c40bc80ff1dca0144237826928aa02f495c8da7001a0b5c3d393bd2b7a45b2134c013000a14dc29f80d70182360407f8dcf02f20324a3f42318026001429b80d71b02194429f834b0cbe135406484a9090e17b486d88951c9e136c6d38df304224a1209cc0ff256a48e431340d781ae575408a85f124a6004c28380050a7e121c06080470daa1b5c11881070e12372472f8e1700a6026c3d39441256a442473a8ea10ebe04e41b7818b011a0ac49538eec8463035caea80130a0e032400285370a7e0d2c25480c104d237246d782a51b0e07c418387550e961ff43ba823100d6141471d84e11b8d0c1e06081f10026001429f85ed129e4994b218dc6854b17c49298013000a14fc1348db50a0e372406b95d50c3e032429b834b0952121c06080470daa1b5c029809b0f4e51048848db71b7a04e4027828d02fe393c6e3846b258109a608a801301920014060804704d2014c04d94412212048486a81ed24f203aa134c0d72baa04542f892530026141c0648005090e0304023826903720a9418383411bae17c49298013000a14fc08a8047090e06e406b95d526d6141c70b86d70d820e2432b865f0bda062c727808d09e60ac41518dff1c2a388c2708c26868304940f890d4860f03040bc8013000a121c6cb8d8b1b4636446c482971c9e3684028846b0e750a960608151054909a6060817900aa01641838269054b048c86a96592cb509a600980050a6e14fc1a584a9018237b46c48dd708d60eba06bc1150be2494c009850701920014243853f0182011c32b865f0dae1b041c580d7054a51040dc870900aa0164279830704d237b46c48ddd1bce13841b8893884d303040bc826928bd0c1e06087090026001429b8eeb1b4637bc0fb941e854b004c00280d7019203040bc85f124a614fc9d781470ebe1edc28382a500ca041c1d58ea0854b004c00280d7019203040bc85f124a614fc9d7814704d31d64a1040d78026001429f85f124a6187c08a85070192121c06080471b92041c06b80550316393c0dc808d1b8e36f4145805108d6036e0bf916a81af004c002853f1b5a4d5406081730026001429f85071b9214dc08a80c9069612a42438047288206e46c3805903ee371c23586ce8193004c00285370a7e03049a480bb2baa03246e781dd1b81032600980050a6e03040eb81d51d8102ee00980050a6e14fc18380c0800b004c00284890bda18e49bc8013000a12241539274800b03042f8800501b602ec77880c9053a0a647459253068102ee06d8005051602ec00980d70986498406086570cc219442f685f10bde09a414c82a5099610fc23e836d05120e3c227937104ce494c1be94d0889f36d472c8ddd1cba048c0fc8edc86db17c49c7925322d90a9606080db000a09a414c80bb05160a741528341956e4e4c17896511b690a9633086510be23944928937084d3036c002806900ca0a2c05d80d7018217c46e9826926e2099c1b3837d05ae3b1c0ea82a51b0a4a54a1042a581b6374c06080d701760014009826926e20df476381d50be217bc2659253087e4e3c23e8803071e0db2134c0650182004c8b687831cca0c2414a838f1daa3a4c6fb81f90f4e4ea46d5876927a61d4471195d71af23612064cef105323982002c01301ae15140028dcd01824efc05d82a507b6004c06b84c31dd2041c930873b1c3603246bc8d7e81930014060801301ae130c93093bf1b9a3ba408380bb054a0f6c39d8e1b00763bc477194150ef2011c0e992bb046237c402a93cd0f9e3692062c3410179001605d801301ae130c93082a507b609a40608181074a00142548545018a0324311858f089e15746e3444f87b606041d286230b1e2adc0e9855d1af5032606b80130986498405d82a50bde00142548545018a113c21f8089010a0f6c13480c103020e9432b865f1af2507406484f30052023c2b1803b0e761ce42c78e151b161d3c2aa8565280a375c0f6816c8ac706046e38daf1b0e13844a7874f0eaa459439c87fd0b16164c01e898b0a12158c37f92e0889f0f6c06081810026130c3a08dc90076163a062c01309860304384941d2741001600980d70986030422780d70026))) (q (q (ReplayFast.packedGroup 6 0xd9c3c382d704b9030e02c8005085e1b543608e7100821b2436a857b012f06e49aa404989d60262000c0010d8251f4002842f00a64ce436a85508003014c020809b2212004c3d380c10be2494c02d80f50dae0124000913b01de0c2418e80970132059409080050bda375c6ee8ddf1bda4edc1218421258609ec061878c813317b42f7946e812f004c04d80f5000203bc184804900a6010488481210f4e03042f8925300c601946fb8e7b1c4639941c38dd3037e031c0a087570e7e5142000c04900a6010404d91090242004c3d380c10be2494c02d806300ce0194002803f0bc6136c27580c51dce37dc73d8e231cca357c210838703ea090c6e98ed5037e037438f8721018e05043ab875d0fbe1dbc39287850892026404b800127ba159c2db88350bea06b41e186bc818f374c2f892531cca0dc49a984091d8d03162f8801324a6136c27580c703ea0312063c7a7000a198436b85ed1bfe37f470a93ff048617fc3f3911b1c1e09ec3c980dd07fa4b0a062c5f10026494c060809b0092136c27587a700ca03d4002842f018e031406e80eb061203245c2963727fe17fc93e40c989d6014c020809b22121b2436a8b3f0b6e2ccc2bb815f0a1a451c1a1923e818f00142f68ddd276e4eac2f9937f1a3d031604d80530082442411581650445030e002803f0bda090c2f987270352347a060c48d2b9101260fd80130136014c02091090be2494c09093ab009203d406080ef09b613ac090806302aa019c3b487630fc61dd406181c50465030e002941b1c2903062f8801324a6026c029804122121e9c032830901861dac06087931bfe51446fe40c38242018c0aa40c180260c2404d80c70f4e17c492980650ed61f343c980c301823964a288e6e818739b4a288e5681830f04201404980261e9c031806501ea398c73c8e1f048607bc02480ef061202ee3c88154809305440318067000a136c2758ed11dca055c21087690fc61122009c105020e59845358e890136004c9d58e8e80270414535966100a601242d381071d12004c0fd81510456001421786d50d82154499c8e010b3e088c50a404983ae07146dc93391c01004e029804101364424002842f0daa1b046f0813b275a1542002c0c1018605e401d80490026001429b853f069612a405d850714d64d2406480d101ae1ddc3bc80c51ade4e646bd40d78182004c002853f0a6e02ec2839349009229ac06181790471034605d8013000a14dc29f82d9069503260608013000a14fc29b80bb0a0e4d240248a6b018605e406880c92842030400980050a7e14dc9a4804914d6030c0bc834b09521d6406281471ae20d9c1b788971ad503260608013000a14fc29b80bb0a0e4d240248a6b018605e41a584a9019103460608013000a14fc29b80bb0a0e4d240248a6b018605e41a584a9262a03266c29421018b45743ac80c48177012400980050a6e14fc1a5865f0ca21354068823501b602ec7768e9302720a6c75340bb81b6012406480bb053e0a7473e40c9802617b423c846f01ae3b843bc80590192436a05dc0bb01a2030ca0580c0817708d406886510026001429b853f0696197c26a80c1018605e401d8049095202ec17c81d7194211e474793871be60a74285804d2291036e3288049046a034400980050a6e14fc1a5865f09aa03040618179007612a42f680db046204e423c8ab70b2a075c843938707b6453a09cc0c30026001429b80c11de604e40eb805108d6065a118c049000a004c32b86610bda17c4145938f155e0cac14441978182030c0bc873b0ece388c6508df68273030c00980050a6e121c0608ef31dce393c18340db800a08d400985370a7e030417c840a81af034406080c302f2004c00285370a7e0be411c40d18092030408381051d1103263ad86510026001429b853f0696197c26a80c1018605e424380470cae17b48438e4f0aaa13d404d91090242050c9c280c1018605e495140c3802600142f680c30b2a421a061c0c10026001429f86510a6e0d2c32f8dc70186135406880bb194236b40b9809d095201246dc81051b9211ac064850b0ffa1df43fd87a9046e07b40fb8d87021603ac9fd830905ae0cf2068c013000a14dc29f834b095203040248db9020a371c0618dc908d6032428587fd0efa1fec3d486510cbe1354119823900d205cc19f8dad061232846d781f10c3a361a064c0490026001429f8db90bda1a7c3188dd2818703040248013000a14fc6dc81050a6e0d2c25485f10a0e4d246b180c91ba64c546de817f04721ddc8ae80c305ae0b6cb088db48193004c002853f0a6e0d2c0688dbd0a2a0322068c46f0092004c002853f1b720a742838d630072030429b934900a2041406d40c98092004c002853f1b72141c6b180c10a6e4d2424380470cc219442f68197217636dc2ff80c91b0e014c8a39343055636d416d8a2c8193004c002853f090e065c02390bb1b6e17fc6b180c10a6e4d240248db9069612a432b86610bda0344a2a831106521d14495878f011a4b0c15582431b69012600980050a6e14fc1a58487008e197c32880d709aa0474ae481391ba608c46e38049053e0a4c6de94231b6d012606081390026001429f80491b7a05fc06b8d6301fe00e424395c91ba60324028846f22d5012606080d70026001429f81391ac603fc01c84870ca214dc1a5865f09aa) (ReplayFast.packedGroup 6 0x3a4a72897b13e2277c11c866f0596118c4f484f129061a0c27d94af0d4a27f41378c6e843f04fc046821f016e050412b95a10462243c2db891084af266c2db89ba84a703a434d832b064a199c1438810846308c411cc63b074108c605b814101d204fc046821f047a089cace867729ca093c34d801f08c620442789483092613eca57832b04de0e3c1ca8331252e08c43cd879f105a213411c85b70dea26f488689be8473268c4cf89a70d0a08e2127c9630b6e2592118c019282606ec84683dd0462093c44e88c8849f16ac2d789c4846319dc11880b929e20b8425e864504aa1fbc4a18941128e212c11cc6210d4908c644888bd118622dc46486e92959065e0cb909e828302dc09f808d008605040b59596828308c409f808d027304e40a04231827e023410f81391395087e97680b6832f00740dd4141932e17044c34139827216dc2da898e827326d42dd8980816f04fc0468043008200dc02280470032504c0a08139032e16fc2de8887131e43742ca852103e6153c2d986eb12f606d4467894b0c6e277c0ce82cb20323cac7cd8ff7204210c421980b7016605f409e8253049e21d20dcc5dd203d065e09f808d282600640a08139121216ec46e81b9032e236a0f9c043008e16542a541b9a1ba23dc48186fd0086011c2ca852111fa153c2bb86eb0882236447995fd07c61fe48c541ad8cda445209cc1390b7e16e44da4141939623ac2e285c7132e05044c341ab86b20ed494b4141939643744de868b0de623ac4e289c10dbe065c4a883ff02ce444c49e887906b2050494b4197836a44e20b3c3ff06a60f8cac24141904646fc4dd413f80a601640a0813f1326059c852413f8282015c0298055027e065c484416780ae014c333865b065d050602b805300aa0504b198167032f0c941cc8415044d059e0b388e70b82237a0b3c5c50b8e26120afc5bb11dd050602c805700a61a6ca41832e827f16f44e74139921223ac2db88e281b7044406d40ef907608da071c47d251903760d88365246d036e23f84eb0a2d035e34f847923690346041808726be42aa063c52f0a821b6a061ca690186031652e85b714bd030e9768a0d0b7e297a060c701076102663ff858a80b700142178e5a80931584093820726b5005e9e2800480271594995400180ce001407f80f9002600049d08d6101821e9c6c28d6d009235ec21085ff002e359402d8d67024e07bc04c844d0eda4d9204cc0490ad235ea02dc005009235ec2108a511ac607ec2b4943f0e85005e07f800100264e840608d8501f235843d38d6d009235ec2ff805b00a64f3400b405b800a17b4022805b13a1005e00080ff002603e46b087a71ada4e840608d85009235ec2ff86610dae17b46b380171aea0f6413d83c11aed016e2f98d6a802f005c0218387000203fc00980f91ac21e9c6b693a1018236140248d7b0bfe00141788d6b0be6359c33086d70bda35dc88d81f304f62d2c0718e1317fd005e07f80011ace004c07c8d610f4e35b49d080c11b0a01246bd85ff00a600142f6809905e235ac2f9801713a244246bb81f302ca2d2a00bc00101fe004c07c8d610f4e35b46b58243000a4e840608d851ac604940df80491af617fc210805b00ce00fc0478d7703e6005c39587e90ee24ffc22685b5035502666b38d63037e1e9c6b680c11b0a198436b8d7507b2030c6bb85ed078207cc13d8a0d0bfe039404c8d7a81871e9c6b680c11b0a014c2f68d77078207cc44d827b141a44242ff8167149e35ea000c013020e17c4020925300021c24b328e5f00a6026c3d38eb91cea030c0638e17018a0e1c6e48ecb06e207cc42d40c78be2494c72f93391b924f0416b948a818b0004009813f0e11030e08380010be2004c9298e5f0e121e9c73a824300a6010404d910902425994031806501ea1dfc3c2875d01864afc6f740c39d7201046508387274637241b88140812f1e043d883aa800317c4009925301f2001406080011b5636442f980c31b42031c04b8da501a2015c6ce80d719420e3c6c58d97018a07cc3808ce9169e111c0b58d0681af36746d28da10456001436486d51b1215f42b292a903f2361c5999339043d034607c8001012e030c6d08005002603046d585f124a636442f98d930bfe105c062cda51b5617b46cb87011a79025e07c8001018636840028013018236ac2f892531b2217cc02080f50bda122c06880c51b2617fc4e9809681a3122c00280f90002030c6d08421002603046d585f124a636442f9804100ce03d402a818b011a0a8c6c985ff01921f6c21b40c9848601949f240c7800a03e400080c31b42108400980c11b5617c49298d910be6010403380f509b6031c02a80c90916062c046843705461f4c6c987df27fd032602080010be2004c92980f91b22030c063805509b6368400280c11b56019c07a842f0daa1b0428880c91b260a8c046818509ee361a064c005084217cc06493fe818f136c07c8da10a2203e46c480050842004c0608dab0be6019c0638da50aca1124064c7e10f8a10da063c0f9000a004c03280f5018a364c9ff85ff0fce1e4c92f40c580ae025a061c01301ea1b2436a8a4f08fe030c06285cd0af5031607a80f90026000400280c11b5617c49298d910be6293c23f80c309921554031806700ca10bc36a86c11c9e36942a7858b030a04a40a788072952)) (q (ReplayFast.packedGroup 6 0x748f346e9803a496a367c01d23511af600e917e8d4b007489a4695803a21ca33bc01d222d128600e84a08a4b0074292465b803a42ea326c01d216500d600e8034811b007404646438e2606da320c5c1065915fe00e857e8c7f007424590a88c7705d40aa40118bee1484008463787de478a31ac66f0c85130e34484c28c4f1c2c40946238dbe580230fc66b2a0d1876387952088ff11fc00245ff8e2647ca2fac6e72c5d143e24f850e8bc716acae845938dbe52b2194c111065101e625380788a4f0a34a2843758a4e0dd22bec6851a8d159e07b95d68a530d8429445638dd647ea28ac6eb23dd141e37592fc870b1bac1c244f784324c62264c6eb2389130e33892f0897b0a549f644b18dc65422255c6e12a1511fe09d94b088c71b8497c444f8dc24b82223c6ed211100560bb8014887f19bca3a4433803a123c158915a882b50248b1877a817b0e0cae9401f85364d1a008c21725a5001e25a800b0e8a02f40038011003d102e204860b2359102637590d885e70bcca4543db87e20fb452c43cb87d245321e2c72f0f7a0d4c96a864107890f0e0cd95e88763432c06343af83e23d8a1d1c5af22b10e2e0c0817f0e0d0e26286918309e25294956437d8dd60e221a5c35906950db600e895286971bf49164037806e2af469b85ab198d00de01b85af0b522a7a1a0c42108d210da19fc03902061cda194c4eb01d90c36074869b238d0be637686f31a55093e2e085c7166107ce1478477030606ae084858e80ff19c415b833305c501f60168031037501ee0bb815680f30b4407380ac808f1f043e1873110e2169431f871a808b0b3c1934041803a01548bb403794ee16b4657401f807e12d423891ca803b06ac00e801f131e007403d807900fa01fc4e585b50b7a26d49768908803f007400f8935006e257415f8a03061a0f8c1a989f10cda233c17c92d4806f00744f88041003a007c49a8331066600dc48d4041803a280c00f8935061a01ec03c8041008e01f403f804512f6143412784d11236169c1f682b7241e46844f04045803a27c4186804525fe00744f88a030cda1c2c00f89350d120c3403c8041008e01f41a7891b07da0adc8478e7f20c23cfc194886c808b0074501801f126a0fd448d81f3119d00de0208045006d0cf633694b2861b00744a543078a36169217cc86521460f2c0d189ca85e3074c0df8f1c859319ac34a42578e1e193200ec01d13da095c00f807900fa0b24198834f13f2277400e879707fa4bfc4ad42c9803a27b412b82f106662464a7d83f512b60b244fc42f1803a27b412b89f90dda0bc4420907d225655d41fe82f9060d0bc6186801d13da095c34982f10d450c3600e89ed0cde19c44bb891929f6093c164895a85f316dc4e242e18dd64262165c35324ed0b2637683dd04ae007493b835307ee252212bc01f003a24c2127c041008a0b241fa931c83e7423c09cd4b52b11010e1fe834a806f0fd417e401d806e010c17c801d0b66093a021c01d006e16cc29c897305c225a201bc01d03e60104023824f2c5204e200ec33d003a00dc36e95812c3e095a01bc01d067a00dc2db80432b02095e2d788aa80871b944dd403785f2265cb0f86df134d007619e886520fa007436e86a90dce0be487c825707fa0c344a680431275007600e82cb05f200dc4d3830d8b6e06ac49e4257803e248c2db8928806f219483e886b104621b44199181067a19b4342870d003e00dc376912b04ae189496f93030d461a8438284330956060c281954d061a21f4aa942cb90ca41f4436883323020cf433686850e1a007c375891d127e251c31292df22561a8c35084ab061a553200ec33f092e0074432907d10da20cc19e866d0d0a1c3400f807b00f201f403f888f1162230caa6862522560c34351401d8b6e0db4361801f0b7e007449188d70b2a212200ec33d10ca16fc2db85bb06da1b1436186bf214621b4417879d068256241be8595003a212446d401d8b2a0b2cac985770882007447e88f32bfa23da1bec94d23e2243a1b6c865214621b43ce833d003e0be419f85b712460d044a692ff114a5624487433f90ca428c436879d067a007c494834112a24bfc455958912210cf619f89430dce007c4968693067a19e438689d5117a26fc1f78497231e19d44ab92ff12250cfe37582f9134616dc4df433d83560cf44b889431226275433985e5067d0d2e15f9620867b06ac19e434387ce1c8a19ec343003e24b419e8b5d231a2194376895720fa55d447c89bf003a16dc4d143438dbe1b9c4a3434187fa20fa19fc01f125a1a4c3868041008e4bfc33f8957057e0ff441f83e3227e1efc2d388350926135a19ec01f125a01148c6908f12ae583c4a140438086011437583f321310ca62588834863b1a143514307935e256c893890285f3010c02385210b2a153a178c9dd0c4a27b2170c6e10086011c2a585a712ca25dc2db86730e2a258c2dd886d0a42257c417854f2b261afc4b695ff0aed0b6612a95ca8597007446e42a5859e44e41ae90dd050e1beca57885c85131b7c1b8836f2381007e03d807900fa01fc00f42698bca459a129cfa71e6e071c7f742398cda1c6a118c2071eb9087e35f86cb0aa1065e7d495251fe105067838fa103823e4209fc17f1f6902de3708856803f0064a09813f011a02dc0a080e9043e065c00f82530662) (q (ReplayFast.packedGroup 6 0x7d40fd8fce9257312465c44e589ca41da48dc92b20a2246c7d544e589ca3e0a4a8c951038206fc782492f925e3e544af8fec925f24bc4af81c11e1524be4978fa485e30bc4870495daca64722423c847032e07140ed8efe92af07840f18f208607071c0e581c91e9103ee33f8302801f03ec007494b92ba16bc4ae85ab168d22de496894b208115060e181bf1f810ebe2a0887e84930ab41244197916e065a0a8c95702a20ebc8c949658cce13ba4a6c4590e61003e0ba800e925b25344968f49038240324b1c1d103ca3c6a4a6c1c303ba25324aecb1d0b5a2c52495c92b1f8e074c7a8491d923a25740ed81d71e05254e2099224929f253c4b18f9a85e3254c17881c11e05258e0e98f2a92bf06fc0e98f24925324a47ac495d9e86074c7d944cf8ca2197c26748bda63e0f5445e495b870e418a4acd31f0069255e0a88fce916f211c7cc81c11e1d1eee19d8daa82831eec0a088b72a723e2a4a9c2f11f19254678f81d31f1d253e0df81c11e2124b60ed81c51e4121fe063837912590ac6158887e929b0764794494b9e7207347f849499e32074c7c441af835e434a4a3cabd14ca0f8c52a49459e6a078482549439faa41141028ff092833c2c0ed8fc4923b40d448e8f9c860b19443308304927f19443308302825f06440979299018d24f67dd81bf201124ee3279564927318943108cb4926b3eac79d81c71fe524c69bd8aa8925f071c79a492d832246da26ac67f09a924ae0eb81db1e2124a60e981d71df9248e1ac837c923b0784796491b83c23cea48cc66b0dc24b7498149178d0a58e248ac36f119d244e33686712b6d2446336930911ed243e6338d511a7d23de373961290ab23dc42a4427885e001421391d6920719dc27748f7820a23da42ac8f70212040479a414d829a4bec42a47ef92062d3c3108b4a84631fbc11849038c4a578a47ec2950536409a47cc297053e414a214c0e3084a10a245ac0570546023209fc89b027d22ce238843690ff014c43f47ef916622d40fe81f91eb5009e2a887ef004e023247bc8f701fe041c7a048f79e5a040c81948f38cee429207bc8f301ee040c07e8ef681ef3cd407b8f7491e703fc08380f91df516c62cf85b091d7014c085808c8033121400c48e38cda1b7cb2b4019822e006246ed18b0dca49aa46dc6992a39236636f877c91af016423e808c885710ac2a840cb809a3b6a00cc01901950e1e0938386919f05ec9628146919310341ce47438e86491ca2f48c58da61b1c1ce48c38ec64ea2460c3b90e91134e328865f09a522fe14b93e10f5e1ec43b187812786055245ed20d006922ee310876c8f7705040ec87ba917302e491a48b7839207347804141a30e050245acfcd1fd207dc7b5400f8622003a459c1f5046322cc105823091673d941088fc8800f11c400346118c224922458c6212615184622a8285011a1844159839a86db1bac2f686fb2535064e0c9811b06d922ae3108558915316b42d48a7086870aec1a148a58cf6588a44ec12b24851d6e029875a913705f40c081831f3d13ce32f865709e5225e014816501d502a605180a9065522560bd836f2c591f063e094bc898f131ca21802d26ad132e265928891231c2c62b4087810e55f2447cf931fd2074c791415182a2464c0f781f71ed9221e0d18b0a910b54045884883a022404c25a8f229103071c0e08fa290ff043c046487d80aa015c1cc4229a62e08a4111810d01190a9e02b82a70119007e0bf801e90eb144c288808c90e74ff42df85c714f921762db85bb14f521264248f332076077c7d1484990ba0754424487187ca0aec33e825690d30f84165485590aa2ed242ed61d1f71215642a8ba890b743141be48558b7e16dc42a8acc90af0afc1fe83c890ab4bb45ce484d8c32489a2acc6f1105a208c91186010ab21c0a1eac36503620f52425c6e1103a208c2fc870504960e941c248499f460764784483b8e1e439a413c2b72a1d204e9888436865f1a64167828722720a94a6480a3065d200e23984368ffb20443338677050252ba3fdc35304d11e6e143879a8fdf569c2a647e38d161a1490947e18dfa1bec84347d186fe4cc23e7c12522dd1f3601c8101225d1f0e026949908da46923e0c34b266112be3378833095e20d21e2c3e307891efe0c1829b2b591ede937887a8f0b1bb437a86f30f091e9614f95f281af0d641c240bb853a035a007c28f25621d3c069800d001e02ea3cfc0f72a2e159a3cdc69724c61164074832f05a20b34398803502ca48ca3c8c1a31a610f1e35d83c68f0b2d5c8938d0c8f07060c9f543cb834616b41e5477d892e587c2d490e28ef71894676477182c208ec07287308edf4d64398476d866653723b3c70f2b890dde373837685cb19c4172475f8cf21d7a28bc4850a2d17ee2fd89d88ebf00e401f84970b5212fa1e1c3e907850dde01e803b07c60dda2fdc9f70ce617ec40e886b231627dc33985fb104e1e7c40e886b0ebe245c97f895907d223023afc9f7007200f484789450ebe0ba41f888c08ebf0aec15b8959241224ba2fdc03d007e1b942fd42e5807200f41724387840a05d431d93db216d007600e83868eb700748a34755803a4f323a8c01d2c191d2600e8d568c7b007431e4747803a47fa3a0c01d2b491cee00e95828e6300749404723803a54ca390c01d22a91c2600e90a68dff) (ReplayFast.packedGroup 6 0x18842d6961311c655b42c9886d10d60a3c4178833104618040d5d5b9035654524c6c66d0dbe1884b09877b90da20cc41786f30c02137cadc462799f216ec66844459a8e1dec6a382c91ac6189c1f48445131a1fe633685b50ff234e24c6c5b51a5d111633689170e1633bc4c8898d19e61bdc36f862111c61c5c436886b105e20cc41185592a32180435084452a29351e8a282c91abe35441f485b70c3b170437a8ce1189e3372164c2c9233a351c68b8d1d18ee3364680866d0d0e0fa42d681a30932346c91d886d10ca20cc40585a50d6e187441a955117e1139e34384fd0c3e10fc1a084e69a8f45146a38d7199f635be2dd8cd29a8f351c630cc6b0b7631826a3c66d07d2010c5f082870df608f4ab58d4697c32f842dd8be69adb316c47b8b5c9ad718946934d6790ca202c435870b0a3616b4a814d658bea306269fd59b08390b2616491450ef733d42da8d3a84d3208c371866b0c4a55cc13442c9859234fc3138d3f0ef6358e67885b51a691dee1f485fd0cda1dec2da8d390df60d64ab586f10dbe54bc38b886d10d620cc6938625109635863b683f717651dee33683e9047a33cc67286fb2ad61bc436f851b03461df41438717194615f4436886b0b6620cc411877b0f4534fe6a88d3f1abf16dc6abc5c119bd34fe1f4866d008616dc2e08c5517c531a62e9892e859334fc164862798d216d464142c99a7e08f46a383e90592146c2d681a30b6a011c616955717c90b266228d3519ca349c69c8bfd0afa189446e82bf296e0b24488842f0c4e2ecc65984fb092616ccaf64d3f9a7e35462db85c118c534fe11e8d3e98770fa461d4d3f8b6e34fc6a3d4bb0742553ca6089dd005a01f44fc83f9266242ac0a04d3f87d21bd469e8c3b90d2010c3398c3a9a7b17045f14d3187de20ee1f48c188ff356543fc93f48c97125c41d43c7878e192a686c62107e233ae19988e28dff477c37f851499d31c9c3e34cbf997e164a663d519197f0c3ca76485787fa215a65cd1010fda21b411c4cb58c4a489a650d085082243d2637c79b0ff9319e1a986e3101d3196312884a901f1c444074c578a365632623c6f5231621b4435882f1046311a62ac6fb050e55aa623c61b188e57f2628c62111c51116381828f03060d4c2229334989f1b7cb09886d10d620bc4118c488357060c23681aa9893188441e8c478aba1c0a455c353115522463738890973b10bc46e47238e4625124a8c9511739309e36f8bb98a361df25dacbb5038607247d54bb59f3607547f94541a01e15048214ba9a09640740e08f4c911f246c34f891c9103223c4408f33037e3c225cecf9f1e5e071c7f24857aa8e422c42b476fa99e1dba5cad0051f72071c7a3442b9612421c2154b87a2360fe25b8ca6b1fd2084c7e44acd968e2c1c1f18af689a7001421784d295633534b0d4aaf858a4d12554c65b28b129f6902847d0a9529de24482a694e30ca4016944694d7081c1068fd294c73c9c80582dd1ff9295e29292010069132631284c894a73cc40e78fe684c30ed413080d6949f021c20e4a4787d2010a520c6e706a61cca51fd287211906be07f81ae8a931b2c2a44a3d87fa435a1efca6714ae0f7c5194a2f8cda19c45194a07914a28a2501cac107b628d24fecbb914a62ae41f18a6293f30214a6f49dd850e0e624edc9dd13b527de1da841c9187230c3ba43bba7a2100498243b987760ee404649f187e22dc24f6c3e707da291a4f4c9e9161e10045ec49e987fe57ea3fdc7110ff523f617888fd053625423a8c6610dae1d4488d40a1a7f60334a5480a109e9277e72481c11b0525264a48fd4925324a47bb49dd93be0ffc4ee44b9800a12e42598d7c93cf19ec15d873293cb279481a81011e71279608280ff1e85278e029805909e12786142803493bf2c2c1fe8ae68edf1dbc1ce49dd88022f524edcc8d16c20fec60749b5936a53ba4ecc66d28e608e24ebc20b1ee52756adf8b62937f26fc6fd820d1c71274e098924293a31cc41ce49cf8dbe43fa003c103000d105608384148c83136c32040b78dde02da43fc6c510fd04fe0bc813e91bb19cc46e476d8ce21db2127c5bb049d0a36146925e837b08740de48f9853623e24e5c28d29351d56029875486eb12941ba44958cde12521d6d5f9075927161ff95e48177042405d41678dce059a4e0c055242d1cee34196348df31be439d49bf83ea080470849779ba225dc72449bd83fe08047bf49bba0ae0a5482e49b583f607fc7b149af83fe3db24d3d4f72061268e11394cf026200d24cfcf1503c23e124cdcef703c23d4a4cbc49f29c213ba43fc6d30dae21fa49cc4790c5d17e697185f891fb23f481282972059217649c885d14fa17045454939952e2a8c2da8a88925724e44954993a99a264c2dd85b719a9264e67085c119f9263e87c90fb0639262ea0e962727f525b64b6901c8c9f193c32a8326930f2e1c1998bdc93031cc4a9a497b82f2050a4bbc1d7037e38824b9cdbb1b961a7c6ea41dd92e6070c0ee8e2092e73b0c0e28e0c92e304ac98d835b037525b67ff869f2045211e7df8fb706d63eba0cbc197108e25b478d81e11f1525b60e781cb1e01251684986ff220d25064a089451f4925064a081d303ae3d324b4ce411c5a1a7c726496787aa4cbc0a7495f9eb23bf40e38f6c92af072c4ab43d7a13a47941eb49439286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24742a584fb130e264c21787530b5e10fc66d443988a21b742d385d30a86047c21c445197622fec6718443196110e6489857d04de467438c886d106610e427f8593132510e613f808d08a21244216861709261a8c350898709fa30945f18cdb0cea2e4a213c5d90b36173c4a0811f054e223a10fc525006a1c4c84986fb0d3a087c2a78439084d192699890b9010254fa10fc59b0b9e4c6c213821e8c0326142dd89b88b57346c2dd8cd48a1f316c3738d5a89ff33742e08d2e894f040ca6d44639016428c43042e78ce20ccc15b82e6888b189448c444389fa209a05bc6ab0889011e02380b7192631d42db8c808593073c80240b78592011c05b43c9a55a1344843918286e753ac8c1850f01c90bd66ad8d550c423562176c3e107ca2dea05bc0b7047a06aeace9569299e576403e81310cee1e6c40840b783560bd42d9850d047a17842c18373016e30542db8bee816f0f246ad8d551a960bb434780b7085e11044cb43c98346466c1fe954710f221dc41187bd147a1abc1e48703121e350a1e4c5b71a310dce69d8bfb1a6e349469983fd24ad0bd60d586972306143ca75850d13c60392176cd1d1ab6352c6ac86f108c5039622a83b901c906ae27f82bf094e08f40d5837303460bb46ac8d1d1aaa332c344866f0a36179c2d5864a85db302c8cd83fd03460afc22190f7076a21dc40687bd0f2228f41e486bb07ba563420e80d719862e3417682f5245632ea1b9cd3b1a6634b417c8cb106e60ff4337862106ce0ed44c78331066634fa253c4a709ff30545f785b717f5129e0d587fb06e6110c0d18d1d19963174378851b18ae593463344438dda21a41e5c5b7186d0dce69d8cff18861bd443441ab9a32356c2db8d3682971b7c3814047808e0b240a58c8d19221b7c3368c830b5a1c54436882f18ee146c37881ab04f61a0c310956d0aba18020d5c6df0cda320c2d6871510da4604435870b0ff6307c1348c868297052c0d541ad8df61ae20d5cc710b6e31f20a5c685035609ec324814b179e31cc63586df0c4216b40d6844321fd052e11e94cf06e60f741f883cb094e1b7cac085b71aca0e8c2d38b7f076a48941308c5f0a0e10740a5850d0cfe494ca6244a798fe16b48f68c8487971bcc436886b105e208c2db8c7f0dbe31221b9c6f3189e16dc63f41ab8ff606ac6398c170dda0fbc47b886b10460f2c3128c6c83571fec37a85b718fe34c460c81ab10d6208c1b983cb8dbe1a1438283a5094d0dce3128c78835708e48c585ad18f1011e1648373047a0fa432481ab008e346c68b8d1117e2340436f86830c420afc2d688e30796110e1878592808f0fa40238d4f16ba34d437b86df0b5a146c0d1923b0efa21ac66288230a1a16cc6a285e12cba4762023c3e9008e30346098bfd0d061bdc31086df0b5a584cab6886d0aba576a023c66d07d20afc3448443008e1b7c378961310da21ac432882f1066208c40590a3112213fc4308cc70c5733042d9862b1a81224669786211ac24472023c689057e0fa469c8d530b5a146c0d184ff0dee08e4023955510da1abc4178d490c325772221c689057e19b41f4870b08861b7c378961310da21ac43288331046202c85188911ace21841a98c2118a622ae2d986210f45224669788ab1889110e1f48d6d18b634e443283530346428caaa41ab8fc622440d58beb19f6110c5ae41ab87d219b40218bed124224945f48be716d61b7c31085ad10da21ac47185932ada20bc4198823051e06ac41e489187d216dc4488b5d1a521b7c6238d20912319b4021860e8c9308f4a67959d2ad201f409887fc8c1f1bd45fa8c4f17f10dce1b987fb0df61ae41f486491a2e2fc43078c388c931fec3248b5d1a6a31643b7c6df0de216b41a98d67191519263fd86fb0d720fa43248c1317922ff436f86f106a6359c47b46498cda1fec11e83e90d12183c62d91db188a1b7c378923b0a36068c436886b0efa20cc4118c210b663134315c6250f45183e34482bf0cda1a5c11e94cf0dce0d4c3998199044a088c06f84a707720e3c22a926286e71fec37d86b90c1e0dcc5f58b5d18661bb443443738ff61bec35c83e90cda1a140218bed12422dac4928bc317ce1b7c376886b06a6068c3d588230e66192415d82c30582224428e851f0e4a1dfc25383a50e0a0dcc312862b04b1129e37d823d299e236c25284a70ede26040b282850ced236e34b823d299e1dc407294eb11b51dc634b952d09de185c27d891081cb037c07286fb08b211543b8898104fe023246dc7fb0d2e08f411d822509ea13e403e90b90bb2174c53e47fb8df608f4a6783592ad6519c0b0828504fe236a307c6f50df61ae430785b718762fda307c6f50df61ae434b823d299e0fa433680430b6e2f145b58bf90dce21ac41187fb0aae1c1c38183a50c2e503c307828504fe11643b8876f11b721d40b2880f8cee1d1a3fdcbc50ff62fca35cc8db0f3513fe1f485ad0a36068c02383c8888b1adc35886b9101e1692221c6df057e0ff41e542c9859211146308d171a3a31dc4d989b719b2344448b83e91a36179c385866d0dbe1884377961311c621b4435882f1066208ca8c86010d425454381828f088613fc26e81830e6e20d43c982bf058209c2630d145088a0b2463086271ae20fa44c8898d8d1616ec4c68cfc932319b4379868b19aa260c4bf8ccd0dbe) (ReplayFast.packedGroup 6 0x353c6a98bb70cda1a2437895870c550dce3858d011a6a34e46978c4517fa1b7c341862107de17d4471886b066615645d9835123e10c3636f923b0e2e16b433d8bac850b1b7c3738c34850708a411e94cf06ba1bec0b281610dda03945f88439174d09fe1c584db1a3633f45f68c35134a26a45d186850b5a1b9c2fa833321fe2764436861708f21e74ac4845102de0392114c23d299e0374074830d224a0a0c0d989a308b223ca06fc66d004a011c97f83730dbe1bc406f85ad0e2a06c6435882302cb08f4a67869706ba1bec0b080e50c2e1c141d2839b073a09fc142860b02ca21d448140df888619b436f871710d6208c43688330de208f4a67869706ba1bec0b080e50c2e1c1406f83a517fa0e6c1ce95b9050a182c0b284fb1205037e11e94cf06ba1bec0b080e50c2e19b436f871710da20cc344876d01be2eca072c6fb223e54b4a0783cf08aa09fc0d881650451037e11e94cf16ee101c88382250cce037c0728770880f0d7437d8161223e19b436f871710d6208c43688330de208f4a67869703620f3c30b88e32b721c143d1833109f60e942d994c32b760e6c308880e879f1beca96940f08b227821b9c69709b60dcc1e78406883f1ca49c844078b6e304a1e7c5ad077a07b42db86890df619b462d850f177e0fbc2fa8829056e0ccc4ec886d080e43fc3ce87cb08f25624af8957086e708f4a67869717f231042fa886d0f3a4bfc5d7958906e632ba1c5c3ef07e22dd216ad08f11ee2eb210fd24f247648c45c540b381661c9209ccc69032d0096023823d25fe009416a932f033204e410f838b07e20f3c2dd85b5174d0f3e1f883cf0c39087e8ef82b5043e0e2e1c585b50c690e2e2138cd6843f087c1c585bb29950e2e66985b719e1087e2d69209233a15f4336823910ca202c10f84992b1e20da10fc5ad047221ac411886d106619b4904857d043e16dc4c986df083d087e6798b9917ca188c67641398272087c24983f1176617045cd4139a4120e2c09c8493a28a34ea21cc6170ed90e2e21c8cfa827315f409c838b0b822e6c67e8be70666238c3128cf6871734e45d98bfd066635ac471413999c22e4c5f183330272238a16ac047004a4bfc11e82d50716124c2d585b50c4d180662e83eb178116ae61583eb172d124e1f883ef16fa16ec5b9438b808e08f497f802505aa0e2c31a86370b5a08f424985bb047221b48c08d1b1872153e5d38cb51a1113fe74684111d7d124e2d6823910d6208c43688330cda308c66c8cd50dce1a1420fc6ed083d114611c886d0f3a0ccc173807f13b202d412894da883f16cc3d18625199d0e2e8ce8493071616dc20f438b8b5a146c11c85b510da21ac8c085b7185a33cc378838a85ab0b542218bb107d6310a221c3f107de2dda16ac2d5185e33fc6668d01173633ec47b898d0cda1a1c4368cf9106611442218be088a352dc67b42d588720b5469d8ce51a7231145d987f90cda1a1c47b84ff10da20cc6b5876d08862ff216ac5c105a9110e167913c85ab1a1437a8ce319c230945c9867b0dbe23dc436886b1066208c2d987a30273189466d4025808e4bfc09c9209265e066401285ab0c6e192430e85bb1a3a0fc45d3402585aa0092213c5b719e90f3e2db8b9885ab16dc2da8cf50cea33ca012c025043e170469d83f11765087e67183f11725009621c844308a234f42e08913004a325c5c9871b296a561a09cc04725fe08f410f82d5027235340a08967031e293a09cd2ff07ba04e42d583cf1a3a336468b8c3919562e9c2d6910511ed0f3e2d58d6f2272192209cc41107ba04e42db83cf083f16d467843cf8b6a244c28d919d19ea00946798c2d0e361bc4436886b23020e2e1348cec827310e41e7854f2bc204e210fc04725fe07b40cc81b10366087c98f84270b56180401a841f0716187431383f10b762e9a313cc3707d62e9230eccd707e22e422d5ccff17360fc430e44278332109c97f85ab0c4e34ec1ed8bb28c4f45142e083ef184916ae97f84390b56153e69d8ce51966153c5d945aba10a04e21e8c6990655087e02383d108220f7497f819903da087c34e861d071616ac28e86ab1ade192496886268d57347446c8caa8c4f45142dd89910c4d1a762138439079e4b4409c844397fa33946598443176504e62288d3d0b82244c0128c97184a2e4c09c871a843f011c11e94cf07ba4bfc0d981b1033207b401a841f043e0e2e30e85ab071618de6b78d168717244c1c58635a28a34721c5c5ad0e3621b43f6838b19b232ac8808ba6871716b438d886b104621b441987ed0dbe1a142dd86ed184632544c1897f17221df405c86b70a3e18dc3b38635071608dc15c82bd2acd1926489864919ae2fbc6548443174919262d6871b10da1e743248bf11956561c5d346498b762f8464a95871721187667f8ccd1736329467d854f8b5e32e210fc411043e153c0cc8427892616d421386750dce30a22a7c43907a20f7496783cf89fe0f3c8af8d3a879f18743fc8ce4843f06cc11e94cf0ea20f4497f81b1033219241e7854f043d19d636f84268c971b7c287454f8dba109c249c5b70b6a33d2213c51b0b6a16dc3be8ca2879f08f432481b3299e14940d880350ea20f441e7840d08220f7497f94c3043e1afc1ce839b02c2087421384399aae34d2213c6dd0afa244c21384510e2e21b43f684390bc2)) (q (ReplayFast.packedGroup 6 0x7660ec8e448f97060c0c08e2e8f3742d473e4493a72e001401f80010926163c3a78ee9281236923cccb210b762cc23c8ce4502ee376a0eccd7f03b23af21b9d3b906e635a40e68df883bb07747248dfb03a238d23b8d0cd01ae0e6437d95428ea73d4c0ef8ef68ea306dc94390d08e370f941f88b0e8c6b1b2431a40c19d323b540609057137623e482f454d836e065a292c5250a990f5e08983d68e330fac57f47158d9a21fa37bcfd31e2e07047e646e986ba1bf446446b9a72635a471981df1b651aae1f783f11585188e56f8b2d16522cac563862316491426235844b23ba14222d5c9290b56266a34ec1a316190b5616a8f7081e703ccae680f08c031804827468f87de0fa457741d592ae3c1c0e78f9083932c0c1fe8ade83871a3c0e481c303aa3e32347d02f1f6206fc7fd467585360a5482a46378c6e2c32324ce451c3607046bf463783462d12315cb5d0a1e2cdc3158b5e8c6b1b5c464462b95f62c2c3b78b428c4f2abc991461d8b5a4032308c8bd036600d2307c6fd13a10f2e99886fd2245094e1e582528c17253c49a431b8d260c6a300c1c11e9d0bd629082f4837725640dd45fb8c1646422fcc541240516ae0ed81d71de916468329003039a3d12077c10501dd115622a8e2c8afb15e402c86e88abf1344a70898b29d5150635f86c30af50a167a482852019143e976802489cb22dc496896314a5138e82281c11e95130e27284df09c63e0221cc7010b21107e21c841f20f211d483844a58a42517489144998c164f1a1e5c3cb1e1a07047cb43cb83a606fc79341c983923f8a1adc35b0795124e8b287390b16013c0258f7888ab380c0df8dba889338640df8dca887311dc21c413f827e226c224438b871640fa114c03b007a3eb20d6c1ad02ca08a21e7c6fd079d11468938024889340dc0bd817f1f4d10e6238847920e9107e239847b20e50f6e81d9005037e3ee21e7c16b24b243c21e5c93d20790e2e7de900a86e74ee471941c983923e721adc35b038607547ca435b9fda07247d2430d976a150217cc6210c4a2ffa17ad3310a7615ea176c4770b1d0b567aa81bf1ed10b4e98f95d8850b071c7df42838aae157a13fcb9b0172329211dc33313b108a61f489f083630e2c31341ad82ca0bb460e416587d60f841f78b8282c318041ed83ef16f903960df8f5881bf19ac2fc40dd81ba037c0ed81c51e39037e7ff81c11e8503767f19035039e3cb2058d0390162076c0e28f1e81633f940e78f2e804b011c0588024816b02e424b84c281630d6c11e91df07e647c416983b52c1e461420e4025804a011c058919d01ca4bfc65080dd1816037c0b283cb1816466c26d85b7136226b468c8bef0c4e2e9468786e30ce20adc19985e70c420c7497a884510860e9c1d4882d10461e6441c883d0e060b9c24d846d089202d4a2240df99fe34cc69b8c4317f634b45d886e30c420fac3b680df108a1aec2ac40dd82c203740b2c5b71a2903761e58ca125fe16dc68c8bef174a1bb406e416199424bfc67f8d331a6e310c5fd8bb10dea037637180dc81bf0ccc34486710dc61bc497a86a3108a210c06f94fe81cb31746ad86e31a3a1bc469d851b233a35646508c150d124bfc3008bc10ce20ccc06e82f51aaa1a8c97a85e71086210439e80df8f320da403f40dd86ba08f4a6786fb02ca058442f80e5106610e2058c047004a07b405892ff01be2d745bc86df0dda0c34435882302ca03740d685b7079e30ca0d6cc3f05aa0dca06fc047004a4bfc05881ed01be0a141c5961310da21ac4198823036206b406e83cf186a2dd45e18c310c421db20d6d2ff07160a14b09886b104621b4419823d299e06b4141827e83634bfc1c5828519fa30bc376816501ba0b545f340df808e009405892ff0dea037c2db844301ba06c417c8c4081bb08f4a6780dc83630b5430740b1808e009411e94cf06ba4bfc05881ad0df60584072861703622fc468b8d1b07162e9c3448cea8363011c97f802501be2d745bc86df0de206c418640b1808e08f4a6780b101bb037407490f50d361ff41a3823b094a21d427a40df804a011c11480de880f58648e643cf8b5a1f8c1de83ef0dce322c2db886d10d62194419882320fa4bfc3c290f7079e100c5f5892117d224945f6878b0cda164cab686212a2a53b41478911075252aa1e7c5ad191621b48c083cf16ba342c5d095611a090f3e2d68c8b10da20cc33683cf197e2e7ca5b8d02879f2e8ca5b8d0685f3313c61e42d585f20b54436883323020f3c203841f175a5584690441f8c42313c3b68b9a880f2d745d794b71a450f3e6948bab296e347a1b9cbf70c1e2f9a058c047047a0dcc97f80b11792316c6298c5916fa1a3c68640b18b5a322c43688330162345c5f88d1b1a222e9c33688ba816316b4645886d106620bc43586e707de1c2c28d80b11826303c4998c0d126e488c336951929da1a0c310956d06aa0a3c13889110b0e5562058c51b0b5a322c435882310da20cc3ce91810dce1c2c26d83cf29fe0d5c1aa80b1080e107c213cbbb2ac2351220fc68f0dee19b445544078d1e179c5c48407198a2eec15b8766880f1a3c2f38833105e5464a76830b06661d9c5c740b18d1e16b4645886d10661e7443283ef0e162d742fd89ff177e19b415b83332b0e0b9c3b6946b0d4e02c408184790936107a1e7c6e707de) (ReplayFast.packedGroup 6 0x202c83e8431044a16dc87c8b1306e61df420a81990972427457a8ac92b1244e457043738b6e1b7cac085bb16421a1443688330f3a19b435b851f0a3a1d9c15a854f160a0fa4021887115c22b2434d913d068a0c9c1b98b348a9f239447083bd09722bd497f8ac92b120af415c8ce9080510c640585090dbe2cf458f851b18ae1df45888199097242745808ad72b1210c2284cb6509bf16dc59c44d3833a134c36f958110ca21bc40590a30ee616fc2dc8cab09be06dc63b83e909f30f1c279c2011fd647e47f644df8dbe56044369181097230e497f854e89a716fc2dc8d1a87670ecc5b344cf996613f467244c3963e16f465144b980360fcc3a8932e8967067444244a5a5da2a4224ac1ab1471124e2488a970b722a8a248c5bf0b8a2a2a23fcaa10b6e2a52232ca15142616dc5104435962a54445914431a2722bb220acb13160a5634598440b8b7e567a1d9cb470b6e2cea1cfc6832af50dce137859286870fdc912433b98260fec64842af855e0cea117c79d105e08bcac58af9159e2c5cac48ae486770504497860b08221a7c1784305a4762c6a065c0cb16e207ec7e6430196e207ec10086f685ff29941fe8a42846b080410a823485bb0504157d41d036109de58d84fd1655098637695ea846b1d4c7b8422f96362bf4574958915a5089637686f516710886376870483b308045b841b18362083410082151ec906c60d889d71fd106c60fa81ff1ed506be34286911505063e43e860e829b14342af411f8b2a129207bc3e31481022e0b9808a819707d453540c18aaa1902056c3f704c1026e184849480af015c3a3408b83f222fa042c1770f85017e241840a80b711b4065404990fa260200ec67b0685001e14b8894800b0a5c3e74001803a177400085d9003900060008007000a10bc267804900b6017c9cf84b880bf17b44ba896f0c3625aa02dc05300b213cc0038005085e133c9a68eed1b5612cc19d896080930004029805909e6015400386c90daa3b44261962b1309000600e85d9003a17b42f7805f046a016c0038005085e133c32b865f0bda00047258e3f1c7a12cc27784df1936326430d8c9e800308d402d8007000a10bc267801d0daa17bc36085952b6600040028049097212cc99c8eed1c2e071455b40498cbe195c2778007000a10bc9d284cf0bda0124776892b194e32742da8cac809300142f6804912563b9c21094110fea10d2024c0050bda12cc0248cb7197a1fdcb2e87d725663b9a02dc007003a17b42f78e47000208d402d805f8b2a2c2202dc0070cbe195c77284ef000e3bac26f8ef300b6437c00385950b3a166c4c984112c921a9431282771d81016e002842116ba142430d8ce6809312cc285401d80b6001e2e98657000e014c32f805909f21b54364962b269a01542f685cf1b3e26ac4ce89a1130a186c3dd40178c363482005c27b145a0f9c55940078ba6173c2eb87e30dae002c0428049002e4cc400e808b0eaa03dc05680070eaa4cc40ec809b082e017a04dc3670dae17c41c296110181017e9988129000a10bc9cd838f0ea2009411a8555029a4e3c0c0805e81170dcc99886d7000f17c411787cb070a5524b088006803b4cc41b3801d011e1f8c2f683050c624e6c3e5809b0eaa03dc05680c1156e022a060c7cb000a00fc21781d91d2e0ecc6c78e4b00960aba056c005085e38cc75c8d752676521c6cd409b860a4e6c2f6893f0c62007432f866106e602b43d380078ff62adc0028eed000e3612045ce4b1dda10546d54049810a134c0058005085e1b2436a85ed0bde1e442bd80c1009229441cf84651b3e026c5368a7b151a582c04584311b4a527c6d1409b8182002c04281af009208d444f85ef0bda1b54364857b14a20e7c2328005085e12446cf8791023e27d436b809b070a06c208fca51023e17c42f7812b006a023c3f18005085e4e6c0c790c7029a196c145849280931f8c1b98235156e3bc471180491bed06be1108304818302140058235113e1ae43c88005156e11fc7258eed1b0a3a4c6fb82dd096a07ec0d7409b89a6001421785ed267617cc763892b196d021600580172672030400e93310b66026c04284171381021600e809b073e107400e809b0d921b5433086510bda17bc9cd82ff0109030644f800b002e4ce406086610ca20bfc110d39b26a9030636a86c90af61b5c33083d90bda17bc9fd895d073e08842328d9f1592284c5988b050e36068c705400b844a005c31a87d1266203042088a5101ee0e0c3e887cb0fc6001401f842f0cc21944180879b046a0fcc0a681b703da08dc3bc87390016012c9b6955b1b4a4cb46d540c1803a1b2432f86610dae02b406087a70735017e002803f085e163c027880f00bd0306330933107060d9c3e587e3000a10bc32887f906021e6c11a814d018207b411b87790f66002c1d5936c818319843288301000a10bc0a6879b26620d9ca5e855501822adcaf78ea6818319843288301000a10bc0a687cb0c92162c060916504024c92112c01726721b2436a85ed0bde18d400e93310b66026c1cf83f7010b089406794bd010a11842bb480f970a39ea3fec29b0f0517ce0028e570be63b1a3fdc7fb053e0a4c73447fb9d4e0a4473d47f9800238fc0848e2a88ff3af423f8dc08f371e6c85a82951ca51e464f587908f971f2c4508e448fc7001423884731dd1))) (q (q (ReplayFast.packedGroup 6 0x8e458c8b612c3e16dc2dd886d10d62cdc594882f1046148422e82d996aa1a2c37e930b0c362d3211cc09b04720a262df8cc4847306745ae86df2c3e1df443688650a321acc35d851b230220bc85185bf0b7a345c678845d1a9e1bf42bb844108a608e464683e90786581c60782b50c8a1a6c302826f0c7908e668992ff084e316204dc09b04720a065508ac104ff16fc50f42398b4e08e4551826b80022a7c36f958110ca41f450a86850dda44acaba849107fe4c142908a5f065e425c54d893129f908e62d3823904af287436f958110d6208c436882f1442119434285bb0a42284422e8289143108e62d382390b7e29e211cc2390dbe560443691810926148405581a50b7e29a497f8d13146a296465a8aac81571b7c2df85bd0efa2a24359851d08ba02ac55a42398b7e2afa08fc689106620bc33785e70c422554a76830b0ecd0306377839e81571b7cac0886b104621b4417956d0e760e7ca8a8183293d026e04d80ab19622d1c69b8d3b0cde1bb40608c8107fe44ac43c88770f7a42548fe959b18860d646328d248183000469b86ed0d0a271c65889c301821554290909725fe344c69286dd1762310c312825507d612c406f844509560a6c1d495ac8183102c5a340ab81561554290811f16c62d9c4828b1d12021a14376866f047227545ac8257161e1bf40d1857708820304ac5425793aa24044828b6325fe344c5a8863115aa0d8c57f8255083e0fac258826b0956007c815423988ba08be2dd8b2c823f14842aa819d016a16fc5008ccb140a19bc2de8cf508ba355434186ef0c421bf42bb8441073e0306415882d105e2034422885f29d253b435086ad0a065454381829b09e502d62df8d5a81570ecc2df85b91a39026e2d3866d015602d429080c1168a2c545a486df2b0221b43f687f1105e20cc08f8b0707d2010c57186fd0aee1104ac58b4108ba026c591411f96922d142d386df2b0221b43f68b15045e12e4880825701a747c456540c1815602d4290866d0b4e030436f958110da21ac417882301a6047c34289c50b8e318c22e86fd116209ea08fc001036e148437e9123137e06c43e0941d055e04e4318845d099d034e2d386df2b0221bc3b9886520fa21b441791810a42034c376912b2aea171c100820d09720d8c12b91f1088607a409d9199023e1afc2bb86810882562c0b4823908ba0cbc5f1423980022fd466e86770bfd034e97f8d131a4e2ecc65a8c44818319b469c8685018231fc1f489c507fe08e435486af25ed030697f8d131a462ebc6208255296e572c5fc8619065e34aa05ac66d0b4e02d45a28b1516622d2436f86f10d0a0304ac08b2310da21ac3ce88331046034c58383e90086313c5718b41227a18cca5f82d11299034e37884b915ee0fbc6278b4125fe0cbc565958715c502d633685a7016a1b7cac0886510de41f43b980d30d0a1bb42e290f9138a08041068c6b09724bfc221827f03d5034e65980d3036e320ca8081b1283a220c18094bd0272080427c8fea81a732cc2d386df2b0221b43ce87ed25fe344c2218bb32202561c6728bfd054a1a6c16790851a5e10444128592816b33f42e28d38815746742d38373015602d414080d28513188437e930a85031bb42d386df2b02219483e90f90b7621ac411886d105e1484336822f036e0a0412b81c90dfa52fc2bb82f50882562c13d8af916961fbc31881a32b960a247cd41c98dfa15dc220958b05b211740e442d995ca0ff413d428180021bb487c88230dbe148414086fd06960ed41ac8577073652fc22088672b1644a43f781a31c490a062aa86fd076a0d642bb839b0882219cac592f307fa44a2117c5a70972095c8f8822f059e46e488d841105020b640da422f8dbe560443685210dfa188c2bb845d088208ba16cc0a301520c941e8869b04de164c5934281825604c408f42578d8a1b3417a919881a70dcc58f80d304ae12ca069c497120e242c36f958110ca428c405886d10661fc43f685550efa1aec28f851d04ae2c441f4955510c22bb415d82c105862b5c39587270e4a0d1440c874d0fa6172c273926701a5095e25c8b0125fe2d4c16c8ad6816b14843368b1b16ca16ec3428b2b06ea11745ab85e7016a2c341f4804310e2095c5748ad3056a1a6c1a2921f0dfa0c9c0739123050205a401a40b58a422c6c2dd8b2b08ba2d5c2f38407033212e484e8afd15a60fbc05a913915d1101e2f3868511f623fc58d866d09722bf42fa840710da147c28e91810fda1d9c20a92ff15a502ae1b98521033a16fc25f85bd03e602ac0db81b1283a220c1008feb1fda13e625a8f1a83e71b7cac0886b104621b441985550cda25f44bc8ca308ba330434186212ada164ca76951503e61a82279c18305d902ae0ce85bf097e1b7cac0886f0ee612e4055909d03620584a0e84f3110502ae1b9819d0b7e12fc25c86df0efa1acc389958110da20bc29086fd25fe0d7434091230aee05a42209287036a0e7c84680ab081a0e6c3068d4118a62edc16cc62505b1134e402858a897f06741b98cc9097e06dc64883e904722194437880b21461dcc27c44bf9992125c4ff89fb033a1484336919d0972192c62d95810efa21b4432851f0a3a46043f685bd19e611746a9946b082a10c697f8bbe882b125c05c85e3109a0af415c8813097d0dce26985090dbe560443688650f3a) (ReplayFast.packedGroup 6 0x2aecace8a450d120afc3b385e90bd61ca439287790eae08cc7218db10b0e050a00fc0010036150c2988017003e425c05541c38dbe456443687ed119a15540dd843f156a117454440ab8002217488389450fc219744b2401f8036005c00f80aa819f2a5c5608a791546309c55f401f8a8614c42a285a7003e4bb400081990386072423f885d073e1b7cac0886d105e424c3f086fb09e2033c10e840d073209bca8c8a9b0b6e2a3a0e4ca9d0b6e2a420e1ca97158229e4551864b177102ae00d8531002e169c055416d943216fc54d40ab8332033404f8abb158229e45518a2101562afa04fc13f0616027c2df826a827f09fc55040cf86ba0f4c8728964819b124c232401f87e6007a04fca1504ae287a00fd1e905c2158c1699270802f005c00d85a70a8a14c410f850f003d012e1f483f11701007e00f809f0765007e00f83dd07d20fbc9128aee803f007c025809f8dfa020e071857680970b0c43290a3101621b4419836d044a0d0c31582dd0cda012c5988b07189e010c5a0954f15c5012e33686850b6e2c4c4708b050376010c4308b352aa22b8200fc42f003e2d1c58e8ad5161e02e433e871b057648d423187ea803f0f44161886d106620bc3f6842f027e06dc5c482af0d0a0bc41fc814105aa0e2c1ad80cd019e538c0258477005600a404f80830102070c132869f04520c34841801f08ba44f421a827707b616ec0e4401f97120f44161886b104621b43f6813f044a0b74129816d0dbe1c142b0801f1fa10bc6000842f07a20b0c43687ed17120abc432907d10d6208c09f81b706ce0bc41a586fd244a15dcab5841110ce11544b48973020a1124993869f1c490bc65c482af07a2089412990f90b6e2c1c5a283fd0dbe313c5718b4106b252fa10fd2ff043d0b7626f8b44858748c4182421f8036150c2988017085e169c11a850f043e0b06160871915a90b0628786aa843f0004287813f212e424c37d83b31712087c43687ed105e094c15785b7168a015c5a042af96322b4445c8b4284a72cc458988b9159108d62878d12827f2c7c5b38b49082a2b5c33c80b9220648d209cc235109102d6aba8be6802f006c00b842f0b4e151429882c1016a097409c86ed0dfa15dc22085bf1a6632c4640868507fe43dc43d87ed105e10fcac583e519c504e62aa81ed036e35645008a051a7616f467a845d055e06c424490830c7242bca0e828b027e215412982ed02710b0600085430a62425c12ec40b064907ce69a85b91a2d005e00d81f30a8a07b42d385310a860b0412e85bf002e32b2160c1ed036e10bc12e8b5d1a6a27cc66289ef191a1b7c0ce877d0cf20fa438e86bb0a36147c28e886d10de474c39987ed0ee6080416082c3097607a47f7872b02fa11dc269425d83da06dc4df8001060210bc94982af03620b7430b93c9283a10446e2888112a20bc447e820d04023c6c7c58fe105b60dbc12e95e702b10c06118941d06010bd61f489c50d521abc9a741f383e6006a144c3f30ac507ce00085a70a62150c0f982891966425c2e28ca48513150c29881ed0b4e0bd400082890b8a425c8498cfd132a1bec0dd8cf88513000424a886d105e34e484b90931a021bec02b8d2e83e7129414481ed0b7e332426184db03e616e465544a5800216e425285bf212e345a252c001085e16e433c85bf094a192cac0886d0fda48d405c909725fe2e9a252c1ed1a2512568f683a30dbe348a248c19d29f232021e8c3f107a10b560a0941d05a9116653785bf141d110e2db8494873f0e7c54f442d8922284c2db8a14823f047c537442793da28941f18a22883f29741f18a4a882b48ec9188cc8880f4c7c30843e588ba34b205ac0b51a6d0f461f48ac4878f0ffc2008bd686db2cf45b38b6516922c7c28d86df09661df2192cd1d0b7234ea11ccccd0b8a2c8a0d9cc8f07ca2ef204dcb41065e2b8a00dc01b01360c9454e8abb0b6e129200dc01b01360c9456092ed08fd015eab6855d0181006e192809b0b4e015c54f92ed15461b7cac0886520fa44ac42e801b14be0ff40d58a3a80371b7cac0886b104621b441991810cda006c52692ff145632d454c401b8002006c37f91df07e606cc3658667223a10b422c8a9a80af026c97685a7064a0f1c36f811f10ba5604432907d0136015c1b683d1047216dc89583fd092908e636f958110da4604435870b04710db636f958110da1fb43af918110d61c2c11c85b70376292c54782a525fe4c1451494b7151908e654b8a590a361bc41348aac80af006c2d3811f0472015a08fca790b6e29b202bc5a700ae1b643658533244a0ed4ab583f710b5015e36f958110da1fb43af801b0356015c08f85b703762a3a08fca97148a047c55a40578df60db4ab5866300ad0f4652e85b714d108e600086df2b0221ac411886d106619b490486ff265e477c1f981b3223a4c143658199056a199c216845914e61a2411c43c7957e0e7e2db8a9286e7068c1e343258a1e026a0ddc6df2b0221ac411886d106619b4ab685930e7653b4a8a804f051e140c27941b3a65e0fcc0d981ba8473125c336870b2b021df460d886c8137026c11c8d331ab216fc5af4239813608e4185ca9d143616fc55d4239813608e465682f59a6a005e5a18b5d0dbe0e8c436886b105e208c2e38cdf0b8a33ec290845d1a521a2c37e8017261508e604d8b5d0dbe)) (q (ReplayFast.packedGroup 6 0x5cc8b9815a823f197432a8111023d0306510842d1442286c50f828701822864342834b141219ec43688330292008498241498182286450f8a1b06962824143886d10661db430b922927f903065108a1b143e0d2c504867b050e21ac411886d106620bc444888b0de6287436f95150c420304a76814b2366060c19b846d02910d2e50d8a210d0a287c336834b260a0b14143886d106644f450c85490c4228722a4ca1f050e21b44198a210d0a0d2c98282c50cda44f450c8345105e213c137877b064e1a6c508434ba5fe283450f828710ca428c83e886d14420ff450d866d0696551c35a8a3d0b4628522a1c5d30bae173c1f242879436285c8f682871432287450a85a9141e169c3728a2127fa05341c4842f08824b6440f958a850f28542d48a0f14424ff490a842c80430084143423f804208fa1f2c02107c90d0e0108342802f008400b44078042101a0c9c02103250b4e01082d28a83008452b43b980420ee229ac0210e450b7e01082de8a6700846374531804218fa294c021287910ce01084328a4b008451b4509804215fa278c0210e8113b601084ec89430084384415f804244c2046c0210d9d01de01086bc80eb0084352407380421a52038c0210ced016601084a0806b008401a405380420232011c84b108900860298059004613c4b1980210a1201cc038807500ee009446f815f121108c6389827e8047008c010807300ea01c403b890911de16dcb1988e680ab4c249fa40238bbe533a010c02103da14944f1802300a601540da85df0461149602c80550a4a15e429485b90b862622294c9850b7a2662292c1ed004600840298055036a1774118451b83f63dca28ac6ed0b191426284888d11a616fc4564509847a533a041d2af0106152a27cc5c70b7a34ea279c6ed260244aa274cb4309cf2d143128b3e879314341e4423b87e208ea26fc4090189134e6208c5b0b7e2bf42878a54894f12d425344cf8af21504290959923a1133610682071fb1130e7ef8f1703c23e1a25fc69b21e5116e417882326150a1e37e913d050e18cc34c92e905a2116c37c873102d248ca1bdc37b04a512ee35f8548897311dc95e44b390e612c69fe8aa30b7a2a22252c56102b512568ba815a891b05cc934446585fa24ec557446384360aba22ec48d054d11560989240889307849489456888704ac10c9240887f0acc326443582c61bf42cb857a847f090411f808c871706b41c544298b06052a171c67b05ee52d417144278d063142205c40b1955105636f86ed2a81102e2058b130b7e3292205c02514d90f9600b85e087af0fec2008a6883670ed43b8404b809606ca122c0d7048a1dc217cc5890acd0bde33d871683b3093c0ec8b6084c3098454b86f1157d0afe17b85b30a1a0afca7984d105f2194c1f285e10a7e4c1401281971282470ca4489f9123a246c34f83d687cb08f4209824109ee2ac41dd42f98a1a16cc15f94f305ee1654a988653047a104c12084f715622f445ed85bf15b50afe98282f9004a4eec15f43d797ee303c2db8bea85f30bdc98285b30a1a127c90a859505f2278c0a685e1085e133411e93bb09ea19741eb8bd117a62f642d68dc487af104c1eb931f07a6534c44e86c50a490f6e847917919690afe2d9850d093e0e2427a8653217e196432e82bf29c10be617c965d180e189460443bb97a22f6c2db8bce85ef0bdc1de85b30a1a0eec11e85e10b2a011c9838a4487770bdc1de83ba879b4bb402343bba5da011c51d43b18dde313a17ccc0305f2300217bc2f717f62bac2df8c1485ef0ec41e683b1077a16cc286849f07762bb460281a507b62dbcb1384d5036e291421783e90b5a0ebc46e901d05ee1a7c7ff43db8dca2bb40d2866d07ce0aec8c580f70e6621b44358bc90d6a460441186eb182656a429083d18b722fc21ddc3b1077a16cc0db83db07a20eec1ff83af0b6e2b8420983df8b2a54c21edc1a3034a282a1e8c3b1077a16cc0db85bf141616b480a43cd981e16fc57343b197fa2b8c5f986e50ce62fdc34289c514750ebe1f481a30c390e2e21383de86db1b7c986435b8b7a16fc67941f3aa0229a42598c8283b307640f9424f83b2093c59b432da96e2a62127c5c50b6e2d0a0ecc5bf0b8a33ea065c1d9019508e61968239065a093c2db85bf16410d2e1fe95af0d6243e21a1c0350afa04a429443258c2e2c94ada87ee84771a2411d430d833a221a182c19d0d390c06aa288408473093c11c42f18222465a170c5bf045d0b760ce81a3161d0006000953685ab00041d842d380021bfa161c001075d04ce0008132857f0004214412f800204ba157c0010f8109fe000834a84ef0004a1d401180020042135c0012525031e00080c684cb00044864257800251da129c0010a6908a60008514844b0004274421f800250020e1c001265106ae000921c8353000495241a78002425a08fc00110c5033e0008668818b000436d40ab8cda56e200bc5d3002d027e0dd8b5a802f16cc00b401f857e0f3200dc1690af9005e00b801b085e14c400f80ab0b4e4bb404f40ab8b4e2b0453c8abf03862aea00fc01f0036151400b85a7015609840e480c50d0a2174216839f08fe047c36f915910ca06ac83e90f707fa110c51d40ab952e2b0453c8aa3157e29a406786df092621740668199034e06a48ac886d158219e455f88d1119a) (q (ReplayFast.packedGroup 6 0x3aa40eb815d119e0dbc72a800d04ea05c473595b11d8900360eb873f0eea0804119400980c638c40308dbf1aba17ac2f385e51d5e0024034838f04d6003473585391d7e075c09982750f1a1d643e2897b0682048426c8eb280d33abc004806900c638c40308dbf1d2a05740b486bf0d8a14e475f81d70736436448a8e5482d33abc004815d00c235742f585e70aa205bc2f485e50f1a1f1445985cd1d6d05766ae8291052e39ac72a8395072e137a004c0631c62062c02e85e90bca04d42b594d703da143c0068e9500120a2c036829b086e39fc3e285310eee59e475b40098ad604d4a6b800d0a1e14ac36586d90d86018c71880611b7e00ec02e85e90bca057421b87c50fba1d8495a897b1c12002410e873501f236620aec47508d23b14759928b0855003628781ed00c638c40308dbf0bd617a42f385e5071e3aa4735813304ea1e343c787590f8a1d3c95a897b086e38240068067043a501c6cc4133851e03ee20b8e7e80d3018c71880611b7e01746ae85eb0bd2179c2f283670dd6430c1c7826b1cd614ac75f81d7028e1d5c3ae873f0fb209d4036843680c701846df818b00ba357403186eb21860d6413f85db071e0e4c13581330bee3adc73581a90a56086c704804f00d23abc75f8d99024a072c23880fd2779018e0308dbf00ba35742f585e502ba3b142198e7f02d21f740318eaf0a7a14b407d826b1caa19d474a836f04b6579c85b416982ba3b140308dbf1aba17943b0878902f238242fb856b02d23abc29e80fb04d639540038e9482d304c410b84d91d6617dc2aa85e90bce018c23493f682bb05a40308dbf02e23abc03187d30fba1d840bc87df1c1205742fb417980ba04940a181cb0ba23afa0b8cd5d0bd6179c29e852d04d63a5414f816f84ea39ac1ca8397018905a60308dbf00ba35742f2878d0f2a1d643c087c50fd2018c757853d0a6e14b475f826b1d2a001c72a80fb1d8a05742fb8e09024a52520aec5e90bce15542b78eb308de113207dc4870866224c13682ad0066091c29480fb25dd01a614782931cfe10cc76240638bd2179445985db1d6d018603180611d2a062c6ae829100d1018e031933080d70e5c0634063831635742f585e700c61cfc13a80699cd60e5c16a406380c20d9c74a805d2cd101866ae826480bb357402e8e3102f206040bf81731b7e3aec74a82651bc9017603485eb0bce179402e8ebb02fa05dc0c18dbf1bca3a541c78e6b04ea1e343c0933106ce0e040b4405d80c201740348d5d0bd617a42f3806b1bca05c40ba8dbf1d2a018c0ae8e6b04ea1e343c0816f1c12049c3938095012636640d58d7282df17ac2f295cf104205ea0aec06b1bca05d474a81711b7e05bc6ae815c80c701ac6f281751d2a05c46df816f1aba018c735815d87220b52031c1ed02ea3a54030805d00d205bc2f585e90bce179413a878d0f1e1e4c3c0874f0ed6018c6cc810d04323824093872702ba023c04985691ae63acca1a874905ae0aac4e58e5480c71e040ba8e9502e236fc03485eb0bca018c04a80911c1235ccae790b102f70d9c0b4c25b1ca9018e0f68063280e3aa2035c06300d217ac2f3806b03da085c10d8e091d52366404a81691cd609d42c4940682d305bc6ae838f072e3a540bd82d51b7d01ae030805d00d217ac2f485e702d236640358121026204a47048dbf012a05ec3938e950f1a0e3c21fc2751cd501ae035806902de35742f585e90bce4c3c26c90cf0aaa3acc22687e70f2609d421f416980d601a40b78d5d0bd2179c0868169261e136486785551d6611343f387930bda10fe735838f072a3a54063817b1b7d05a6035806902de17ac2f485e7006200a40b48897025203b41848dbf09b605ec74a838f072639ac13987950fd2112c7598481087e2aa22f6c5eb0bce09d22f1cf8704223d5a2eacfd904223df22e9c5d303f607fc78b81ab1ec1174e7e98f33042206ac7b945cf8b9e082c1038f608b9f3dac1088fcc8b970abc063857a86c31bec1b080c48b8701fc96d876c8b4743f430f44c9a24e2172011c02314f60a94547449588ee158424a442983c2517a20fca9702cf2a44011ca950046059c9828a5d0cda107c021402382ce4c1452e8023140e2a520b3ca930d0a1bb42d18a5d0b86292c21480c102ce2a52214c5a30b86132411e8a95149629743768685083e5184488886b09f6208c21483e48b87168c2648a5d0dda1a140118a95145228bc36f857107ce030438b823d10da21ac41988230a861e8a2d1c5a325fe28a22d1d20914962a54376868507da423c436886b105e208c26486df11c624440a58705066213ec2c183a507ca44e4af085f7151e54ec1cc459790ba5394066457f8c4a095406f440787aa101a264c6170c420e8454740ab8cd61322011ca9304c20fdc1ac8a8d0cd602ac312802281572a5433683670d0a228c4538a9304c2189428380ab0d46092c0848445089e11dc3fe457187fe00722b1c5d5002d157e31288e2867f126c24e872484e309c43c9833e8a9f4cc42b892ae8a9316a40dd43bb87762f645e88bdb17ae2f542aa891f0a922f2c2dd85a9179a06ecac9827a8a932f6c15f85bb179910b631085e70e1a0adc3b68671108a210c91185a110710ede7e182150b5504ce1ac86eb297a50cc0994263876e098c06b434b876a55ac1cc86fd29790a1e1f882f68293) (ReplayFast.packedGroup 6 0x15140318ebe801b000c0038de500323adc0208e31000601840338e0900ba00346df8d5d04ee35cca3484db0b0601240038de5009a040c23b85eb0bd2162c8b88a7f01661ffa033c0071bca0814754400d801e3abc00685451d7d00362c1804903da11dc0038de500ba018c70482031b3202640038de5009a35742f585e90e4a06ac0064063831a11dc02e95cf06ce019c2c5404983da003c75780071bca357401d803d007236fc72a8d730a8a044c0d58d9904063824ae7812b286e027409b854709e2097c2a040199b32083c75440039d6e003c75780491b7e15140208e311d6e01246df818d08ee001c6f2805d1d7e018c00181271c12573c1b3801900cf11dc0078eaf000e3794026805d0ffe200440287df22ba1f940198eb308fa019c27688d71ae603d408c810d096e44bc73f8d990a160cd4a9e4067900e1e1c40480071bca013402e85eb0bca0a2c037825b021239541548e7e80c73adc23b80071bca4d6c030c0070ac2379202fc0fd001e3abc0038de5009a01742f585e90e4e017c3b284db09c2055c759855523a9017e2f585e901a901260038de5024611dc2b0935a808308ac2c183e4806717a42f385650899003e2f485e50066003c4018eba801f00cc2f485e5086e010475b848b009238c40ca811b00a60a2c0078dbf08ea11a402f8ec51d661e340c994170f023a540348e54809301940078dbf00823adc004800718963792020c0330bd21794459400f806617a42f2800f1d8a11d421b403f90361e52007c0330bd2179421b848f032217ac2f2806d00ce11c42348eb71d66128473f800f1c62017c08d878d00a6505c3c08e5504b609641b382d705b603446b9400f800e37940fd848f00ba003c6cc811100c61cfc3ba8236801f06442508e7f091e001c6f2803f0a4a0a9c74a800f1cd500fe2f585e7022e35cc24c8e6b06220be41394033807e001c6f287db0fa61e4c3a580491c620104233806d08e611c423a84691d763adc7628eb300c239fc0488dbf00c6044408b8d991ae607dc2b3942506120c4426d8e6b27de00cc2fd40918ec6001c6f2804d0bd617a409180c90e4a07b40fb808f06523662031c5eb0bce0644153843e80c3010423a8ec508e23adc2398ebb009238c43ee8761000e379402e84a1032236fc004929e8083012471887d30ec61f6c3c380071bca019402080f500c60242020c0fb1b7e00fc3ee80411d76001c6f2804d00ba357403780611cfe0a6c14782951d2a39ac72a8409072204ba030c0071bca013402e87dd007e01bc14580411d7603ec6df81910fa61f7c2988eb700c23664087874928323aca048c48d1c1101860208ebb01f636fc0c880491c621f5c3a287d30fbe00fc0628eb300c204546b98091286214ec0ed8ebe818b17a42f380c481f7012471880650fa61d8c064c00727523792062c4e1089501960038de503f23aa2031c5eb0bca019408280ff1cfe35cca3182f305ae096472a40498fb61e4c02f804880c31f743ed80071bca013402e85e709021d24145806f021239fc45a82a91cd6032472a405f8bce11cc238847508d23aec75b8ec51d66065408d845d282e39ac1468e54809301042ee8eba80831f1440080071bca017400cc5610b1500360498d728013074c0df81d71ae63824a3e8ebe800f01740038e6b00920624754800d1d5e017c6df800905160a4c1478ec51cfe057c08c810f022a38c46cc8d7303a607f418a879e8013017c6df803b001a3abc0248189000e39ac02780091d7601742f585e90bce09d43ca873f0f261fa400c82ab00c239fc0208eb708ee4af439b8d7301ea041c07e88d71c623664759821b24f6136c2254041890a047402040618092006415585eb0bce001c73582750e7e1dd402f8dbf007600347578ea9009e002475d805d29563adc2428721008238c408b81111ae636640fe9168803317ac2f380071cd609d43c68781001a3abc024818900123aec2f28e5513960b5c030847708f63adc76284a1056639fc00c82db1ae501862f585e7000e39ac13a878d0f02179472a89cb0092017c3ca881b0f2636fc01d800d1d5e0624027805d0e6e03d416f8ec50c5a0cdc07d405f801a3abc0248393071a3574129400d80923aa40c480071cd6002475d85eb0bd2179c2f2847300be0a4c1478ec51cfe10dc3ed87d30f261f7c13c83151b320ac4241800c80933a540038e6b052217ac2f382750f1a1d640048ebb0f2a206c0308ec500c636fc861878100d239540628893006600ac02785e5024a01245524125912600bc015803b0bd617a42f2850f027a1c9c0da8e09259206840cf8c78818b224c017802b00ba05140a381250a1e06d470440698bd617941b7825a80c7002475d8e950bd6179c0038e6b052209d43ca881b00c23b146ae8129030a017c757814f0912035c1bd82ad26c5017e2f585e7000e39ac13a878d0f8a002475d85e90bca200a003c0091d7635742f485e70bca0e3c1ca83971d2a001c1298eaf08e610dc3ed87d30faa1f7c0308ec500c61024062852100bd018e1c78007030a04a406b814e800f0e3c74a80091d7636fc86180070f6220c40308ec52b62056472a40618bce1794380829f08f618ba02fc05f001b3acc2ae844c800f36fc74a85e50eb21e0400390d91ca900260308dbf1aba17ac2f380631c62002429e85370a5a09ac75f8e952186))))) (q (q (q (ReplayFast.packedGroup 6 0x407c0248051008e38841578fcf02e60134079805f203a0bb402d855508be406a02fc04d1c42016c80d944708c21554a9586070b1e033c23984c5202d014600c800d09ca010401491bb200601240a78191203e02047948ff101fe38841578fcf02e600e402880dd00be03cc18483231286189c7fa82db01dd017e79480ff0072011a02ec0152035014618f80f1008f136c0238015203a13ac80d404985220a5c14d8ff91fea02f47ff4041801a3ca47f880ff003238841578fcf007201048dd814f200602040c880eb203e0124148829b1ff20c7c7ff4049808e4074194805b2035011e0b9804d08ee15842c74041803204840068f291fe203fc71082af1286010400680190a7e38841578fcf1fe205cc0268047202e3ca401c85950bb240742688471096a129c58a85b51625011e2728019001a14fc80b81911e520a2c3ad901d09a212d458d8af1074e0192020c9431f9e3fc40b9901f0ac2458403d403d861a56ac63e400d801a104c00c800d00ba4cc41bf837907061bac02489df00820184058803d00d6180402f8183008e15540e190490822014423689e50b1d011e15793310dd60e5c29a804680bf017400c89df055e07b4006933106fe02c41b3841102fe03744f2885280bb0034209894300be049c031860102ee1034058805d0c763ce43b18775046e10444f240418082019620680b080c70124006841300321034058804100920034209801913be017c271841113ca037438a80c70d7e14bc0c88127128602c431d83870ed60d9c3d4850f029e018c184832106720b5c5c3406380525824972405d801a1044024800d082600644ef805f009a02c40ba8127128618ec3b4876522ba010404981c10ec612e45d4805d00c200e406e89e505d6021425480db209101760888383017a4c8c4f282d705de0bec9ea80bf044a411c254851680830a5c14d8061017a0372019c4770ed21d8c89784b9020e3ce2006c01909ca04340c680650b2201a4231804100ce05d4287814f006600a42ef85dd083603ac02e800d08ca059403140699b060734761406786ce0194024800d063e0912032c41909c901260248419003201940248067073100362c8800d0081019e10d834a801b00340e6895b20d10126024801900ca13941bf837921e20092024c01900ca13941bf80b10706018414b89df06ce0abc4a1804900bd019600c806509ca4cc4206839880cb0064998850f021a0634019814f0bbe1774209841b0052017402080eb02ee193c91081ad00c741a483582050929018681481c11e79017e78c81c11fa901767a781cd20d901060208f188093049c0ba93e8808307347ed403b85ba2d1a019c10d031a4cbc0a7802906ca48dc0754019832e006420982850606073478740199f323ca40ef82850826065a007c29104860dac04b8552801b3c647a18f291e960e1c7a24009a2ba20c2003c5210105000e0048ebb00c2001c6f280331b7e048c0068003001e3abc02685eb0bd2006403d87650e4e00ec04794431ae5006602080091d76018400180071bca017410882071b32382400c80a306523aca01dc009000e37940198dbf00061d6401d404180123aec03080071bca00cc6df8123001a000c0078eaf009a17ac2f481ed00f61d943ac8727011e510c6b9803b8852158c75f40098012003c75785371d7e000c0198dbf000e37942ed8e310ad250b475980f9254213ac6cc4009806636fc00180071bca176c718806500121d0a019c00f1d5e14fc75d8061001e3abc0038de50a8a3afc0198d73007638c403280ff03b6052201dc00f1d5e00cc6b9803b1c120184001848500ba17ac2f385e502360634ae7805306ce0a2c0208e5504b61dfc3c4873f1012162c23d8ec514ee0a3473540418516018400680071bca013402e82ad05560aa47628e951cfe040421c403b80c200340038de5009a17ac2f4812701261c9c3b2820700f500ce0078eaf098e000a00cc46d266600ca006c003001e3abc01c84c71ae5000e0078eaf00063aec006803b0031003675b800d1c62041c0038de5008235cc02f80491b7e048c0e990d480bf001c6f2800d03f638c2020c00d1c62001c6f281fb1d6e00347188041001e3abc02f810b09963afc0018ebb0a7e36fc0eb80071bca0174461967880bf01246df806300be3afa031c0031d76003c29b8eae80bf001c6f28123001a38c46cc81f71d6e041c9eb404980063aec007853f1d5d01060068e311d6e001c6f28e09024e07bc0208d99012a017a020c00d1c62001c6f28e091d6e041c024808f012635cc08593e3001e01047574049801a38c40038de503de049c02685eb0bd21c9c3b2848c80830714a1c8ebe801b000c75d800f1d5e003400cc53f1b7d00360078eaf00063aec29b8ebf000e37940068e09024e01740e581430ec2205c00c85690b623acc25480e28033001c94e8de4801b000c75d80191ae61654006401980063aec0078eaf0a6e3afc0038de50a7e36fc0918195090e3adc026805d0bd6179c08181e10892050c6cc8757021a13dc39f805306120a2c13993bd1cd611e453b8ec4801b000c75d800f1d5e14fc6df803b090e3adc0038de5009a01746ae852904ee50dc260828b1b3203f40068eb308d65114062400da3aa421c34b84f480073adc0078eaf000e37942c180411c62000c024800d0246049c0a98dbf1c12) (ReplayFast.packedGroup 6 0x1d9a05ec68506021a82011c1ed0b8a16fc01140bba5ea170c1b4842c816f02dc27c8ce305c233d205bcb47045e2d9a02fcb6300be1b945a7405f816e03045b28d1300bd02de0608b65161a0fa4b09886d00be19b45868b6501820fa40218ae9105e1e742a18685076a31545ab86f30176104c1fb8ad3017a02dc49140bd961a0aec060824b07060ba4057854c81772d9433680c107d2010c5748c5516ae1bcc4178685244a02de1a5826f0fde180a02fc05f168902d6109894881670d4c371885080ab19b402a40b1934e08541008f6e80cf00344d78ff0806f019c976803715822a84053c5b7083d019e1408037806e16a453c84590b6e4bb420f403794de297c8d1803715462a7405380c1047a4bb420f8a990d0a1b7c37686790b4e1794312806724de217c43687a326061c5c42283bf0505029e1ff806715310266a5e9224812f12cc42e823d012b16541f24093812640547a581cd20d1024e0498f4703a23c8a049c1e50591024605183290af1023e0609305211a0f5a02fc50f09a6023c58681b716c6017c1fc8543075d023e5b1805f0b5a16ec64585b715a62cac436886b10ca2ce4405907d011e2ba4349959316ae1e142f382b70b5a322c43688330f3a19ec432886b07de1b9c47d88ff0e1e1d9c41b85a110a22d741aa835704761db419f84792be21fcc282408f8cf61b9c1de88fb11fe1c3c1849139054a06645ab87850bce1a2c88984030f921f1c04788510b4a0d541ab849d09361c9a047c70f0a3e14742d08835057a0ae4394405fa5fe2d8c2d683ef1916219440590a3011e1b9c2db8b390b762cac3878039161a215c1a9805f23ee2ba439e82b50d360d1428c86fd06560c9c2ca805b0aee038413e845300a5023e38f92ff06e62c32045c5ad018102261af9562810b173c1098215041a3d6a041c6fd24b20e72040d4d920b20dc4832407b92622a9c5ae406d84ba0eca014c5b71629006e014802f0dfa006a011cb3104ba033411c8d011662008c20581d900da33e42d78995037633f2036c66f0d0a33f437686df074627144328c6b20fa0a9405a40239a0208e42a1807b0472150c1c48d0103b21a14286849f01021a5c01194eb17ce4eec26884d5085e01b41998cf729ce33f2040c44119f2442c30c8cf6804717f41978d0103b22cc411c84db18d633f412e841507d2008a03dc50d166210041ff8be718d6548c19792ff27f60f22036c06d00f616fc2e28b9a80f72ecc2dc8ba680db2b5c56585b7159101ae51a806b0b7e16dc06092ed145101ae5518a9f153a28ac2d9868500d6165c42e814d260a10bc19994e7153101ae5508a9d153e165454c862507b601a4375823123a2297c21783e711b901a652c8a4d00d216ec524406994b229342db85bf1496030411e859507ca144428983b9079d019e37686850f6e43e2002d05b1f7e4194002900c80cb05845014063801a257a030c50f0581017e32380b680bb199408f405b8a4210d2028c81d04d1013628485328093570455f4047878e0cea020c1d5050900ee2ea85e303be3be41088f16807318dc182819b18fd00ce266900504263f2a015c213042a3d7a00cc00d1c4200640ee8da9003239240f886650cb21c4c2088ed306563a441898adb03462b8a00cc7131b52199432c841b08263b4c748832b1d86082418983c115b50036287800d03560064015840d118900ae006850f03564fec00c83f708264cc44bb4019801a0064710850f0355006600693fb249a006428781ab0d8e3b4c6fa8ec328ce0054102868e803300349fd941d0cfe143c0d593bb294a49ec33281dd068a568c0c38327054223ac21e9132802b124401d400d8a1e0032009c595099d00360068019002a004c0c6802b00520d2c0a7402b801a00ac7ff8019002a004c7fc9015061e38841578fcf051e3ca4080810d031a552c075869b064e199c1668041203a00cc0a780350dd617748a084ee806738841578fcf006605d420c9002806704b40908031009a00e47108033017611dc2359023203e406c30480c68083136c2ed84eb00ba407a019c04d0f9a1da410981548057106c00a4013821a063471082af0026103c18f80eb005600a40d9814e80273ca40dc80391c420abc7e7810d031a3ffc08085df203a01340bb847700660a9c53b8483202e406c25a8421002500ce80e8fff204625b414e80bb22f60c2426d924a802b003400c8e21055e3f3c7948ff109ca01041b3838306fe3fd48018033002a012402380dc80930c7c84d40158066003400c84e500820dfc80183831fea0a5c1b38ff11c420abc7e78f29002a407c16180471ffe043c151831f0df64f7a023c2db01164052019c00d00321394020837f20060e0c7fa83671e523fc471082af1f9e05cc0268ff9008e407c1618033009240742758943203615a40ad94a70ed5012602484710a7e405a024c29701fe00e49f5403384863f3c14b8ff101fe05cc02685d9203a00cc23584712036405c2b691d4808f3f3c7fc82971e523fc407f8173009a00e400a8047203a04448a183090a4e1cfc396846701da450c01680a7014a017a023c243052e11dc019c271097a0c2484d8ffe802b3ca47f880ff1f9e05cc026803909b6005480d84eb203a250c01984a4808300347948ff101fe139400c8e21055e3f3c01c8041005a00a405380a52376053c80180890322)) (q (ReplayFast.packedGroup 6 0x98446888cd01861c44001919f156a052c3828683084e164c2c385850522156419b835327d5000e51a8ac12bea1b7c17b886b1046030c15d867b0e2231541d094bf00d20fe430b824906a203dc2a1800302961c140cc88510ab60e9400293311fb502f62db8a2a814f1714060408f80162ad2035c08f07c601ac13d964d017a296c52f9593014d02f604783e32c9a16ec52f408f94ce0d4c0358ab306ce0e2c560954f260a55e443b87bd147a01bca7c92ed018101be23f8ac080d717f4035800f2c9901ae1f180c2803b19b437786210d061c5c02a886d10d6042441787ab10465464a89814b2a2a013c147846b030646f41bb8898801f2acc00e813f001e299c02191271529010e2db8aa0803b1b84555400f8c42179c46588c70dda1a14386801d001e03041ff898f21f2442c22380bd09e60a6c43d887910ee11b408481830f7a1e0c03792eb06a61fa48de92230ab256bc21184dd285500763358aaa801f18841de8685047a003c422887929da1a84abc833109f64c14ab783e5150e16542e0841e801f18843768685105a208ca8c95130e0609bc22090ed0aba107a005c3bd0dda19b436f800f00160074aa0804307fe4c14060806b1502142420f85b7153501ae2dd8a9a803b0f741f1806906b201ec4258aa4801719b436f83bd001e21ac43c94610e2e44acabc806907ba002c1ff9305076a0d14035400f8cda1b7c007884510d621e4a7694610e2e44ac198806907ba0ffc060823d13ed003e310866d0d0a1bb436f881d105a208ca8c95132bbe052ca8a829108da060c04780dd082a007405e83e3001e042496b88af0f05037636f88232a2a0e94416951904de18841de86850e1a0ffc1cc80c102d6107c2ac83bf0761023e36f88232a2a0e94416951904de188433683bd0dda1a14386898f11c60ffc1df8399018215640b5816680d7107411e80c080970ccc16b86892bea2b042af8aac807f28ac51985a900d5002616b80090a1e040401f8d5b07e2041c1998543009602c4831841b011e4104a4489bc8163356c2d68d388097150c28781010826104405893fb01ba038c48e403f8012041c16b8671007e012c08780430a1e042c080410f801200fc28781010b7e31fa01fc107001208d426983eb0a1e0404200803f021716fc69b403f856e1a241998671211e1b9ca5b886d05c655043d08833049a094437983170eda1a9c49c803f04e900260838009157e2af44528a65224e0e7a004cabf020200242e2810480132af420088a50216134c1f68008821708c453240098e1a0adc34483330ce2423c37394b710da43bc171879d0f4220cc35886f304a20b9c18d876d0d4e03140044107a60a041c1dd8c1308a204042df8bf8820f304c3428c11077a15c400e81010a1e0bfa004d455001224e2082ca93004a2ce40118d1a8203017c5ae40ff98fa0d4c61f40fd968616a458c40fb953a2ae42d48a7481bf2afc06f86ef04c22ad4ac9920b0961037e55d80fb260a012455f83f706ce2b0433986e511a2233462a850706b22ad4125884b0d06037a07dc049157e0fdc1b38ac10ce61b9446888cd0d12141c1ac824b1096037e222844f01be21140c18477191103d62db840a81e719bc312930306da49bc42f40d7954603d406b83f319062a8c69d83f717660aec33d8b492c2a1e740db83dd082603cc4df8359076a0abc1be824b05d202bc07cc543032d03ce06b841307e606dc0658b4881af0ed469d80d7049603cc68992ff23be2ecc15a8d39154608f436f83f1083a0cc417140f3954603cc07ad20b004903ce64183b5218604ec06b824b01e60d9c4e48d3b139a2d2455183e9033606dc8038e0d20020abc7e5817501ea2ecc693918b10da2194437918121461dcc96b87a5075a0f0c23a87b517fa4fac1a2822d1ff61f340f340f587d2066c1b3867b057658543ce95f724220ba4198829b015e4fac239847114c6176480440f3954634d42178d3b1a72349c31288dd07e20fa45d992ff190503c61ac83b521e2034413f40ef8422146a076c2cf23d503ae0db875102560a22072d1ed2b023412047c0cb03da26fc15780e5244a023a072c0e5040208347f340e5a07607d4802408fa0fe0e2c4df81b103da06ac04786550cba0b141638257083a4d0417e408fac9e0e2c4df81b103da06ac06582af028227f40728345011e0cc45308797128d03961c589fd2c9e01a420e846505fa24ec1d28393071e023c30a894700f61b8c22340d58b2a005a066cfdf01ca03540f680cd036e03acae7812b07e61d42075cfdf1f0e130c0f1946507ea3f62072c0cd03da03942ee8fdd092615e42fc84cf0a42564422080eb0b7e05b454f910b08321c047eb40eb9fbe2a8c560859f0b523f3453c889d08864ab4a7540e58bbe03360f680cb1fa6443c0ff8f6101c6033417885110a1a176490240cd9bd207b42e98fdf1fa6076c2f085950199038e05180db825606d206acde903da02147e681ab039e3c5a04dc0d50cda1a1404d83bb05ea2b845748ad90ede2b8a04dc0d525fe036c5708ae900c20ec42db809a81b717142df8be681ab2fbc2e28aea8103020442340758b3a166c03a40cf81a203544da82af019d03567bb80d102a23db415780e481a3190c00c40cf93a616aa035c06b144d0326a5c81b5026215f2063d1af1775031615b879d095e0b9a05fc5e70d16) (ReplayFast.packedGroup 6 0x1bc55d819d0b72345c2ca8027095201cc11581ff002e0f9403380cf000e0abc0484073804e12a402c807500e6011401e8abb033a01bc437877300c607ac97f80c6804f01640228027007a16e468b85bd19e2564c6a7806f198a35142d9814d085e1722037c05900dd018e01e804503da02040db819d004e16b403a805900e63234432886f1016428c3b985b90b7a0dcc68b8cf113b614842ca86fd0aee080410a845703d207ac09d80af00f2018c1a180170832022203ac02700ea0fa4040407580ea020602c8aba80eb01d401383f100b24bfc5dd4075991a016602285bf00790116022805900ea114455d4075808a016489381c9008a114402c404580b24bb4022805996c200f402c85b7166d016601380751616344c57d92ff15a2423c435882310da20bc5ae86df16c2016402585212b260b6203acb6100b2012c01e802716ba1b7c3768075163203f433c91590b6e21b44328b37105e41f429085952b261bf402d955d0aee2d54573844108a602fcaaf869b00ee0ad44124075877a150c02c804b007a009c0ec83df082606dc1d780c080e7009c8c58d4480df00f401385ad1575016601e805900ea00f42dd87ac80b316d401e403f8dfa432c2e5403d807e14840138d35007a31f48938231034e4bfc5ae8d21168630fc36e8bad07da0bdc4369181244e55842e3861726e500f669a83bd00b209fc905864316862a741ff803d1c2101661de8d35004e30fc07f86e707c64bb45a183ff0a2a2d7201fc03f153a08d469a83cd049d00fe01f8d35049e114454e403f804e30fc63e83e301fe33ec5ae86f10dce34d4165858d17ee0ffc5a185c1047a337cad08bad13ce06648924027804e2d7c2878ab8804f34cc2df8d58801f02a4007841b015a101c1ea802701aa148c98f84170b2a0f9401f8425219215dc2bc9185070a153a01fc52306ea570c0584027805a4c8498f85b300b210ec26b86550b2a01cc1e9400f815a101c0169321001e009c2d9843b0bb21342013c00f080e148c016803f260a0d241a38d4d23721b144b885430b3a009a01fc00f00de160c130803f157629e400e868901e62ab201fc261015a0c24007806f0b06012434981c9001200fc53780f3153100fe056804904c2003c0378583001203d407985b71519003e203852307aa4c7c05684170a8642149828087016210ec05e8425230a02040a792af0c2600fc0078ac0807f01a401f8a2b065a2a7205ec0ad08360d3c08e83e4816312ec2a58229029d020697382d2807f01a40a78081007e03eca5b88a8815b128c054d2ed0005029e0868897261d01f610e8454803b029c03e8543157e02c469c845116ca2d7405685bd017a33cc2dc90850d3601ec0828411081a1ba437e90f30152007406440bd801210c2053c07d0a86029c5b28abf016206dc056c00d0361029e2878abe80fb150c55f85dd0bbe02c403e8d5b19220fa44ff89fb08361064209906320ca41ac8368109030611dc89b407d88264bfc5ae8bbf210a002203dc34901c212fa00ac0150181015602a8b4300eb16ec5b0405580f601d4375805480eb136c2a1807480ab1b1436e810100fa015405385bb1629029e080868709fa16ec2748b3f122215fc0698acc80fb2c7c5a48b530b52168c8ac407b89b602da03ac595240603044a580d1055e004a035cb530b762cfa026c04b00d651b40264071a3da2d4a035c04d0b82012a02ac5bb15ed01363cc8b3c80972cbc0258b210b6e2c8a025cb2d0a862cac00c80c1002616545948b2d15e64cc42fa854b10da20545924019846209fc00c8b43018206dc01e85ad0a86388200cc04b04fe148408086df04621bf4342866d018206dc00c8b07148e0fa4571961318aa21b4435845b1681006606085ad0a860062025c0c10a8603c42d684e8809302f45144025804a16dc5144045804a000a01bc6890189000e001841e803b062c10e91cf026259eca5094a3011201c4b1881bd00a609f4022400b957e2b04001841f0dbe00dc51a95f500960bdc982886d105e31541ac83b50dfa31ec55a40038016000c01b800b157601240058ac1018601a4a30886b1046593c55f855504c2052c2c1801d0d120cf448880c109f608f41f2401d8016593c0348ac1157e1b7c00182d7260a553c55a801d084d00de06f8aac80171bd4061800b260a0ff434990f710f61e840018555009a0fdc05683b504c606cc2a18099047a1074198834d00ea43ac137956b0d961bec278863100f600dc837404d8dea030c005930507fa1a4c87b88770f7a01a4165883f128e01ac55c400b8006002caa7800e8017000c00595a1014d002e00580a700060d1437a80c3047a06bc87b8877078a01a41fb89f68017000c06183ff01825684aa7800f009a002c2e08a84801f2ae4002c00f1579000e0028043000501362db8a9c800b000c05e804d018622942aa80050615013600180c3114a155434285710182001642e823d260a03a4ace822700fa04c402640039576030c51a82bb2bea1c4455f804b260a000c2d380052a3e2b0455f86df05ee21ac411855504c2052c3828583074a3154a5f89dd26624482002cac1157e1b7c17b886b104621b441788650aaa098433d88d1119a467c55a814b0e0a1a3434184272a3251ac2c385850522015419b84ad29b5000e51a8ac12bea2afc36f82f710d6208c02593050aaa))) (q (q (ReplayFast.packedGroup 6 0x3c4a00dc01b002a0114005401b802e0abc91284130015005e00b87130da21b1c0058007003608340f9819d0336008c2e38c630bba00e42bb9591088209ec9fc802680371c4c00a83670da61b44363800b000e384410982151bb2363420d85dd1c06387420c8e0700520a6c0c1839b07564b343d7878b003601642bb80470bf61c04712401b8da21c4c18484050046171c2df801b18c500a600580071c22084c6ec82151b1a043438980150da61b1c703802901b24c3c04c837d005e225c1cd827d0056099a014ce11000e002c10a8d8d0836380c14d8713002a0d9c2ee8e1d03060eac3dc880907fe1b4436386650cb215542bb80292496552c193802d27de389406b870106b500a62758e1908ee162a00bc6d10d8e1c4c00580070006030c20c85dd0aee11042599591002e38441fd801b2609005e38980c3000e08340f981a51d9e3a6c0b68a9f0e02442a005c007137e001c0d8800b055e00a2005c1ab006200f40038595002a005c0cb80270186002c3429225005616fc5158571154100f6014803d00620d7497f803f0ae615d41948229014a2e1c1ec403d812a00c6025803100020052018c04d009600540d5800707ca535c8838031026a00f458483610a72065c249404d80960054538803e8097150c0d581971a26000a022c41320fd0106157895280031c4c00391072272195432e80290002021201fc35d223600f632e866701da0b3c02e84ee803b007401ac03f1ec207fc7e9402b87ee0fd400a40298196088c003402180420fbc1f58b6c80432da41f88bc6803300ac2ea4015802a06dc00c401d807e080410a8f5c80330054003801d003226fc0d581b08033006400e80f9002a007499880cb000d0076209801d002a001c010820b042a4012010c01d00423da400a8e0d0356006400380330a864cc40204021803a006400a8007041a00cc7be8ead2662087c5ca401f9ef608347b3401dac9e006400a80070b7e007441d8c42803b0fbc1f08c808033009c00a800700322a842df8ac0803301a406183e311ee219483e886d10660054003833d260a19b4001801907fe1a14889802102d9006637e83e311ee21ac43290a3104621b4419882f067a4c1433686e706a60074551921b056a1914290913d1162023a00ac50f0151004e98283331465001e013800716ca030400a800700262c7c2d7807110ca202c00c8b3d1692315c588886d105e015c5ad92ff002a03040038013163e006459e85af00e221944058b4918ae2c4424b83070332150c9978b0107de0034026869710da1e7456b80a1017256247a48aed082212fa00cc0150182001c0098b1f0b5e241c2aa80550096564c04f8100802703040138015000e004c5a485ad00e221b48c0804d16a616cc00c814c8027009c2d980c1000e00545a48b530b5a01c443691810026006621792df16c9004e2ca91d10976152c3759646800f001c025804d00aa00540138007009603042dd85b3009a004c2ca8101003e189400c8af726620fbc5ce854a803f001c035804a800f009c34280150cda136c00384a90b66143400f803523c201141c4841908a604043f786310182053411f86ed0b5a10bc14589cf06da41ec8338dc5021211dc0c188f511e2536a00fc0c1002a2cfc3728029050e462c1f4801e806b16dc00a8b330dca00d404580e4806b2ccc014c0070b66009c080886d23024b7c217814c800f150c01a80070052102a003c595000e00f400a4035802a00d42ca8007007b00641e54035806a0144013801502021b7c342866d007a21b441984e70d4100f601e801480a3005408086df0dda00d4013805316621a14281850109d2052c11088e911da005436f870b0aae03044a583a3139e21ac14d878300a22cfa029c01510b21cbc01ec3a3018100d608086ed002a1b7c26d80270d0a19b42db961f10da21ac4198823006a014c3d14035802a16a42ee80c1007a009c00a81010b6e136c472803500a7189419240358dbe587c43687ed0ebe21ac41188330b6e16a4376866d063a56e41b687bf0441007e58392ff1595005605b801f15d6005497f8d1300da03040308b6700be2d8c376959316b22bfc3718ad5168e009c33889d5223202ea00fc01500da1bf489c807b06c6443c00f80e700fa02340648581031e1664460401f8d36421420890f2802b01b45b3805f16c61bb400a90f713d2165405b852100371a6c00d86fd0aee15ec229845702c601dc00f803505a23ac200fc077298e42840708052802b009c00a8b0f10f646045b192ff1a262b5457f8cb516a1005643b87bd16ce2d8c37683bd002a009c0318aeb13d228f442b801f06a20f7457f80ab16a1018e0138879104621ec419882f00be01b437e8b6716c61bb4386806316b227542f3951904de55ac57f86e301661464985406380be01b4aa780210ce22b5202fc06d16ce1a4c348868b15d6012c86e8b58802b0ef400a405b804e016c031805f15c6171c5f182bf2b262f745fa930517f6249c2aa85af03762fe202fc5bf0b76012c46a8aeb0aaa0afcac98add15ca16a40dd805e80c7016c2aa8027182a24cc5768c1317fa16f45f282bf2b262f7c2a48c0c80b7016c5fe8027260a08d404d405b80b60f44576405b8b6e16fc57040598436029a022c5b307bd00fe10980ee807b016c29080d1007e001a013c059008a07b401e80630e26) (ReplayFast.packedGroup 4 0x5497f801b002a01a400288f710ca41f40099305003e002451886ed2aea001c89380168013150c00f8013260a1a24034801b000a23dc432907d10d6208c43688330f421e74373870b145e0b9419982b70eda01fc17380090d4e0a6408186ed0c5213ecaba8097000e136c11e83e50b061c1c1d4802329b647d4027831880471e741738333006e12dc27f40138026007e0028069146a2afc1ed8aac802700540098a9f0b6e16fc0118104802700548428413059e01a400d800511ee21b44198a2f0d0a44f443588230dce1bb42a187a30c4205b465084c8800b006c00a8069158228cc55e80051556095425583312bc2004a00dc0250052019400f801a80534bfc00a4025802a01a400d92ff07da28ac03285bf0047449c003401f80d20fb400a92ff0091006e00a92ff157a007c00d8a94803f005451983dd00d22aac65a8625103a211489390850eda016a00dc01525fe010c0324017804a28aa005c1b7001500360db8001804e00340058001000e083410380170036175c066401b80820052006c00b083609040008007041a082c00b909d001a007c04282af220e3d5c16791e500b63be419981c7146a16fc515400d801609042098ab08003005c00580070bba006c04281ab000200541da8083000602142a1841301260034019821303ca)) (q (ReplayFast.packedGroup 3 0x160098001000e00242a18005001e0072002c0130002001c0988d13002200140da401388a2000a008c0090006143c00080070826150c008801d13a64cc41db40118006143c000800fa776004a004d0850826150c001913925fe004400387130012004c1db82af001d004e001800700fa004a002c713013a028c00240138026038c05a4013800e0074051800301b60804109899e8023143c001400f8a1e007400340098006143c00393fb13a60072002c1ed0006007415781388007009c004801300061c4c002920907e64cbc007931f076a430c0d980110839004e002920b001300140048d13018500261de800c800b) (q (ReplayFast.packedGroup 2 0x240f68005001e150c01a80030e2606ac0718fc2801f000c0f68d132b9e4bfca328009000a003c27b84132109003e209803a8013003c2098008801f07b44e98713055e000c00285431f8500260f68131147d001600480050026000427b8003000e104c20c92ff01d60d741e992870262006403284010041) (ReplayFast.packedGroup 1 0x60004002823d0002344c00640058a1e344c0054001802a143c00381ed0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31968 : (runProg 6 (evenMask 217) (s31968,get4 s31968 0) p31968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h47 h64 h78 h91 h95 h96 h106 h109 h112 h114 h128
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u124 := (R u128 (R u112 (R u96 Z3309 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s31968 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3726,Z7343,(R u1 Z4 1)⟩,⟨(R u47 Z715 47),(R (R Z4729 u126 126) u127 127),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1573,(R (R Z5299 u114 114) u120 120),Z1573,Z1573⟩,⟨Z2634,Z6246,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z168 68),(R Z3950 u114 114),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u91 Z954 91),(R Z4854 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1853 68),(R (R Z5564 u109 109) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R (R Z2805 u114 114) u120 120) u126 126),Z6454,(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R (R Z2805 u114 114) u120 120) u126 126)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4113 u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1125,(R Z4951 u127 127),Z1125,Z1125⟩,⟨Z2042,(R (R Z5795 u109 109) u127 127),Z2042,Z2042⟩,⟨Z3072,Z6733,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z564 4),Z4518,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1328,(R Z5112 u124 124),Z1328,Z1328⟩,⟨(R Z2241 u111 111),Z6014,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3489,Z7018,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3776,Z7390,(R u65 Z24 65)⟩,⟨(R Z753 u111 111),(R (R Z4750 u78 78) u127 127),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u1 Z1663 1),(R Z5362 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2671,Z6280,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z208 65),(R Z4008 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4881 u78 78) u109 109) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),(R Z5661 u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2880 u64 64),Z6510,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z387,Z4217,Z387,Z387⟩,⟨Z1167,Z5003,Z1167,Z1167⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R (R Z5824 u109 109) u114 114) u120 120),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u47 Z3231 47),Z6769,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨Z608,Z4604,Z608,Z608⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5161 u120 120),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u47 Z2306 47),Z6074,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3540,Z7072,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3826,Z7449,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u112 (R u96 Z804 96) 112),(R (R Z4780 u78 78) u120 120),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1765,(R (R Z5394 u109 109) u124 124),Z1765,Z1765⟩,⟨(R u53 Z2725 53),Z6328,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z253,(R (R Z4037 u78 78) u124 124),Z253,Z253⟩,⟨(R u53 Z1041 53),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1957,(R Z5701 u127 127),Z1957,Z1957⟩,⟨(R u121 Z2932 121),Z6554,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z461,Z4294,Z461,Z461⟩,⟨(R Z1208 u32 32),(R Z5031 u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2178 106),(R (R Z5856 u114 114) u127 127),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3372,Z6823,Z3372,Z3372⟩⟩,⟨⟨Z654,(R (R Z4638 u109 109) u124 124),Z654,Z654⟩,⟨Z1450,(R (R Z5192 u126 126) u127 127),Z1450,Z1450⟩,⟨(R u47 Z2418 47),Z6130,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3595,Z7135,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3866,Z7644,(R u4 Z149 4)⟩,⟨Z895,(R (R Z4820 u78 78) u114 114),Z895,Z895⟩,⟨Z1814,Z5533,Z1814,Z1814⟩,⟨(R u117 Z2748 117),Z6382,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z317,Z4085,Z317,Z317⟩,⟨Z1097,Z4928,Z1097,Z1097⟩,⟨Z1984,(R (R Z5729 u109 109) u124 124),Z1984,Z1984⟩,⟨(R u57 Z2948 57),Z6630,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z525 91),Z4472,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5053 u120 120) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u47 Z2196 47),Z5954,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3420,(R Z6908 u95 95),Z3420,Z3420⟩⟩,⟨⟨Z670,(R (R Z4692 u114 114) u127 127),Z670,Z670⟩,⟨Z1506,Z5259,Z1506,Z1506⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6186,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3644,Z7293,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3732,Z7356,(R u1 Z9 1)⟩,⟨Z719,(R Z4733 u78 78),Z719,Z719⟩,⟨(R u96 Z1643 96),(R Z5304 u124 124),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2647,Z6253,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z172 68),(R Z3973 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z966,(R (R Z4858 u78 78) u127 127),Z966,Z966⟩,⟨(R u68 Z1860 68),(R Z5580 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2810 53),Z6470,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4118 u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1129,Z4974,Z1129,Z1129⟩,⟨(R Z2055 u48 48),(R (R Z5806 u114 114) u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3076,(R Z6739 u95 95),Z3076,Z3076⟩⟩,⟨⟨(R u68 Z580 68),(R Z4524 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1338,(R Z5134 u120 120),Z1338,Z1338⟩,⟨(R (R Z2263 u42 42) u48 48),Z6034,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3496,Z7049,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,Z7407,(R u65 Z28 65)⟩,⟨(R (R Z757 u95 95) u111 111),(R Z4759 u78 78),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨(R u65 Z1698 65),(R Z5370 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2683,Z6298,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z218 65),(R Z4016 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4891 u78 78) u114 114) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,(R Z5678 u126 126),Z1924,Z1924⟩,⟨(R u57 Z2914 57),(R Z6533 u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4222 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1178,(R Z5008 u120 120),Z1178,Z1178⟩,⟨(R u121 Z2125 121),(R (R Z5828 u109 109) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3321,Z6775,Z3321,Z3321⟩⟩,⟨⟨Z619,(R Z4611 u124 124),Z619,Z619⟩,⟨Z1410,(R (R Z5166 u109 109) u114 114),Z1410,Z1410⟩,⟨Z2356,Z6088,Z2356,Z2356⟩,⟨Z3550,Z7078,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7470,Z88⟩,⟨(R u65 Z845 65),(R Z4788 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R (R Z5404 u114 114) u120 120),Z1787,Z1787⟩,⟨(R u53 Z2732 53),Z6336,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4042 u78 78) u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u117 Z1058 117),Z4912,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,(R (R Z5706 u124 124) u127 127),Z1965,Z1965⟩,⟨(R u121 Z2936 121),(R Z6570 u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4306 u126 126),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 Z1216 96),(R (R Z5035 u109 109) u127 127),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2183 106),(R (R (R Z5861 u114 114) u124 124) u127 127),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3380,Z6844,Z3380,Z3380⟩⟩,⟨⟨Z658,(R (R Z4645 u109 109) u127 127),Z658,Z658⟩,⟨Z1471,(R Z5207 u127 127),Z1471,Z1471⟩,⟨(R (R u47 Z2423 47) u48 48),Z6146,(R (R u47 Z2423 47) u48 48),(R (R u47 Z2423 47) u48 48)⟩,⟨Z3609,Z7173,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3875,(R Z7737 u95 95),(R u4 Z155 4)⟩,⟨(R Z914 u114 114),(R (R Z4825 u78 78) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u4 Z1822 4),(R Z5541 u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),Z6406,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z327,(R Z4089 u109 109),Z327,Z327⟩,⟨Z1101,(R Z4934 u124 124),Z1101,Z1101⟩,⟨Z2007,(R (R Z5740 u114 114) u124 124),Z2007,Z2007⟩,⟨(R u57 Z2955 57),Z6654,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4490 u114 114),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1290,Z5057,Z1290,Z1290⟩,⟨(R u47 Z2207 47),Z5970,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3427,Z6922,Z3427,Z3427⟩⟩,⟨⟨Z675,(R Z4706 u127 127),Z675,Z675⟩,⟨Z1510,Z5280,Z1510,Z1510⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6200 u95 95),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3651,(R Z7298 u95 95),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R Z7362 u95 95),(R u1 Z14 1)⟩,⟨(R u47 Z723 47),(R Z4740 u78 78),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5310 u124 124) u126 126),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2661,(R Z6260 u95 95),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z176 1),(R Z3984 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z978 4),(R (R Z4872 u78 78) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1865,(R (R Z5585 u124 124) u127 127),Z1865,Z1865⟩,⟨(R u53 Z2820 53),Z6480,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4158 u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1135,(R Z4978 u127 127),Z1135,Z1135⟩,⟨(R u112 Z2061 112),(R Z5810 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6746,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4551 u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1376 91),Z5139,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2267 u48 48),Z6046,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3503,Z7058,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R Z7425 u95 95),(R u65 Z32 65)⟩,⟨(R Z780 u48 48),(R (R Z4765 u78 78) u124 124),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1718,Z5385,Z1718,Z1718⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),Z6309,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z236,(R (R Z4026 u78 78) u114 114),Z236,Z236⟩,⟨(R u68 Z1015 68),(R (R Z4895 u78 78) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1931,(R (R Z5685 u109 109) u126 126),Z1931,Z1931⟩,⟨(R u57 Z2920 57),Z6538,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4246 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R Z5021 u109 109),Z1182,Z1182⟩,⟨(R u106 Z2167 106),(R (R (R Z5832 u109 109) u120 120) u124 124),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3337,Z6783,Z3337,Z3337⟩⟩,⟨⟨Z637,(R Z4615 u126 126),Z637,Z637⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5170 u109 109) u126 126),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2370 u42 42) u48 48),Z6109,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3582,Z7108,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3837,Z7484,(R u4 (R u1 Z92 1) 4)⟩,⟨Z875,(R Z4794 u78 78),Z875,Z875⟩,⟨Z1794,(R Z5409 u124 124),Z1794,Z1794⟩,⟨(R u117 Z2738 117),Z6354,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,(R (R Z4047 u78 78) u127 127),Z281,Z281⟩,⟨(R u117 Z1065 117),(R Z4917 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1972,Z5720,Z1972,Z1972⟩,⟨(R u121 Z2940 121),(R Z6586 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z493,(R Z4390 u109 109),Z493,Z493⟩,⟨Z1235,(R (R Z5045 u114 114) u126 126),Z1235,Z1235⟩,⟨(R u106 Z2187 106),(R (R Z5866 u124 124) u126 126),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3386,Z6879,Z3386,Z3386⟩⟩,⟨⟨Z662,(R Z4674 u114 114),Z662,Z662⟩,⟨Z1481,(R Z5227 u109 109),Z1481,Z1481⟩,⟨(R u112 Z2493 112),Z6156,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3620,Z7192,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3879,Z7803,(R u68 Z160 68)⟩,⟨(R Z938 u27 27),(R (R Z4843 u78 78) u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1831 4),(R Z5555 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2757 53),Z6418,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z332,(R Z4097 u114 114),Z332,Z332⟩,⟨Z1113,Z4940,Z1113,Z1113⟩,⟨(R Z2025 u111 111),(R (R Z5749 u120 120) u127 127),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z3002 57),Z6682,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4498 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1305,Z5074,Z1305,Z1305⟩,⟨Z2225,Z5986,Z2225,Z2225⟩,⟨Z3446,Z6936,Z3446,Z3446⟩⟩,⟨⟨Z707,(R (R Z4718 u120 120) u127 127),Z707,Z707⟩,⟨Z1520,(R Z5284 u127 127),Z1520,Z1520⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6214,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3684,Z7303,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,Z7375,(R u65 Z20 65)⟩,⟨Z733,(R Z4746 u78 78),Z733,Z733⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5332 u109 109),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2667,Z6272,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z193 1),(R Z3993 u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4877 u78 78) u109 109) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),(R Z5657 u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2845 117),(R Z6498 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4182 u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1152,(R Z4998 u120 120),Z1152,Z1152⟩,⟨Z2083,(R (R Z5814 u124 124) u126 126),Z2083,Z2083⟩,⟨(R Z3181 u64 64),Z6760,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z599,(R Z4592 u109 109),Z599,Z599⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5147 u127 127),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u112 Z2275 112),Z6061,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3528,Z7064,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3803,Z7440,(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z784 u32 32) u48 48),(R Z4775 u78 78),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u106 Z1740 106),(R Z5389 u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6316 u95 95),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z248,(R Z4031 u78 78),Z248,Z248⟩,⟨(R u53 Z1030 53),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1942,(R (R Z5695 u114 114) u124 124),Z1942,Z1942⟩,⟨(R u57 Z2927 57),Z6546,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z436,Z4272,Z436,Z436⟩,⟨(R Z1203 u32 32),(R Z5026 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2174 106),(R (R (R Z5836 u109 109) u124 124) u127 127),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3353,Z6789,Z3353,Z3353⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4620 u127 127),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5188 u120 120) u126 126),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u47 Z2414 47),Z6122,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3587,(R Z7128 u95 95),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3859,Z7518,(R u68 (R u65 Z118 65) 68)⟩,⟨Z887,(R (R Z4798 u78 78) u127 127),Z887,Z887⟩,⟨Z1803,(R (R Z5414 u120 120) u127 127),Z1803,Z1803⟩,⟨(R u117 Z2743 117),(R Z6366 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z306,Z4058,Z306,Z306⟩,⟨Z1087,Z4921,Z1087,Z1087⟩,⟨Z1976,(R Z5724 u127 127),Z1976,Z1976⟩,⟨(R u121 Z2944 121),Z6606,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4409 u124 124),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5049 u126 126),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2191,(R (R (R Z5871 u120 120) u126 126) u127 127),Z2191,Z2191⟩,⟨Z3413,Z6897,Z3413,Z3413⟩⟩,⟨⟨Z666,(R (R Z4681 u114 114) u124 124),Z666,Z666⟩,⟨Z1498,(R Z5233 u126 126),Z1498,Z1498⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6172,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3637,(R Z7248 u95 95),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3883,Z7835,(R u68 Z164 68)⟩,⟨(R Z943 u27 27),(R (R Z4848 u78 78) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u4 Z1837 4),(R (R Z5560 u109 109) u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2761 53),Z6434,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4106 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1119,Z4947,Z1119,Z1119⟩,⟨(R Z2029 u111 111),(R Z5791 u109 109),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z3039 121),(R Z6722 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4509 u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1320,(R Z5084 u120 120),Z1320,Z1320⟩,⟨(R Z2237 u111 111),Z5998,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3471,Z6966,Z3471,Z3471⟩⟩,⟨⟨Z711,(R (R Z4722 u124 124) u126 126),Z711,Z711⟩,⟨(R (R Z1551 u78 78) u126 126),(R (R Z5289 u109 109) u124 124),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2582,Z6234,Z2582,Z2582⟩,⟨Z3692,Z7328,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,Z7349,(R u1 Z5 1)⟩,⟨Z716,(R (R Z4730 u126 126) u127 127),Z716,Z716⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z5300 u114 114) u124 124),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2635,Z6248,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z169 68),Z3954,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z956,(R (R Z4855 u78 78) u120 120),Z956,Z956⟩,⟨(R u68 Z1854 68),(R (R Z5565 u109 109) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2807 53),(R Z6458 u95 95),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4114 u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1126,Z4968,Z1126,Z1126⟩,⟨Z2046,(R Z5802 u114 114),Z2046,Z2046⟩,⟨(R Z3073 u64 64),Z6736,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4519,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1331,(R Z5113 u126 126),Z1331,Z1331⟩,⟨Z2242,Z6016,Z2242,Z2242⟩,⟨Z3491,Z7023,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,Z7393,(R u65 Z25 65)⟩,⟨(R (R Z754 u95 95) u111 111),(R Z4752 u78 78),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨(R u1 Z1674 1),Z5364,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2675,Z6286,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z212 65),(R Z4013 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4882 u78 78) u109 109) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),(R Z5662 u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2881 u64 64),Z6514,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4218,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1174,(R Z5004 u109 109),Z1174,Z1174⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z5825 u109 109) u114 114) u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3233 u64 64),(R Z6770 u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z609,(R Z4606 u120 120),Z609,Z609⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5162 u124 124),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u47 Z2310 47),Z6078,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3545,(R Z7073 u95 95),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3827,Z7451,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u1 Z814 1),(R (R Z4781 u78 78) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,(R (R Z5395 u109 109) u126 126),Z1771,Z1771⟩,⟨(R u53 Z2728 53),Z6329,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z254,(R (R Z4038 u78 78) u124 124),Z254,Z254⟩,⟨(R u53 Z1043 53),Z4905,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1961,(R (R Z5703 u120 120) u126 126),Z1961,Z1961⟩,⟨(R u121 Z2933 121),Z6556,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4298 u120 120),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1209,(R (R Z5032 u109 109) u120 120),Z1209,Z1209⟩,⟨(R u106 Z2179 106),(R (R (R Z5858 u114 114) u120 120) u126 126),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3373,Z6825,Z3373,Z3373⟩⟩,⟨⟨Z655,(R (R Z4641 u109 109) u126 126),Z655,Z655⟩,⟨Z1459,Z5199,Z1459,Z1459⟩,⟨(R u47 Z2419 47),(R Z6134 u95 95),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3596,(R Z7141 u95 95),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,Z7648,(R u4 Z152 4)⟩,⟨Z901,(R (R Z4822 u78 78) u120 120),Z901,Z901⟩,⟨Z1815,(R Z5534 u109 109),Z1815,Z1815⟩,⟨(R u117 Z2749 117),Z6386,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z321,Z4086,Z321,Z321⟩,⟨Z1098,(R Z4929 u109 109),Z1098,Z1098⟩,⟨(R u47 Z1986 47),(R (R Z5730 u109 109) u126 126),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2950 57),Z6634,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4478,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u121 Z1279 121),(R (R Z5054 u124 124) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2197,Z5958,Z2197,Z2197⟩,⟨Z3422,Z6913,Z3422,Z3422⟩⟩,⟨⟨Z671,(R Z4695 u120 120),Z671,Z671⟩,⟨Z1507,(R Z5260 u109 109),Z1507,Z1507⟩,⟨Z2507,Z6190,Z2507,Z2507⟩,⟨Z3645,Z7295,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3733,Z7357,(R u1 Z11 1)⟩,⟨(R u47 Z720 47),(R Z4734 u78 78),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u96 Z1644 96),(R Z5305 u126 126),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2649,Z6254,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z173 68),(R Z3975 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z970,(R (R Z4868 u78 78) u109 109),Z970,Z970⟩,⟨(R u68 Z1862 68),(R (R Z5582 u120 120) u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),Z6474,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4119 u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1130,(R Z4975 u120 120),Z1130,Z1130⟩,⟨(R Z2056 u48 48),(R Z5807 u120 120),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6742,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4529 u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1339,(R Z5135 u124 124),Z1339,Z1339⟩,⟨(R (R Z2264 u42 42) u48 48),Z6038,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3498,Z7053,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,Z7409,(R u65 Z29 65)⟩,⟨Z758,(R (R Z4760 u78 78) u109 109),Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5371 u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2684,Z6302,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4018 u78 78) u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4892 u78 78) u114 114) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1925,(R Z5679 u127 127),Z1925,Z1925⟩,⟨(R u57 Z2916 57),(R Z6534 u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4236,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1179 u95 95),(R Z5009 u124 124),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2163 106),(R (R Z5829 u109 109) u124 124),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3323,Z6777,Z3323,Z3323⟩⟩,⟨⟨Z621,(R Z4612 u124 124),Z621,Z621⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5167 u109 109),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2357,Z6094,Z2357,Z2357⟩,⟨Z3566,Z7080,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3831,Z7475,(R u4 (R u1 Z89 1) 4)⟩,⟨Z864,(R Z4790 u78 78),Z864,Z864⟩,⟨Z1788,(R (R Z5405 u114 114) u124 124),Z1788,Z1788⟩,⟨(R u53 Z2735 53),Z6342,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z277,(R (R Z4043 u78 78) u126 126),Z277,Z277⟩,⟨(R u117 Z1059 117),(R Z4913 u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1968,(R (R Z5707 u126 126) u127 127),Z1968,Z1968⟩,⟨(R u121 Z2937 121),(R Z6578 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4310 u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 Z1219 96),(R Z5042 u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2184 106),(R (R (R Z5862 u114 114) u126 126) u127 127),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3382,(R Z6852 u95 95),Z3382,Z3382⟩⟩,⟨⟨Z659,(R (R Z4646 u109 109) u127 127),Z659,Z659⟩,⟨Z1472,Z5223,Z1472,Z1472⟩,⟨(R (R u47 Z2426 47) u48 48),Z6148,(R (R u47 Z2426 47) u48 48),(R (R u47 Z2426 47) u48 48)⟩,⟨Z3610,Z7178,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3876,Z7755,(R u4 Z156 4)⟩,⟨(R Z915 u114 114),(R Z4838 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u4 Z1825 4),(R Z5551 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2754 53),Z6409,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z328,(R Z4090 u109 109),Z328,Z328⟩,⟨Z1102,(R Z4935 u126 126),Z1102,Z1102⟩,⟨Z2010,(R (R Z5741 u114 114) u126 126),Z2010,Z2010⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6658,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4492 u114 114),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1299,(R Z5065 u109 109),Z1299,Z1299⟩,⟨Z2219,Z5974,Z2219,Z2219⟩,⟨Z3428,(R Z6923 u95 95),Z3428,Z3428⟩⟩,⟨⟨Z676,(R Z4707 u127 127),Z676,Z676⟩,⟨Z1517,(R Z5281 u120 120),Z1517,Z1517⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6202,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3671,Z7299,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R Z7364 u95 95),(R u1 Z15 1)⟩,⟨(R u47 Z724 47),(R Z4742 u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5311 u124 124) u127 127),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2663,Z6262,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z180 1),(R Z3986 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z980 4),(R (R Z4873 u78 78) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,(R (R Z5586 u126 126) u127 127),Z1871,Z1871⟩,⟨(R u53 Z2821 53),Z6486,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4174 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1137,Z4993,Z1137,Z1137⟩,⟨(R u112 Z2065 112),(R (R Z5811 u120 120) u124 124),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6748,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4552 u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1377 91),(R Z5140 u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6050,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3505,(R Z7059 u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,Z7428,(R u65 Z33 65)⟩,⟨(R (R Z781 u32 32) u48 48),(R (R Z4766 u78 78) u126 126),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1724,(R Z5386 u120 120),Z1724,Z1724⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z6310,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z237,(R (R Z4027 u78 78) u114 114),Z237,Z237⟩,⟨(R u68 Z1016 68),(R (R Z4896 u78 78) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1935,(R (R Z5686 u109 109) u127 127),Z1935,Z1935⟩,⟨(R u57 Z2921 57),Z6541,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4249 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1186,(R Z5023 u114 114),Z1186,Z1186⟩,⟨(R u106 Z2169 106),(R (R (R Z5833 u109 109) u120 120) u126 126),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3341,(R Z6784 u95 95),Z3341,Z3341⟩⟩,⟨⟨Z639,(R Z4617 u127 127),Z639,Z639⟩,⟨(R Z1420 u32 32),(R (R Z5171 u109 109) u127 127),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6110,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3583,Z7114,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3839,Z7510,(R u68 (R u65 Z115 65) 68)⟩,⟨Z879,(R (R Z4795 u78 78) u120 120),Z879,Z879⟩,⟨Z1796,(R Z5411 u127 127),Z1796,Z1796⟩,⟨(R u117 Z2740 117),Z6358,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z302,(R (R Z4048 u78 78) u127 127),Z302,Z302⟩,⟨(R u117 Z1067 117),(R Z4918 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,(R Z5721 u120 120),Z1973,Z1973⟩,⟨(R u121 Z2941 121),(R Z6588 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z506,Z4402,Z506,Z506⟩,⟨(R u57 Z1242 57),(R (R Z5046 u114 114) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2188 106),(R (R Z5867 u124 124) u127 127),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3388,Z6886,Z3388,Z3388⟩⟩,⟨⟨Z663,(R Z4676 u114 114),Z663,Z663⟩,⟨(R Z1495 u95 95),(R Z5229 u114 114),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6162,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3632,(R Z7193 u95 95),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3880,Z7806,(R u68 Z161 68)⟩,⟨Z940,(R Z4844 u78 78),Z940,Z940⟩,⟨(R u4 Z1833 4),(R Z5556 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),Z6422,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z333,(R Z4098 u114 114),Z333,Z333⟩,⟨Z1114,Z4941,Z1114,Z1114⟩,⟨Z2026,(R (R Z5751 u124 124) u127 127),Z2026,Z2026⟩,⟨(R u57 Z3010 57),Z6694,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4502 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1310,Z5077,Z1310,Z1310⟩,⟨Z2230,Z5989,Z2230,Z2230⟩,⟨Z3456,(R Z6937 u95 95),Z3456,Z3456⟩⟩,⟨⟨Z708,(R (R Z4719 u120 120) u127 127),Z708,Z708⟩,⟨(R u96 Z1527 96),(R (R Z5286 u109 109) u114 114),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2576,Z6218,Z2576,Z2576⟩,⟨Z3689,Z7305,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7379,(R u65 Z21 65)⟩,⟨Z736,(R (R Z4747 u78 78) u120 120),Z736,Z736⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5336 u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2668,Z6274,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z202 65),(R Z3994 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u4 Z987 4),(R (R Z4878 u78 78) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1888 53),Z5658,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2848 117),(R Z6500 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4186 u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1153,(R Z4999 u124 124),Z1153,Z1153⟩,⟨(R u57 Z2095 57),(R (R Z5815 u124 124) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3182 u64 64),Z6764,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z602,(R Z4598 u114 114),Z602,Z602⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5157 u109 109),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6062,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3530,Z7066,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,(R Z7444 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 Z790 96),(R (R Z4776 u78 78) u109 109),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u106 Z1743 106),(R (R Z5391 u109 109) u114 114),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z6318,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z249,(R Z4032 u78 78),Z249,Z249⟩,⟨(R u53 Z1032 53),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1945,(R (R Z5696 u114 114) u126 126),Z1945,Z1945⟩,⟨(R u57 Z2928 57),Z6549,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z440,Z4278,Z440,Z440⟩,⟨Z1205,(R Z5027 u126 126),Z1205,Z1205⟩,⟨(R u106 Z2175 106),(R (R (R Z5837 u109 109) u126 126) u127 127),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3355,Z6791,Z3355,Z3355⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4626 u109 109) u114 114),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5189 u120 120) u127 127),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u47 Z2415 47),Z6124,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3589,Z7131,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3860,Z7527,(R u4 Z144 4)⟩,⟨Z888,(R Z4815 u78 78),Z888,Z888⟩,⟨Z1805,(R (R Z5416 u124 124) u127 127),Z1805,Z1805⟩,⟨(R u117 Z2744 117),Z6370,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z310,Z4066,Z310,Z310⟩,⟨Z1088,Z4923,Z1088,Z1088⟩,⟨Z1977,(R (R Z5726 u109 109) u114 114),Z1977,Z1977⟩,⟨(R u121 Z2945 121),Z6610,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4414 u126 126),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u121 Z1268 121),(R Z5050 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2193,(R (R (R Z5872 u124 124) u126 126) u127 127),Z2193,Z2193⟩,⟨Z3415,Z6901,Z3415,Z3415⟩⟩,⟨⟨Z667,(R (R Z4683 u114 114) u124 124),Z667,Z667⟩,⟨(R Z1499 u95 95),(R Z5234 u127 127),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u112 Z2498 112),Z6174,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3639,Z7253,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3884,Z7838,(R u68 Z165 68)⟩,⟨(R u91 Z945 91),(R Z4850 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1838 4),(R Z5561 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2762 53),Z6442,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4109 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1120,(R Z4948 u120 120),Z1120,Z1120⟩,⟨Z2030,(R (R Z5792 u109 109) u120 120),Z2030,Z2030⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6725,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4510 u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1322,(R Z5086 u126 126),Z1322,Z1322⟩,⟨(R Z2238 u111 111),Z6002,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3472,(R Z6973 u95 95),Z3472,Z3472⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z4725 u124 124) u127 127),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1567,(R (R Z5290 u109 109) u126 126),Z1567,Z1567⟩,⟨Z2585,Z6236,Z2585,Z2585⟩,⟨Z3694,Z7333,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R Z7353 u95 95),(R u1 Z7 1)⟩,⟨Z717,(R (R Z4731 u126 126) u127 127),Z717,Z717⟩,⟨(R (R Z1575 u27 27) u32 32),(R (R Z5302 u114 114) u127 127),(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨Z2639,Z6250,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z170 68),(R Z3958 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u91 Z958 91),(R (R Z4856 u78 78) u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1857 68),(R (R Z5574 u114 114) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2808 53),Z6462,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4115 u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1127,Z4970,Z1127,Z1127⟩,⟨(R Z2052 u48 48),(R (R Z5803 u114 114) u120 120),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z3074 u64 64),Z6737,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4520,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1336,(R Z5114 u127 127),Z1336,Z1336⟩,⟨Z2250,Z6022,Z2250,Z2250⟩,⟨Z3493,Z7038,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,Z7399,(R u65 Z26 65)⟩,⟨(R (R Z755 u95 95) u111 111),(R Z4754 u78 78),(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨(R u65 Z1689 65),(R Z5365 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,Z6288,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z213 65),(R Z4014 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1004 68),(R (R Z4889 u78 78) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1909 117),(R Z5672 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2882,Z6518,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z392 1),Z4219,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1176 u95 95),(R Z5006 u114 114),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z5826 u109 109) u114 114) u126 126),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3317,Z6773,Z3317,Z3317⟩⟩,⟨⟨Z615,(R Z4609 u124 124),Z615,Z615⟩,⟨Z1394,(R Z5163 u126 126),Z1394,Z1394⟩,⟨Z2320,Z6082,Z2320,Z2320⟩,⟨Z3546,Z7076,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3828,(R Z7457 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z840 65),(R (R Z4783 u78 78) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R (R Z5396 u109 109) u127 127),Z1773,Z1773⟩,⟨(R u53 Z2729 53),Z6330,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z257,(R (R Z4039 u78 78) u124 124),Z257,Z257⟩,⟨(R u117 Z1053 117),Z4907,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1962,(R (R Z5704 u120 120) u127 127),Z1962,Z1962⟩,⟨(R u121 Z2934 121),Z6561,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4301 u124 124),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1210 96),(R (R Z5033 u109 109) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2180 106),(R (R (R Z5859 u114 114) u120 120) u127 127),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3375,Z6835,Z3375,Z3375⟩⟩,⟨⟨Z656,(R (R Z4642 u109 109) u126 126),Z656,Z656⟩,⟨Z1469,(R Z5200 u109 109),Z1469,Z1469⟩,⟨(R u47 Z2420 47),Z6138,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3606,Z7159,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3873,Z7693,(R u4 Z153 4)⟩,⟨Z911,(R (R Z4823 u78 78) u124 124),Z911,Z911⟩,⟨Z1817,(R Z5536 u114 114),Z1817,Z1817⟩,⟨(R u117 Z2750 117),Z6394,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z322,Z4087,Z322,Z322⟩,⟨Z1099,Z4932,Z1099,Z1099⟩,⟨(R u47 Z1995 47),(R (R Z5731 u109 109) u127 127),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2951 57),Z6638,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4482 u109 109),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u121 Z1280 121),(R (R Z5055 u124 124) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z5962,Z2198,Z2198⟩,⟨Z3424,Z6917,Z3424,Z3424⟩⟩,⟨⟨Z672,(R Z4697 u124 124),Z672,Z672⟩,⟨Z1508,(R Z5267 u127 127),Z1508,Z1508⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6193,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3647,Z7296,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,Z7358,(R u1 Z12 1)⟩,⟨(R u47 Z721 47),(R Z4737 u78 78),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5306 u127 127),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2658,Z6256,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z174 68),(R Z3976 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z973 4),(R (R Z4870 u78 78) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),(R (R Z5583 u120 120) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2818 53),Z6477,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4120 u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1131,(R Z4976 u124 124),Z1131,Z1131⟩,⟨(R u112 Z2058 112),(R Z5808 u124 124),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6743,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4549 u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1370 91),(R Z5136 u126 126),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2265 u42 42) u48 48),Z6040,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3500,Z7056,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,Z7423,(R u65 Z30 65)⟩,⟨Z760,(R Z4763 u78 78),Z760,Z760⟩,⟨Z1706,(R Z5372 u127 127),Z1706,Z1706⟩,⟨Z2689,Z6304,Z2689,Z2689⟩⟩,⟨⟨Z225,(R (R Z4020 u78 78) u109 109),Z225,Z225⟩,⟨(R u68 Z1012 68),(R (R (R Z4893 u78 78) u114 114) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1926,(R (R Z5683 u109 109) u120 120),Z1926,Z1926⟩,⟨(R u57 Z2917 57),(R Z6536 u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4238 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1180 u95 95),(R Z5010 u126 126),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2164 106),(R (R Z5830 u109 109) u126 126),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3327,Z6781,Z3327,Z3327⟩⟩,⟨⟨Z622,(R Z4613 u126 126),Z622,Z622⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z5168 u109 109) u120 120),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2358,Z6102,Z2358,Z2358⟩,⟨Z3568,Z7085,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3832,Z7477,(R u4 (R u1 Z90 1) 4)⟩,⟨Z869,(R (R Z4791 u78 78) u109 109),Z869,Z869⟩,⟨Z1789,(R (R Z5407 u114 114) u127 127),Z1789,Z1789⟩,⟨(R u53 Z2736 53),Z6344,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4045 u78 78) u127 127),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u117 Z1062 117),(R Z4915 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,(R Z5717 u109 109),Z1969,Z1969⟩,⟨(R u121 Z2938 121),(R Z6582 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4386,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 Z1222 96),(R (R Z5043 u114 114) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2185 106),(R (R Z5864 u120 120) u126 126),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3384,Z6870,Z3384,Z3384⟩⟩,⟨⟨Z660,(R (R Z4647 u109 109) u127 127),Z660,Z660⟩,⟨Z1473,Z5224,Z1473,Z1473⟩,⟨(R u112 Z2491 112),Z6150,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3611,(R Z7179 u95 95),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3877,Z7759,(R u4 Z157 4)⟩,⟨(R Z916 u114 114),(R Z4840 u78 78),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u4 Z1827 4),(R Z5553 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2755 53),Z6410,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z329,(R Z4091 u109 109),Z329,Z329⟩,⟨Z1103,(R Z4936 u127 127),Z1103,Z1103⟩,⟨Z2013,(R (R Z5742 u114 114) u127 127),Z2013,Z2013⟩,⟨(R u57 Z3000 57),Z6666,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z541,Z4494,Z541,Z541⟩,⟨Z1300,(R Z5071 u126 126),Z1300,Z1300⟩,⟨Z2223,Z5978,Z2223,Z2223⟩,⟨Z3430,Z6928,Z3430,Z3430⟩⟩,⟨⟨Z705,(R (R Z4714 u120 120) u126 126),Z705,Z705⟩,⟨Z1518,(R Z5282 u124 124),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6206,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3675,Z7301,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,(R Z7366 u95 95),(R u1 Z16 1)⟩,⟨(R u47 Z725 47),(R (R Z4743 u78 78) u109 109),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u96 Z1649 96),(R (R Z5312 u126 126) u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2665,Z6266,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z186 1),(R Z3987 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z982 4),(R (R Z4874 u78 78) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),Z5654,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2822 53),Z6493,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4175 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1146,(R Z4994 u109 109),Z1146,Z1146⟩,⟨(R u112 Z2071 112),(R (R Z5812 u120 120) u126 126),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3179 u64 64),Z6749,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4589 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1381 91),(R Z5142 u114 114),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6054,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3506,Z7062,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,Z7430,(R u65 Z34 65)⟩,⟨(R (R Z782 u32 32) u48 48),(R (R Z4767 u78 78) u127 127),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R Z1734 u42 42),(R Z5387 u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2715 u114 114) u120 120),Z6312,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨Z242,(R (R Z4028 u78 78) u114 114),Z242,Z242⟩,⟨Z1023,(R (R Z4897 u78 78) u127 127),Z1023,Z1023⟩,⟨Z1937,(R Z5693 u114 114),Z1937,Z1937⟩,⟨(R u57 Z2922 57),Z6542,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4250 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1195,Z5024,Z1195,Z1195⟩,⟨(R u106 Z2171 106),(R (R (R Z5834 u109 109) u120 120) u127 127),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3351,Z6787,Z3351,Z3351⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4618 u127 127),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5182 u114 114) u127 127),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u47 Z2412 47),Z6114,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3585,Z7123,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,Z7512,(R u68 (R u65 Z116 65) 68)⟩,⟨Z882,(R (R Z4796 u78 78) u124 124),Z882,Z882⟩,⟨Z1797,(R (R Z5412 u120 120) u124 124),Z1797,Z1797⟩,⟨(R u117 Z2741 117),Z6361,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z303,Z4053,Z303,Z303⟩,⟨(R u117 Z1069 117),(R Z4919 u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,(R Z5722 u124 124),Z1974,Z1974⟩,⟨(R u121 Z2942 121),(R Z6594 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4404,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u57 Z1244 57),(R Z5047 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,(R (R Z5868 u126 126) u127 127),Z2189,Z2189⟩,⟨Z3390,Z6891,Z3390,Z3390⟩⟩,⟨⟨Z664,(R (R Z4678 u114 114) u120 120),Z664,Z664⟩,⟨(R Z1496 u95 95),(R Z5231 u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u112 Z2495 112),Z6164,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3633,Z7198,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3881,Z7810,(R u68 Z162 68)⟩,⟨(R Z941 u27 27),(R (R Z4845 u78 78) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1834 4),(R Z5557 u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2759 53),Z6426,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z334,(R Z4099 u114 114),Z334,Z334⟩,⟨Z1115,Z4943,Z1115,Z1115⟩,⟨(R Z2027 u111 111),(R (R Z5752 u126 126) u127 127),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z3011 57),Z6713,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4504 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1311,Z5079,Z1311,Z1311⟩,⟨Z2235,Z5990,Z2235,Z2235⟩,⟨Z3469,Z6940,Z3469,Z3469⟩⟩,⟨⟨(R u47 Z709 47),(R (R Z4720 u120 120) u127 127),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u96 Z1528 96),(R Z5287 u109 109),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2580,Z6220,Z2580,Z2580⟩,⟨Z3690,Z7316,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,Z7384,(R u65 Z22 65)⟩,⟨Z742,(R (R Z4748 u78 78) u124 124),Z742,Z742⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5338 u126 126),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2669,Z6276,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z206 65),(R Z4002 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1891 53),(R Z5659 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R Z2857 u120 120) u127 127),Z6502,(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨(R u68 Z379 68),Z4190,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1158,(R Z5000 u126 126),Z1158,Z1158⟩,⟨(R u57 Z2100 57),(R (R Z5816 u126 126) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3183,Z6767,Z3183,Z3183⟩⟩,⟨⟨Z603,(R Z4600 u114 114),Z603,Z603⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5159 u114 114),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6066 u95 95),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3531,Z7070,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3809,Z7447,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u112 (R u96 Z794 96) 112),(R (R Z4778 u78 78) u114 114),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨(R u106 Z1749 106),(R Z5392 u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2721 53),Z6322,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z250,(R (R Z4034 u78 78) u120 120),Z250,Z250⟩,⟨(R u53 Z1033 53),(R (R (R Z4901 u78 78) u124 124) u126 126),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1948,(R Z5698 u120 120),Z1948,Z1948⟩,⟨(R u57 Z2929 57),Z6550,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z446,(R Z4282 u109 109),Z446,Z446⟩,⟨(R Z1206 u32 32),(R Z5028 u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u106 Z2176 106),(R (R Z5854 u114 114) u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3357,Z6802,Z3357,Z3357⟩⟩,⟨⟨(R Z651 u109 109),(R Z4630 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1447,(R (R Z5190 u124 124) u126 126),Z1447,Z1447⟩,⟨(R u47 Z2416 47),Z6126,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3591,Z7132,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3861,(R Z7537 u95 95),(R u4 Z145 4)⟩,⟨Z890,(R Z4817 u78 78),Z890,Z890⟩,⟨Z1808,(R (R Z5417 u126 126) u127 127),Z1808,Z1808⟩,⟨(R u117 Z2745 117),Z6374,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z315,Z4078,Z315,Z315⟩,⟨Z1090,Z4925,Z1090,Z1090⟩,⟨Z1978,(R Z5727 u109 109),Z1978,Z1978⟩,⟨Z2946,Z6614,Z2946,Z2946⟩⟩,⟨⟨(R Z519 u27 27),(R Z4418 u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5051 u120 120) u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u47 Z2194 47),Z5914,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3417,Z6902,Z3417,Z3417⟩⟩,⟨⟨Z668,(R (R Z4686 u114 114) u126 126),Z668,Z668⟩,⟨Z1500,(R Z5250 u109 109),Z1500,Z1500⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6178,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3641,(R Z7260 u95 95),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3907,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u91 Z948 91),(R (R Z4851 u78 78) u109 109),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1848 68),(R (R Z5562 u109 109) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2763 53),Z6450,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4110 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1123,(R Z4949 u124 124),Z1123,Z1123⟩,⟨Z2033,(R (R Z5793 u109 109) u124 124),Z2033,Z2033⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6727,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4511 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1325,(R Z5087 u127 127),Z1325,Z1325⟩,⟨Z2239,Z6006,Z2239,Z2239⟩,⟨Z3475,(R Z6992 u95 95),Z3475,Z3475⟩⟩,⟨⟨Z713,(R (R Z4726 u124 124) u127 127),Z713,Z713⟩,⟨Z1568,(R (R Z5291 u109 109) u127 127),Z1568,Z1568⟩,⟨Z2613,Z6238,Z2613,Z2613⟩,⟨Z3696,Z7338,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3730,Z7354,(R u1 Z8 1)⟩,⟨(R u47 Z718 47),(R (R Z4732 u126 126) u127 127),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R (R Z1576 u27 27) u32 32),(R Z5303 u120 120),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2645,Z6252,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z171 68),(R Z3971 u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u91 Z961 91),(R (R Z4857 u78 78) u126 126),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1859 68),(R (R Z5576 u114 114) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2809 53),Z6466,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4117 u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1128,(R Z4971 u109 109),Z1128,Z1128⟩,⟨Z2053,(R (R Z5804 u114 114) u124 124),Z2053,Z2053⟩,⟨(R Z3075 u64 64),Z6738,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4522 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1337,(R Z5130 u109 109),Z1337,Z1337⟩,⟨Z2252,Z6030,Z2252,Z2252⟩,⟨Z3495,(R Z7044 u95 95),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,Z7400,(R u65 Z27 65)⟩,⟨(R (R Z756 u95 95) u111 111),(R Z4756 u78 78),(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨(R u65 Z1692 65),Z5368,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2681,Z6294,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z214 65),(R Z4015 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4890 u78 78) u114 114) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1913 117),(R Z5676 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2883 u64 64),Z6526,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4221 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1177 u95 95),Z5007,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2123 121),(R (R (R Z5827 u109 109) u114 114) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,Z6774,Z3319,Z3319⟩⟩,⟨⟨Z618,(R Z4610 u124 124),Z618,Z618⟩,⟨Z1409,(R Z5164 u127 127),Z1409,Z1409⟩,⟨Z2348,Z6086,Z2348,Z2348⟩,⟨Z3548,Z7077,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3829,Z7464,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z843 65),(R Z4785 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,(R Z5403 u114 114),Z1782,Z1782⟩,⟨(R u53 Z2731 53),Z6334,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4041 u78 78) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u117 Z1056 117),Z4910,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,(R (R Z5705 u124 124) u126 126),Z1963,Z1963⟩,⟨(R u121 Z2935 121),Z6562,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4302 u124 124),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u96 Z1213 96),(R (R Z5034 u109 109) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2182 106),(R (R (R Z5860 u114 114) u124 124) u126 126),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3376,(R Z6839 u95 95),Z3376,Z3376⟩⟩,⟨⟨Z657,(R (R Z4643 u109 109) u126 126),Z657,Z657⟩,⟨Z1470,(R Z5206 u126 126),Z1470,Z1470⟩,⟨(R u47 Z2421 47),Z6142,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3608,Z7168,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3874,Z7728,(R u4 Z154 4)⟩,⟨(R Z913 u114 114),(R (R Z4824 u78 78) u126 126),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1818,Z5537,Z1818,Z1818⟩,⟨(R u117 Z2751 117),Z6402,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z323,Z4088,Z323,Z323⟩,⟨Z1100,(R Z4933 u120 120),Z1100,Z1100⟩,⟨Z2000,(R (R Z5739 u114 114) u120 120),Z2000,Z2000⟩,⟨(R u57 Z2953 57),Z6646,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z532,(R Z4489 u114 114),Z532,Z532⟩,⟨Z1288,(R (R Z5056 u126 126) u127 127),Z1288,Z1288⟩,⟨(R u47 Z2200 47),Z5966,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3425,Z6920,Z3425,Z3425⟩⟩,⟨⟨Z673,(R Z4699 u124 124),Z673,Z673⟩,⟨Z1509,(R Z5277 u109 109),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6194,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3649,Z7297,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,Z7360,(R u1 Z13 1)⟩,⟨Z722,(R Z4739 u78 78),Z722,Z722⟩,⟨(R u96 Z1646 96),(R (R Z5309 u120 120) u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2660,(R Z6258 u95 95),Z2660,Z2660⟩⟩,⟨⟨Z175,(R Z3982 u78 78),Z175,Z175⟩,⟨(R u4 Z976 4),(R Z4871 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),(R (R Z5584 u124 124) u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2819 53),Z6478,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4154,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1134,(R Z4977 u126 126),Z1134,Z1134⟩,⟨Z2060,(R Z5809 u126 126),Z2060,Z2060⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6744,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4550 u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1375 91),(R Z5137 u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2266 u42 42),Z6042,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3501,Z7057,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,Z7424,(R u65 Z31 65)⟩,⟨(R Z779 u32 32),(R (R Z4764 u78 78) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1712,(R Z5382 u109 109),Z1712,Z1712⟩,⟨Z2690,Z6306,Z2690,Z2690⟩⟩,⟨⟨Z228,(R (R Z4025 u78 78) u114 114),Z228,Z228⟩,⟨(R u68 Z1013 68),(R (R Z4894 u78 78) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1928,(R (R Z5684 u109 109) u124 124),Z1928,Z1928⟩,⟨(R u57 Z2918 57),Z6537,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4241 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1181 u95 95),(R Z5011 u127 127),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2166 106),(R (R Z5831 u109 109) u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3331,Z6782,Z3331,Z3331⟩⟩,⟨⟨Z623,(R Z4614 u126 126),Z623,Z623⟩,⟨(R Z1418 u27 27),(R (R Z5169 u109 109) u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2368,Z6106,Z2368,Z2368⟩,⟨Z3581,Z7091,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,Z7479,(R u4 (R u1 Z91 1) 4)⟩,⟨Z873,(R (R Z4793 u78 78) u114 114),Z873,Z873⟩,⟨Z1790,(R Z5408 u120 120),Z1790,Z1790⟩,⟨(R u117 Z2737 117),Z6350,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4046 u78 78) u127 127),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u117 Z1064 117),Z4916,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,(R Z5719 u114 114),Z1971,Z1971⟩,⟨(R u121 Z2939 121),(R Z6584 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4388,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1231 u120 120),(R (R Z5044 u114 114) u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u106 Z2186 106),(R (R Z5865 u120 120) u127 127),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3385,Z6874,Z3385,Z3385⟩⟩,⟨⟨Z661,(R (R Z4648 u109 109) u127 127),Z661,Z661⟩,⟨Z1479,Z5226,Z1479,Z1479⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6154,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3613,Z7184,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3878,(R Z7792 u95 95),(R u4 Z158 4)⟩,⟨Z917,(R (R Z4841 u78 78) u109 109),Z917,Z917⟩,⟨(R u4 Z1828 4),Z5554,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2756 53),(R Z6414 u95 95),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z330,(R Z4092 u109 109),Z330,Z330⟩,⟨Z1107,Z4938,Z1107,Z1107⟩,⟨(R Z2024 u111 111),(R Z5746 u127 127),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z3001 57),Z6674,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z546,Z4496,Z546,Z546⟩,⟨Z1302,(R Z5072 u127 127),Z1302,Z1302⟩,⟨Z2224,Z5982,Z2224,Z2224⟩,⟨Z3441,Z6934,Z3441,Z3441⟩⟩,⟨⟨Z706,(R (R Z4717 u120 120) u127 127),Z706,Z706⟩,⟨Z1519,(R Z5283 u126 126),Z1519,Z1519⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6210,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3677,Z7302,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3749,Z7373,(R u1 Z18 1)⟩,⟨Z732,(R (R Z4745 u78 78) u114 114),Z732,Z732⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5331,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2666,Z6270,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z192 1),(R Z3988 u78 78),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u4 Z984 4),(R (R Z4875 u78 78) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),(R Z5655 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2844 117),Z6494,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4177 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1151,Z4997,Z1151,Z1151⟩,⟨(R Z2079 u120 120),(R (R Z5813 u120 120) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3180 u64 64),(R Z6755 u95 95),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4590 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1387 91),(R Z5146 u126 126),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2272 106),Z6058,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3527,Z7063,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3801,Z7439,Z35⟩,⟨(R (R Z783 u32 32) u48 48),(R Z4773 u78 78),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R Z1736 u42 42),(R Z5388 u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6314 u95 95),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨Z243,(R Z4030 u78 78),Z243,Z243⟩,⟨(R u53 Z1027 53),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1939,(R (R Z5694 u114 114) u120 120),Z1939,Z1939⟩,⟨(R u57 Z2926 57),Z6545,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4251 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1198,(R Z5025 u120 120),Z1198,Z1198⟩,⟨(R u106 Z2173 106),(R (R (R Z5835 u109 109) u124 124) u126 126),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3352,Z6788,Z3352,Z3352⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4619 u127 127),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u91 Z1422 91),(R Z5186 u127 127),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2413 47),Z6118,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3586,Z7124,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3858,(R Z7513 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨Z885,(R (R Z4797 u78 78) u126 126),Z885,Z885⟩,⟨Z1802,(R (R Z5413 u120 120) u126 126),Z1802,Z1802⟩,⟨(R u117 Z2742 117),Z6362,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z304,Z4054,Z304,Z304⟩,⟨Z1076,(R Z4920 u127 127),Z1076,Z1076⟩,⟨Z1975,(R Z5723 u126 126),Z1975,Z1975⟩,⟨(R u121 Z2943 121),Z6602,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z515,(R Z4406 u120 120),Z515,Z515⟩,⟨(R u57 Z1245 57),(R Z5048 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u47 Z2190 47),(R (R (R Z5870 u120 120) u124 124) u127 127),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨Z3412,(R Z6892 u95 95),Z3412,Z3412⟩⟩,⟨⟨Z665,(R (R Z4679 u114 114) u120 120),Z665,Z665⟩,⟨(R Z1497 u95 95),(R Z5232 u124 124),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6170,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3635,(R Z7239 u95 95),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3882,Z7819,(R u68 Z163 68)⟩,⟨(R Z942 u27 27),(R (R Z4846 u78 78) u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1836 4),(R Z5558 u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),Z6430,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4102,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1116,(R Z4944 u109 109),Z1116,Z1116⟩,⟨(R Z2028 u111 111),(R (R Z5790 u109 109) u114 114),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z3013 57),Z6716,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4506 u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1313,(R Z5080 u109 109),Z1313,Z1313⟩,⟨(R Z2236 u111 111),(R Z5994 u95 95),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3470,Z6942,Z3470,Z3470⟩⟩,⟨⟨Z710,(R (R Z4721 u124 124) u126 126),Z710,Z710⟩,⟨(R u96 Z1537 96),(R (R Z5288 u109 109) u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2581,Z6226,Z2581,Z2581⟩,⟨Z3691,Z7318,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7388,(R u65 Z23 65)⟩,⟨(R Z752 u95 95),(R (R Z4749 u78 78) u126 126),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1659,(R Z5339 u127 127),Z1659,Z1659⟩,⟨Z2670,Z6278,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z207 65),(R Z4005 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1900 117),(R Z5660 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2878,Z6506,Z2878,Z2878⟩⟩,⟨⟨Z384,Z4197,Z384,Z384⟩,⟨Z1161,(R Z5001 u127 127),Z1161,Z1161⟩,⟨(R u57 Z2102 57),(R (R Z5823 u109 109) u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u47 Z3230 47),Z6768,(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨Z607,Z4602,Z607,Z607⟩,⟨(R u91 Z1391 91),Z5160,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2299 47),Z6070,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3534,Z7071,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,Z7448,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u112 (R u96 Z803 96) 112),(R Z4779 u78 78),(R u112 (R u96 Z803 96) 112),(R u112 (R u96 Z803 96) 112)⟩,⟨(R Z1761 u114 114),(R (R Z5393 u109 109) u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2724 53),Z6326,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z251,(R (R Z4035 u78 78) u120 120),Z251,Z251⟩,⟨(R u53 Z1038 53),(R (R (R Z4902 u78 78) u124 124) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1949,(R Z5699 u124 124),Z1949,Z1949⟩,⟨(R u121 Z2930 121),Z6553,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z452,(R Z4290 u114 114),Z452,Z452⟩,⟨(R Z1207 u32 32),(R (R Z5030 u109 109) u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2177 106),(R (R Z5855 u114 114) u126 126),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3359,Z6819,Z3359,Z3359⟩⟩,⟨⟨Z653,(R (R Z4634 u109 109) u120 120),Z653,Z653⟩,⟨Z1448,(R (R Z5191 u124 124) u127 127),Z1448,Z1448⟩,⟨(R u47 Z2417 47),Z6129,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3594,Z7133,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3862,Z7641,(R u4 Z147 4)⟩,⟨Z892,(R (R Z4818 u78 78) u109 109),Z892,Z892⟩,⟨Z1813,(R Z5524 u109 109),Z1813,Z1813⟩,⟨(R u117 Z2747 117),Z6378,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z316,Z4080,Z316,Z316⟩,⟨Z1093,Z4926,Z1093,Z1093⟩,⟨(R u47 Z1982 47),(R (R Z5728 u109 109) u120 120),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2947 57),Z6622,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z523,Z4470,Z523,Z523⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5052 u120 120) u126 126),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u47 Z2195 47),Z5947,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨Z3418,Z6907,Z3418,Z3418⟩⟩,⟨⟨Z669,(R (R Z4690 u114 114) u127 127),Z669,Z669⟩,⟨Z1505,(R Z5257 u127 127),Z1505,Z1505⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6182,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3642,(R Z7261 u95 95),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3930,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u91 Z952 91),(R (R Z4853 u78 78) u114 114),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1851 68),(R (R Z5563 u109 109) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2789 117),Z6453,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4111 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1124,(R Z4950 u126 126),Z1124,Z1124⟩,⟨Z2040,(R (R Z5794 u109 109) u126 126),Z2040,Z2040⟩,⟨Z3066,Z6732,Z3066,Z3066⟩⟩,⟨⟨(R u4 Z563 4),Z4517,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1326,(R Z5107 u109 109),Z1326,Z1326⟩,⟨(R Z2240 u111 111),Z6010,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3488,(R Z7005 u95 95),Z3488,Z3488⟩⟩,⟨⟨(R u47 Z714 47),(R (R Z4727 u124 124) u127 127),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1569,(R Z5298 u114 114),Z1569,Z1569⟩,⟨Z2623,Z6242,Z2623,Z2623⟩,⟨Z3725,Z7339,Z3725,Z3725⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31968 ok31968)
