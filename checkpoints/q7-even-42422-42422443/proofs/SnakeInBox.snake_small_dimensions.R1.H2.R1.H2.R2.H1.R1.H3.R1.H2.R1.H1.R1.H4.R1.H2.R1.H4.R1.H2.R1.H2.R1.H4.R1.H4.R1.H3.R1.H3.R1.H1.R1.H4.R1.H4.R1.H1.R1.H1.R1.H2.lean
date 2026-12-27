import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s29266 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 12550791339) (lf 7896134300734210031662) (lf 12550791339) (lf 12550791339)) (node (lf 7047094345) (lf 7010438369321756573716) (lf 7047094345) (lf 7047094345)) (node (lf 16040714415) (lf 140750239793214) (lf 16040714415) (lf 16040714415))) (node (node (lf 9597722763) (lf 131950321729566) (lf 9597722763) (lf 9597722763)) (node (lf 62125695672361) (lf 124804502618132) (lf 62125695672361) (lf 62125695672361)) (node (lf 5436465229) (lf 1153009475603660822) (lf 5436465229) (lf 5436465229)) (lf 2023639)) (node (node (lf 1243022086067363844) (lf 136347495727111) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1107989974287270054) (lf 6644531280) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8523603999) (lf 1153018272367902752) (lf 8523603999) (lf 8523603999)) (lf 17249050865)) (node (node (lf 1297054836638023696) (lf 117661435084876) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 17114325179) (lf 8191029986742780477454) (lf 17114325179) (lf 17114325179)) (node (lf 1117024664621465800) (lf 1153018272770555942) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3350935))) (node (node (node (lf 1597575) (lf 11543085063) (lf 1597575) (lf 1597575)) (node (lf 103915460059301) (lf 9150512904345811009594) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198019) (lf 6789140490831622602772) (lf 13893198019) (lf 13893198019)) (node (lf 1085498367919587504) (lf 1153049061244076102) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 112711552868493) (lf 918829990555516974) (lf 112711552868493) (lf 112711552868493)) (node (lf 8855234388183685070992) (lf 1022425977802244128) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134154915709076) (lf 882787995705966614) (lf 134154915709076) (lf 134154915709076)) (lf 9445854497302812360920)) (node (node (lf 3825410071) (lf 15435874334) (lf 3825410071) (lf 3825410071)) (node (lf 1515689) (lf 6051198665889813790732) (lf 1515689) (lf 1515689)) (node (lf 6241853521) (lf 7305793446681575456800) (lf 6241853521) (lf 6241853521)) (lf 3326221)) (node (node (lf 99517413531813) (lf 131955757547606) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248526513) (lf 8560009904213916385294) (lf 17248526513) (lf 17248526513)) (node (lf 1941731) (lf 1153025970023153712) (lf 1941731) (lf 1941731)) (lf 3211601))) (node (node (node (lf 1105927) (lf 819207) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 8855401038958056620110) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 8560117993903508357140) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023603) (lf 140752387293276) (lf 2023603) (lf 2023603))) (node (node (lf 927837190347636870) (lf 1116991672560844852) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538930286613) (lf 1022424878693253158) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 8191075029336124031002) (lf 135804116066455) (lf 135804116066455)) (lf 141304224719037)) (node (node (lf 14563942553) (lf 139649520484396) (lf 14563942553) (lf 14563942553)) (node (lf 855787295844221098) (lf 792710505600253964) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 107598678076771388835266596) (lf 8560262115688654241824) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408159)) (node (node (lf 15503515811) (lf 138555109113976) (lf 15503515811) (lf 15503515811)) (node (lf 13624729795) (lf 7010591488410552565774) (lf 13624729795) (lf 13624729795)) (node (lf 7315693645) (lf 1153024871048380472) (lf 7315693645) (lf 7315693645)) (lf 3539301))) (node (node (node (lf 1187973) (lf 17046683653) (lf 1187973) (lf 1187973)) (node (lf 97318524477583) (lf 1044959917515800588) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104501263) (lf 6493947550754970746902) (lf 52232104501263) (lf 52232104501263)) (lf 2023543)) (node (node (lf 11879456909) (lf 1144026464464650316) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 124806918537272) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136903762043033) (lf 140747823775770) (lf 136903762043033) (lf 136903762043033)) (lf 141304358887647)) (node (node (lf 52229017165839) (lf 12080414772) (lf 52229017165839) (lf 52229017165839)) (node (lf 12685058221) (lf 1153049057351761932) (lf 12685058221) (lf 12685058221)) (node (lf 9076870067985174806694) (lf 828752497564123172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457327)) (node (node (lf 15637749927) (lf 1117019159478976542) (lf 15637749927) (lf 15637749927)) (node (lf 127007486173379) (lf 891790796914212878) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584210991) (lf 140750105477180) (lf 7584210991) (lf 7584210991)) (lf 3457393)))) (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 6862972516324592599178) (lf 7527109350565335220276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012103) (lf 7305604288900155785236) (lf 15638012103) (lf 15638012103)) (node (lf 62129454063665) (lf 8191246189211708604484) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403045515) (lf 139647037456414) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914660876304) (lf 124804636737558) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843418129) (lf 7010555464011580047382) (lf 62127843418129) (lf 62127843418129)) (lf 13872496543863466164280)) (node (node (lf 810731505810817156) (lf 1080990361923141639) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989973884518550) (lf 17180680272) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364353055) (lf 8560118000500578123808) (lf 69825364353055) (lf 69825364353055)) (lf 3416479)) (node (node (lf 2886000675) (lf 136353133035596) (lf 2886000675) (lf 2886000675)) (node (lf 12819341473) (lf 7010456380421731205134) (lf 12819341473) (lf 12819341473)) (node (lf 9150666052579047833768) (lf 882796791798988838) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3260741))) (node (node (node (lf 1335443) (lf 12080685108) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 9298276008120105762874) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663115) (lf 8560027921910960783380) (lf 1663115) (lf 1663115)) (node (lf 974965) (lf 140751984590928) (lf 974965) (lf 974965))) (node (node (lf 918828891648401540) (lf 1116988374025961518) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959840787) (lf 1022439171941974048) (lf 3959840787) (lf 3959840787)) (node (lf 52232775721031) (lf 999881586957221910) (lf 52232775721031) (lf 52232775721031)) (lf 9445854497302006923448)) (node (node (lf 5972893717) (lf 17046683678) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 675616915288408076) (lf 1531963) (lf 1531963)) (node (lf 1585318752055656528) (lf 7969885240535582031904) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3260687)) (node (node (lf 810742502000967812) (lf 15435874404) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17248493729) (lf 8560027918612425900046) (lf 17248493729) (lf 17248493729)) (node (lf 1958091) (lf 96763197915184) (lf 1958091) (lf 1958091)) (lf 3424599))) (node (node (node (lf 581639) (lf 15435874311) (lf 581639) (lf 581639)) (node (lf 26941189349391) (lf 9372026971011221946454) (lf 26941189349391) (lf 26941189349391)) (node (lf 129756131049668) (lf 8560136008302017871892) (lf 129756131049668) (lf 129756131049668)) (lf 8389599349)) (node (node (lf 3288473615) (lf 963872583764852794) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337364) (lf 124805710577702) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553853078) (lf 792718202181648410) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 140754468896956)) (node (node (lf 32437673615379) (lf 113261375242286) (lf 32437673615379) (lf 32437673615379)) (node (lf 855786745484361882) (lf 1153024868095590412) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 108203214782563847118798886) (lf 140748226527264) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244321)) (node (node (lf 2751782949) (lf 837764092583575582) (lf 2751782949) (lf 2751782949)) (node (lf 11953940559313576148996) (lf 846754800640425998) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315497005) (lf 999900278654894136) (lf 7315497005) (lf 7315497005)) (lf 3457383))) (node (node (node (lf 1253521) (lf 95666437472286) (lf 1253521) (lf 1253521)) (node (lf 105015105872015) (lf 1022424877082640398) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644899552838074382) (lf 8191048005539336503318) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8523800679)) (node (node (lf 1812111379) (lf 1144027563976278094) (lf 1812111379) (lf 1812111379)) (node (lf 12819308695) (lf 124807321092158) (lf 12819308695) (lf 12819308695)) (node (lf 14966939803) (lf 6493992592248802672672) (lf 14966939803) (lf 14966939803)) (lf 140203773386943)) (node (node (lf 52228882915351) (lf 138550545711156) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564735) (lf 6493920524759159963662) (lf 1564735) (lf 1564735)) (node (lf 57731273498665) (lf 8560136017098110894116) (lf 57731273498665) (lf 57731273498665)) (lf 3424565)) (node (node (lf 12416589993) (lf 7527082324569524437036) (lf 12416589993) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 999877188910710798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735119) (lf 1153043563014766652) (lf 8523735119) (lf 8523735119)) (lf 3473779)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 9298122882434240004148) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 6493974571253223391252) (lf 1663051) (lf 1663051)) (node (lf 141303419363561) (lf 140750642446404) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13624369291) (lf 918828890909671468) (lf 13624369291) (lf 13624369291)) (node (lf 11879702673) (lf 1022424877887946778) (lf 11879702673) (lf 11879702673)) (node (lf 1522263958621798418) (lf 1153022669743390742) (lf 1522263958621798418) (lf 1522263958621798418)) (lf 136905775456473)) (node (node (lf 84023517438318590189256710) (lf 11543085086) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405189058262892568) (lf 127558583386204) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 140202699579599) (lf 846764697050382368) (lf 140202699579599) (lf 140202699579599)) (lf 3211529)) (node (node (lf 8338730055520019054755) (lf 13825245262) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17248542905) (lf 1153006176531857422) (lf 17248542905) (lf 17248542905)) (node (lf 892971) (lf 1153049059096592422) (lf 892971) (lf 892971)) (lf 3227975))) (node (node (node (lf 106501) (lf 13691314252) (lf 106501) (lf 106501)) (node (lf 103915460010125) (lf 9298086866831360507980) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 6789194534027151147028) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 1044957166320730192) (lf 974899) (lf 974899))) (node (node (lf 81605370651179753903570950) (lf 918833288956182580) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12148170899) (lf 1022418281489170468) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 140747555438614) (lf 122610110881991) (lf 122610110881991)) (lf 1007675)) (node (node (lf 10268893333) (lf 112161729380396) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 6789122472035066576908) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 827491) (lf 1153030366995988512) (lf 827491) (lf 827491)) (lf 3227925)) (node (node (lf 88859811084653856798556166) (lf 17046683748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153025970829459616) (lf 8560036925811680657422) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 1663147) (lf 1153040263674527792) (lf 1663147) (lf 1663147)) (lf 3408225))) (node (node (node (lf 1630343) (lf 16643981317) (lf 1630343) (lf 1630343)) (node (lf 34637770743823) (lf 1022401787203895308) (lf 34637770743823) (lf 34637770743823)) (node (lf 1062962225558880396) (lf 891794095449096212) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8389566517)) (node (node (lf 5435957261) (lf 1144016568860000314) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 124806381568048) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401625) (lf 1153024869035114522) (lf 5973401625) (lf 5973401625)) (lf 69826975096895)) (node (node (lf 18144022454295) (lf 131953073193006) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570860077) (lf 891789697402585100) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407277777063) (lf 747687703466000420) (lf 131407277777063) (lf 131407277777063)) (lf 3260709)) (node (node (lf 3288670245) (lf 963872580610506782) (lf 3288670245) (lf 3288670245)) (node (lf 1630279) (lf 7969849201842958352398) (lf 1630279) (lf 1630279)) (node (lf 16980484301) (lf 8560289150480558047288) (lf 16980484301) (lf 16980484301)) (lf 3391851))) (node (node (node (lf 1646745) (lf 112159112134686) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715651726) (lf 140752723230734) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439662223) (lf 6789122477532624715798) (lf 122609439662223) (lf 122609439662223)) (lf 16712130791)) (node (node (lf 12013707411) (lf 1080981567239487574) (lf 12013707411) (lf 12013707411)) (node (lf 12819259559) (lf 1022435875822960708) (lf 12819259559) (lf 12819259559)) (node (lf 14899822746) (lf 1153011675298037792) (lf 14899822746) (lf 14899822746)) (lf 1148553160883421374)) (node (node (lf 34636696838159) (lf 117660227125306) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216607263) (lf 1153002877996924942) (lf 69823216607263) (lf 69823216607263)) (node (lf 66528037642313) (lf 891802891542118436) (lf 66528037642313) (lf 66528037642313)) (lf 3227961)) (node (node (lf 3154485291) (lf 9371783753541599313964) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 8191327224318187470862) (lf 1646665) (lf 1646665)) (node (lf 17114734831) (lf 972881979022901310) (lf 17114734831) (lf 17114734831)) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 245767) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 8855355991966666555450) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893214411) (lf 720657310414012436) (lf 13893214411) (lf 13893214411)) (node (lf 141303419347121) (lf 140750776565830) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9887797105876965343236) (lf 1144008872278605868) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686381) (lf 1022408385615937568) (lf 16174686381) (lf 16174686381)) (node (lf 16443285653) (lf 855766398747000854) (lf 16443285653) (lf 16443285653)) (lf 141303956185305)) (node (node (lf 963853893275631750) (lf 13690830878) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515701) (lf 5903597691702104670220) (lf 1515701) (lf 1515701)) (node (lf 6376103969) (lf 855771896305139744) (lf 6376103969) (lf 6376103969)) (lf 3326217)) (node (node (lf 55528894341157) (lf 138552290541646) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685090993) (lf 720654011073822734) (lf 12685090993) (lf 12685090993)) (node (lf 811051) (lf 1153022671488221232) (lf 811051) (lf 811051)) (lf 3359055))) (node (node (node (lf 1155205) (lf 13825531982) (lf 1155205) (lf 1155205)) (node (lf 6936768500368374268044) (lf 1135019264605716556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140365) (lf 1153018271562596372) (lf 51132727140365) (lf 51132727140365)) (node (lf 2023669) (lf 1044953867785830488) (lf 2023669) (lf 2023669))) (node (node (lf 783705509597364358) (lf 98964972798004) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550824099) (lf 124805576359972) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 6493974574551758274586) (lf 119311441649815) (lf 119311441649815)) (lf 14020088513050675347516)) (node (node (lf 10805780629) (lf 126455380754476) (lf 10805780629) (lf 10805780629)) (node (lf 103916399648939) (lf 1153009474932572172) (lf 103916399648939) (lf 103916399648939)) (node (lf 1859747) (lf 1044923081460154400) (lf 1859747) (lf 1859747)) (lf 3162391)) (node (node (lf 11745435815) (lf 139653412798566) (lf 11745435815) (lf 11745435815)) (node (lf 1597507) (lf 7010555459613533536270) (lf 1597507) (lf 1597507)) (node (lf 8389533805) (lf 7010609525898806263864) (lf 8389533805) (lf 8389533805)) (lf 3375461))) (node (node (node (lf 1187975) (lf 16912449541) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 124803965648908) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232238784583) (lf 1153040261795479572) (lf 52232238784583) (lf 52232238784583)) (lf 16712114357)) (node (node (lf 9731956877) (lf 1035940073407561804) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 1022420481854636088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900403601495359512) (lf 1153025968546758682) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 14093884496544365527102)) (node (node (lf 18144022421519) (lf 102266661453876) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091067) (lf 140746884251660) (lf 16980091067) (lf 16980091067)) (node (lf 135805189808295) (lf 7010555471708161441828) (lf 135805189808295) (lf 135805189808295)) (lf 3326247)) (node (node (lf 7046832169) (lf 1080981565829988382) (lf 7046832169) (lf 7046832169)) (node (lf 56630687948871) (lf 7305793436785970806798) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 1153029269363392572) (lf 1957999) (lf 1957999)) (lf 3285391))) (node (node (node (lf 1812045835) (lf 117656804573214) (lf 1812045835) (lf 1812045835)) (node (lf 26941189365801) (lf 1022420479438716948) (lf 26941189365801) (lf 26941189365801)) (node (lf 1071970524325265550) (lf 7969714098252183502870) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 17114783959)) (node (node (lf 801725406134829203) (lf 131950321729636) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 16577454247) (lf 124807857963078) (lf 16577454247) (lf 16577454247)) (node (lf 8523604055) (lf 792721500716531744) (lf 8523604055) (lf 8523604055)) (lf 141304358969585)) (node (node (lf 86441664369572614550798350) (lf 136351925076026) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564847) (lf 6789077437138304417806) (lf 1564847) (lf 1564847)) (node (lf 136905372803303) (lf 1153040262869221412) (lf 136905372803303) (lf 136905372803303)) (lf 3391803)) (node (node (lf 11611234467) (lf 9372080991117006307372) (lf 11611234467) (lf 11611234467)) (node (lf 7047028807) (lf 1153043559927758862) (lf 7047028807) (lf 7047028807)) (node (lf 16040911055) (lf 140750239694910) (lf 16040911055) (lf 16040911055)) (lf 3219847))))) (node (node (node (node (node (lf 286727) (lf 3473789) (lf 286727) (lf 286727)) (node (lf 11745452171) (lf 8486430111093989425198) (lf 11745452171) (lf 11745452171)) (node (lf 7047159881) (lf 675621313334919188) (lf 7047159881) (lf 7047159881)) (node (lf 9372026984762097385646) (lf 1153043563148984382) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10403029131) (lf 131950455947294) (lf 10403029131) (lf 10403029131)) (node (lf 62125695672337) (lf 140752723279892) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434573) (lf 738672807629848598) (lf 62127843434573) (lf 62127843434573)) (lf 2039929)) (node (node (lf 10268876947) (lf 138547391594596) (lf 10268876947) (lf 10268876947)) (node (lf 1107989974287270038) (lf 15234465872) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 69825364418639) (lf 6936804522011184791584) (lf 69825364418639) (lf 69825364418639)) (lf 17249018097)) (node (node (lf 10805772432) (lf 13691027532) (lf 10805772432) (lf 10805772432)) (node (lf 140200551866543) (lf 1153003977508569102) (lf 140200551866543) (lf 140200551866543)) (node (lf 1117024664621465768) (lf 1153022670817132582) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3547567))) (node (node (node (lf 1204363) (lf 11543830572) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 9298086856935755857978) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695947) (lf 7010501419716539875348) (lf 1695947) (lf 1695947)) (node (lf 1153054011731837104) (lf 118753430536272) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 774698310208405636) (lf 95666437914670) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 124805307826208) (lf 1466419) (lf 1466419)) (node (lf 16376168596) (lf 891795194960723990) (lf 16376168596) (lf 16376168596)) (lf 9445854497302812360888)) (node (node (lf 5972893719) (lf 16107044894) (lf 5972893719) (lf 5972893719)) (node (lf 1515673) (lf 666609716033650700) (lf 1515673) (lf 1515673)) (node (lf 6241853473) (lf 882793493264105504) (lf 6241853473) (lf 6241853473)) (lf 3162383)) (node (node (lf 6641602578041397330052) (lf 136353804124246) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248526497) (lf 1153009475066789902) (lf 17248526497) (lf 17248526497)) (node (lf 1941707) (lf 1153029268558086192) (lf 1941707) (lf 1941707)) (lf 3244369))) (node (node (node (lf 122887) (lf 1106020) (lf 122887) (lf 122887)) (node (lf 8707709976289488437388) (lf 1080977167783592014) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 7010609506107596963860) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859763) (lf 140753058463836) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 1116991671687872519) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 1022425978204897318) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568621101254) (lf 1153009475872096282) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 141304224653501)) (node (node (lf 14564139161) (lf 98967723868206) (lf 14564139161) (lf 14564139161)) (node (lf 855787295844221082) (lf 1153018271025725452) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1892455) (lf 1153040262600785952) (lf 1892455) (lf 1892455)) (lf 3490079)) (node (node (lf 15503581351) (lf 139654620758136) (lf 15503581351) (lf 15503581351)) (node (lf 1017924579749298371) (lf 828740402130911246) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 7315693613) (lf 1153025970560024632) (lf 7315693613) (lf 7315693613)) (lf 3359079))) (node (node (node (lf 1253509) (lf 17046741118) (lf 1253509) (lf 1253509)) (node (lf 131403519221927) (lf 140752723214348) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929465414) (lf 7010456384819777716246) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523817079)) (node (node (lf 11879587985) (lf 963883579015348302) (lf 11879587985) (lf 11879587985)) (node (lf 12819308723) (lf 124807186874428) (lf 12819308723) (lf 12819308723)) (node (lf 16711885001) (lf 972862188082102298) (lf 16711885001) (lf 16711885001)) (lf 141304358756543)) (node (node (lf 52231030448159) (lf 126455917625396) (lf 52231030448159) (lf 52231030448159)) (node (lf 16980091061) (lf 5534689832924518449166) (lf 16980091061) (lf 16980091061)) (node (lf 1908841) (lf 7010609514903689986084) (lf 1908841) (lf 1908841)) (lf 3260721)) (node (node (lf 11879653541) (lf 1144046255204073502) (lf 11879653541) (lf 11879653541)) (node (lf 127008023044291) (lf 1153030365788028942) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523735143) (lf 972880879779774524) (lf 8523735143) (lf 8523735143)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 1417261) (lf 9297996781644673400884) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 693635711844433940) (lf 14564270277) (lf 14564270277)) (node (lf 13577312605488510992464) (lf 999906875724660804) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476787339) (lf 783720902088310828) (lf 11476787339) (lf 11476787339)) (node (lf 11879702701) (lf 124804636835862) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 8191147084731138834454) (lf 7583965257) (lf 7583965257)) (lf 13872496543863466033208)) (node (node (lf 1237015) (lf 1117019160351539302) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 17181728848) (lf 1515577) (lf 1515577)) (node (lf 14967038159) (lf 1153022670414479392) (lf 14967038159) (lf 14967038159)) (lf 3514795)) (node (node (lf 11208532131) (lf 138552156323916) (lf 11208532131) (lf 11208532131)) (node (lf 17248542909) (lf 693632413309550606) (lf 17248542909) (lf 17248542909)) (node (lf 1117024664621220008) (lf 1153029267886997542) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3342661))) (node (node (node (lf 1597587) (lf 12080701492) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 9372080998813587701818) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 1153011674492731412) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 122052099670096) (lf 958563) (lf 958563))) (node (node (lf 1171471) (lf 1135002772535476270) (lf 1171471) (lf 1171471)) (node (lf 1482931) (lf 1044959918857977888) (lf 1482931) (lf 1482931)) (node (lf 48934106488855) (lf 1044917583902015510) (lf 48934106488855) (lf 48934106488855)) (lf 9445854496202495295672)) (node (node (lf 3825475609) (lf 95669054717996) (lf 3825475609) (lf 3825475609)) (node (lf 34638710399003) (lf 1153003977374351372) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585318752055656480) (lf 891800693324169248) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3326223)) (node (node (lf 810742502202318980) (lf 16107044964) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 17248428193) (lf 1153011674090078222) (lf 17248428193) (lf 17248428193)) (node (lf 1958059) (lf 1044931877553176624) (lf 1958059) (lf 1958059)) (lf 3277145))) (node (node (node (lf 1171591) (lf 15436144742) (lf 1171591) (lf 1171591)) (node (lf 34637904994343) (lf 9298276023513268551766) (lf 34637904994343) (lf 34637904994343)) (node (lf 112713499443340) (lf 1153024868632461332) (lf 112713499443340) (lf 112713499443340)) (lf 8121131109)) (node (node (lf 5435957263) (lf 102263507681338) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025196665124454420) (lf 1044959919260631078) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 8191147086930162090010) (lf 1777753) (lf 1777753)) (lf 140754468831420)) (node (node (lf 12550627475) (lf 117659421818926) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 855760900383555596) (lf 1548349) (lf 1548349)) (node (lf 108202919607636519910162470) (lf 8560289137286418513952) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3277089)) (node (node (lf 3288670247) (lf 1135002771930857502) (lf 3288670247) (lf 3288670247)) (node (lf 13758931139) (lf 8560136005003482988558) (lf 13758931139) (lf 13758931139)) (node (lf 16980517101) (lf 1044936275599687736) (lf 16980517101) (lf 16980517101)) (lf 3211625))) (node (node (node (lf 1384593) (lf 95666571690014) (lf 1384593) (lf 1384593)) (node (lf 7010555477762724118670) (lf 78071970005006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439695047) (lf 8559982887014198624278) (lf 122609439695047) (lf 122609439695047)) (lf 8523800663)) (node (node (lf 1812127763) (lf 1144027564110495822) (lf 1812127763) (lf 1812127763)) (node (lf 16577454265) (lf 140750239850558) (lf 16577454265) (lf 16577454265)) (node (lf 1818826) (lf 6789140497428692369440) (lf 1818826) (lf 1818826)) (lf 1153061708850118878)) (node (node (lf 34636696870927) (lf 139650057355316) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638576082975) (lf 7010429358823966933006) (lf 34638576082975) (lf 34638576082975)) (node (lf 66528037642343) (lf 1153024869706203172) (lf 66528037642343) (lf 66528037642343)) (lf 3473717)) (node (node (lf 15637815465) (lf 9371756731943835041836) (lf 15637815465) (lf 15637815465)) (node (lf 8486466154191170060422) (lf 1044913185855504398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735087) (lf 1153049060572987452) (lf 8523735087) (lf 8523735087)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 33538393350157) (lf 9298276004821570879540) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 6789122476433113088020) (lf 5302231115) (lf 5302231115)) (node (lf 132507192074417) (lf 1153049061109858372) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1155085) (lf 927836090164428844) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 124804905173018) (lf 16174686383) (lf 16174686383)) (node (lf 16443449541) (lf 1153024868766679062) (lf 16443449541) (lf 16443449541)) (lf 141303956283625)) (node (node (lf 10256777027746147745798) (lf 11677319198) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11511308765289616048152) (lf 17181728860) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139652943757518) (lf 1153024869437767712) (lf 139652943757518) (lf 139652943757518)) (lf 3227913)) (node (node (lf 1351717) (lf 126457662455886) (lf 1351717) (lf 1351717)) (node (lf 12819243169) (lf 6493974567954688507918) (lf 12819243169) (lf 12819243169)) (node (lf 909411) (lf 6936804530807277813808) (lf 909411) (lf 909411)) (lf 3342663))) (node (node (node (lf 172037) (lf 13825064965) (lf 172037) (lf 172037)) (node (lf 130304812884133) (lf 1035940071327170636) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132458688525) (lf 6936768486617095995412) (lf 51132458688525) (lf 51132458688525)) (node (lf 811059) (lf 140752387293264) (lf 811059) (lf 811059))) (node (node (lf 81605370723237347941498886) (lf 918833289090400308) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1532083) (lf 1022420480512458788) (lf 1532083) (lf 1532083)) (node (lf 135804653084887) (lf 8560289131788860375062) (lf 135804653084887) (lf 135804653084887)) (lf 2072701)) (node (node (lf 10805780631) (lf 113261241024556) (lf 10805780631) (lf 10805780631)) (node (lf 94905178115550791936065562) (lf 720652911562194956) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 843875) (lf 972865486348484640) (lf 843875) (lf 843875)) (lf 3277077)) (node (node (lf 10847144904496058220550) (lf 131956831289446) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1153025970829394080) (lf 1153012773601722382) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 1071986468854513834) (lf 140749300269104) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3473761))) (node (node (node (lf 335889) (lf 16644087928) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 1022405085738827788) (lf 34637770711055) (lf 34637770711055)) (node (lf 129756131000460) (lf 999880487445594132) (lf 129756131000460) (lf 129756131000460)) (lf 7852564533)) (node (node (lf 3288604689) (lf 927853682350473292) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447573) (lf 124806381666352) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882121) (lf 855768596964950042) (lf 66526426882121) (lf 66526426882121)) (lf 14093884496544902529118)) (node (node (lf 18144022454287) (lf 136351119769646) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810925) (lf 1153030365653811212) (lf 68723570810925) (lf 68723570810925)) (node (lf 135805324288199) (lf 1153012775078117412) (lf 135805324288199) (lf 135805324288199)) (lf 3162407)) (node (node (lf 3825541157) (lf 1135009369000722462) (lf 3825541157) (lf 3825541157)) (node (lf 56629748359235) (lf 855762000700489742) (lf 56629748359235) (lf 56629748359235)) (node (lf 16980484269) (lf 1153043562746331192) (lf 16980484269) (lf 16980484269)) (lf 3441003))) (node (node (node (lf 1646761) (lf 112159246352414) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715618958) (lf 1022405086275698708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606491791) (lf 7010483406417541988374) (lf 131406606491791) (lf 131406606491791)) (lf 16712130775)) (node (node (lf 10403111059) (lf 1117010364258517078) (lf 10403111059) (lf 10403111059)) (node (lf 12819259543) (lf 124807723843652) (lf 12819259543) (lf 12819259543)) (node (lf 8389369933) (lf 1153012774809681952) (lf 8389369933) (lf 8389369933)) (lf 141304359002361)) (node (node (lf 52228882882575) (lf 12483067962) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564859) (lf 5682272792713718054926) (lf 1564859) (lf 1564859)) (node (lf 66528037642281) (lf 999889283538616356) (lf 66528037642281) (lf 66528037642281)) (lf 3277113)) (node (node (lf 3959791659) (lf 9298077842039919706156) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 1153040261392826382) (lf 4899528773) (lf 4899528773)) (node (lf 16175194319) (lf 104459779309630) (lf 16175194319) (lf 16175194319)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 1105950) (lf 1138823) (lf 1138823)) (node (lf 90673421238057828838834188) (lf 9150503897146556252218) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980291) (lf 8560009907512451268628) (lf 13758980291) (lf 13758980291)) (node (lf 141303419314353) (lf 999907975236386886) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 81000834017446539126980612) (lf 810743599364210734) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030833297) (lf 1022413883174158368) (lf 132503030833297) (lf 132503030833297)) (node (lf 16376332484) (lf 8191210135125922136086) (lf 16376332484) (lf 16376332484)) (lf 141303956185273)) (node (node (lf 1253401) (lf 13825064990) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 639588118269378572) (lf 12416622761) (lf 12416622761)) (node (lf 6376071249) (lf 8191210140623480274976) (lf 6376071249) (lf 6376071249)) (lf 3195149)) (node (node (lf 88253503491431971867082756) (lf 139651802185806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685090977) (lf 7969714093854136991758) (lf 12685090977) (lf 12685090977)) (node (lf 614443) (lf 1153024870511509552) (lf 614443) (lf 614443)) (lf 3408207))) (node (node (node (lf 1220741) (lf 14362001413) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488486564) (lf 8855473095452583051340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59929625468997) (lf 7010591491709087449108) (lf 59929625468997) (lf 59929625468997)) (node (lf 2007267) (lf 140751984623704) (lf 2007267) (lf 2007267))) (node (node (lf 927820697673220230) (lf 98962757812231) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550824083) (lf 1044959919126413348) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 7010483408616565243930) (lf 135804250415255) (lf 135804250415255)) (lf 14020088513050675216444)) (node (node (lf 12416393365) (lf 131952938975276) (lf 12416393365) (lf 12416393365)) (node (lf 103916399648923) (lf 738667310071709708) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731139018789) (lf 140748226428960) (lf 57731139018789) (lf 57731139018789)) (lf 3211543)) (node (node (lf 127005338443943) (lf 136355548954736) (lf 127005338443943) (lf 127005338443943)) (node (lf 4765294659) (lf 8191147080333092323342) (lf 4765294659) (lf 4765294659)) (node (lf 7584194637) (lf 846777890384609336) (lf 7584194637) (lf 7584194637)) (lf 3391845))) (node (node (node (lf 1253511) (lf 16912523388) (lf 1253511) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 1022435872064864268) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 140747421220884) (lf 44535523106831) (lf 44535523106831)) (lf 2072821)) (node (node (lf 10805715087) (lf 1080976069681348684) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759956) (lf 1022424879901212728) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 972862187813601306) (lf 14564384969) (lf 14564384969)) (lf 115457101795695841518534718)) (node (node (lf 34636831121431) (lf 112162266251316) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399665325) (lf 972854491500707852) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076870068535266394310) (lf 1153018272636338212) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440941)) (node (node (lf 7046897705) (lf 1117010363385823262) (lf 7046897705) (lf 7046897705)) (node (lf 98530627489893313900199942) (lf 882783597659455502) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211047) (lf 1153030368875036732) (lf 7584211047) (lf 7584211047)) (lf 3375473))) (node (node (node (lf 2885787659) (lf 8926298142) (lf 2885787659) (lf 2885787659)) (node (lf 62125695688749) (lf 1022424877485293588) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978770998050958) (lf 720658409925640214) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2089207)) (node (node (lf 1220629) (lf 131948912345095) (lf 1220629) (lf 1220629)) (node (lf 16577454231) (lf 124807858061382) (lf 16577454231) (lf 16577454231)) (node (lf 6376054815) (lf 7969786161343779700768) (lf 6376054815) (lf 6376054815)) (lf 17249067257)) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (node (lf 2089151) (lf 7010438366023221690382) (lf 2089151) (lf 2089151)) (node (lf 132506789404841) (lf 140748494962724) (lf 132506789404841) (lf 132506789404841)) (lf 3440955)) (node (node (lf 12550774955) (lf 6862999539014284247086) (lf 12550774955) (lf 12550774955)) (node (lf 5436416069) (lf 1153049057485979662) (lf 5436416069) (lf 5436416069)) (node (lf 16040911023) (lf 972881979291402302) (lf 16040911023) (lf 16040911023)) (lf 3375485))))) (node (node (node (node (node (lf 548871) (lf 3506557) (lf 548871) (lf 548871)) (node (lf 12550758563) (lf 9150548926545760272430) (lf 12550758563) (lf 12550758563)) (node (lf 13490512069) (lf 8559964871516177481748) (lf 13490512069) (lf 13490512069)) (node (lf 1974385) (lf 1153049060707205182) (lf 1974385) (lf 1974385))) (node (node (lf 11476770955) (lf 138547525812254) (lf 11476770955) (lf 11476770955)) (node (lf 11215841098488869093392) (lf 1022405086409916438) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 7583965263) (lf 1153011674626949142) (lf 7583965263) (lf 7583965263)) (lf 66527500640313)) (node (node (lf 12147925139) (lf 139646903238756) (lf 12147925139) (lf 12147925139)) (node (lf 1107986675349635222) (lf 124809468690512) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232641437727) (lf 828750297735561248) (lf 52232641437727) (lf 52232641437727)) (lf 1157564759124410608)) (node (node (lf 1335331) (lf 126457528238156) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 5903651735997144842254) (lf 17114325167) (lf 17114325167)) (node (lf 1080992019110232232) (lf 1153024869840420902) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3195205))) (node (node (node (lf 1335435) (lf 11678031918) (lf 1335435) (lf 1335435)) (node (lf 103915460059277) (lf 9298122885732774887482) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 738671708118220820) (lf 13893197963) (lf 13893197963)) (node (lf 1153054011731804336) (lf 999917870841004112) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 918813498284261508) (lf 1035923580733145134) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 1022435873407041568) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 891795195766030358) (lf 1761367) (lf 1761367)) (lf 9445854497302812229816)) (node (node (lf 2214797333) (lf 16643981342) (lf 2214797333) (lf 2214797333)) (node (lf 2039993) (lf 1153002877862707212) (lf 2039993) (lf 2039993)) (node (lf 6241787937) (lf 1153029267484344352) (lf 6241787937) (lf 6241787937)) (lf 3211535)) (node (node (lf 774711505958748292) (lf 138552827412566) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12416589985) (lf 6493992582353198022670) (lf 12416589985) (lf 12416589985)) (node (lf 1941675) (lf 1153030368069730352) (lf 1941675) (lf 1941675)) (lf 3260753))) (node (node (node (lf 188423) (lf 15435874309) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 9372026966613175435342) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 846758099175309332) (lf 112713566560397) (lf 112713566560397)) (node (lf 135256306630834) (lf 1153049062854688862) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 1140973581) (lf 1144013270325116980) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 91266109538342) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568621101206) (lf 1153011674895384602) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 140754468897004)) (node (node (lf 7969822190145161576596) (lf 102266258800686) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 855787295844155546) (lf 828739302619283468) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 57731273252903) (lf 999887084515459104) (lf 57731273252903) (lf 57731273252903)) (lf 3178785)) (node (node (lf 8486285992611741450374) (lf 139654889193596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 8560117990604973473806) (lf 1613893) (lf 1613893)) (node (lf 8389501005) (lf 882806687403638840) (lf 8389501005) (lf 8389501005)) (lf 3408231))) (node (node (node (lf 1384581) (lf 17046683655) (lf 1384581) (lf 1384581)) (node (lf 105015240155279) (lf 1022405085873045518) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364581849158054887438) (lf 693636811356061718) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 8121147495)) (node (node (lf 1204243) (lf 113258623959118) (lf 1204243) (lf 1204243)) (node (lf 12416606359) (lf 140752723607612) (lf 12416606359) (lf 12416606359)) (node (lf 16711884953) (lf 1153043560733065242) (lf 16711884953) (lf 16711884953)) (lf 140204310388959)) (node (node (lf 17044242358287) (lf 131953475846196) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091053) (lf 5903624714399380570126) (lf 16980091053) (lf 16980091053)) (node (lf 62129454243941) (lf 846766895268331556) (lf 62129454243941) (lf 62129454243941)) (lf 3309873)) (node (node (lf 12416524453) (lf 6862972516317008347180) (lf 12416524453) (lf 12416524453)) (node (lf 127008023109831) (lf 972855590743834638) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927759) (lf 1153040264479834172) (lf 7449927759) (lf 7449927759)) (lf 3506545)))) (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 9371783757939645825076) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012101) (lf 8559982885914686996500) (lf 15638012101) (lf 15638012101)) (node (lf 13577312605488510992432) (lf 1044942872669454404) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624270987) (lf 810742499852582956) (lf 13624270987) (lf 13624270987)) (node (lf 132503030849709) (lf 1044959918186889238) (lf 132503030849709) (lf 132503030849709)) (node (lf 7583965201) (lf 1153018271696814102) (lf 7583965201) (lf 7583965201)) (lf 141303956300009)) (node (node (lf 47830836371475) (lf 1144040758115811430) (lf 47830836371475) (lf 47830836371475)) (node (lf 66524279119897) (lf 124809066020952) (lf 66524279119897) (lf 66524279119897)) (node (lf 17114587351) (lf 846764696245076000) (lf 17114587351) (lf 17114587351)) (lf 3383707)) (node (node (lf 11476967587) (lf 139651667968076) (lf 11476967587) (lf 11476967587)) (node (lf 12819308721) (lf 7969687072256372719630) (lf 12819308721) (lf 12819308721)) (node (lf 909421) (lf 999890383050244134) (lf 909421) (lf 909421)) (lf 3162439))) (node (node (node (lf 1597603) (lf 12482723845) (lf 1597603) (lf 1597603)) (node (lf 103915728511117) (lf 927853680135880780) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921869) (lf 7010510426915794632724) (lf 44535388921869) (lf 44535388921869)) (node (lf 958515) (lf 127550328897616) (lf 958515) (lf 958515))) (node (node (lf 43433863667727) (lf 1144009971790233646) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550840499) (lf 140752723378208) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 140747555340310) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1024123)) (node (node (lf 5972959257) (lf 98967589650476) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665770) (lf 1153006176397639692) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1585318752055590944) (lf 8191246169420499304480) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3178773)) (node (node (lf 1368103) (lf 16643981412) (lf 1368103) (lf 1368103)) (node (lf 855787295642878112) (lf 6936723447322287325198) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1859787) (lf 140749300170800) (lf 1859787) (lf 1859787)) (lf 3318163))) (node (node (node (lf 1237127) (lf 16107044871) (lf 1237127) (lf 1237127)) (node (lf 26941189316623) (lf 1135039055815114852) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062962225558880396) (lf 855765298430066708) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121131061)) (node (node (lf 2214731789) (lf 1080966174076698682) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740181) (lf 1022424879364341808) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401673) (lf 1153018271965249562) (lf 5973401673) (lf 5973401673)) (lf 139104597409980)) (node (node (lf 12550627467) (lf 11677761582) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 882782498147827724) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563297027211302) (lf 1153043561135718432) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178789)) (node (node (lf 3825541159) (lf 837768490630152222) (lf 3825541159) (lf 3825541159)) (node (lf 13758963909) (lf 1153024868229808142) (lf 13758963909) (lf 13758963909)) (node (lf 16175177933) (lf 1153040264211398712) (lf 16175177933) (lf 16175177933)) (lf 3309929))) (node (node (node (lf 1646737) (lf 102263507337246) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715651750) (lf 124804099866638) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609439694991) (lf 1153006177068728342) (lf 122609439694991) (lf 122609439694991)) (lf 7986798679)) (node (node (lf 10134659219) (lf 117656670470230) (lf 10134659219) (lf 10134659219)) (node (lf 12416508055) (lf 1022425980218163268) (lf 12416508055) (lf 12416508055)) (node (lf 1818778) (lf 6936714450018637217824) (lf 1818778) (lf 1818778)) (lf 1153061708850118846)) (node (node (lf 52228882915343) (lf 112162668904506) (lf 52228882915343) (lf 52228882915343)) (node (lf 69823216705583) (lf 666610815545278478) (lf 69823216705583) (lf 69823216705583)) (node (lf 66528037642341) (lf 1153025969217847332) (lf 66528037642341) (lf 66528037642341)) (lf 3178809)) (node (node (lf 15637881001) (lf 7527109346167288709164) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489772093574) (lf 140747018469390) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449731119) (lf 882809985938522174) (lf 7449731119) (lf 7449731119)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 33538124849165) (lf 9372080995515052818484) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167996995) (lf 6936696429023057936404) (lf 5167996995) (lf 5167996995)) (node (lf 141303419347177) (lf 108857825820742) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 42334217707533) (lf 94566926286892) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686313) (lf 124804905271322) (lf 11879686313) (lf 11879686313)) (node (lf 14564237461) (lf 855766397941694486) (lf 14564237461) (lf 14564237461)) (lf 141303956283609)) (node (node (lf 10256777031044749778950) (lf 12080021534) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1405189058262794264) (lf 140752723886174) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6376104025) (lf 855771895499833376) (lf 6376104025) (lf 6376104025)) (lf 3260681)) (node (node (lf 29140078370853) (lf 131955220676686) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248542897) (lf 6789122473134578204686) (lf 17248542897) (lf 17248542897)) (node (lf 909387) (lf 7010591507102250238000) (lf 909387) (lf 909387)) (lf 3391821))) (node (node (node (lf 303109) (lf 13825515598) (lf 303109) (lf 303109)) (node (lf 130303739076749) (lf 1080976068271964236) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132727140421) (lf 7010555462912068419604) (lf 51132727140421) (lf 51132727140421)) (node (lf 679987) (lf 140753058463824) (lf 679987) (lf 679987))) (node (node (lf 113811198713999) (lf 927840488210939956) (lf 113811198713999) (lf 113811198713999)) (node (lf 1466531) (lf 90166597910564) (lf 1466531) (lf 1466531)) (node (lf 122610110881943) (lf 1153043560464629782) (lf 122610110881943) (lf 122610110881943)) (lf 68727329235005)) (node (node (lf 12416393367) (lf 117659287601196) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 7969714092754625363980) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892579) (lf 87967104892960) (lf 1892579) (lf 1892579)) (lf 3293461)) (node (node (lf 10847144907794660253702) (lf 136354877866086) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1153025970560958624) (lf 6789194530728616263694) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 1941613) (lf 1153043562209460272) (lf 1941613) (lf 1941613)) (lf 3490145))) (node (node (node (lf 79791760605869320014184452) (lf 16643981319) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 1022413881831981068) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1695823) (lf 1044916484390387732) (lf 1695823) (lf 1695823)) (lf 16980582645)) (node (node (lf 5436088337) (lf 112159112331340) (lf 5436088337) (lf 5436088337)) (node (lf 101716973625493) (lf 1044959919931719728) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901705) (lf 7969849208440028119066) (lf 8120901705) (lf 8120901705)) (lf 14093884496544902529086)) (node (node (lf 34636831121435) (lf 138550143057966) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685107381) (lf 999876089399083020) (lf 12685107381) (lf 12685107381)) (node (lf 128108608413863) (lf 6789194542823244169252) (lf 128108608413863) (lf 128108608413863)) (lf 3211559)) (node (node (lf 7046766629) (lf 927853678659469342) (lf 7046766629) (lf 7046766629)) (node (lf 47834058006599) (lf 8560145012202737745934) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906480301) (lf 1153025970828460092) (lf 15906480301) (lf 15906480301)) (lf 3457387))) (node (node (node (lf 7379454317793767374980) (lf 113258623778846) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959233624260750) (lf 1022407285298987028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770998051014) (lf 7305631311597431685142) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2040055)) (node (node (lf 12013723795) (lf 1144031962157006934) (lf 12013723795) (lf 12013723795)) (node (lf 12013854871) (lf 1044959921273897028) (lf 12013854871) (lf 12013854871)) (node (lf 1826911) (lf 6789194540624220913696) (lf 1826911) (lf 1826911)) (lf 141304359002353)) (node (node (lf 52231030431767) (lf 126456320278586) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819325103) (lf 5903633721598635327502) (lf 12819325103) (lf 12819325103)) (node (lf 108807751456828358694338600) (lf 1044925280483409956) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309881)) (node (node (lf 3959808043) (lf 8486466138791496826924) (lf 3959808043) (lf 3959808043)) (node (lf 5436416071) (lf 999877188910809102) (lf 5436416071) (lf 5436416071)) (node (lf 16175194287) (lf 999903577189777470) (lf 16175194287) (lf 16175194287)) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 11543085061) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 7896134307331279798330) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679563) (lf 1153009475469443092) (lf 1679563) (lf 1679563)) (node (lf 1153054011731837160) (lf 140750776664134) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 95117487743115) (lf 837765197128482862) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686377) (lf 1022418281220735008) (lf 16174686377) (lf 16174686377)) (node (lf 14497120404) (lf 8560145016600784257046) (lf 14497120404) (lf 14497120404)) (lf 141303956054201)) (node (node (lf 1677910037) (lf 14362001438) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 1152999579327774732) (lf 12416622745) (lf 12416622745)) (node (lf 6376071201) (lf 8560145022098342395936) (lf 6376071201) (lf 6376071201)) (lf 3244301)) (node (node (lf 95119098552483) (lf 14362116182) (lf 95119098552483) (lf 95119098552483)) (node (lf 17248526521) (lf 720654011879129102) (lf 17248526521) (lf 17248526521)) (node (lf 109412288176133264657432618) (lf 855780691592855600) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3440975))) (node (node (node (lf 1351813) (lf 14362001415) (lf 1351813) (lf 1351813)) (node (lf 8707655931444491223180) (lf 9150621000632472748108) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458639373) (lf 828743700665794580) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007219) (lf 1153043564893814872) (lf 2007219) (lf 2007219))) (node (node (lf 7600842263877932630150) (lf 1035926879402246196) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 140752723410980) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 720660608143589402) (lf 122609976533143) (lf 122609976533143)) (lf 14020088513050138345532)) (node (node (lf 14563877013) (lf 136350985551916) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276699) (lf 1153011673955860492) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280644) (lf 972865486616985632) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227927)) (node (node (lf 11745419427) (lf 138554572243056) (lf 11745419427) (lf 11745419427)) (node (lf 5570617411) (lf 8560081961807954444302) (lf 5570617411) (lf 5570617411)) (node (lf 7584194605) (lf 846777891189915704) (lf 7584194605) (lf 7584194605)) (lf 3424613))) (node (node (node (lf 1384583) (lf 16912449543) (lf 1384583) (lf 1384583)) (node (lf 97318524510351) (lf 124803965747212) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784527) (lf 1153049057888632852) (lf 52232238784527) (lf 52232238784527)) (lf 16980549813)) (node (node (lf 11879456911) (lf 1117004866700378188) (lf 11879456911) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 101161714188344) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885015) (lf 84668570009626) (lf 16711885015) (lf 16711885015)) (lf 141304358953183)) (node (node (lf 52229017165847) (lf 113261777895476) (lf 52229017165847) (lf 52229017165847)) (node (lf 139100906021045) (lf 1153040261258608652) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870068535266394278) (lf 7010591500505180471332) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457325)) (node (node (lf 11342766245) (lf 126450683117598) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 8191237152325639897102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523751535) (lf 972880879511273532) (lf 8523751535) (lf 8523751535)) (lf 3408241))) (node (node (node (lf 5033271307) (lf 9060515870) (lf 5033271307) (lf 5033271307)) (node (lf 62125695688745) (lf 81370504888340) (lf 62125695688745) (lf 62125695688745)) (node (lf 1071978770998018190) (lf 8191075027137100775446) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16577781975)) (node (node (lf 1243006692703223812) (lf 131950455947364) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16577257623) (lf 1044959921408114758) (lf 16577257623) (lf 16577257623)) (node (lf 8523604047) (lf 8191147090228696973344) (lf 8523604047) (lf 8523604047)) (lf 17249067249)) (node (node (lf 2214846489) (lf 139650460008506) (lf 2214846489) (lf 2214846489)) (node (lf 17114325167) (lf 675618014800035854) (lf 17114325167) (lf 17114325167)) (node (lf 136905372803273) (lf 1153049058962374692) (lf 136905372803273) (lf 136905372803273)) (lf 3473723)) (node (node (lf 11611234443) (lf 9297996778346138517550) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 5903633724897170210836) (lf 7047028805) (lf 7047028805)) (node (lf 17114718415) (lf 8191327250706466537534) (lf 17114718415) (lf 17114718415)) (lf 3391869))))) (node (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 12550758539) (lf 8855473078959908634670) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 1153003977911222292) (lf 14564270279) (lf 14564270279)) (node (lf 62129856913457) (lf 891820483728162884) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624254603) (lf 139646903238686) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914795094032) (lf 1022424877619511318) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 7583965261) (lf 1153012774138593302) (lf 7583965261) (lf 7583965261)) (lf 13872496543863466164312)) (node (node (lf 12147957909) (lf 1080990363332509798) (lf 12147957909) (lf 12147957909)) (node (lf 1107989974287171734) (lf 127558583386192) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825364418591) (lf 828750298540867616) (lf 69825364418591) (lf 69825364418591)) (lf 3195139)) (node (node (lf 2617548835) (lf 131955086458956) (lf 2617548835) (lf 2617548835)) (node (lf 12819341489) (lf 6493947546356924235790) (lf 12819341489) (lf 12819341489)) (node (lf 1117020816129196200) (lf 1153025969352065062) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3227973))) (node (node (node (lf 1597579) (lf 11678048302) (lf 1597579) (lf 1597579)) (node (lf 103915728511141) (lf 1135009369001066554) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663171) (lf 738671708923527188) (lf 1663171) (lf 1663171)) (node (lf 1153054011597586608) (lf 1044953867785797712) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 918828891447050372) (lf 1080959577006932014) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959840803) (lf 124805307924512) (lf 3959840803) (lf 3959840803)) (node (lf 48934106587207) (lf 82469546754070) (lf 48934106587207) (lf 48934106587207)) (lf 9187586568371679461560)) (node (node (lf 3825410069) (lf 16912449566) (lf 3825410069) (lf 3825410069)) (node (lf 16711622837) (lf 5903633720499123699724) (lf 16711622837) (lf 16711622837)) (node (lf 5973352481) (lf 891800692518862880) (lf 5973352481) (lf 5973352481)) (lf 3244303)) (node (node (lf 810740302977712260) (lf 139652339056726) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 17248493745) (lf 738668409583337486) (lf 17248493745) (lf 17248493745)) (node (lf 1958115) (lf 972874282441506864) (lf 1958115) (lf 1958115)) (lf 3162451))) (node (node (node (lf 319495) (lf 15436128358) (lf 319495) (lf 319495)) (node (lf 26941189349415) (lf 9298194958719975735382) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886822541) (lf 846758099980615700) (lf 130305886822541) (lf 130305886822541)) (lf 2007157)) (node (node (lf 2214731791) (lf 918836587491065914) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337380) (lf 124805710479398) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108004270018969750) (lf 7010555466210603302938) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1153060609204256956)) (node (node (lf 1269787) (lf 112161863598126) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 846753701128798220) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 108203214782563847118798918) (lf 1044923081460252704) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211553)) (node (node (lf 1384489) (lf 810742494416699422) (lf 1384489) (lf 1384489)) (node (lf 11953832472922519257092) (lf 1153022669206519822) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8389500973) (lf 972878680488017976) (lf 8389500973) (lf 8389500973)) (lf 3424615))) (node (node (node (lf 1646725) (lf 17046757502) (lf 1646725) (lf 1646725)) (node (lf 131403519221903) (lf 1022413881966198798) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 7969687076654419230742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8121147479)) (node (node (lf 1543675923) (lf 1135020364721520718) (lf 1543675923) (lf 1543675923)) (node (lf 12819308711) (lf 104460249071678) (lf 12819308711) (lf 12819308711)) (node (lf 1117012018962432152) (lf 1153049058291286042) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 140204310257855)) (node (node (lf 34636696870935) (lf 136351522422836) (lf 34636696870935) (lf 34636696870935)) (node (lf 1135011022429913260) (lf 6124985643284297842702) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 66527500755045) (lf 846766896073637924) (lf 66527500755045) (lf 66527500755045)) (lf 3375413)) (node (node (lf 15637749925) (lf 9297942734051098345516) (lf 15637749925) (lf 15637749925)) (node (lf 7896134315035445444742) (lf 78071500242958) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927727) (lf 140750105575484) (lf 7449927727) (lf 7449927727)) (lf 3424627)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 33538393350181) (lf 7600977391653600460852) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638143177) (lf 6051252713483388846100) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510795824) (lf 140750642348100) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11476885643) (lf 837764097616855084) (lf 11476885643) (lf 11476885643)) (node (lf 11879702697) (lf 1022405086678351898) (lf 11879702697) (lf 11879702697)) (node (lf 101553901283135817486237712) (lf 828744800177422358) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 141303956299993)) (node (node (lf 10256524826167014998022) (lf 1135039056553410672) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1405154423310975000) (lf 124809468690524) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 17114587343) (lf 7969840204539308245024) (lf 17114587343) (lf 17114587343)) (lf 3178761)) (node (node (lf 12013838499) (lf 117661569302606) (lf 12013838499) (lf 12013838499)) (node (lf 12819308705) (lf 8559982882616152113166) (lf 12819308705) (lf 12819308705)) (node (lf 893003) (lf 140748629082150) (lf 893003) (lf 893003)) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 12483354682) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 9150512914241415659596) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458688581) (lf 1153012774004375572) (lf 51132458688581) (lf 51132458688581)) (node (lf 974947) (lf 17180622928) (lf 974947) (lf 974947))) (node (node (lf 81604190059559036492267526) (lf 837768495663366196) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170915) (lf 1022408385884373028) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215052822) (lf 1153040261929697302) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1040507)) (node (node (lf 5973155865) (lf 102266124582956) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665754) (lf 6493974566855176880140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585318751787155488) (lf 8560181050895361425440) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3195157)) (node (node (lf 10846892702916925472774) (lf 16912449636) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1153025970829459632) (lf 747675608838094862) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 1859755) (lf 972874282710007856) (lf 1859755) (lf 1859755)) (lf 3375457))) (node (node (node (lf 1368199) (lf 16107233392) (lf 1368199) (lf 1368199)) (node (lf 34637904994319) (lf 1022399588180606988) (lf 34637904994319) (lf 34637904994319)) (node (lf 129756131049612) (lf 882786896194338836) (lf 129756131049612) (lf 129756131049612)) (lf 8389566565)) (node (node (lf 3288473613) (lf 1116994971095728186) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995733) (lf 1022425978875985968) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901719) (lf 1153022670011826202) (lf 8120901719) (lf 8120901719)) (lf 2089087)) (node (node (lf 102264984453258) (lf 126455514972206) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860085) (lf 1153029266142167052) (lf 68723570860085) (lf 68723570860085)) (node (lf 131407277777095) (lf 1153049058693939232) (lf 131407277777095) (lf 131407277777095)) (lf 3195173)) (node (node (lf 7046766631) (lf 927843783054671902) (lf 7046766631) (lf 7046766631)) (node (lf 918844288368394372) (lf 855761999895183374) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175177901) (lf 140749837140024) (lf 16175177901) (lf 16175177901)) (lf 3359083))) (node (node (node (lf 1384601) (lf 102263641554974) (lf 1384601) (lf 1384601)) (node (lf 8781442908838841073806) (lf 124804099964942) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131406606491847) (lf 6493974572352735019030) (lf 131406606491847) (lf 131406606491847)) (lf 17114800375)) (node (node (lf 10403094675) (lf 1035945570965700694) (lf 10403094675) (lf 10403094675)) (node (lf 16577405079) (lf 124807723745348) (lf 16577405079) (lf 16577405079)) (node (lf 1654938) (lf 738678305187987488) (lf 1654938) (lf 1654938)) (lf 1153061708849987774)) (node (node (lf 52231030431771) (lf 113262180548666) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216705567) (lf 8559955861018387841038) (lf 69823216705567) (lf 69823216705567)) (node (lf 66527500738633) (lf 882795692287361060) (lf 66527500738633) (lf 66527500738633)) (lf 3211577)) (node (node (lf 1400875) (lf 9150422824656682041388) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 972855591012335630) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 891817185998585918) (lf 16175194343) (lf 16175194343)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 245765) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 7600977394952135344186) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167996939) (lf 720657309608706068) (lf 5167996939) (lf 5167996939)) (node (lf 132507057856689) (lf 1044943972181082182) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9887652990688889487364) (lf 1080958477495304236) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879686289) (lf 1022407286104293408) (lf 11879686289) (lf 11879686289)) (node (lf 16443449493) (lf 7969849206241004863510) (lf 16443449493) (lf 16443449493)) (lf 136905641238745)) (node (node (lf 14429642899) (lf 12482723870) (lf 14429642899) (lf 14429642899)) (node (lf 11511308765289616048152) (lf 140753059471464) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6376104017) (lf 7969849211738563002400) (lf 6376104017) (lf 6376104017)) (lf 3293449)) (node (node (lf 55528894308389) (lf 136353267253326) (lf 55528894308389) (lf 55528894308389)) (node (lf 17248542881) (lf 7010483402019495477262) (lf 17248542881) (lf 17248542881)) (node (lf 909355) (lf 8191183127821809025072) (lf 909355) (lf 909355)) (lf 3457357))) (node (node (node (lf 565253) (lf 13825064967) (lf 565253) (lf 565253)) (node (lf 130304812884109) (lf 1117004865827799116) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 792714903646765076) (lf 44535388872717) (lf 44535388872717)) (node (lf 111830139851395718072385586) (lf 999917870841036888) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113811198697611) (lf 927840488345157684) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466515) (lf 124805576261668) (lf 1466515) (lf 1466515)) (node (lf 135804250415303) (lf 1153049058022850582) (lf 135804250415303) (lf 135804250415303)) (lf 14020088513050675347548)) (node (node (lf 14563877015) (lf 11543543852) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559963) (lf 8560009903114404757516) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859779) (lf 999887084515360800) (lf 1859779) (lf 1859779)) (lf 3326229)) (node (node (lf 10847144907794593103878) (lf 138553901154406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153024871049330848) (lf 6936768483318561112078) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 7584194661) (lf 1153049059767681072) (lf 7584194661) (lf 7584194661)) (lf 3514795))) (node (node (node (lf 1106053) (lf 16644104312) (lf 1106053) (lf 1106053)) (node (lf 91277957880799342247591950) (lf 1022424876948422668) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535523139655) (lf 140747421122580) (lf 44535523139655) (lf 44535523139655)) (lf 2040053)) (node (node (lf 5436219409) (lf 112159246549068) (lf 5436219409) (lf 5436219409)) (node (lf 6936804533563976614036) (lf 140752723509296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120901657) (lf 8191210137324945391642) (lf 8120901657) (lf 8120901657)) (lf 14093884496544902398014)) (node (node (lf 52229017165851) (lf 139649654702126) (lf 52229017165851) (lf 52229017165851)) (node (lf 12685107373) (lf 1044912086343876620) (lf 12685107373) (lf 12685107373)) (node (lf 131407143297191) (lf 6936768495413189017636) (lf 131407143297191) (lf 131407143297191)) (lf 3309863)) (node (node (lf 3825606697) (lf 1080977167783411742) (lf 3825606697) (lf 3825606697)) (node (lf 56630687899719) (lf 1153025967741452302) (lf 56630687899719) (lf 56630687899719)) (node (lf 1135039063399170220) (lf 882808886426894396) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3539307))) (node (node (node (lf 1006739467) (lf 113258757996574) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 1022418280415428628) (lf 1450033) (lf 1450033)) (node (lf 999912930287337614) (lf 720658409120333846) (lf 999912930287337614) (lf 999912930287337614)) (lf 17114783975)) (node (node (lf 12013756563) (lf 126452763508836) (lf 12013756563) (lf 12013756563)) (node (lf 12819161239) (lf 140752723673156) (lf 12819161239) (lf 12819161239)) (node (lf 6376054863) (lf 7010555469509138186272) (lf 6376054863) (lf 6376054863)) (lf 17249067261)) (node (node (lf 52231030431759) (lf 131953878499386) (lf 52231030431759) (lf 52231030431759)) (node (lf 17114325179) (lf 6493929531958414721038) (lf 17114325179) (lf 17114325179)) (node (lf 108807751488355205487591464) (lf 140748494864420) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359035)) (node (node (lf 11745468587) (lf 9298276000423524368428) (lf 11745468587) (lf 11745468587)) (node (lf 5973286983) (lf 140747018567694) (lf 5973286983) (lf 5973286983)) (node (lf 17114718439) (lf 1044939574134571070) (lf 17114718439) (lf 17114718439)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 11543814188) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 8855364999165921312826) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 6493992585651732906004) (lf 13758980235) (lf 13758980235)) (node (lf 9445818464107210014896) (lf 1153043563685855302) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 112711552835723) (lf 918829990421299246) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686353) (lf 1022424878290599968) (lf 16174686353) (lf 16174686353)) (node (lf 16376332436) (lf 1153025968278323222) (lf 16376332436) (lf 16376332436)) (lf 136904835801273)) (node (node (lf 2214797335) (lf 819230) (lf 2214797335) (lf 2214797335)) (node (lf 16711622837) (lf 5903624713299868942348) (lf 16711622837) (lf 16711622837)) (node (lf 6376005665) (lf 1153025968949411872) (lf 6376005665) (lf 6376005665)) (lf 3260685)) (node (node (lf 99517413499043) (lf 126458199326806) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685025441) (lf 8191075022739054264334) (lf 12685025441) (lf 12685025441)) (node (lf 1958125) (lf 8191210149419573297200) (lf 1958125) (lf 1958125)) (lf 3457359))) (node (node (node (lf 1613957) (lf 819205) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486540) (lf 9372081008709192351820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 828743701471100948) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023651) (lf 1044957166320730204) (lf 2023651) (lf 2023651))) (node (node (lf 927837190414786694) (lf 1080962875541815348) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 33538930286629) (lf 1022413883576811558) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653068439) (lf 7969714100451206758426) (lf 135804653068439) (lf 135804653068439)) (lf 114852565098911132447113276)) (node (node (lf 12416458905) (lf 138550008840236) (lf 12416458905) (lf 12416458905)) (node (lf 105015911211163) (lf 1153012773467504652) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304280612) (lf 8191327234213792120864) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277079)) (node (node (lf 127005338427555) (lf 139654083887216) (lf 127005338427555) (lf 127005338427555)) (node (lf 13356277955) (lf 1153018271159943182) (lf 13356277955) (lf 13356277955)) (node (lf 8389501029) (lf 8560136028093227171896) (lf 8389501029) (lf 8389501029)) (lf 3457381))) (node (node (node (lf 1646727) (lf 16912539772) (lf 1646727) (lf 1646727)) (node (lf 105015240155303) (lf 1022439170599796748) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232104534087) (lf 5903651740395191353366) (lf 52232104534087) (lf 52232104534087)) (lf 2007221)) (node (node (lf 10805715085) (lf 1135019265209892940) (lf 10805715085) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 124806918438968) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 999883785980477466) (lf 14564384921) (lf 14564384921)) (lf 141304358953151)) (node (node (lf 34636831121423) (lf 117659824472116) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021037) (lf 140746884349964) (lf 139100906021037) (lf 139100906021037)) (node (lf 8781695141208057757862) (lf 828752496758816804) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522861)) (node (node (lf 11879653543) (lf 136347495727134) (lf 11879653543) (lf 11879653543)) (node (lf 118211393151171) (lf 1153029266276384782) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584211023) (lf 103360267681852) (lf 7584211023) (lf 7584211023)) (lf 3441009))) (node (node (node (lf 1812062219) (lf 126452897726494) (lf 1812062219) (lf 1812062219)) (node (lf 62125695688721) (lf 124804502519828) (lf 62125695688721) (lf 62125695688721)) (node (lf 8781650092016033906830) (lf 8560009908611962896406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023655)) (node (node (lf 10182836929063844724740) (lf 136348368306276) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 855785096216887446) (lf 124809065988176) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6375989279) (lf 8560081971703559094304) (lf 6375989279) (lf 6375989279)) (lf 17249050873)) (node (node (lf 2214846481) (lf 113263388508236) (lf 2214846481) (lf 2214846481)) (node (lf 12819325103) (lf 675618015605342222) (lf 12819325103) (lf 12819325103)) (node (lf 136905372803241) (lf 6936768496512700645414) (lf 136905372803241) (lf 136905372803241)) (lf 3522875)) (node (node (lf 11745452195) (lf 7600977388355065577518) (lf 11745452195) (lf 11745452195)) (node (lf 5973352521) (lf 6789077440436839301140) (lf 5973352521) (lf 5973352521)) (node (lf 17114718383) (lf 1153040264614051902) (lf 17114718383) (lf 17114718383)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p29266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10bc22888e08e1b1c343bb4ef58d5a3ccc35c45e791a222b40fa82a5065a179c77a47bf858e1dae3df87e30ed53f4e01c803d051a07dc11e475b8f7a1fcc3ad4fb98cb23ee27e8c5ab0c453ee601d803d05563ee27e7c1c915953ece7d980549f9b0c941b983009f9717c43764fc9807200f430f85ab04793f1e32b8fc09f8b17bc2ae4fc38bea0a4c30f4fc1864a19d435147c78f8e1fcc3ce4fbf85660c027dec4dd09853eee3f187be9f730c9416e4fb78bc6151a389c7eb0e2601523d1c7a300a93ed617083049f5b1ef43f988009f4b097c0e2413f9f4e04fc35247398fee1ce209fc13f1f4927c67d6873c8e5f1fe439749eb93d60d3c4f84fb39f521c4276bc0e702211c6e76b871a9f63013402783088fcf1fcc3f386369f5f1d14391c7f70e453eb63f587489f570c943524fa98ff21c6a7d3c1411f4b038c03a4fa3809a013c182488d86a20d3c4464fa1864a1a8a7cfc71b0ff21cea7cec4e50d491e8e38987eb0f453e6e0a180749f330a4c1da4f9789ba13127cac29f053a01d27c9c28d1f2317d413844ad824204bc2564f8f86120c04079813502313e360e8819a9e5b17fc7964f098cee17dc37647a98fe61ea23e7c59d0c163c243e747d18bbe120c2ce87d108c53e2e3c1877e9f130a2c1364f87851609c23e4c7e30f913bd62ce8ef50ef93e1633d8f8386f61bb27c0c3e50ab53dfe40487770dab1abc36a863106593df674b87fa9ef7183413b826c8d970ddc1ac86f70d953de63ff87b09eef1fec3ccc80b0f313bde2998ef69eeb19a42f186d29ee7037405d4f718b5a13ba7b7c2011e253db61ec85469ed718f415c849b079600ba7b4c20106ea0d647354f678b961c043634f65897a0c22779c2b31de53c8620680749d1739c41a384ef05720aec79046cb8d921b2c31e8e8a9ec71d2c38ac71500a93d863a487718fd61dc23e8c7d10ffe1e6a3bac7ad0ee93d7e2aa85869ebb173430e4f5b8bba1b4a7acc5f50c451f563ea859c9eaf17c43754f558cb61b227a9c5cf1e6f108c79b4f518bea09b27a7c6790dd51c2638487fc9e9b120c307470d8e1a1fec35c4f4b840216ca36cc6af0db1081e103814d068d3d26036807103053d1e1f28e489e8b17a436c4ebb883a13aa749ce930f311ed62f98eba8e171c2c3da4f4385663bcc7234edd80aa3b7418b4f41837a3c8a79fc65b093d3cf62e88e4c9e5f171c79786d289931a042644f3b8702391a79cc3810de13cde2f985b2884b1094210802e9e6b1abc35b8f339dfe3cc635786690bc61b522a6c5330a993cbe77f86bc9e5b0e0c3764f258b963c92795c5350a720712792c3591e493ca638687cf0b393c9e2ce87fb10161f3a792c7010cb61b1a790c4291e413c8e048814b1e43109c0174f1f83f639f61598e7c9e3b107c20d802e9e370d7c2e9823a9e3315942a44f179dfa203a78ac5370a7200ba789c37305660d22788c66b0a061b4a3cbc7e30f2d3c3e3068f0d8ffa1ffc3ee4f0b9c9e1f6a784c80b0fb53c1e2ea8eba9e0b1774781c6af0da93c0610082709dff3ba44044efd8fe61f1a77dc1f504a93be60f8827b04a9394e729859c9def0f642a64ef58fc61f52779c5ab1cf93bc62c8859b0c1e09242334eef8a1a13aa776c4f509d51b4e35786d29dd7196c3624ee990161fea773c7e30ec13b9606080bf004601a408c4ee38cea3b8619286a69dbf0c5402a8edd8ee61c563ec87149db70adc3224551877e0fa2131c04f0aa2098c0e242e1807a07740c581a685af0b5c31e82e0814700e411680a29db31cbc76bc7f90e8d3b5606681809da703c43224ed1855a0d02767c68102313b3615583029d9700ec15582b70211392633f8e489d9312cc3224ec79d8e33d40ed8cfe9d8f075c0ec8d088aaf14d42ab85b29d8b062c0d24ec38cbe0b6a760c051078210641f34ebf86a2395a690cd2107ea0fcc6914d219a4e0fec690446b88d60f041f34ebd880a112275dc1fb0b653ae60ec81d519d13ade07781089d6b075c187433f829e0cfc759c4e90b653ac6077813b02113abe0fb85d51d5b10742d94eab80a2102403a4ea99a9e182469d4ea787220e346804ea58a6a19dc3224ea384623a7a750ce9f014a175411d4337866e053a74fc03901453a761c783a5075236823a7c7f90e9d1e363fb878c8ef319bc74d47418ef21ffc3a04e9b8bfe0df43764e9986d602b40bc447f8c0211fa74bc80b0eed3a5673f85289d27202c3d74e918902104c2214e8f890214b21a2c1fb06ae0d12746c6af06da17ac0fa86d91cd20cc272ec5310ca6170c72e4e8b8b4a0d02744c5d30cb60d943634e87855a0b7a742c6810c893a0e19382da9d030acc3224e7f9c9e1eba73ec373068139ee32a8e798dfe1b2273bc1a100e939d621184ea9cab142c72a4e73868e39c62d884ee9cdf10742774e6d8ca2171c1a986b89cd70acc1a04e658d5e39aa72bc6af1cca1c343fd8e570ef21c244068e6b8dae1b64314858d0d71395e197862d1cad39a64068e678ffe1de2732c6af0eee202419786310dad392e2118e4a9cc70a941964e618566397e10083409cbb06642a04e5b8cba1b3272cc4810a51395e19885910d71395621184f09ca71ffc3e84e518c92171435c4e4f90162022726c65b0d99392e28584ea9c9314d42fd81c30ac1391e33d86f08b0713dc20983d908c516062c080730b05) (ReplayFast.packedGroup 6 0x14f2805c80b08f140263f98687200f1e943f65005879a126a801cd431a6212ac640500186160b627ffc08901713ff632b84e30d493fee38487ee9ff307b42c24ff78c96159c34447658eca1c427fac13b02113fce04480c09fe33b4c0844fef8e221d941434fed8ea60f1a7f5c1130e721c1a7f4c0891ee53f9e04480ba9fcb03cc0a7429185220a3c03a4fdb854a0cd27ecc4f31f9b171435b45838902160a7dbc5d10d893e9625884e69f3b1c2c2944f8f9746056c5c14f8d83c606aa7b6c1eb0b093dae14b829500e90a26388876505113cbe2e284f31e693be626786869de307d419a4ee58bfa1baa76bc0dd017d3a9e0f887bc88ef16a423b4ea1877e0faa731c5670d0d0aee15d8f6a8fa3104c3e848998bda3bc244ac6ad1e5d202e0258fd88fff0adc44c47f99f623e3a3fbc0391d411fce3368f6c8b0717942c147f18a663e723f5c6b11cc51fa60228ed68fc714cc7db47e18b9e22523ecc5cf1fb51f5e0278fa48fab0acc7e647d3806a3e323e6c5e11df11f0e0268ee48f770e3c753433781060cda2a5c5330a950cc635883308a7b14c429e45478a66151a0cdc03503350f1e01b83c6879300dc1e4409b8062026a04bc031012d02660188098822701140894111808a044208ac0450229043e022810e81ff00cc07f40af808602ba059c043016502c602180b08363011c0d841b3808e06ca0d7c047035d06de02381b6820300cc08041b5808e06d207ec03301f90f7602483dc87b701241ed46d78d5e1b5a2a4c5330a911e563ff87948f6f1ffc3dd47a590161f0a3c4c7d90f111d463ec87508e3f1f6438f47638fb21d8a394c7d90e511e463ec87a48f0f1fac3c3473d8fd61cf2398c7eb0e611e0e3f587908ebf1e0c3af47438f6e1d0a3dec7e30fa91eb63f187e08f4f1fcc3f847698fe61da23c5c7f30f791e063c0878a8f271e043c947858f5a1f323b2c7ad0ec91d5e3d6875680231fe400847538ff21e12248c7f709211c663fb87528c6f1fa431b459d8fae167238bc7d30b3912463d3849080ab1c6402a47118e2e0152387c71100a91c1e387805480231c1c0084fe38326150278cc5db0a663c627a2c6af1e890cb6358832c866b1ac419a432f8d620cba199c6b106651ade35686b68d7f1ab435f46bd8d5a1af2728c6ad1ca11b6e35786da8a7f14c429f45418a6215027bcc04b1ef10a6e2e7829a9ee7012c7b94fc58a6a3f12774c5cd1dd13dfe2e68f7e9f2707dc7c94fe18a1e39d2767c04d1d9d098e0ef826281470384051455180a2154278dc1fb1e353c462f48f1088d701442354ec583ba3b12758c03b1d613ade01d8eb69d47020c75141c5809e07121f5c05107d50fbe02883ee87d301441f443e780a20f9a1f6c05107d9069601e81a4814f00e405340a5807202920c8c53903210f0e29b83c2821300ec08440bd809602f2060c04b0181158629a85608233013408c40bf809602fa05cc04b017102ee02580ba815300e4054455f8a6a157a2aec5350ab9156e29a855a834700f40d141ab807a06aa0d3c03d034d06a601e81a8879f00fc1e74e6d8d5a39b27e9c5cf1fa53cae0278f2a8ef31bec3bc4fdf8426083c59e4fd98172022c7eac08d0b653f261f585370c893ee62d786449f3b178c2a44f818c7618fc3504f79811a02ea7acc20106fe09c23bfc53503861dfa77ac5c30332085a523c6730be614d42bc8f80921b14e42d781a704792416209848108cd234632b8f9c85370a6c77448cb8cd219ac52346ab8ce6195c26e86a48d531aa431c86aa918b04dc09a86a4915f17cc20c847a915b195c32248999f6200a407981c50611223e32b84e30d411c36356870c9117393c3dc405780ae179e1498f5880af3ee442d8fd9111a015c7eb85e7113622e445788c50b7e193c0fa87fd86da22622f3c85b1fb2223402b85e7064a082c1b38fd48bcf179c41247619ef21ff22f3cfd71fb2179c3b0836d06d6221a3b0cfd711a20dc443645e79fae3f642f387611115015e42d8fd900ae223601c803d0696225444688af06a6223a44ac2990485015e1b48fd9112a171c02b889b117222bc0f8864f06f6231444cc5eb0eef1ab4456405786d21ab402b88a31196398c3bb880b0ff639b202bc6750ca2171c1b486ad0332015c44e82a503e60cb43bb880b0cae3f7a02bc1990026018402b80b9064a005c01e8065113235ac0e2838711c1226601e8bab1faa0e1c6a9824d1ab522567ec889910520da47ec888b06d21d82445c6510d5a222c44788951cc616fc38647619fb200e401e8299047a23842d788250cea1ab448287611195241642385bf0ca23bd2404c80b10123cc244cc89906f6231244cc36906f6179e482889905323f2447085630bce24327ecc05700ca005c7ec4fdf8a621ee43b3853f058e158c18586a29fbb193c2df86b98d5a1ae27edc29903f608f27ecc67505663f340e285791f8d3f5e3378fca9e5b19bc796475d8fc61d727eac03b007a35ac62582c31b813dfe01c803f08a53cce01d803d0cb23a1a35dc6ad0d75398e0fa8e628eff15e43388fc48ec317ac0fa82a5065a1df43bf87e30f061d8440a8f3111ee15e47e288e1035a09dc12a4ee98be6188a470c5790bde187a456c6b91dd23dfa3cfc7e30f3d179e2df85310ca21ab401c803f11a2179c45681f5054a0cb4208877710161ee43fd853d0d7e)) (q (ReplayFast.packedGroup 6 0x28404f8075005e067415782d89d0f090c11f819f03fa00ba500c5b914023a1c1a589431cda452e78f892aa293159429e50c38f5a1832743c6b90ca2250a500ce7706963a1c35a85dd1402204436c8fe38a02244a500c2ad0cae0c9c16c81930b723eec4a6864f0a820f1424d468d8d1a191235ac6b5140225141b789129e6719441a786b894031ad41b4865709ca28044a18e871ced3b4678586d29d0f0ab41b4834b21863b42500c2bd0ca239b47ec89471e6639bc251814d029600fc1e58827125600bc15c904c8d6b137426585dd14021b64409870b2292251c35a8e779fba253235ad1530bba137450086d910223eec73b84e309ca195c2dc834b0d6a3a1c15e8e6d1e66128c01f83c5104e24ac4a68f6b03f617542a0819304753cce75b8e6e9d0f454c35a834b0bba137450086d910223eec73b86570b7225344a18f33055a3a1c0828827040e3c548a54e8789463a1c1e28fe2a2a716e435b91518c9e25328a7c41d0891452e33a8644a293121c27985289cef13742dc91490d7a1adc31486510bba3c0c409870b0996280429484871ced280627a84f909fa39d45004e77928a453473b8946a29316e42ee84f32292452c8a6c94506a224aa8a5c94722960d3c4a2514b928a39de2ee841d09d613d436c880d1cce39bc0a3834b09c6139473b81ef0b5e0cd415190c49cef1754413882512863dac11f823b014239da8a4c6b90c5218b4781880d1cce251419781471cde251a8a3cf0b0c151a5e07a86918d2e1a44322514582ca43d28a1c0f50c89450604080d91d3e029487680b9227f106430090848e571e4c395513d8262042432f8ecf1d96191289dc5fb04d944e68978706a26f039c07f51358b3e16a422650798b0a41e42c5445388a6168c225513381fe44c618787750e691cde1f983bb01fa1cdc1e341b18a8a06c23acc7930eb144be38c81af048a02e2896c0cd00620114073912b8e1e1cbc07e51298b4a16c4227447d805200940a7447788ee11f23c0c5f70de11c861e387810e41449e2c4912580de139a891c06909cd448633d86eea23f10241f6511d8c72127a88dc59f0b52113a842c5d521091cde3c08736a23305042734e458c123912787c5b91e1d445e1fc8712a22b0aac87051138cfe17ec0e1855c860f168c2d8823a85ff0c1c32082fea223139c32b86710c89443e2498644a21b03dc322510b8bf219fc2ae510981ce03f2883c2ab0c894416322818f831e069a881c2d10211440617782e50c8943fe17a8644a1fb42cc07e50fb81d203f287cc3651c9943de04180a4a1eb01dc058809921e73ea439250f181fe42fc08850ef856e00ba86bd0d70e4d43b604080d901751b567278e970da943ae321863f060943a635886330f7a1df440886d48c6718bc31990e79e064396734832ca1c7078c0d34f0f9e1e1ada870c67506013c8601f8f20a1bf1e9c34450dd8c620cb286dc0eb021d436603f80b0a1af1cf408750d58bd607d43bb50d38cd23cc478b87e29d43101475050d18f4e203a867c1870335433611481a4a19739fc29650c985663a12863ceff0d79431633a88aca18719d42d788aca183036c05f50bf8e5e1cea85ec0d9015142ee2f586daa17305945cb42c98ed20b2285bc2b3060542d632486ba9ce70acc73950b38e3e1cca26cc71509b11eae33186d689b31eac26c50b18ba60d7c36350af8cea41ca856c1c3061142ae0798118943f07c48354a19943e120450c50a98cf60e04376435d86ba1b1a853c6632101429632f8644a1470d642d28e7ca14317e433e83e50ab5427e207858aa13b0664329853ea12b0dc484a509b863242661558ec2a12f0d3c3f550958bd61b6272fc3250cea1f541b982b31de60d0472f83ad0b5e08140ef8645038a1a4c2ad4fab8cea3eaa826c3572099424e2b1853ea12319ec74d47e78cca1f9a32ec65d06c61b1a847c2b50389423619286aaa1170aac18f82d8a11307dc11f508783ee09c2842c1f70b653eae32b8faa9f730ab47dc8ed0a10710942d950818d6e3bfc36b507f8cfa1912821c5f9208541c632885c720e141f6040802ea0a717fc829507b899e1a2a83cc6710ac1281e2f58a06a0db0dd483650778ce641ca83ac66f20e7196419386a4a0e30d4c35f4ea78bda3a9a837c5630ab941b6100903ea0d702b42f68258992f05440aa8c969ec73d8c0c05069815a17b4482506787a212ba832c6491fb13a0e32c8e82a0c716c411f506181be113282fc06b00de060a82ec405079d416e1e7849ca0b30f2c24d5057855a0b6a82ac3950de108ce11985b2a0a70df4378504b8a0217a47a2848120962412828c72f0e1d413e30085b2857739bc0a682baa09b07ec1a0504b82be14b23d1c40103b61e8c24750498b7e193c35b504781160302822c1fb207d410e1f28474a0831ec4295503f86aa3b4281ec4eb0b463baa81dc6770bee1baa81cc3751cbd40de77f86d2a06b0dbc0f983311cd21b5a819c1550a551ec63d887af0e12393c35b858d0da540c67dd853ca05f158c816c3d10ab540ae2658686a0533bfc35c50278bf6156a812c18f0345408e2eb85b2a0430efc1f3501f89e63f642408f9d9f3a201280ec6b91efa0cba80dc5f70cee101c207855aa03317dc33b85610ab607842c5501782a2327a80acd3b1a62116c5d1501387a211d2808c3c7201f1e0402a500d8c96) (ReplayFast.packedGroup 6 0x46744ab8207129606744a8918712a62534849892b0d5225542e5865506b21b1a354c5c3033219cc27a8e791cda0d4c40188010ff63eec3b48e4f0a7e3dd42b1894f0bde291c2ad8949096217a43549067061618c41635093a30e254c8a5819d12a2173c84991a9129d424e8a5918712a642c44aa85bf03f646744ab84f5033a254473c85e31eea19a48338811101a0d2c7dd8709212542c632a90b0a35317bc2bc861ca12739b449585cf1cf216fc14c823b0c4a064c84951879d0225548c3919d12ae198c103894b09ea1b4c2f4850b1291452e8ce8957040e252c8a582ad22e6253c33484f51eea06744a887010e060d544aa8953234745cc4a7865f1cf225348c2c5bf0ace40028b9c5350cfa42928a5c19d12a2250c3808955234618f44a69173101a1c247368fdd0696452a8b9c19d12a21c044aa85bf233a255c38189530cc6081c4a584f51cf23dd43699185129e17a41b48949209a428449585631cda06648b98802a347081c4a5919d12ae13d48c38f752351461e406870922f339b48c7892aa0cf40a43694e81833a3c944a846278cb63d9a312c6270b3e18923f9c5330fe5081e833819d12a212948ce85130be6255c33584f522f2255410387fb1c9e1b5c7ba8369129e0acc29a867f1d0222b44a95179a0ce06748bc4207884606744a88e791fb2251c774819d12a2173473c829f053224ac2e38e6d0d72250c1a582ad040e3a7c2275067894a4674289819d12a217cc4ab866b09ea39e4380870312aa254c26783731d0220343848fd9235e251a740c4cf0cd639e47ba894f056614d433f904d1d0224ac8d188010f521e9c8c386870616158c181855b0216419a8d7c19d12a2173438189530e02255473c880f101a1e9c38491870d0e0c2c2b1862107420a7414c892b1cda250c81fc2ad207e197c16c8205034946760ce89510dfa06744a8919b8be242a2816c6b70dcb3fec34344c38cf63a02225c5470d0e0f4426584c2833b06744ab844b0cc21b944a986650cce253c8ce894a99b7143437846e5889619840ce89570dca252c336894f070217dc375c6fb0dd91b96225866105661b942d688ac8dcb06744ab850d235e13c2225c19d12ae1bac8cd86e50896336c2dc85bb12aa1bcc4a34cdb833a255c37286eb2336112c4a584f50a1e25242ef848519b6182c2b1902d0cde209441386571cde052c0a691559e2a3a02816c19d12ae19bc4a484850bbe39e44a3841322aa25547ec88030f3e160c231902d129d45560ce86cb12ad336e3378e790fba1f6c384879919b6251c2c18fd9129e255429a86551d011bce32a86f31f6d336e20e866f104a209c737814b029a3c5478388ad12560ab419e89430dda39b43798954889706744ab850f1292252c73c8953099e40244a7894b12a6133c0ce89570a1e2524242891309ea46c4371844b1be2336c29791550d9625528aac7b30f5a12142ef85b922aa182a66dc15502be336c7f98be4889706744ab86770a6a252c4a984cf0c0a39e480d911909ce01bc03481430d96255480f8947083a39bc783814d05423a7c1d6844b0676443a8d8c3771e111b960ce89572336143c4a486eb129639e42fb894f0dca254c26790088dcb06744ab919b0dca169c32b8e80a3371bac4a5819d12ae466c4a991b11292121427b91bb8df638ca8d8c66f2365466e8d886eb1296133c0ce89571cf240244a78677233540262ef85330ad640228dcc5fd1c8d46de3d287fa8dd70acc0ce89570a1a19e48d784f10b6216a41a3834907161baa8dac8030f5a182a8d7c19d12ae19e428691af090a25248d9c5fd1e7146be0ce89570a1a46bc8d8ce75129146be48982b3033a255c286867908aa13fc7f98e3317d20ddc3788df50b56057c1a083a31a6d46a68d4894e87cb0f9433e84c2a35b19d474051ab8826118a8d4c5352191469e2b68686a34b0afc29f51a39cda197c4a1419d833a19a4331866b129e254c4a585352343195c864419d8bba3f8c369880d0e1206744aa90a386b2428c726519f8ba21b328cec50d23370e043c05199869639f28cbc37b1e1146561e2853ca3271c0c2bc8fc0a323203c3d38686a31f07ec1ab8e7ca31b0d8416c518b838a0c028c4c7ef0a7d461e73c868aa30b3c0c2f489491e621b5c4a784f509f2252c821c4232085460e38e8096a3031a1c8038546a2ff1a248bec7a70fbd45ee33e855aa2f325448bbc5cb1dd545d60a384eea2e73eec29f5171a1a23c0a8b7c1e7035545b620683cea2d70f64788850310221e7c231515d878a10fa7c1c5fd1f05454633d91069cf345748a88955129a194c4a1864706c639e28b4c5dd0b76121c305516783e60cb28b2c1f31255458e2b182770c19458637f86c4a2bb45744a9515f8cfe19128aec64b1299451e2ee86630ada451c781515b8476090414b80a4a2b3109c1e7515787960f0a800c811101e3eec3d3853f0d12064c80050c3a186204286fc7b70fb9280686f880e833b16e42ee819d0cc6192435b8fd9128e107427584f50da6204440787ad0f4e28048aac56d1299454e2b6853f0fde1a220cec19d12a545362b6853c8fdf1edc3f75031a0621fd2500c60b0a421a1a0cec19d22a23f6235ac5631dc506760ce834b1ced067650086b5128e195c4138825128a25348028e6f1fba126c24f914d069e0f2c07785d512860c9c0838f6b1d0e))) (q (q (ReplayFast.packedGroup 6 0xba937c02d034949b62f984190b9a16ca82ed11d093a4174263526b89e249a60a5802ea4cf19e47e552658b9a1064457926384ba463606e880a887f104c21f51238556463286cc49d0936197c75b50d7a1b203ac86b40b18e461ce40588007021d09ce036912284d709cc2d5826a902b205436c4ee5a3ea0e5c7725261855a0d54741524d81063dc49035247a49a11223a1c37b248d05e63a18178a4bf16dc8a4525d81b63f9a3a1c7431025496e18c8ecca4b3009c015814f09dd495e31e8302a4ab037c929c0831d3d49462dc8f32a49f1924833524d8baa3a7c229524b87521a9a55dc0e71575442608e91089d9f3b3c3225249897a0462923c6fd1f95491621c924380ee031404c5241844616ca0d7c187035d48fe2038074a40701fc901523d88e243b2888c407028212c488883ea84870b0c8f4423984721694121523b8cfe161a91cc14123f1457e01481c5056e457a91bc40907d548d606f80a4a467034421b8098a46301e404c522f8cf214448fa51e187ea0f6a55dc11d23c22aea916c03f081601d2915c077018a02c2914d14302313d860c08f6106293f5e17982fb0c891be637c8fd6a44f101c1f35225886a0f1a911c08101b20292175c0ed02310b8e17582e30c89488675d90f6a43f079c755488989d602440a748879112221c03a521d81061fda88bc049222d005600a801d00e9486e009801b00e948660078007087a1c8404c5217887a026290ac0070131484e08486571da54846339867107d5483e02483bb202148360f68586a41717e42ae5209824a43ea169c2d31d61481e04280870b65481625a91fca1270774849520388b602c286cc16521b144ae019912aa40300cc09483ff225547fe4b98961069e26ba04dc077086e026a8fec137215547ee06c8e9ea3f300e406f8074a3ef1d4c3c751f58bfa1bc2133c6490d71097612e82670b6547ce01683e1038947c609b84b5023147be38891ed8eea0c3a3abc04707f215143888757036547ae2368f78a3d3074c18751e788e20f9a8f2c4711fcd478e26e86570941478685f80fc95b310142389020956309840e28025017929e603f80ae8f8b24a448b836d12251ede3db87c4862304ac18848c3a38e230a53bca7915622b641628a76a3bf031c53651dd8c122a8a8edc31f1ebd3f3e160812701fd2aee073810e947b159451e4aaf955e3f3c55d51d9858a433a8ebc0d923ab020405c51c1a38206028e9c03d007209028e6c7150d0a47328e8c0cd239f01e404b50e38a72438a559c0d7019229b253ccab314f20afc53a4ab385820b0c55951cd8ee60c4a557c1d5039e2aba8e5c0cd01aa29628e4c9850ace260a8e3c01b00b2029256ac2d51ebd2b2e04080bc957f2afc56a81cb15952afe0ec81cf157d45e62039178a35f452c58b51478b6e451a8a5c535229646bc8e2c56b0ada26a28e1c0c50e294536098914ca3831d1439c810e9ebf14e47af47679d2e1d9a8dfc0d3051146f60528023021146c62078586a35f14d4586c9b30ace26aa57fcaff0a4e14945864aff9606148c57f51a38a7246760f381a6a333079c11e47858f0a1c428bcc5350a6e12c41f551739f52025a414c829105601d27d1c63f0c863e8a480c03b1201452e29a90ff935a26ec2b289b4a1633adc7b847659d62127a142c76505093f26170826c9ebf07940d34eb5953a2a5c1618a7297bf077c0e2490181de230e0418f14917717743318f028ab310247af42fd808a0bf45c144c18e221dd475a42fd808e2ecc538804917c60bf42ac90ff00922f8c0238bb305fa15545fd8559216229c431e82ed05c22f1c5d588c317e6443c24b8bdf22962dc217ed0b1008e2ecc0248be3009a29c417e82f505da2f1c45d84b909821aac5f982e11f922eac4618bfa91772f1c0238bb300922f8c7508bdf1202195c1708bab1f922fec461853b17e622ec24b91729f9307848bc490180922f8c7508bc7008e2ecc7e4840708123ff45f982e117f62f7c4808baaa2f310242c348c38cae24043428bdf118612648b9c2c316e145360768108a163197c0238bb314e242c27afc1e11ebd2406342853b1201452e161853b117513062608644a1630bf487f50938316068a7dbc65b1f6d41de0708e9e9aff094c6bf4fe3856619fc1814f39857208141a049ff890e12144ff42bb9cde0064156863d05760f2c2518e81827a3ada58ac64b2299291e070844c87cb17341aec0df089d081e06d8ffe833b06744a8820706ba252c1f28957148e141c4894a479d0225541ae894b040e39e433584eb0b62108c20e8949128e17a42e2919920cd1aa632b91ac87cb17c479d435d86ba255c7408955040e06744a88fe30d52200c40087fb100a1e7c3d38e4f0e163dd44a78ebb128e13cc1f289492096244a1f2ce79148e42841f289530ac6132c33186868d531aa44a18e8122f22552354c6a912a619cc156835d12ae3f8c103819d12a242943818b148d530ab41ae89571fc63a044aa83550cc639e48b9865f129e25348c28f7486bb081c0ce89510be219e479c4207833a25448a586a90cbe081c4aa85cb06b9081e103894b233a255c354907712a6198c15690b12126468a8c3c2ad214942c6103894b233a255c354907712a6197c33184f51eea1b5c4a783690cfa0d547dc509386aa1aa283bc2071296452c35486c789ba41da354c9432296) (ReplayFast.packedGroup 6 0xf7e1ef83c285930b24400502f8826182c8178462837f07fc0df5389a1da113a9c3c6b103e64b7620992dca70b15ac2a353838cc63d6a9c0c2991dd14dfe1b587eaa6fb14d42c08b168eb71d6c77a53118cfe4c4291ac08324694dee15282caa6f30db445d476b833242743b582caa6ef0dc47814767854a07cc0cc83330ece0b2a9bac36f22cd439e1b685eb03ea439a9b9d273029d4dc676282fea6df0ccc9b6ce970f714dae155831906014da666d85a91ddd4d9e2f684131e5127c64f88114a6cb16ac11f53638b9e08f29b0c42709e14aa695392a909d54d7e0de92bea6bb17a428486d2a6b7159c3f853598b9e08fa9abc56721394d562f1854ca6a7058c7ba47fd86a207cc2e387fca6a30a949a7c1f5066513060eb84c0a69b1074777534b86d602b45e8528d869e4a329a4c1f705164b229a3c5b70f792ac60ef8ab0a68b0dac949534383be0a829a0c63b1d8a0b62835c1f306d609ec83547438cf61d0a99fc50d070943be15a90ee9e9f3bbc2d48f4ea67b16c4213842923a600ba043c0a7256e021c277533b8a1a13c299cc5ff19b54cde28791f499b719e466d4bb999ee32240ac8bb8a66b07dc2e7828d25854cce2f98620a66317ac781532f9c9e22ea996c67f1f894c5e98b92e2a65707740e253298bba16e481445998bea3aba2c9c5990b254a3694687ea9e9717d47a552a18bea4a82932d2651dd14bfe93992fea64f17fc7574f4f8a1a3d3a971c5cd25c54c965e98c9902b23462991c4190899369e2928da6a64317dc2ad531f8f5a1eca98ec1f7210e4afc876931c9e833d0495f531d831608f298dc5cd2633107422747e78a661f9a98bd1fb08f14c5690380a6a627132c32c53118bf2156a8b1c5630cb106fe0df91628cb319d432c831f0d4d4c3e2008712a2ab052c8aa530d8c0211ea985c63d0c821a9a984c4590a8d4c1e02780510ac14c162d8823ca5b3176c96c4595831607122a4c5db0ad619942a4448989120334307859508854c0e2b586650d114b5e15992d69e870e047a15301890610fa97fd10d029d422e32c908aa5fb19942a352fb835a1522975c5df25d54be630084230b654bde0e18300a5df15b497752b5a2264ad472452f585ce09c2979c60108e94bc6038806f0b154bbe2de853f0f821e2c3af87df042e165c30652ed8b6e15b430552eb8906182a974cb1521bf437c30542559dce1eb412a860d20df06b483747178f161c5a2aec5f70cee15721c2c5ff070a391a216c42d0c1d4b9e013802b029d4b960b08bb8947316ec2db8a38a5c710642274ead8b9a3ab2970c67d1f894b7e67e8cb902d231ba96ec5c90f793d362ef8f4ca5b705845bb52d98ad6183279dc5fd1e754b5e1c083490b563cea222c445088e16ca96ac7ad0c1d454e2db9152a5a7167c2d48448a5a317843064e6186fe3982967c05107c600ba966c5ff1e75402e2d585af0b62402a965c13702314b260e1913aa15b19fc85652c78122020c22752c5847e488c13552c3847e488c84352c1867613ba95fc26d1ee609d2803c6650bb615ac2a490070d114af62de8218a577114c227803f1e394ae68be8686a56f020c05352b583da10242c552b38532173c31152b19f761eb429f820f0c194abe0e1867f22260c042b1830b0d11458e2fd826d22c61572956cff30182022c1a352ab8b7e193c29f52a9885200ba0c8c1c103214a9e21384eaa54b107478352a38b6e15b47dd87ad162a10d430550c3940222ea854c5dd0b6e22ec2b690c29cd742a42d58e6a9ef717ec88981c30ac63dea2c6c7fb0b2e1632950c1f70b9e16ca94fce4922264a7620483e6a53739b477f90948f6b173c21187b482f317ac28480ad02f21b6a8bfd17f0c19493e1a6924ea5330d4c0f8827b1cda3bd494bc75f100d40a68148f02a52b16e43288663117615b4408880f101a3eec3d387090a7e1a2415f86b8a5273ccc7be9096a2cf0a941a69166a49f0a940f9832d0efa1dec3ae87690ca6066477a82c704ee0c2c1d744b780da12da8f6c1d323d944468bc9110a41f0fcc9074757839e1d5a899c1272265402633690088fa316ec3e850d782ca435a8afcf2b22bd45ae331924ea28b03148a2512d823e44b289ec0ed2279449e2f4916a8c67103c89345938b2618ca486c5a112194a1e0f59286a4f3049c93c51238632448a901c0cb2405026e065809aa4b3109c92c51d983924762461c03911852ac606e8ab0a523049407e50f5818a43d20d8c1cf03613fde3328ff6a0d313fc834528f83ce4842175c13105d5433e0e490ce962b16dc58a5115863e44523f9c5e50fe543360f190cca0eb1bec83a47f18cd21fc23f4c11d0fd11f8e33487e28faf077c3eb47d58cea1f524a2c19d128947ee04091fa85fb010c17e4acb81b22b2a3c0c6770f01408620290208aa310142a84ec5807a3b12735c3811cd549c61589270a1130a34844528d9f16201c35d458d9d2e0cb2234c58d0b22439a12dc0ad0bda0dc428486db10223b9c3cf825b0b3611a27b2ce4903863d927cdc1e91f354a2e0f181a2a51307ac2c55211881a161a25bc6392422126c25b82728933126432252878c2e08ac15052858c0211e2941c12f0e254a062e78620a4ff00dc3c38713000b00141e3527d81c2494a93dc0dd1ffd49e61618100a4ef40642c052758b3e16ac11d52738122023c2d95271855e)) (q (ReplayFast.packedGroup 6 0x18fc29a863b0b020784a51c6a5081e16126b3c2c10586359aa50c5cd0891527e4e189b10ace26e27dcc65f1f7152764dc89c30ad626faa4dc12503013d662fa8f58a9333524717851f1c81525e6a48e3b0a4e38baa4ac353105138a629285231c510b2616486be9d0b43bc74254938b061f1c3f952a98b8a19242b591b51f99386e0a7802525512fd67158bf508b6386aa48cbed2883118470c51b78c9246da70fce331c3e116c5fc54058be60144025841908f1449e20991269cc7199473153df8bd25012983c5bf1eea15949ef8810a43f17dc33b93069a570564695845b1a69463622d8b7e949317cc2d1861c948b17cc2118621231a11e2520c5c72881278e01e921e93b300ac1f349d7948227644f18a4509fa392c4eb4a458a02278a4ecca4113c613e428089d893c729144f184fb149129164f184ff1c962912a47c681056a1912520c37b1481523628d8d1494834da452084ff09ee2762520d48d13ae13ec520548d89ea46e2a45c25d101505e61b88178a47f014491f548981c244a2a43c5d30d994cee99d85a919b552162fe837b1c8d520e2878384a90312042798e2ea1570acc0e18f6f215a3d941808135826a42aaa3fc35103e60db4a3ec5eb0eed51ee1ac8f54a8f3174498c54779e6245de78b87f09f330df47cc46f58dea45daa3ac2a50ca24e42a1dc361287551ce33585070db5179633685e4a68f14c49a34f278a6216fc7938fdc8e1b1c3419954718a821e2c4008fdca88b07d4a2250e58a6a161a3bbc77728e218b487254719e0618a43bb546f8b721ae27c4c1f71f1151b60f381a4a8d70acc32f831906aa0b62a34cc9302b22f32a33d14d06053bde1ac8f3c8bcb179477b54658cf64cdaa31c1e105fd3e262ff8f88a72b020c017458d88d24e542c686b8a8c3197c01e803b05b941be28f8df09e1f17842dc86b710063b9c13d87cd20de3c3a92dc37b24b5517e5e38c9102b2342a7aec5f11eb951762b387f2a303199c1ec85e523013be63fd8fdc889b199c77c4085883a17349598623089a021483b50898b9e4222a2dc17d02fe47baa2cc18d0411112e332844aa29f17348a754579ff6099aa2ac37b19b51306260860ca8a7159c3f149cb86da272a8c0c56723014dde2f59376a8a317cc23a544f8436033c10b544ba89614b406980cd0431512e06b80d104314b862f792e10ab606b4a25544d8cc64e0c86891a6a8970f4412d54498a024252a23c66b13451b6677f86d8a88b0dac198544386da1b62a20c1f11ca550fe0f9836f0661437636c86d70b2e4372a1ec81121291d463a8877293c315944f0543b86320ebaa1cc36f1d7d50de2ee86d8a86b0e446e454338aca4f62984d3090c1550c62fa8eaca85f0dec3c0542d8c7a18e497b46178c2e16ca9aac049008e4d527abc6fd1ead50ae2e68f4aa85317d41498620a36f19942dc856b20593bee2dc8549236e1ada500c36d1df51e163318a012705130606b84c08aef1e142bb5427a706121c74a542582be2fdaa11c0891fc950862ee85070cd61b4aa0fc40707d550761bd922ea83702240a754198b961c0477554178ce61a9aa0ac29926b1504e7f781d703b21a22a08c7610a59503e8599108a81b14247a2512186f64482a05cbf902b232d2a04c4f90cd63d6aa03c7031f55501633186d2a8070d947b350f98ba643e281bd03720c9500620e933aa7ff01dc057422d845a49f29fec6550d894fee205803f009603747cd50319fee159c81853f982723ada9fbc41908914fd6267901ea7e717cc7ae53f18ad64f6a827c201209d3eb69558fad20914fbe073912aa6af170c9ab53418c864d0215dc02105754e6e335939aa6930de49a453558cd24d52991c5cd264528e62dc8a3883230ad40c8509d8b86427232ec5cb0cb944e60239138a30b193c8c250018c9640023dfc5c3213a06643df461f8b9a187a9f6c5d31c994fae092912aa2cb07d48b253218cee4c824fcc34d13f112260698488a7d314d42f78621240e4f9e14c9076a7cb174472d53e38ada4f6a32ec7010cb9396e1b18e5aa7c313fc80f53df8f5a4f6a9eec5b722fb15b48d3917d27b545ee2b1917aa7b7177c242860aa7b3176c30553d78ada26c2878c0e721e14f560fa832c9e9b16ec7a652ed8bbe121497653d389d64f462d18e4ca79f3eb435b53cd877e0f3a9e5c5f308f14f26242860ea78f121c2dd860ea78b177430552dd8bd24b729e1c5350bf63aba747c4fd1d1d46ae24091aaa78317142df8982a32b1884224856323294efe0a183aca10717cc84153bd9176203c3d391470a42469a083c65f0936127c1e68106a77717341e68621081e12729dcc18b2339170629885c127694ede0a38e6ea76b1ac42f581f50f794ece26b8f62a7631ac40f985bd0f794ebe0ec8feea75b2c548d383c50996126a8d3c64b234d4eae2f189b2945b12142438a2c941f121c50752b18c964ac29d4c40b09454e9e0f989e6820f041c03a52c383ee4b0a9d2c3c509454e8e3009086a743133c294539f83ee17d4146826ca73b15ac3f94e5989fa39627e1c5cb0e023f0a9cdc5e90a061b6a9ccc21d045616ca9cbc4290149179e2e785e6943f09ec50f539588d240a283fc53520fd45ee2fd917aa72717cc9325391865a3df435f52e98ada4ba2958c56d25614e3e96785609f0f17fc7c3538d8b721ada9c5c0690541) (ReplayFast.packedGroup 6 0x2a8247dc3a71d69223e795863f0c860c22352caab05b62a5c0ea8aa308021a9402585370a7200fc040802f01ca44ac53946a58c7601240228aa1150a15de20294bb093d0b6e555804b007e169c2d685a10a6a14e429b8aa308021a9454e81db14e229cc16d8af50066049c54d91dd0c42113c06b80d9010200bc0728a87154a15dc341912b1212539c47d457788162a8c54d80d723ba2aac200803f0a6a223c26e84e51d4201d455081dd009253842bb4a87953a2aac31f863b09961a14353888e94e32a9c3528a9d15562a8c31f85ad0b4214e431d8495154a1a9c342888f219a294c22784391311223e2d385a123ba18844dd46a583ca2b545438569809600fc2d685a10a6e102c0a183cf2966113a059c015155a0fac059849515822bd20f6c0df15b502ce1f5888f016614dc20683cf007e18fc29a863b0ad21a947fc81ed280a20e2447c4550b5a1684447849515ea113c8768a70911f18fc29a863b1e9202cc2b486a51ff20e94a6645698b4e168429a858129a6188a059c5a70b4215a200ac3eb002a223c0594a918b6e4ba2447c3eb0b5a168429b8a910272223c54f83ce911f2a4424a853508aa15442068acf111e2bc48a5488f8c7e18ec925888e959f2c1c22d8afc816714d422a85511542116c551401587d602cc00a8aa10a6a154405585a70b5a2a8c23d9179154a0d762908aa6802b0fac1ae85ad0b4e02ac23c83eb15e62b3c00a83eb081a14d42c288390a6e0f3c2d683e51e412b3e05585a70b5e07ac0f08acf158609bc126894895e702ac2d385ad0b4214d41ae847915fa264c4c885650ace26544cb87030c3915a630e8f81235d0d762d68537080a0f3c2d0835d162d02ce05583eb0b4e16b429a83d10ad22a8c0598479160e264c4c8856515e22652531c11d27dd04fe1d58a6281670f4405980c5081a02ac2d385ad08f2296400a883923f207ac0f08af315a2093456340b387a202ac57b813f016601dc57940b381560f4409f8af70a6e10341e7842b01661c947d4809915e52c5e00a818295e710342d385ad0b5e11e452c8839002a252457991f8827f103401f813e95ef103401f824529622b1c126813f15a1295e1fb92828ad315a4553879187d61e4400a8acc8f230fac2d685a10a6e113c00a83cf00da060a2b4c3d107ea0fac52b87910ad12bd629b863b14b752a41e747918b5a0f442d380ab08f20fac2d085370f22113c1e7897f081610e42908a5a8f2316b427785ad07a2169c05584791072240454883ea8ad316b42d380ab08f2032c02185350a6e2a3c57a8aed150a26444c9883912024e5453980e5023a2a1c20583cf085644248958733038e15a43c88aab091e18142c24af58b5a168429b844f079e102c2908aa495e707841374ad7962e2b5c5854af18b4e168431083ab0c39005601f853700e201bc02d806902820f3c083863b079a127c09c801502112bbe32785bf279d2bb602680f327292b6e0a08182952314dc31d8a91079e127c560c5ad0b42050454fcacd089d04fe071863f0a6a18ec0f58f6d29a6186c09f805b03052a4631d94a8950f18ec24f4a7b8272060a534d0f3012d295e2d69174941b012c83e43eb87d653cca568a7b0b5a14d457984ef272229a40218a0d153e031c2918af115ee45e490286990d3a2bb45438af515b6047c54883f903b6295c480804f109615145604a5794ae00c47b14a0da95a29ec2d684ef272229a457994f30b4e168431d81390936060c8bc80df20c22bb423c8aef141a116c4bf4acd81be060a521c39b0c7e18ec1d186a487d72bbc1f58a9f0a4a2bca1f5d4f3295a29ec2d385ad0b4214d409c81831e92417c07180db07d6161c5668aef14d211e45768af50c42182422d89b329ce290a548d4ad14f605440ac8a91272229a2a7cc0ed1e29472629a91c8a9ef03b48f854f58c761b341d186c4a9e716b4275539180964e42a78c0db030508c611881a8a72b14e429b803927293cae0ef82611e5553be3a487710487049c12154ed80ee025aa75c2651ffd52b607d90e38c76128a189c3130ea2066a16dc6430c7652b416d90e28147020405154e983d6186c2c254a58c7e18eca5286a2a9cf159c2b289baa60f13f498354e58c1a3c34a3754a78c7e14d431d94a70d454e4601d85390a6e0224077802e945707cc9c84a1592d627e64e2834f12f927ae4f58a2b13f22852a71d4e315f15386a708aa0a9c72c1c2a28ac6a9c32a642a28aaa87d714d429b83eb0a160fa2a6fcb1715ee14ec55e41ed8d3607b431f85350c763fe409f94cca9bb2504a6dc97d06a22712a6cc63b0b421b12a6bc75f04354db684e936d22cd535620794d383d64392a68c5392955283652b843915dd27ae4f5835306a22832a67c53503da4842a66c5a70b42188434d8622a997294c54d8211152d515ea2b8688a99307840e254c7881e4392a62c3f52255530e036806b21c953065698ab9042229727acc2931eb152fe1b083b6a97b2bec2928af8a97714d429b84b907d543ae3428ede8faf18fc32185350a720c0c3eb90eaa9730b0c899507983ce278c2079078a96f26e42b289b0a79f4f3c29e54b58c76126aa59c0d900e90b1e152834f058d52c60f08f2aa95f14d4036806b0b092b5e3048ad6a95b14e411394ab83c606928eecaab23ba2a6aa54c40b093d4a460039290a94f1a942078f6ca94b)))) (q (q (q (ReplayFast.packedGroup 6 0x13f432386390cc64f7c40787a70d0e158c8898945122e4b844bb8901a89a25ca47dc74d12fa13f432386690cae25e49ef88bd901e1e9c343856712e505e63a6897d09fa197c4ac864702f225d432b897927be196c408880f101a25cc4bd8fbb0f4e1c242df85671fee46947ee41798d361d344be84fd0bd2197c4ac86470cc61b4c406865b0e1225cc4bd8e6d1fb24124497896d0a4639bc9e18147128a05e448b48b7858631223a6c74312ee18e432b89790e9a2514829850f0a1a223e4b789710fef199c26793dd12e51d363a189770cae25e432385e10cb625cc4bd85bf0ada1d3430593e3090e25bc3b5c96d0a1e3aea3a6c7df0fba1e9c384844d1fb225c49a6896c8e4b196c4bd47238e8625da34dc65712f115de2b685dd0b7e198c7ad881122d61e147dd91a48ad34abc4a243eb87d6382c22d8e0887d7118422e8e06827f1684a7a412983920fac09485690b4216b400a83c5018604fc0118449014904fe09c86430a7218ec09f81090aee43341cf82d88ad30fac0948569027e0e942bbcab314ce032c568456995aa0fac09480c30b5e008c1cd83a50fed0fae7b880a31546028c06180cb01ae299454d94eb111d04fe01c85390a6e2832094c13f019e03440518aa302522b421a3c5ad0b421142184c015078a52d20e4c015078a438a09fca5901ae2954051813f14a504a61d287d68147472c0e480d5018616bc32185390c7600e4866812901462adc02580811e562b8c56383eb0ad22a4c1a383090ed608c416f8a7f15d20b141958155139915a629c90cd156e240453f91d9041649f2184c1c902523cac061863f0c860c24040823087d7035429c81c9219a2adc0948f2b158e061c040874d00a6030c89743db8e9e0d763b7830e8463099405c410387760f6a07cc015078a16b431d85770945005639183eb0d36125400a85a115ea16b42274015802a29cc09280f907d61a6c2058103026e52ec57694bd11f6012445b92090ede1ccc1ae85250a322b445828b0b096a15a42738adf0d06075c118831686bb0fac34d8a73002a040c57688fb24121ccc45b8725081652eca5e8049026e01340928033007e2c0c1fa835d0e2a29bc0e394b282070fac00a8a73024a00cc07c869b117a1ccc5278b0315a62a2c28f8045161e2c4c8bc94bd07ea1c540ec81d71622040c5704a4f917a1cd43ba8733002a29cc09280f90d36149428c8ad115122c14585804522f252f42b48adf03ae08c41874569802a29cc092803307d6040c5838569150108c615e853905820b0c5718231156d22f65398015117a14948848a88917b29cc8848a8a916f0fac34d8a73002a1cbc904849515ea10ac45b9109117a23ec5768a890a4a2a2a47dc0151526149454a48bd8d36005452e8a51149e14649028a5e916f3ea439788fa8ad303e434d83eb0b4e16bc29a8539038e2afc2b492f503891c8e07c8015039303540698ad08237392c27340f987d61a6c24a8af50b5a168407c844e81ff42cc91840f987d61a6c24a801514e2046c116869b002a03e407f85250a3e29bc54a8b0f241245e439694bd0e460d7207fc01507d603e40948125023608b429c90cd0d36102c5818ab714da2a4c28c8043160a2c2c8bc80ff297a2c1c0ea83f90f2103e600a8125023608b407083eb0d36102c24a803f0c86012c0408f2b1e2a039407c8137297601d416d94bd038e07ac0e4912b07ea0fe458341c9802a04941f5869b009600fc0408f1501ca03f439a877527f614e486680d514ea2adc1618ade8237038429c90cd07d61a6c205803f14e6046c9fd8f9b0b5a169c0288479009e01040268015025204941f5869b092a18ec32182df0a6a52f40e48ab715c629b454482c502b243c445e83d9116d072600a852507ea2ae45458ac90392298a08dc01514e604941f5869b092a14e4866811b14ee040439987350eea29d454285250a3e2ae45708b0f03a645e457d8049150f0fd438a4a85802a29cc0928539219a0fac34d849514ee040439a877515be47a455b4a8187f21c5253ac01500a603541878ade94e70fac34d8495002a29c6540852514fd27ce29c8abf219a2aba484c0dd29d523ee94880988f2303a4895476b809a53e2352c6530ed51a6e57f80148aef2404277435d82a6480a16dc049008e2b0a0d8c64b206104a606a91de823700cc01a8a7481b310e410989f28167190c31f8302802b1e44059801507d6299408d80d902071a6ca6740ff8a6a53a206cc3eb0166005453280d90236103431d80ff21ca1a6424f40ff953a29cc0938537081a0f3c025803f0b5a168429c81e7152e3ad42278081005e039407f91ed0e69036629b811b081a0f3c025803f0b5a168429c8495154a2a8c22783ff01b2020401780ed020604145428f212346048c0e381e103d62a5c54c8a9b006a061c06b91388237046c24a8aa506ba2a8a08dcaab15461004539811b14a603440d882db024e04a454e93fb15490b6e16d8a971e562a640c380471556075401a870f0e5e15dc87d8a8e8aef3cac54c80dd011244e20d8c11b05b6169c2d785a123ba1884a65823d1275046e5398aa30362046c093811d02522a745428aa508161a74553851709ce12d455441b1809614dc29c803f010200bc0728a7315462aac16d8a970c761a9406b8a9b1e562a640c391d7048a099444788fb01fe1cb438c81b10aee) (ReplayFast.packedGroup 6 0x2b145738a7d156a0b9c1618adc912f19449c6488d9fc2015a43dc37728c921c62dc934490db057c0b88c6e8dd719bc3754863858633a242dc67b07023efa412c74300af015c43142159b362d0c10a8d5a8fc31f8454947c18f8236fc1628c4087d70fac5ed8bdd08b22f6240fc65f22a11f862b68567120d015e53b805680c7018c030806500ce20a202bc05710b51f6615290e68f830afc45b475f869e046e1b6887080af015c30286b30d9e046c53a87050b3b13cc2438e2e823700ec01f8a71151e00ec01f849d0996015c46e866311aa4f7408d88d280af1f6445e88bf0ca211fc45385eb00ae3f643fd8e4f0b3a1ff4478459d88fe229c01d803f23c626ec43d888088670d4c2e28531033210cc72e859d20e2200c3ae87e10f791676217843d29ae1672219c3530b8a1ee43e0878b1e521d7c400821b086641c23ecc8250fb221b440f487b8cc64dda436c8bd007600fc43688b91cda1fec727887b0cc619ac47f91e311d921ee9bb887a90db018c030806500ce52540f885eb00ae1abc031806100ca019c7ee8f2710063eec43684311cba20a2436cfdd10061d7402b81f10b8a018c030806500ce086c0cc88288fc310c410d47d9917a173c02b85c510da209455787d90652223486a47d9807200f43ec834b0fc11f6655788250bd621b402b85c52052198c33586690fb2232447988ef056614d486247d9807600e401e803f0fb2478c467482588fe2092436c47f10da0db41b7886890db11fc01c803d10da1f6444e486d86e2226c43648918cd613e4833405788fe00e401e8057117a225c7bf889f11622244463836d1181231e46a85bf08fe227c01c803d252623063ec88c6913700e401e87d8912f22f402b88db117e225c47c85bf0a622332438c1f528f9015e45e80568eef0d443bb405780ae226c73687fb1c9e11fc54788dd113e198c9bb88709137171c23f806300c20194033889b118222c42f58a85292a45aa02bc057155f193c32888b880af11fc01d803f00ae229c55791e30bd61fec4788e4f0ffb19ac27c86d280af1acc23f801700ca1c0c02b85cd113e195c3fe9193118e07143ea4ab7918e463c4484ab386da425a466c47f114e17ac3578039007e463c2ea88cd03ea0db484b877d0f7a10442284aaf88fe229c01e87fd1cda2334a3588be95533d6c54fceff27192a7674b8e4f0a020dbc86e4a679022298e3d693c491f7197c19386a291ef177430648e784020dfc964447f94ea11fa472c04514c5214e3278fd8908f29dc42d44c988a6237223fca67007600fc0328067151e23944298663099211fc2b18587153a2a5c469849d00c6019c47d447f951e1324472885314ce198c031806100ca019c23f911311b2159c54f44c990a6239426485670ac6444c42348b5808a3faa449ca971dfe4192264ca6710a6198c47284c9153a046c54b889314ee239c27988f71f5a197c0cc88b48993299c367806500ce3f4c2c58aa909921c12554c039007e2d8470984371c692a960cc8fac953f3dd454ec64b007600fc40787a70d0e132c24e4a999cb239fc9ef48fb9e8e139a3fccf6f05663d1c0e1867f0ff1239647288fe91ef198c01d803f0c92419447d880091cb23dc5478a6700ca019c46a8a9d1532161c4728a7712052396533864920ca20043fd87a71c9e113454b88ed1e8e239254ec8d50d9e0194033858b11f2121c71a8a770e0923de2b188ff153223e42b588f6953323fc54788d515323f0c4814a99a0ca1fec727806300c20194033847f14ce3dd447bd11311ed2a5e27e93de952715ac47b4a8f807200fc2294a8589ea3aea53fc649058a0b0ca2b4a6794ce218a53bc03b007e196c251411b80c600ec01f80670236127253ac03f007629c2539c4cf0cce1a2a538c6570945299e1be877900c600ec01f80672672139c24e4a5f8c7a128a52ac15502a62f3a0b6c16d02ca31f2529cb9f02d22dd2528cceb058a340a527c639094528ae65d90b918e507560ea8a0d87fa44b2474c50f0175221e2e38a2a90eb01dc0628a6927fd1d6e84e834d0eb511fe23f807509ea0e14474888710ea24062118eec91f71e9c81584a090eb13f443a48f58d0223ae32f910691d311fc03a84f5070a39d428084ff11d1238e2dc8f34917b0aac18c946089930d940fb85d323a511fe27a83850096014426488bd08fe23aa45ec4f5070a132445e888690ef013c02585b10b5209d2264c8f50992238c43c850310ed238e283850911c51326028804d09ea132247ac051009613d423fc42308fd22f6028804d09ea141426488f48e9b03749a14725880a4f3234dc0310086470a2b4c151023e470212dc4970c8905e612d897102f2392c4b7425b84b6133c34d425b8e9a25f427c825b12ee195c480897884b71a6c3a6897d0cd613e4323825b12ea22f47ba425b92e615a4392874d12fa13e412d45698e9a25f433584f90c8e18f440087fb0f4e393c36986d70bd60da42b4425b82f225bc21185bf0be61d344be865f12b2191c31d8e6d1fb224bc4b685cf053244fc4a28917232a222c84a417982f225c432b8979099e283447d897704b625d2506c74d12fa13f432b897902f225c4267890084b7191c32b89790e9a25f40bc89710cd6133c27e93df101e1e9c34385632226251431c85ef1f8a156c0d683d104b6245a0bcc69b02f223ec4ba874d12fa)) (q (ReplayFast.packedGroup 6 0x12c026918d194906260c48830804322945ce401f831220c420e84ef115220e400f80ad00b6016400e801b009a060c923814f078a005475d8513113e209ca158705114632b200fc83909fa0084025805f17d22fb4289801f17b60f3c4548e6f113e1c142e6931900b2007400d814f231e3a7a00fc05900360f1400f841d248d007e028804b17c20fcc1dd883909fa2fa42898bed031217a40db881110263b9c3cf87ad0e16119c2cd858f003e3fb43aa401f91ae01440258be107e600dc0268b7d009e2ebc5368041003e017447a8681034e22cc2638ba70996065c0cc853b0a5e06bc305817d02b646fc12c41b7a89222044504189907213f42f486af00a2013c010804b00be10ac2408413079e229c457890517d22f845d78a6b17b61e6c3cf851308760eec1f98e53102212940c494491eea0f743ac81b6915f1204453842b009a22bc650843d238e2ca2457c481114e10ac0ac8171238e22bc21e8d231c1e0e5c6f648af96b22d2c1cb8b32914f012c02688a69157012c0268ca717ce056429648a980b2007400d841d0ba213bc98c8f3d045a3a8c0a78f1b1d3d229e6538be7114b0144695805100960134453845b1c3a229465248a780a2012c0268ca71c5e22960b8839707d5228e0ac8d3a913f014402684dd0ce6131a44ec12d02561a2a44dc639098d223602c801b1d3d2206027804b009a0de417f83a704d521a6028804b1a6e2e7c22d8d2c908f148469b483580a2012c5fa48258026081493447e185564312270d3f31dd2173420c85f30a6e14d400a9237078a11e49918a4723aa0a348fd447580264fcc77481eb0be61064457847524ca03742048eab0c7618fc87284e1118a13123e3c47308da16ca16ec65f05b91bae7a484e68d7f049ca778ed487930eec1f983c88bdb033406a8b588abb3a841f6840709350cde0798336899319cc7de447f8cce177c1ec856b0a8e1f1c231446185fe423c18143eb9bde2f4c22d8df286b7195c24f42cb819a48c2163c03300622c7a033c5b70cce133c8be40658cce133c8d340638bbe1eb43cf8483205d018627989c480af0d340f982a50332194c2e1880310021fec7dd875d0ed23a5c72e8217289e0b1c165833307fa075c0938790807f197c1ad82d8807b0804136403b802601d47cd81eb0d4500e601b843707f64042009c8bd002500662cf85ab0481005e2648bfa80270fac02b806314ee11fc01d803d0032118401f8f0900ce018400988ab113e22942dc80391152199462e8a7f1af9004e033801700ca11fc00c8057007e3c240e284c90025019e00c8057007e3c24412806500ce1612264ce0504a63642030c01900ae00fc784846107d620943f080610072242c2b288fe807300fc01c805680c323642b288d4802700fc009806108fe223405e8bd5002e019423f801900ae00fc78481c50026018444680bd00c600ec01e8bb117522dbc12582c505862ef45e5839917891196056836b17a900fe1bd8056807300e401f91350dd5118601f803907d620942304019904a00fc01c83eb0032118622988da8033015c37d83eb007200fc26483eb08ca11842b688d500ae1194230856300ce22344128039003200fc89a87e1264251541f3446594ee16dc2dc890288c311841f5806314ee2a3c46f93db0fba1c247369251156d118644683eb007200fc22988d287d7223441a847f104a119445384830bbe29dc45585c50826015c0318017007a01941f584f508c21afc401879f0f5a118c30583d10ac617b499081c5114a15146a84461904a015c031803b007a00fc03280671ade313c16182c51b8a375c230855d073a3c242c2455d80ae00fc031803d1ade00ec62782c31b8a0b146eb8461111a38342ae839d1e11157623f8017003200fc0328067038a0fa44528d890a8a381a230c03f0dc6383a1f5c47f104a1194453848300ae018c01d803d007e211c1f5878108c235bc62782c307223712230c46100ae0fac3c0847f104a119445384830bbe29dc45585c500c2223400980bd00c600f435f88030f5a182c2b185ed0aba2e9c17b8c8302e621a235fc5c50ca21ae435b843d113517b623f888088c3015c1f58781108e11fc4128465114e120c031803b007a314c6b982c328690fae23f882508ca229c24185df14ee22ac2e280630ca20184033888d002602f401d8039002e006401e803f00ca07141f488a507d622742f6846116aa314c6b98d8d087a1afa2f6c47f104a119445384830bbe29dc45585c500c61944030888d002602f401d803d174e2db42f68baf0d7f0b1435f85452369227653b847f11561714328803b007200f45a88c511ae210f416286bf10061eb430588818a76228a423c47f104a1194453848300ce223402b801920760fa442394411c65211e23f801300c2223405e8bec88cb1204232806300c22234009847f017a00ec440884717da2db416282c317920e745e1484788ca20944234881904a0184446801308fe02f401e8ba7108f02b44404465908e120c2dd8063007600f401f86ad0ca2119435c86b7113610f46b782c5189d226e01d8039007a2c8c1628b3a8bdb00e401f8bdb087a2c6a232c4830b7617b42098061111a015c009847f017a018c00b806510061fec3cf87ad0c1e182c2b1889b08ca29ac1e893672642091c0e28bae9137120c2dd803b007a093c124824d26ce) (ReplayFast.packedGroup 6 0x45620b6c15302d92e1e037938a8dff2e1c65c815918c1195637f8e7b06c6195433a8fc11762195477585a1178901c6038810915c52f1624d84a309ca484a5deceeb0b4613ba5d8ce7b0dfe3edc8b6835924b11a5e272869702312ebe06d80dd07692ea6026804f05fd2e9e73494368d93013c0f0807484231954364420f841e0842501c5e10bbe176c5014b6fa3c61c942644b55890e12044ca4b47890a257250cc06d00e60a824fdc6731f2d279650c8487090a285a4e6cccd19c2182467342119aca08445a349c993920dc44f244e193f60dc44e6447588ea13849c94b5190261c2c7474b4b890e432a58bc501286d2c566b18db90586310a57fd1151d8a0c7a157c2af03491d8629687610d790c7e155831f05b92bde2b2909c894f199c77e87a70fce151c253868695eb192c3c587a70a7e1a240c9830b05b12bce96a881095db17ec100837f03863dbc3fc92bf011209d2574c66f1f963c24a5186a295cf16ec24393d8953f2a7ca044ae3a752127a503c5e30bba281a56ec21123a107a60f481e504712b3e07494b8958b039c7e74ac381b64792216c5bb0f5a10b43de4a9989fa2a623e8c53307b21f421afc34f06bd227628590428f4703543458687113a1e8a547c5df090a2a3a43bc97306a226ba390d233086e1c820dbc2011ede0dfc43b81b695830d547dc4ab985560b6255bc36d21752ad609791ee8b9717cc2e587010c3916560ee8594955f172c380862295430d9479e4a9384f61d6a547c529263e182a543c27b25a129fe2dc90c7281129c63288a708907020c0a74441806200dc20985bb0906110253ec7f31e2e3c4253bc1ad0fa929d634f83b694e300d4019834f26f529968328f7720d1295e16091328027004c91f4a4780263a12520c0131c35041e0098106921f004c9c7490d802643ba485c01322a9241e00992ce9207004c93848ff802649aa148c013052123f6009890c91f3004c7b548f380263e52478c0131d151096009842491df004c79148ed80263c72355c0131e2918960098eaa805f004c0174075802601d22bec65f07120e4c1cb838f0c4a3a0c45582d70c820abc15890730d4605040f3857d28da173c355921b029d1aae009805901be4b9c743462581de18941b9814e8c4b0e5c1c7839307121892107c213041e2cea312c02501061aac2e7862521151aae01280ef11be1aac312d46d0c491aae009808f0122006c01286ab01de0b6432182ad0b66420c70d85f10a25237e11f81fd03f6053a46ecb49042235aa46dd3a5002923662f28f1727351b6636c946e91af17fc2fb81c491ab3e3c0b8815f1901234e090810e810b16ac04248cf8b864ac2244c5bb0911166e077859a8a77012429d46eb82821baa2b4c0eb0ad110ce3568432919b012452b48c9869e51d2463c6ad1481230632591808d4b170c35248818be62202412c08f10491d6e0f9875a917f04cc0c148bd8a72523a45cc6491df51d9e1a68766916f047489b48b381d23f3a081c3f3020500fe156803e84630374118474d84c21d323fcc37f0ff122c633d925a915f0df47c4475586fa1d52455c65f20ad22a632f912285b3197c16c42df8cbe0b7a453c65f233922961bc828f037209aa451c5cd2329228632f9184913f197c800488d804a4c72442c1f725890cfe939833e9107198c9de488188324c5a43fc5a5201521f632592ee90f31abc96e47bf8ca61efa3b3c6530ecd21ce328928c90df168c99e486b8c96454a434c663218520e633f8f64906b00dc90747598b764c023aac1f71f0d07ae009840f03d63e9a2cdc1391d6e41b40a7458f8cbe0b8229dc0d5150d0b2e21b82ca887710ec68f8d4d02ee2e8a21dc43b1c06057c5fc443b82c605845eb43eb86a625aa1afc7091cce0a947998591065906de009814d0b52108c7a0401f8096014400f842308f217cc0db884e867b3b2c12d41b78096014400f818910ce11dc211833d06be13d47ba88111f76203438483eb003a006c277814f036e217a1f5cfd9106216e422483c52292210a1afc01f00a2012c21184790bf2212a19ec01f00a2012c21184790bf2212c31480510096007c23b84f510ce3d6c409870b10221eb4323833d06be108c23c85d903120fac21d8831090e16ec305856b10be458442b443b9062121c27988aa87d7191c1f5885f0c9e210a1f5c01f00a2012c2118189089e467c1b2888c86bf0144025842308f217e42f985d9250a062402c801b10f221ac441887f0cd650244088fbb0f5a0fac4398449089e0f1421d88850a76191c316919f0696439c437835f1d3d14ee211804b00a2062423c85d90be6220c2fc887f281220443d683eb10e611241e28fbb24be21f221dc5b910fa1594327853c87d7121c2dd860b0aca21f219ece4b003d06de1ac8e4c835f4e0c4458b14832f13741ad41898b3e168c23c401f90ce007c40d40218a263aea00fc83909fa014400f8189083a13bc0db8197035e21a428980210a420fac22d8d2915420cf21f5c04b14ca2e6c19ec41d00b2007400d9247029e124c8644021809600820d7c839003e12140c488a9083a13bc0db819709fa014400e801b009614940ac815b0a4e20d45378bef1e8a0fac28984b3101a1c240d785cd0892443c19e814e835f243c82488fc832f065c29281ae836f016c02c8182835f0144025804d16ea116c63a419780a2))) (q (q (ReplayFast.packedGroup 6 0x27fc2329345090e28c24f7c9f7069e27ba608c2c11ab5303e34c8dee849304dc2738073034e00a408c420d841a092443a4a5194a2303c60982bf18293026a4d8ed924112d066048b41188a0b0c6b24c0d824e44aa431cc1110c633d2604cb4105820afc6124c058f8235a25fec5b9236a2e3a5d0cd9d19f205546644791824a1e425c7c65128dd2e160958f609683357c61e82c51b752cc60d3818f16812c6e58d8b30964714945e94add93e2056c0ac8bce8e97030c58c8fe11fcd074663589e10e8e1d2c7d4872f183207446048b2315ba30925bdcc171a0a33bc65e81d7159d07460eb81d118411bfe37f8bfd0242304a5b9cb731a42349c6918d351666341463b83bb087a075c090901096eb2dd40aa815119112dd6663815b18c12dce024804519452db68f584ee941f12145074b65881e162c93b806f19650b8e24b82e2858f0f1400a91592045010e02182c6968b442493c8c829637034c58d4b319636035c5ba410196322db40808b3096430b1c60b46bf83aa31545ab86bf1ae92786019803500622c82246c6050b023b1c24689e0967718142c089dd16f6306c606856918090c5e59d8db882db05b418b8b8f0c122e1259dc51f0a4a38fa597c9d513ba34e2246cb65091a2dd24f0cec7167633e45a28b2e93bf2e845b98c7e93bb27844ef856b13b932ce2038fa4995332ac0ad8df696e705c468e4a2b96e628aa4f0c56d13c1302e6058abb18c92c165818519160931ae08f812b191d2e1e33d8460943328645c384e6971f32cc5c74c1ba9361d1c3979109241231aa60cd209221231925c2cb8502a2055c6544b8599be05746324b7b81a603546d54a2b94562dec5c2817118bd2cee59d8c16964f2d945938c1097ff31840ab8c8a978305440ad815d19ad2e560928bfe93e3047c4f8818096cb2d946938c77182e360c69c4b658c122d92057c07702b23b54057874704f645ca005c0370e261c7421e9217001640425bac0cf16652d966a883f51a5d2d160688b26968314e43224b3b9822182460d4b3799ea182468441d5991e30f46e58dc51abe07545a24b318256320c6128b3b1ade35d402280e7019a0ff40ed912a82030b0c0804b1fa25e1db2528ca5105820b0c67642c7966230641638b6517fa2c7c6098e0918352cc606580d516c9010e58c804322121ccc38f8b371682341c598924517292cde6a38ba1248a2cda021cb1900862dd25bccbc102b62de26aecbbf199a05946464c719a022efc0ac8c8c98cf34040a88c8c97b7056455d48d591aa2f5c68f8159193d2e060ed8d62969b319c0ad8cd49653034406a8b38945b18145164a0d81aa3572390c3fb0e411bfe0938125023a31c218bce030dc61bfa080c12b02021ccc38f8317012e01dc5f58bdb16fa076c506431796ae2d3418b8b28916f305c59988b71ae631da18bc1db062d2dce5bd8b8102be056c5b94c09981614ec6044d2b9a5638d41fc8e189a5710041fa8e20968310040ed88e496372c6c06680d516812c6e59780d119f12c6658d8b191a552756243848513a92c6606880cb163134ae59980c517312c6e06680d5018e2c6a67fccc31746059464048fb8cea23ea593ccf919fe31bc20088e48087010c0198b2718fe31ec6389245024e34aa704d2450802011409081db1f6536be0ac815d1775369e5f68159195922de0198b9517322dd45d08127008a22dc0ed840120a12ffe095811f17fd1bfe0b686fe9abb031c5f64a2f9c0214946fc4a2d945e15b45164c019802369c6d74c018a4e148c6d44b63980235745b14e07972631bc0b98cfc9c072dec37f4def881e139a6f6c5251b59375e2dc864929c92db660b8c0302b22db25e1cc3d168a2f0c6b98c8e9ba3338469d81511959313660b8c0b02aa31326e4c2031faa09ba6dfce350a4a390a6dcce2d0a3238c26cbcb2919062b746324d8d9b1a14942938e389b1b38b42918e2694d329a49154d8981ce044a6c1c3f911c935f681084a297f732dc0ac8bfa9ae701dc6504cb382c205646594d71864e1c12600c15902be300264ec15902be3272540c5390c86069416e477380922a0218bc3fd11c9001601b83170ede1dcc3a980050e29358e20191cc9abb056c5b54b678496093c5b34d5b824e44c40804d519836239463f4d378b9a4fda696c151157534ae673871c9a53139c25287e9217e442225cc407097204dc2734d0387f60eec390472b859e096a081c45b24061cac0814ceb9b06072c6cc4ce985820b146ae40af83023ebc0574ce783b64c3a652cd971b9218246e84a2f9376121c2428a2e971315b49b64b8198c632ec0ac8b8896f72dec0b5815502ce2dd25bdca2b02a605445bd416d94a605b40a881571701294e652816d14a532965c28c5f02e63302650d40f012d2d7e09190d6969f32846528b5f086a2d3a652c43708723842650ce0f16b210f47174c75977e116c6d24c539c3e117422c8be298a3074c0eb8d5a842b085446ecfdf11b91c9e38987272455313e1e5802e989320bc1a8885e87870f0c0174c43859a3ac2620c56b08952d465a88a9697f3197c29a867f220d2fd64768f068eef07cc3bb405790063eec02b909c97c31bdc74d4bdd8b8e51fa004c009012d06360c681a297b30eec9124bd58b5a169c23c4bc9804602e2138c089011e09c25e2d26f22d92ec60c58263009e1034762939911da) (ReplayFast.packedGroup 6 0x32da599cb33198632040b38d1e968f125c1674b4196862d843048b58967742445c34b33966633640ad8c6c9667055480b4b3180be016c2734ab1956230e2236c46d291511860218bbd08c12ac662e860918ad28ce0a98bd688c328cc02184cb04e6143c3758b6d07de118469d8ab119c12cbe7178db30c12390a590cb1b140633e4599869f00622dca558c15317d92a0667f8a81172205646364a8182a605445c14a5398123322520cc67199928ce1bd80430cde1bb42d484ee9433059c5e74a039d5234024ffcfc700870dec02191b90a1e010a4fbcc7b02e22e724efccdd02a2329a37fcd1518ee059c65e46df99ee059c65c41258832174422740438086049437d82730152494c73741258dbe0bac45881248dc3054466946df824a426c37d83e7024a010c1ce8a81103d09061558ea4824b049424b813d1d6e13b409e8eb70dba3dc460b4125824a3aec12086050df609cc37b81250086132c37186dd083a39bc0e4845316ca48147f3840b221e139c163814306721d5411989df195232745b18b4717960b045bc4339a5820d9a163d021203104961bd8241058e1bec30287810dbe088419c8143074e139c1f8840b02490ce6163860504820ce437d8043075a0e1450c446193c2247427b891a86731bec16383e700861bdc1c5839d06ce11848fe92d6858f0b1c37b86e309ea1bec02184cb06720fbc37083ad1f1a2d044b3895b12ba1bfc4b449e1924e246c49289190dff192480f46e18df60f9c1398143074e303c273801307e2102c80d812486731b7437186fb04e644641d488bf081627fa163c39d00861bdc1b386dd0dfe010c37b83670dc618141638a5f1ce20d22163c1c90dc21b74205910f06720b1a476c5a10b5a1122157c2af1d85111e46d84a3088e4bfa1e1c8ed189e0f0a157c2af05ad23f6849902506011ffe4818ec28f8328c416282c11aa91cae5ff815d02a2332a37fd205141d1b7e34c863287cf01cc89242cf84b60b3c60b404387ce5214021448d938225e41a7896687cf143c0214317a2f22f52124c4871231090637d86ea80871bec021422f890613ba0eac12b1db904062d085af048102f639592128087010c08082730dba1b8c05e8497092a04f4273807303aa08bc12483ad117e22c2124c2d5059a096c2d085af047508be0848b31004608e418388b683ab18140218b65017a04f46599321092e040436e86e309960eac1458ed703aa39bc2778f710b4616c4214816d22b507561758eb701de13a48228483182a08cc3aa83ef1952277a05ec04302021b8c05e81d5203644649df84e683ab1bac11080bd0c0a010c5b2810104e61b8436e86e3075a050c273807307e2102c0928a5f209a43b484383170ffe120a05ec28b1dae010c302810127da0a2c14a83a7075609dc5b286dd0dc602f41a281d50996280c1178a2b0ea908be139804d026e01d42058a5f1d860924119822e862f39bc9cb84ee845f08bc2db860d0fbe1e2c3d383170c96194c4b343178a7e1f044b3844d12bd08be4b091ff180902f63029205017a406c80c92571af9087e10f822f0b6502f614a828b240a2e1a021c043027a139c02f84ed1d6e03bc05e8377148108de2d085af047d05b609e8ed32206096a05ed0451481010e3028273020202f4021901b2032139c6be902107ce01bc32f8027005a0f040d388b70471010e05e860504e604043198221046e050c0a08137008643b435f8c1504660c5c2464043808648840b640438416010a18bc3ef1b7108de11086050c6602f427383f1081608dc87686eb024b114c58d823307de34e45ab8c551c5a385c7068125243210f439b423789ce102c52786050c6602f408082370dd6181413992210c66072436f816d94a605b44ee83168dbf139c03982730dfe1b7a11bc2e111fa0e5c37840bd89da181405e901b046d02f61d5860504e60404105863313c2102c2738143026e48840218089156222bc05e4043963208cc18b804293c3293c47e8083116e16a482a48fd88a60fbc11983171a7122de92380a48dbf0c1c93a81191c8e008c07a86df014a443c92347559242247c48e891b1182249237fc1190052207c0d346bf8b46418a170c59f26c908de80c92a707cd010e59080431a1a2f0c16088b6844b15b42b58a3282030b8436e82730202125c24a813d09ce01cc1b0810900463b4c2d085ad089202941d088fc82030b8413986e10392040411b8225240e16cc20e80a4846718141194465972a1bfa080c36502010fbe3028b55090a25fa119d1c521fd040630283570202075680d925903a9040617086e30dc218141d1839d074227dc08082730c662db47378a2b16762cba110c40707d904061ab836104e618147f387550202406c97381d587ce4062080c2731fce0724302863325ce13a41f78c150202088411941018416119460c89e11836075408089dd0d7d306e58d8b7319f1306620583ce93ef0b841d08361240a09244fb84ee94a7294c4ee8d391a8e145c6a54c17827a3fc2170c27305c2488427642e186c20b8409e8eb709d90b861b0839d07420e2c1708ae309ce01bc09b84618cf61e04829846085c318e4378859f0b5608f4170824905fd30562ea844e982716dc3259189234d28c66ab8d93058630ca507c381216d27fe52f8302846b08d492049f78b464c12232ca390c0a27545168a0f13ca)) (q (ReplayFast.packedGroup 6 0x29e059844707122b6c06d8b6d014e236c3618ebb207a1672361c17302ea2f5a053cb6d094a12cc5a380a71561111e22384e78166280c597851911b5111e0598b41096212cc0598b2f140634ac5b68b47156244b42928e3503b237b2167ca0316da047c69589cd088d05760ae940a83a312d475d40bb9ba2392c1f740a7a2121cb439c8a40804f02cc30284db0cb61b14251859f0ba60f3c3928027005600b40538b1b01762cbc5018ab116da34ac292804501ce4fac6d681d91c6902ee84f858103c219f2059c0bb0c7e169c26e839d0716074437884b5016507460e4838b073a181431f86430e0a0d8ca3340bb89ba18141d1839d07164da438284e70d860d941b1835924b2136c0e880bb1d022a2453684a28177392c27784ed1cde16a421484b509663b2498a8a2b059e02ec1f7806b189a2e8481289e116f61ccc38f8d9702b61b820e8c4dd074618141ce838b26d21c1427386c306ca0d8c1ac84db03a23a042518a8715130cec95b8ec91d752a1e92c8a6da6320f3a0e8ce4b09de13b473785a90966275498a82cf03a11b662ee86d894b716f45434a538b724f6a23dc37f21550cee07b833a862f0c5c23d4a41823a3622507c67b141d28f609c8acc8843079c5e243df88420f7a12ac5e104a9228633288a08073034401c45778c9a15da189c1d306250b2632882c8921f176c954490b829a242a33ec67d121d28de6798c8702b22eca436cbb910da2ddc0ad8b92865f0dbc19749dd93ba367a197cba7065d27769728cf688c32ac469484f5096a11846464447965e14946f68dbf1c32034c0ec84468d97536416744619562236c69484b50d95111e0248f6283a32c6c22384b1096a07448b7846113ba302a0e8c46516f607440c0447b8b5a169c23d4a318a3238ca516c6570d4527fe5b48bb505862e924f7cba321ea2ce24eecc090ad2300a07fc0d101fd236e7198e451b69230e28987c1884613ba2bac4010ae9089686f853e84430894110474b9e0a3c2c47b472b97f24532374c59f0b4a09b2360cb371a091a56493891712223afc49442af83c60aba2ebcc47187e0afc61344e78d821a5438244619d8e2c9a223ccf914a630da183ced10c1d0b8e2db85bd126d0b1e7658302855f0abc0d5403f807e330c64081691a9900fe01f815102ae32d2110ca3d146d08461a989ee82bb05840ae8b8283d3314ca488e1e808732046a68173174500660218019224104065df8db502ee3682067c0cf01a236b205ec1d3039a354a057ce071b5e4b6c645403f98da0574672403b8e564b7a00cc461058e04f407780190076042424a803f092a020c13984e9116d00fe33788ed230e120a01dc01916f20b1a00cc50f0032118401d82731fcd00ee23082c700321bac09e84e7203637bc90280431459006623082c701de04f4021866f0032195c08491c711864adc271803b017a29040b6803f060e08ba00cc50f08c20b1c00c8089008603bc7f98f2d029d006628786050032010c23082c70cde04042eb81e90dd203bc0578535067d04069fe82110b4202f2057c2c708c207a408084e30c0a16140f386e90d3e006424b80ef027a175c05788db067d02be23082c70cde07a408084e30c0a08847b6869f092a48140218389017a1d2c1f78b2114da29645688a8918d602ba16ad4691a2507a6080869f09c60b1c33780430c0a3c2437685a7017a3db41d74101808623ec1638e8108c10066163813d08c2010c30280190d3e040437481e90b4216bca5794a7294a41e411e41e98086118416380190c0a138c24b866f027a19140f480bd04723db490f88f8817b04f405e41e985a2079c0c7410180321a7c27184970cde3c24376859f0b562ba47b691988033125c33786a305a6006437682e315aa040200cc1e90b4e006432282d5031d0b1e16384470a1e43b2373c7c11461111e30289ff16ca111a16fc90305bd1b2e5b18cb6888f1b2c20e89ff039209cc163846113ba1b9c3748bff24a617542248493088d27764ff86cb008611849028f0916e6102c88c88d513ba390c6a785251c6928b652d8b4513ba28b45ca4b4597f6275471a47558e4a456423c42c788c20b1c4ff82730a1e3f9a163c9ff0c0a2d9428782c68c672fec6a742c793fe1b2c20e84610dd648143028c1508a6102c163860504e60f9c02184cb0c662d5c60787548c67010c46a86050c6608cc65b8abb18b9293e0ac8caa93c344245a28c8e8d970dec4f086cb08c2010c52749e193fe09cc23086eb240a010c4f0837d1ffe143c5e549e188c227fc13986eb240a13d402184cb13c1293e9738a4e94b7353c5168d3a949f196c362859f0dda296c52749e18a1e3f9c4f04c199672352421c8d3a8d9727fc230920509ea010c26582730a1e3f9c37583770d96278646a89e0981f280c5fd8c710c122e52602c0c7019a2c724ffc9ff08c2010c1bd869f240a2cee784946316750ae615c802e97ff4a94929433b81060cec0a74bcb8b3a0fbc5ca4bc39ffe11e25cacda71a752df61f78e2e8f831f0461882bf183d2de624a845288c339bc2304b73a5a6293c3764b6d996e32345b1c6091959286650c8c65171605c46694a1996c628645be4b6382d6059464a4b59864a0dec59d4b5786fa0a8246dc64311b60b640844a41a4260b3412d403b81c200ea2cec9270b3a24624e6ca03139a05446e88a410c12) (ReplayFast.packedGroup 6 0xd3c4bb454b86b61c121e7ca67286d0c8e191823884df177414582771dc60bfc2b181ad0e9a23dc94287df0fb60f4477e8e4f0a963d6ca0489f512ea0d44465418d83860bfa0a2c14513a614842918d1480fb0634137407b80fa01ec3de43238cea23ac19189cc8723363469c8d470a423502191c69303ce441216ecbef02be34f212ec12f1701036606c85150a2623c451580d911e20e4412e88470e062904313832305b90e4681c8375052641b431e876507590c8e28a8513108e1c0c0a3819d06461bbc4a089a713860fac267865f11b634f424d82131802186430d872514890c8e28a84f5108e1c0c2f58373064613cc4e98371123a24943359036864724644c4898106e2133c0a242dd938227144d28927099e0dcc0a28371051f39840ce425d8f6a15ea108c7c506de0dc44a241b18b8e09720c4c5b3240e51620a2c9d31be2149468b40d9828a03642e68e6f1d764c6442392c70e0641dc8a08513090649b4440833700521564147820881b3275428a80d90a2504ee1a8835312b1036628a84e9108e05142f980d90526186409d40d9828a03642f9851509ea211c31381b1064627bc0c4827113a6053c077849f0cbe05e44e389ea831317cc38183690722062424d849d0cbe03bc4f5821126e5062697385f3079e1fa40398189005203dc07781a505ba18c2191c81509e625b41a889308363051406c92e70be6211c381862706f209c41d6814f061603bc24e911d078a1fa48b68725204e26dc4d789c10b6a06c209dd273139616ca06cd2e70be61454274814709ea211c38180870c4e27b424d849d21b2197c077806f027606ac9b983ad06d2036419189ef0c6308444f5432393d2205206cc51509ea03644f789eb0d2a25ec4e0893f0ac225a206cc51509ea2054191848d139218c434280d90a4a3004107893e93db0f3c392806d1785272e104802926e527264f68a0889c3272c4e384e106a627224e3c34f06a20dbc4e349d39bf637cc2938d189397272c4fe89d2842316d4505821112cd282e32490a693fb0dc44fe49cb86de272a318ca09101e18c43d38a27144a28a4325866b20f5282636b87ab0cd6292a318c80f101a1e9c7338a3f14da18b43188a1120f6259a4f6c80f101a1e9c7338a0a93d313cc4f48a0906a627b24f4c34f06a227a2505ca130c5a28fc505864d1451284e5098a6d144a11345144a6d854a28fa509ca11089a284a51fcef1274e0cd20a2c1450af7144c28a432380c228fa0a2c2990b9e108c7a985f313aa4b9c950937301e603bc24e87e925c60cdc9dd80a110fe48dc2bd8075064605123f4d16d0c41145628a87e8948320544f74a31854a0cba4f0c51301de0626392814f01120622423c847292d146628c89e09457453c93683cb1049283632b849a93df378c68885271bbd1fa63f489ef0a3a147c71147e99a7a351428d8d348a2b14543f440d99a662cd406c8cfa902b205429185251bb9280e0fc802e93df38ac2938e3693c3352471d851d1c81275646184ec939b4c2c33a86591f6921ce0779372908f38a46a185211a751fa64e688471a7d14663f488728a2b145428c85171a65273629185251c49236e5ad92b719c522f6327906690e735342918e3c902b343c2908d0c8fd3145428c8d428f1b247c492856712411bbe030898c8dc315844bb44618be6118477446cb96aa261a362c5f3155d16765b38c2d049a2daa2c5c015087a10d452c45618a020dbc8b38e690f55139e2e384bb83e61c3225cc4b902b605645e944b99932057c5bf4479802a0ff41f98afc88cb0dac4394461a4c611e2223cf8b102907060e0802e8877053c515439f8b8a13cc24087608677446c31043378b9a4cca148ce69156d0a3e1bc826a84bb16fc49b40b39f763972013c25d0166009c302865b09be137426d84b1096612d41cc83a1070e1b14944859f175222f417f855b05222f7a12ec0b3004e0e8481e422d9ef20972059ce4b004e0e1c1d0839901662ebc7b98ed7051e0b3a059c02701660e1c1cf83a1094a0cdc25a822c866f10ec2ce42cf89b6137c90d422d91aa275469d8cad141a2b720f6c0c70ad102ce26d80270166012c76b84df05210746a4c81d10a2e14946a640b39d7612c425a842b004e0e1c1cf83a10732129446a8e6f045a2c64229849508ca07b405989ee83db2c64059901482bb18f41804111822205740b3816b170505765c8817118d904465eb8c9f02ca3362059c1810e8a1d1c39c8fa90222490c0598b8282232c943f48b2a81771e341ee40b38e8a1d1c39c8fa9242a0442053c11f0301009e30280b3004e14d456b84dd0b01009e30284dd014e009c82f909e804f029c26e8605004e02ec0ae8ebb21ee01ac84f415d89da02ee2598027014e103c26e860501760cec041910f09d2162c03588b68087057402140278166009c7258ebb16fa0fbc0e8ca311a75009e053840f09ba02cc30284b5096612c401380bb1c96162c2c0806b03c23f9c2b0911b179502ee26e84b50966009c05984b51cde02ec2ce402781663edc32d86cb004d029e05381ed059e12d405381d109da4adc07983370676413424142cf89ce029c26f84db09ba02cc25984b1059e0cec8a0825b181e1182167c9cd102e0b3a053c4dd014e12e425a84bb0166111c1c48adb0dde236c06d847703d21b0e48d85011335111e05384b509cd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38494081a580de530a054c97512720d444db406f86120c5c03780a91f4504261a88886815301bc02d801d03520e6c1938f5f1056042416d406f861206a431f863b03aa14dc18482d303aa16840d481410b5e14e427181c900de08fc054905f034902a632182d9216101be00a83c511da05042d685af0b42037c45b80a9247201bc0118237047514de1d581eb0d4507560d483a503a90b4e0d4863f0c7614dc16983a30d4514de29b81a90b4e168434c81eb0c4652bc56d81a88a6f290c0d4424d95a62b241268a6e85a70e6c0d4c3251f4606a4192864305a614dc16c94d10612072409e8a128a6f07248a681a9064a1f5a16dcae515060b1455e41a9802a0f1447681a883ab1a7434f94cd15ae476c00a83c529be26aa0d4c30914ea1a6429a853709ba507c23c84e509c60724169869d0d06169c32185a10a722a6c31081a9057a0b6408282372682069455f82db00d602a40ea858b130e26148ee852529c5075600a803703a908de11b81a1238e01d404e86aa835307241698539155a06a40d3806f046d2ab61848a7503920b4c34e8aac83ab2a9c0ea8ae0955b3dc409e864316e529d653a863f0c763e8253ac2d314ea0c221f9c01507e60fec57c42d386120b4c18bc1c909ba1bec2d68f7109d64e4418b42d3955a18fc31d86a303920b4c7b84aad86121a645898aad0a4a2c2a18bc3170a252a6e0518aa301ae2a6a387c70f0ea60f22587cb0f1606147c5534b7385b23ada0c4c23503111b365b986cc975f03cc2414bad9d9a2ae417f867f26552e9e18c8ab8974b017c02e90e48aa74f2c2a9923713d92d066fc85271bfd082684882088c2f19245a046138c26185a5c8c12102563202439c5ab0b4a21ca504ca0919d527a64f4815f02aa2e425b8cc0702b22dc25bacf370a251b7e5ba86df18dd071617f8fe303892e866f38de50a4237825b3c13316cd2e7682d840d09392db679f836690ff196c5b68f3e8b0f161c036840910fd154e4f6855327952e36252851280df01ac03791bc970303bc2414b7f804e00621f4cebd07d10b1e1638b8696cf046401480f523150b1e03782c696b72d9c5ad4b7d8cc645c434549fd980a27f459c48b5839a048445a42598bd609625bdc5a51fa10b0e61a8d9505863562392c4c70e4a126a2aac55529912de62598c1696ef45344fd4b6784962d9a5b9c5d30ba24ada5b6c1c91d912dae0128e9e96d333a461182bf18752d9e1278bac96cb079c0d146038a9e180a5b1c56517f913268f1855109912d6e6bf8bb696af04e47f84b558bea4cd210dc1990b86086a5a5c4f9169650225a6c5f70cee018a5a2ce150956329a5a0c56b271a3c345294b37828e13c259ac4cf20112cbe5429382964f0db422393d496431e9c889856308992aa6331864915512c6e32d940296331c0c9c04ae989963b8a112c5b70449070633f931124160f840e04add8bbe15ac9844ad5a9120a8223dc67f08f52b462de827b03e20862558c56d18252abe0fa836d21d12a263248686950f06b488a48fb8ac623ea2a3c663266111663fd8e4f1eea200c3d687c90cd2151c22c93c494db1bec7d54a69921e25d2533c65b0935292e2b6909c9493064ca3540638b76018a51fc1c326d528ae2b58dd68dcb192437290b48fd74e1c49b429186da0a443f541bb837644ea514cab7144f39a41374a1389c623e2320c6410d45274e52493ca8d2b1a544e98d1a942327ac65d817518bd282e0199051116528260e681d71b0127f660280c5174507960f282fe93c307940d146ff93c21bfa4e6c9cd197e345c0b38c7893ef07dc7e449cb9396345c4e58cbf02d62e6a03fc07900fe2c724f7c5a30b52188203ed09300f91a564e986948677173419d42dd85ba37ea4e9c9d313dd27d6149927a93df2f04634816318c527b62d285ab0c4127ae0b4816f18e527a66618ba302d6347a4f0c9e102aa054464a49e199a6056c63249d382aa054464d49cd992e2d324e5c9cb19aa054c5e849cb82aa057c5c649c980ee29a206cc30901b1271e82c802e91e31c0c83948db901e1e9c4088fbb2759232e2b6889e897312e44fb932491031c0c8d4481586324dc455c4323875a0c8c1d947e98b7e193ca3847b584520eb2386c651054a1c323b2c229055d1bbe0ed91168d9724f426789348d271a4c5f746959982059c63e469397ce149c5ce426f86da3bc206cc26f01b21a369e884ee8c4f25ec4b4834d127d036613780d9108e1c1427786570852109c4238ee3121a189a329c36f079d18c61f786ca84df18c413783191d623cfa318c26f01b2211c191c3250e0909be13790a3064609ba270c63924ad0c8e28a8f3d1c9a196c79f89e1093509be31883ad0a2a0364423870504de05340a58f390a2600bc72f87d51cc2077c8f9426f864618c41d681450a2a03644238705148213a433a88eb0ab20b8c4f584f50a2613841ad865705d60634137463181b2211c38283230a2a0da427a8a410cea0dcc47589eb0ab250dc4088fbb06e629041718657141a3b8c1e285630ca50fae4e283eb12810c8e06c8323231e18c41d84653a3fe14f4329864f12d118c628a87050cea13a497386310d2644342418c1522da2832318d30b2189152e24188de864703644238705072a152c17583230a9603bc8c784828c4f1a4c346457b834e08e22a5c0d90a96211a2acc965137a) (ReplayFast.packedGroup 6 0x7024a7c6490cc64ca24a6c3611297426c4e588b0929314041b7834f153a0d7c3fd880d1cc9251e0c98ba6811b411c04680c0928b3dd44d949438ce6190a495c36b06e225f22fec5fd1f09244e37b8f850b3e3baa3e7c5310ada1f3a0cec5d912ae25144a4834b033a2544489892b06a20d344aa89430caa254c33188ad128e2e9a489c949128a244c4a1834f21f22552489c19d12a217644ab8e79122625344a9865512aa2a7c456894a929b06744a885d912ae198c45488ad128f064c4a6894b099e2ac2489c65f0bb2255c0ce89510bba25241a5948712aa13cc4a38ebb129a13d445682ab17f210d44a784791142254a0cec949128a50644aa83511256173c1a78943069617644ab819d1cf2244c1088501213622b44a6894b0b7e19ac84084f3128e3aec737887314b125264a485d912ae251454e891292931ee43f687fb1cee25542ec89570caa254c331865b283225449d6894c8bb32a0c33d8e79151625542ec8a8d0df61bf41bd895312a21e0499b85b9129e2524332856b25724f6a546ca830a1e2524286894b0df61bf44a9895100ce25322ecca830bb2252c26786fb12a51766545895515062514456850d12860d3c37d86fd06f6254c4a8922f1c8e1e044a485d9129e12142b58bfc95171bdc541c74312a219ec7c18949090a244c27f8e7914ba252c00c837b1f563c244a98b35129d29762868e3294070c645d646958e060c9c52e46278b8e1ae211ec24d134e199c4e1423783fa280a110c13b0c4d0756324902c808708dc110403f808600fa052c69503aa02920c7c59506090276486818f013a08f2046c08d0b6529d62dd85c9127529be99787da80873ffc0214a61a5ce4d8252ec299297d184e209879722b9002e005861294b3002c5ba4873801621ca523c00b16f129160058b568d53002c354433d80160cf2521c00b286111860058460843f002c10f4a3b80163d4a475c00b11d528d60058b468313002c0c44a1380164dca508c00b245111b6005846c846b002c11a416d801605b2502c00b25fd27ce0058eb293d7002c5fa49e9801637224edc00b17611a5e0058696888b002c22249cb801644f23e3c00b0f8d2726005904e91eb002ca1548ed80164e6245bc00b2201096e005825a915b002c47a48ab80164312443c00b148d22160058a44906b002c7a5459980161662418c00b24e520ae0058eae903f002c993480b801644fa3f0c00b25f11f5e0058eac8f6f002c95047a180164a9224cc00b09311dde005926c8ea7002c8c3475180164432386c00b1d9d1b5e00590a48d93002c8a146ab80164502351c00b21091a7e005881e8d23002c348469d8016443a322c00b1015190e00588ac8c7f002c769463b80163b6a311c00b1d910cfe005833e8b67002c2d9461d801619122d7c5b9278916b600591a08b4f199456e45a195da06722c5c9cb0f8627322c0c117098915160d686811f7d14e63fd8e4f10061f248b185379e621fc41b48a868a6b0eec1ee44c386f24daa247c00b098511e63698f750cd6267a225c5a50b56187221ec2ab255d10d600587e084871d4412143fd88464bca1f9c35511550f1e2838f1112350eae2f1856708950d1e2e385c5126104ee09d892f069e24b218bc971069e257a184d3531e6108de36b90950f5608da110c2210dad0b6e3db935685a71994169422d9dae002c06e822c85a7176c9c242cb83b20a12144c4232619029634a80a514222f04631424d8cc6511a11bc66b14090886331866b13b507560b18a10839f002c7eb41c9801643220d4c00b235906962ee85e9132904fe1b489e882530d3c38640f98bd62aba05dc5eb164d02960ab89ea814703144e4406f8dd22212020c6fb16b100de2e38776802b074c567400b802a00dc578800a802b002c09f800b00820724184806f002a0f142d688ed09d61bac51e850d0b161c1411b40418016169c2d0803716222c4c1d5862100de452a01bc3090016069456d400b80de14d4005804f00a22e9401b94e1109500de005806f0a6a00dc42188570ace212a01bc00b009a04a40378ba500a2013c00a83c5151a2bf408f803708560d1c4f98834806f002c03783091662129401b8ba500b2006c00a80a514c210f4418403780de2e940288479009a04a40278041002a00dc5458ac915f62c4408f81cf0776151405d8706801700541e2800b01f20d1a005c00b03aa03e42c582d280170c240ea800b15560c2416d81e700de00540ea8aa3086a53542d785a10352532c11e89308017002c2928b0680170b6c0e3806f0a6a103c90681c9027a069436480a3002a06a42928b05158e2b7c52c9179008e04ac1f9800a835301bc29a81a90b01075600a83c511da0c240e48b03027a09345888aa700de005429a8b0f22f22bec0ea8481086e29749118bd51326265c2b3899083ab00541dd8b0316220ff4051806f0b4e168429a81d504420f1c31087530f0e1e8438e848f08aa116c5378fe924462a541658a5c849b2a9c051806f002a00dc1e2853529aa16040d2840f05b62b4c302920d0d92071c0f38ae1159204ac023853705123fbc18b94c1048a093469b8aca8a6f00541fd8b02862f2b240238ad3002a00dc1448fef0416530485e824c85b701bca6342d3a39201bc4c4423780de4df40eac06f0a6a088451a94e7147506a67b88015078a23b42d3808721ee)) (q (ReplayFast.packedGroup 6 0x1574286891c8abb0ae489084a50aba249432b86a10032190c737892301ee17c437c85cd067d157648f891b00ce3d7449142b9923618e433786790cee247449083d90f1a15747104017802e0ae22a7c0170a9d107e00b841e819f005c0674825802e234211bc017046d027600b809c9047005c4e340d9802e036240dc01725751ffe00b87fe85bf005c16f43c3802e0f0a3e3c01713d51eee00b88248f1f005c91c41eb802e07aa3c3c017110d041e00b81068ee7005c4864755802e21ba39bc01712151cd600b88fe8d1b005c8fc4589802e23e221dc01711e5109600b84248737005c477402f802e00ba03ac01700e90e2e37e919a860f148c2908b9884eb09d46fe85271be909d628e906e84cf16f454a418395ea1f7a02fca2f1a3d01768da826680b70dcc1d6405984b63b0a027c5dd060d013627c94091289012e2db943280832bcc45d401f9d2a1b4a00ec4cf1bfd006e1b7940c802f016c02c8183003e0dcc00f881b003a006c025804d029e2a041c580170d1a217a00fc041003e007400d804b009a10ec40d404180b2017c02d805d003e005c42f891317520c644148867105e013c02583a507360ea4135819d10860db49278e891045007e00b90a310bd005e00f80170e86213a00bc04110ae487c42585db0d66013c0258017104e0df445785ff04d609d4411827704023124515401780ba487c302805f0082162442b8735105e212c2b585b900b60164027804b009a0dec4588ba9002e20a41d3839d069e2d6c949473586ee0acc33d8fb08083487c026805d00811c7e2e3811b03391c467ce86bc8e1b143475d86e1910227ea364ce2306b628341759021168919f62ef93c8857303dc15c814e8b37198c8c888ba896f106425b454f8cbe240c30e41f98baa07e42d944b78baa16ca24cc5f10fad11d62f5947288a732b42558e18883f03649fc835a871314242f480ad151509462e285e90d5a13cc27e8fd910061fec40287970f3e393c3858e91120a3d1482586d310ea09443179366865714047ba431f8efa204486e42e585f60caa0abcd0b199e055c6e9409f883e027c22742d19682347a10acd1f14663362102c34d1252245c05d819c8117022c3e3417592461b8449d417389de109c214865b09da143400f888682e30dcc23a831920da0d541f982051396280a0b4c4dd0031045e2868018821b02142894101a1160c7c51a88f0819f1a047bd81c31c9217ec0df820307c619f4486811721590316168849881130ffc097871080db2aac680806d191a114c0448d5d199a059c6d0838f1b32048406d8045071229ec56d86ab1b3630e46d88b431b5a033c1608ac5006609741ff87331b6e282c38f8c51239e082c84c916e81132aac680806d191a114c0448db502e62efc0b48c3901ce05d46d0838f1b32081c1348a09071204048994089955634040368c8d096e36940868db3018a2efc02580db0d5602241038b431b5a033c2cd83f5087230e408e873711ca14846d181c71b62050491640c59b6612dc6d28aab1a02031461c8a3d168636b41fa92450e3a14843c38db117b20b92062caab1a0201b4646845302e23a746cc81211b420e246d9810d096e369407e87330a9e1c7c0198aab1a0201b46468121168601dc06292431942485c3b9842b041608546d184211b6d043625b8da508a62aac680806d191a003c073810d187228f453d8b4301b636b45df8c7523c21e3c7d48aac896f2aac680806d191a12dc003800f01ce30e451e8b431b5a1b243908da2896f2aac6808db3096e2d0c2a7c0df15b636c42908dac896f36cc2298aab1a0201b46468ac3177e05c403b80c51d3a3664090854f187229ec9fc8dad0cbe10e4922871d0d92368c1fd927f0e4231441dc849b096e05b2364cdad1b661254551454f9b662aac680806d191a04745578dac88a7114c6d88dad0a4236ca229cdb3155634040a081831b5a036c06f8517177e2d0c6da843921ea246422a8c75154e114a195c2f304b50bbe2a7846f223d0b9624a8da282d71cbc3a3949a823f047c86d406d80da36b2080c2c11b3501b6099818305ca0e246d08101199a04cc03680db01be27645df8b4302d643d448d842b086e121c6d189230be61d52172c101199a272c61c817b1b360b943dd8d9911661cd43ba89f685cb04046668d9b1b420cac1d78e7305ca0bbc09981790d921c32080c8bf01b62efc0808d9905d20bb474e8d8104d6094c0ce410182662b345a188bf01b62efc080871d155b49146d94101939630e43b889f71b360e246d988bf01b62efc0998f4913b22b345a18aad21ea04049028aa38a4236c24fbc12706960c2c16083af15460c3a4eccbbf08aa117463a8db5249212f44ec423984720b844fb4aad885610e4556477383b61dca557d0fd24892ab691a8b4282d305cc0b48bbf199a081c92e80b70b352aae6f68db2954f12c48104aa385ee282254dc51f0a3a371a54ac1f104f6095210fc5cd083217cc774924d043e41da376c5ff0dd923464688ffd11e523164628a10842f171c3139297042d2a3634083009103272c5b7447586aa39f2230cf750fc613d480940858eee173420e8703110211d423080850a163a82545c4670f3e50f2541cb4d1005255e1a687d88e8307d41b58e990e823f6a4a9c6730c392546a438936902b176c51541c185d62052028d31100a2) (ReplayFast.packedGroup 6 0x249c1fe8923087a067422c8461122110f60df8563087906fe219892107fa248c0b9892708b2244408688030f5a296c0ce911304fa24a40b98927021a200c3d683fd1246116448885c711ee09dc52d819d0bba0f1c2658433124220043d3867f03862bb41bc826b26d606fc06791fb122a0d9c5b2891d0ca2237433586990d0e24921e3c433124209f449483fd124617740b9892708b2244408688030f5a3eec1e386710952158c52d891f033a427448a906d122e00dc1b48a3e89530f1c0b9892707fa248c22c8911087a067432c891508c34a6448f443d886615da1e3c173124e09f449483fd124604343fd8e4f124a4e0c27a843d123a39d41e3443d84fa24a41fe892302e6249c08687fb1c9e249445d8369270610cc49085dd08b224442e388030f5a10f422fc0cf033910f6219892109ea05cc49383fd12461164488810d10061eb413d8a5b0ac6428448d8f4d1d762462219c27d12520ff449185dd02e6249c22c89110b8e04343fd8e4f10021e9c40187ad0cd23dd421989250ad62a2428d860a886710cc26e84330ce609f44948173124e0ff4491810d0ff6393c798836908b224444018fbb087a245c560891515ee247a21ec27d125205cc493810d0ff6393c1fe89231eea13d429985dd08b224442e3880303e64ec42088539122a2cdc094443384fa24a40b98927021a1fec72784611ee90ff613e8929086624840b98927021a1fec7278f31087a05cc493810d0ff609f449483fd033a17ac21989210cd2393c40187c90f8a3dd422f854d035a1f543c6445f89ea05cc493810d0ff609f449483fd033a17ac22c89110b8e07c43578433124214cc794841107a2117ca28891a887b10f40b98927021a1fec13e892908662024490443d84fa24a4219892102e6249c08688030f921fc40d683fd0fc619a43fd8e4f10021e9c1b487c505661f54492864915123dd434484a906162a3448e443387fa06740b9892708b224442e3810d0ff6393c4018fbb04fa24a421985630af2249448f86490a8e427429f87c514922452219c27d1252116448883fd033a05cc4938bdd122e4cb42f781f10bd604343fd8e4f10061d747dd891f1d8a51ac48a83530866086c77a8e5d1232024c13b83c50c3e4c8c381891b152e24921fec3fd1242444c2ae83fd124211644888173124e04343fd8e4f10021e9c4018fbb04fa24a42b18579124a247c32486630f5642741b4843d1229157613e89290aba13f448d455d87fa248413e8929113a118627c891c87fb09f449485e30cd217d40b98927021a1fec72788030f920a4c7ba84fd1e6213d448d836908460ff423083d10ac61534a1481ad0dd11166362819d03ee172c22c89230b9e157222cc6c5033a05cc493810d0ff6393c13e892908b23cc49a4892088b3247c0b98927021a200c3d6827d12521774362819d03ee16e41b48f7b12420a2c2e586d10f923c642b281ad08b209b4300891a8d8b463c48b8173124e04343fd8e971c9e09f44948ab306da2454998866b115a24722e5c173124e04343fd8e4f04fa24a47ba8921231e245c1029349033908162f5944282e709f44948205123605cc0ce82b9122a19544928a9710223eec3d690f9122207c448f85311cba4bb443c83c51246453c48c4571869a0a42102c20521f22442102c2b9122a15c448b82a504fa05cc48082048ae309f4494890102e606742f58655124a198c36988111f760ae448f8915231e244484e8a4b0ac6172c491417384fa24a40b984f509fa39d448d4173a1f2244413e89290caa24942b8891b0bd22a5c40887ad02e6248c2de84850c16158c2b58577a22624820b9c2b9122a3da448b82a521f224440f9834d04fa24a432a89250ae2246c54b880d1cce0ccc0a3880f0f4e19347e18563089a05cc48e45718ae20a4c362457184fa195449489250cc60ae448a90f91222248c7ad88111f76292c48f43e19c924abc1f087728abb09f449484fd0fc2246a15cc655124a1974491827d125222b448e84f9099e513448f410d821a2464429891e821b3aec27a827d123e0ae449188531fba2464086855d0bde15c45fc89148ae30d3c1a989170f4224422aec925123e16fc327827d125224843348f751022203c7dd87a70f1a3fdc34392ab0a7a132c15f83c5122a197c24d410d8e06423408642b989ea3f7415c89250cae157448a834f0352245a15dce6f029a0aec00b455d89ea0ae421a8924857309f449486630aee4e0c48a827f8cbe236a13ec2490696244c493827d231e252c4888353122909f6489892704920d2c48b834f12962452124c67b06f64cdc48d8913124e092448882b90dfa1bec49189250c92189c40187ad25da247a124d18f0572244c49389170dfa1bec49189250b72192435c88030ff61f243d68e970aba067433d837b129a24549a88147049247d43c0891b27e22482124c4f51cde0ae437e89230bc2244c49386fb124a19242dc86b910061eb440b88191232092427993c717fa1c443b0827f04fa15c49d9455d85721bec49286fd12460df40fb828b115e06b42a492c912410ae6890850f05721d0c49142b99e9e247415c8563123615743ef8efd0fe6465c490455d9236244c49382b90ac6294a15cc91b224213d448989270572157448c8f4f123a1be449286570d42132c80f864f123d1be627a8913124e19249fa455da242))) (q (q (ReplayFast.packedGroup 6 0x13644b944198826177c2dd8419021a177c284836f228e164c3f5831e88331ac44a0896b136207cc2988717149509764bc893d12ce270c4d686b103e64d1c3be937502190836a0b88b7098d06fe20985df0b761e5c3cf87ad0f7a110c482820d0cf904b644c819c808304b44cc8547025a266402090f91265010620c825d12de266c0df83ef0b7601042be819c80830db413d80408afb106412e896f13360fbc2dd857d278a1f6c727861f8d4622ea12ec4191336198c0df812d13320fbc2dd918f12660d6412e828e883304b44898998837f04b44cc85dd083104b60df899707de419427988050e16187c27a93a10259187e0df899707de13cc48789930c3e50bc4cd461f837e265c83287fb0ba3393c9c185c18a0204322bec5630ad6444c4c9425d84f6183c3ed8e4f26ee04320dfc5c1133617742be86b3106e20cc1f785bb0c0a13cc2e8898f0cd6502427c8a9f16962044719804f003e19440bd80d30f5a09dc265895d0b5e35c42b1825d037d1746215857d0dc11706386898f0afa0fbc8dd84fb021915f62be84f3025a129400c83ef0d9115f65c6812d89ea20dc419898f0a1a266c086812d1c9e50dc7ba909506de264c0ce8aed12dd0fbe21583ee8a8f19544cb44199226266a10cc4fd132d024e2e884190b7a0d2c092809304322b440f7819d0c0216ca261c14d0296014223cd113136d11468898984862f176c8bf428d96562c740ac8b3884fb26342a6899a8407080c4d081890e86269a101c203134a09f40c489a712e211e42ec9483131e0a342ff89a30c9213cc4c0882b126a26741a886271e1a4bb2146c9a30c924e3440187ad25da267213ec203134a06244d3801912e20a340ce907512be21c413e428d8ef2269a101c4c30313099c4d0941904ce26844d282030b9a0a3414c81890e062c64470898f133e17a427e86690da620343848451062e3f744ce44518e060a641b083270d2a0ebc2be8e6e83130a3413389a1040617344d28971134619242cc819d06da151c408880d1f760d7c4af8361055622a44ce81930a6216fc4508541276a267c1e284110bde0624228428d926a25c414689a48a6f189c217c7fb07c32a74086428d86a226741e3810c8407269413389a112e226044ce85310c9e10bc0ce828d126a0d4431388030ff61f24727829306f2080c38183250efe0ebc4cf836711f614da101c379052607cc1a88627100621e44c788010f4e268c12685fb0bc6267c964820307c10a3613389a1130210bc0ce828d0b9e17d41bc939f1f264b0c0dc81bd24460d840d3861e885f26743278267134225c41b68bdd126a173c14c842f13461c0c4708f2f133d10be2e289710ebe257c5ee893506da267432785471152204440681931f7617043848541085e3f32351c36f021917ee34c810c89b319342b681990449130e48989a688f311e44d2891304ce269a23cc971021a099c4d388710d3e257a133c267130217ec49a90f909b1099e26c86c1102204343678479098606741b88ee7154219fc49a8267143e17e44c745fb89b21b0440887ad021a177436793c704f60674261847889b304342ee89a50bf624d426c880d0e1239b44af869912e207061aa831906e607041f9469986de00da26cc10d0a02177426c45fb934a1a644c0810d0d9e00842fd918f12e117ee280836f286e203438485fb209226722fdc80b033a51241b8880d0e1226744418fdd1346463c21a831688f31774280847910221eb44cf8655134615ac8b489810ba23cf487c8e5b06b224d44af844712e1130e4d385fb0d8220443d6810d0a02177457691131c9219fc0e189710ac610248b489811d821a8c49a84470986257a360c10d0a024e0c32a89a28d33043428085dd107620f40968e4f09b311e4a1b909506de06745768970825b13cc55484870b7617743d787db0a5214b4307860b080604b406981d909b11a463ed87e51c9e1e64385904a8cb3268448989a509e6121408684ff1c661bec4d1861720ca2a0c4cf461f851a07dc9b145cba22619fc95a818d1e8e4bc4a168a108b0719544b3453f8ada375a183c30717ca14945cd41838ada060c8b441bb86ea08040dd4447a6ea0dbc2234385870a424436e853f17c225ea29fc53f267e25c22bbc2ab12a514fe29f877912f114fe84886fd06fa14fc4bb84cf09e6143c8db878112e9157624085831d2614a22a6c649099e153229fd065100a1c2c40087a70c9213cc2158667099e1a2c185853f0a9b13dc80f453f939e13ec295852902f6279437e8f988a2314448214539829a1cd228dca27040912a6300837905164b0a230c36f162d07960ee81e488bf2e6c28d8b9e88bb2fb486087c31fe6374222cc31926d60bfc34082ea886716dc2b6864b0bba198c1558ba7113e064c9c18ab10a3608921fec4f9089a43447ba43c7953a3be2180c36908bd095e4c58913131906fe3608a9b194905ce1928675145a0acc3488faa821b206440b827d125205cc493810d100620043fd875d1dce1eb43d38e4f08b224442e383fd124617742198921078e132c0df843d033a07c413d8bdd0c1e245c200867f0566096c23089250c92198c9c188bb0d1615cc1b4830b06020fcc0d6891504ae0d4c186845d01961c9c5684461878e10cc4908173124e09f4494843d033a19fc22c891117ba245c159825b08c2498448a446182e6) (ReplayFast.packedGroup 6 0x1e601486ab179a032c6f040299bca00a45a489cb0276334462580e9025a370409780791bb601241fb912b03ae074c6cd87651ad501e609d8cd101d2005406f812d1b8204bc099923d02720bf489581c703b618946f54029825a37046f2812f0276334400a81330052376c25e813924920bac0728c4b1bc203fc21b8dd90222040c8954029825a37046f2812f07ee00c402480290e2a1ccc09d8cd121f6272c62540298276334403c812d020600a46f0413ba40a2e82096c12d179a00541748dd505da3614129819d074a09aa096c01501b622fa014cd031bb10056689813b034e344c096920519a2079ca7b81d9189647c46ed8029004601240df8dc1021a055400a8dd51ad60bdc0e78231114e28246f583f90f2106fe9028cd11a2606fc08641e79a2648146688bcd02a604320ecc40723ce00ac8f841bf82aa06fa081cdc103a6040c6b541bf85d237520d3c4b51a2604ee6f285231bcd04e61ff8de0825b03546f041039b8207340eb81db1b0a366c0818dea8223012417e8ad91bb5040e9dc89db0562041476140ed81da04b41d28dc081db07ac6f280e30b1e078c09c80ed01de278c6498cd122be376c6f0826104be12ac5e68111020504b618580230056062c0f187ff034d03fe07f90fa819310ac21040c59f521f2a040c0810461021e2068ab9018a079c33a923a80c71bec0b9404f8cfe18ea020c7a70f16197c9d6401f810e034c02789c5003e2704331804108260fbc2dd810d07124d740ce881114c6158c2b58478809f032400f8041025a013c03189670ca20942031c0c9025a007c02083ef115a268c8938bf91369013e00f812d019201041f7813b0cbe0aac30e866100c6177c2dd86d3009e2044406827b0e120674836897906a24e1c315946e827704b406486ad010e1814069801f00820fbc4b38e6d10061fec402879f1c9e1c2c3828219161213cc82581be825b0324020841307de0834109812d0696076409d4213841a0324043804107de09045fc82128483010403193de8427104c408880d0f5a1c242d78e510ad60d2c0ec80a8841b01040648649041609420ecce61021a05a61c4819c825b032402085df0b7608348b540c981a6007c4e193d701a6007c4e180870082104c2ef83ef0b764bac3ef87dd0e1239441a580c912820faca6d906d055a04340ce92ad015a29ac46340c98b760d2c4e1918f142a22b4155823d15ea26c2031c20d0081007e06980870082177c1f780630192132c26e812d09fa13cc00f8629203d04b635684130bbe16ec03089a709ee1574109901f0a522a3c4dc83d10c561ecc2b18671204e1ef43cf87ad02590326031865701a6021c02083ef019205a427a84f7134e250c4fd82ab048d05a62ef821307a207644d382410ce6195c2dd87ad02d2182a123c0610b7625ac8a688970942184c40142138826177c231879b0e12084a0ecc06107b226e40ec82419006084e42989b083b319c432b85df0b7618143cb87ad0eb2182c1e2856309421a84353863f1ae23fd2064c06300820fbc10985bb0a0619ac0278f1110221eb42d781d90826177c3cf84670192118c1ea80490f2e1104406870909e6007c429875909a21c3a109c2670856084a106c509021905a62b1820c80c7021c069842b00820fbc4e286af09fa018c1208b0102d206fc408940904262692120c06307de010404380d30856271427e86570826177c1ad8a0d0482148c10989a5204250248938811136e1e7c3d686710e56118c8b484530956158c9258c76842719cc1ad8657042509061f78041010e034c215806306b6271427e86571c4a2e344d286730427272c392406387de010404380d3138a13f426e89a52812449c40889b70ce2018c2d4851309d505a632b86910d6a45a2069c0d302d229b2069c3c910aa214404389c101a613d402084130bbe0fbc2dd82410bb214344d182470f361e7c3cc87950e121ecc3ed860b0c1e13cc294852d0d7a110c24484d1099a084c165424789ea104c2ef846307a20f6472489b48483090428689a284831ab427a84130bbe16ec12089b50fa20f64231879d0f323bf43ed85e5048e183a120c4f50cee17dc031880309e63f6444b86470482259a1e4c0d3010e01041e4850d134a019c4d743c989ea010420985df07de16ec324854d09e6419480f8617100613543cb879f0f5a10fc23192ed0a6a47dc1e4425d94ca0432069c1bb01a5083e438810c83770dec9b440d38c0a01041f7801901a6196427b84cf1c49034ea178041134626d41199492810f244c03ec25d0caa01041f78087138608644e189ad21f224f432d85df0a6239342cf85a309de1b3403e88112812268c45681c9021a259c223897880fb24f435784130bbe16ec3cf87ad270e3a9c233867d22d225e40ce80ab04ee083c119906d037601f2043c3ef0082195412e808701a6106427a93d2883301042dd83ef0bbe2a441e2856d151e132c53340d38826177c2dd89b1107e21043318a9709fa2a645a88811009e135426b80d30f2e1e7c3d6875908c645a41e48573201d021e20985df0b7610ac32d93ed1c9a167c20c89511362198c54b84fd010e2044027879f0f5a083c23191691d8a0f442b1855f0465106620985df0b764a8c4088a97214625044be81f30d621f3a12ec34b0caa010420985df07de244c1ac836506c6097420c892f12b2)) (q (ReplayFast.packedGroup 6 0x674086836f0ff225620b2c649101e20343d3870920ca1e8a038c96900e205760b5896b005a392c4af84f9021e133ca268960821f259c087865512d1043e0b5896b005a392c4af8967021a05744b294211022204c3d6870b0cae05944ad84f3021d0596016842312ce1acc0ae896509de195c0b5896b1c96257c086942110223eec2dc85dd025a22444b0834b083e3a0425183c524be258c338875102da120c60a822082bb02744b3415b8a162ddc5b7410f82d625ac8b48563090e259c2808ae90a5101c6a0c8964805b00b44b48583005a25a44ae816b12d6506454b88110f5a25949768960805b2574038818712be06340ad816b12d605744b38a9710221f240e48e6f1d7605940a6814b12c200b4087890707a2514c4b1415b82d625ac0ae89670d0239bc75d925902ce056a0aec16b12d619cc32b84dd02b906364ae816b12d6256c4b084f310a6200c3fd88050f3e393c385904b0219061e4ae816b12d63c444068709030e256c4298960830f05ac252802080e3259400f895b12ba05ac4b5807112c24c1c4b1811b12ce19c40b6c2bb0c85046e54b8f0b25d901c64ae8965003e256c3598959023608844b0895912ba12140b5896b09fa007c4ad93070c9e258c9e1819d040a0db440691470e12259c038938c823705ac4b585b90bd2046c0ce816d12c64f0c2fd892c82db05ac4b5930712c105ae0b686fb12ce1bf44b2816b12be3f844b0806712b905b633d87430bfa05ac74d810d12ba06740568965090a11720b5c16b0e8625920b5c16b283a257408684ff090a29720b5d41d0dfa259400f934d12b5059e737816592c213d40b3896b27be20443e4816482cf196c4b485bf08aa1734323841d1dde257c26788c112c611241e290212642158c22687ef2019059627a93df101a1c244088fbb0b9a107432d89691fba0594249844882cb196c4b485bf0b9a191c20e81650bde1f5c3dd82210532228a0b2c65b12d216fc22a86470c72258c1f4945d0ace257c29e84c7078a453424e415d9cde3aec82c815b828e13d439b861d12b20a8c3b9851b011e290c0ce407189e6256c737814712ba13f436786750cae22ac0d4875105462564038941b0a3606741bc8325114a056c24f94071dc645340c6858482b73aec09dc4dd0a2504b63278960813b1c0c04e41019316007c4de409d9f56040404e810102e619541b3812c820304ec32f9193020104ee0b983250cea19541bc85e701fe0d9c857811115fd01261b3804882031b1c0804059a15e0aac1b08058827302fc2f98644813b04e42e7870302e6036c3a19407211a22ac06f82b70536144c5308237013904e638183250cea15fc516412d8e060c9406d83b720be3d240b986550f1e2deca0a804882030c9c32f87030cea0aac08088c5031d040633a810081cf039c52b412791aa0432091c63d0c8100ae1b0802a810f021c84c40e588e6039208fc64b1cc504761cd8538822304f419e410f8836455a081c151023d03fe1d780c3076103d62d8855281db19ec16340e581ba11b2071c4dd0d2d037e27184e500e9036e19287030cea2092061c3a501c629ec061839309c22b6c24f40d19e7239840e240cba7ae270a061c0e3117d026e6e18dff0d0a381203fcb69162901261108014807318e40ae40339d8a1162015cba706321ed2014c1cd030e0afc1ed87d2802b2e84002c0291bc2005464980051896039c08e8039009200ac0a08207159a2f345a48aaf1bcd00ae02480391bc2005464980051896039c08e80331a2600ac16a815b24f63fcc6ea806d08e203f46ed87330a76072c0eb8d8505ce3702024c015192600146258cd1009234b4689404999a200e46f0802b002a324c0028c4b01ce0474022816502ce2f346ea91d721820e4c1c78b4908e201b46e080d11bb6075ca624039802a324c01c8141087a01fc6688165009101fe01c8141159a2d246f380151926001462580e7023a03f439987891bc203440a08045155e2f3406d8ac31bb60fd45ec912b1bb2071c2058074809353c45e640399bc2005464980051896039c08e8d1301aa012416a80388093005464980051896344c06a824501ce047402280fd00721ccc0ad87631baa0994134806d1b0a072c9f5848b050d00e60b580fc8057001462580151576324a002cde1007200ac00a8c93000a334406580c301c6036c06f806d179a2d240b2807f1bca048c1ff80e508aa116c6ed90211bb2012439d873f1f521ca434d809b04f229e2024c00519a2032c01580db179a01fc6f280151926048c02440e5802a2d7c649407f800a334401580cb01b6037c03f8b49179a00e400a8c93092a37645a7914508aa116c3908ddb0772489a065ca7b005501260758165021d00160158a7b0056379c9fc82bd0072005464980c301c6037c0368b4908722e8424a8dd90dd60fec34183271b8204840eb800480732e840248dd9005212c46ed83bb092e188c25980151926291c0b682cd1ad6370409081d3005600546498045147a378401c8b48805300a46f34079828e13b2024c495174100ae6f38d130a4a378200acde7002a00a66f485171bc1005600a812d1b8200a4a7b91f1189600ac07280f5024e44446ed80491bc20fd406580791692037c45f40cb9b8207340eb81db03a6040c6c28d9b1bd635ac0768dd880f303448954029805201e45a480d11bc1) (ReplayFast.packedGroup 6 0x1ac49d8057126e3aec287934d126624d403386fb127901ae02b800500d61bf44a0406ba29e0f2c2e68057000a39bc75d86cf00d624cc2f992e31c9620c492980f3002e03d2035c6cf229e173408680051cde107475d84550a264e24035892f11ea0aec0ce80b3089e02b492a810a80d73aec36784550a260434737814706de006c4068e67020e290c0f7806a820f4594035cfdb020d015e0028057127624dc75d806b1282043c285908d1266046c49e410f800a015c49d806b12823edc49b89352812203c3d38065127a043c21a8048821f001449b9409101e1e9c03286a9127901ae0028fb7126e3aec287934d0d3e24cc49a804900ce0aec49e866f0c85015e73785cd229e0f2c02b85f1093220c43dd847d0411015e002810f1266453c1e583c5126e3edc49f864f03623aec27a8e6f1282144c846893d27be20447dd853d0ace24e42f788ad0fae1eec024400580ae39bc03580052636495442340058b9a3aec737806b021e453c1e580050a2602cc9638016821f087c971406b80d60432085c3070d2501ae8a783cb0b9a39bc75d931b258e494c00b80f500d503ce92a927d23f6144c0798a5881eb1a74059868f04e501ae737931b24aa49f48fd85cd258e453c1e5800500d6392c3bb80f381b21eec07a8b810a9e2db2035ce6f2636494c035914f07961734963801724aa001420e8ebb0a26250c08584bf097a03cc5d786d7078623d43dd8373035606440ce814524220dc4a4f8390821739bc98d925300d2453c1e585cd258e005c08588ad1d6d042e737931b24aa453c1e58ebb093e21fc32f889b0aa217bc3eb87bb04420d9c52040b389661a7202bc0051cde051c75d84f5021616f40598f3d021e0054382812500ae26bc4b981f30252057621a802c824b195c73782bb029605340b689430d1e036441183971e71015e45585bd0546015c4e2897d0c9e12ea02bc2a300ae0cbc08640578bba16f44bd82ab00ae3f74327802d0cd219ac40186d9253225d410187ad0601043e0028f3d1d7613d40ae810f29ba088409284350259057679e8877021f0aec455810e825b25e41a889c0824b198c13f9382821f3cf40028705002a05c40028ebb09ea00b41f583530bba27049c189af119e2042059c10b000a39bc059812d021e4f94092802702ba3adc79f412582160014059812d021e3aec28981671cde2e040924167800a3aec289865b1cde127c139925302490576034925328f1043e00280b306963aec27a8367115a080c08789c51362270c7ee8ffb00c9043e2de85dd02ba043a096c655086a0d9a059c35906963aec05989b1138a3f7440188010f5a1e9c09689c300ca4bb44d3850b133504b615d88aa81670aec1a585bd1d7613d42ee80b3128605b413386610ce25024408880d1f761c240b389af112239b41aa812c82cf17741a58057136e0d5457b802c81671774737814d069616f475d84f5021e05740138187078a06bc4e08fdd06aa200c059802c82bb1774133824d2812203c3d3805700ca2702087c9af22d626b2085c0051d7626fc0878e4b021a2684335815d0696059c4bb8359135626fc27a810b0bd6178c0ce847b1365059e4df8e6f028e3aec27a903482bb043400289bf1cde051c75d84f51e7a26f40ae943912ed05760028f3d137e043c72589a10cd63aec27a82bb02ba0054382816d0ce240e44d58a07021505764de8353038200b2087c005137e3aec27a81a5132a043c086815d137a171c34c89770576250c4dd916b06a6041a0aec10d137e39bc0a38f3d06963bdc4bb801b1cd250fa087c0050041042e4df89bd00af170c45e40059d7613d4287934d0d3e00b408780050c8e196c0ae810b0032268400c89bd1356063480d901907a2015a085cebb0a1e4d3434f802d021e0014323865b02ba059c737816b029a061a02bce6d10021e9c3d489bb109a199c26780570d1612bc4bb830b0216283a0c6c18d031e39b44018fbb213a539c11989b2831f26644e080671379059e1e283cd204240640b38803031a39743dc87a51cda26944db899913824e744de418d933a26b44c889ab166a26a20b3c3c51f761f2472e81671339061e737841d21b201a4923416b82ba001432d934d021e1a7c0168ebb0a1e39bc0a3817904420d9c10181f3054a0ccc3be8fbb0f92059c24e93f91481059e1e283cd2042397480c8991135608cc3f989a882bb001432d86470d3e00b47378147229e12641e283cb03de1eec0bc8221054a0ccc3be8f8b1f76201c72e8627135d001634f8ebb1cde05742e6914f0dea17c424c83cb0f7608841b38873140a127c36e800482bb1a7c087815d269a00b475d850f1cde26ac0cc8167093e2b8c6be827307ce406493b9253035626cc247947929ce08841b38d6882cf05744d5802d1cde051c07d8767091e25da0aed34d1d76143c73786050032127c24d90051d6e4fe4810901925e208cc1c8410f8d3e00b49a68e6f028e107437986570cde190c0b68751067208840a7808f0932043c00c849f148a2902087c9ab137a25dc2e181f30251041e456802c820b197c82c865f020e08dc082849e820f175411d823f03420284083402d805a043c038864902ba25942f98e4b12be059c407880d0f4e1c2422690650ac6256c2e692e3066e49349f3416782d625ac0168e4b12be13e408786630f563dd436989630bd6)))) (q (q (q (ReplayFast.packedGroup 6 0x108c20e85a903b203040ce8163142e01cc1be8cda83b3181421185a9139e515403940c1884610740608a170c0a108c20e89e50182091c27981d9143a006471186c9099e28820ecc5a928a903062118429048a0304302841d13ca01cc05684ff0a1a2fa2039c423083a27942148073047e26044e884f3070a058c05680c117cd01ce211841d13ca109c2088073033a058c27b81d9143611fc94f897480e70064211841d13ca04342118429048a0304213841d0b5214140568be917da13a436e86e31716286452a82eb1732416c5ce849d075201cc202855b16cd063e10090468287103c0a18074806700cc0c7416b806605aa024c033009104b6019812c853700cca6e410180660402110c033044102a601980a8850f00cc1f5428380662852140c033147109fe019832284f300cc2ac427580661232030c03300c109a601989f884bf00cc4aa425780662162129c0330e09091e0198a22848300cc4e0423f8066289211dc033127d08de01989a4846700cc4bd421f806626da10cc03313310856019898a842700cc4de420d80662172104c0331389081e0198a4c834300cc1b3419f8066279a038c033135d00ae1b0909b0056173c3a185ab14b20d8477982990b520b845c084f080570d8478f8361033e01c418c802b175a06841cb92b283430d84015829921361d0c04e85cf040e4d6435f89ed034201ac278851317f2161a103c2990e86068404e85cf04462964475867f0c4246c428a402ba13642241bc8a3d0055047608e85d6840b0acc1bf830283df25fc00f899483d70014498402f878200ba0f3c81110261eb438593c50a52158c98941d98852109c0df41d189fe1b0a0e7c429084e1dcc30e41ab826e06aa0e4c623093d071e1bd80e3864a19d47d58a2d01c62cea0e2c1f10eba10b456841c18cd22bdc4458f5a837f1dcc45541a58cca06920d7c31901fd06ae33a8a1083531774537860a834b15ac18b4183836e13aa0bbc3df005d05d618c82ab0cfe0de497b416981a62622026c04d0a4e147c5f84163870a067202ec5b900b903f62ff8f0081d32774074817702c62e4a074cbbb02be33f2038c2eb213501be0039182809b2fa428e8be4806706a4037819d009a00cc038866301d2197401680fd126205a44ab896c82d33c9407440fd963603a60268033130e03a42b6898281d300cc038804d130e01bc0ce866321f224c413d85bd0e9601f61b8810c80df0134038803303520de403e893106ca174c9a4828b095201bc5aa898512fe06b44c3856b22ee2a5a03ec071009a06a47b4896d006601f4074802c8127158c2b5845080fb4f9432e8363006601c402689870866260a026c65b01260134a0c80710d9e01f401981a5132a26ac4bb8a970a6220449c390f91275024e03886cf009a01f41ac8f67135600cc21580710d9e01f44ca8413012600b44eb81a506b218c454b88111f761e7c87c93d32356119c086893b0a260f440569357213a06748bd89b2812701c4836863102d20ae2026c0fd02e219741b1803300e2198c32a82b921f2392c53a818901260aac4d58bf9021e227c02640938a02121c049897306de0f3c5fc8232812716ec331809281fb428c07e8033005a01c4a0c90f902e903f6019807101fa15b48b485d10fb503f6851897301fa43e449b40fd806600b403880e98ac20432049c2ab030501c6851891312fa00cc0d7802d037e06ac03e865500e243e44a04071936214c406582a50c9a1ac44328605069a2e24525875b012601c454986a50f7e0da43dc828105060674074830d0f4a303407e872d0b9626e433282d307a618dc1eb8490837f506448989be835f244c32e89bf0caa244c0d5807d06c600cc4d893d30a16269c11e84cf128e2ac20d5c6b304ae06a687c800481270a9452581f3069a4dba019c65503521bdc01989c280e31d747dd853103e60d3472e909d1dea086c3038431276100ce019865521f224f2019c10d0caa06a438089bb0066067413d85dd0a020dc484a88110eba3b9c3d68a1f278e265c4c480931e7900ce32a81a90e0226ec2ee8f6900660d8c0d740339ed20de4105865503521c044dd85dd0d6606ac038909b063200cc55c41af92ce06ae4bc810d0a02111a0d4d47b0caa244c4e18979283240f45de8f55137613d40a3834b06c600b4518810c834f0e7c4cd419789f2133ca1341918c2218542d9418d86360c7403a4187800a263209fc13f042905ae002893f09e624c20b3c4dd0ce6065c4e584c6824f0b0484c802c824b3ce42bd411d9ace35841628dbc821f08cc58689ba81e33ac47fa80f1068503d609e843b081e0a7414f8013018603cc17580f513a6043c289837b024d043e07a81078186074207ac29d027a0a7c00982930876103c07986fd0c32041c1ca83a101ea13b2083c8850a2503d607792a711123ce408e40f389be136c21d40db81b61c0c1da40b384ea345ca468d1a80d703bc5c088de80cf1a042c040579eea24e2002c005126e3aec27a8e6f021a01ac49d85b700ae2504033850b1266121408d893d0cae065c26e86731286310c353816d0ac6194c4974067800a015c4a0806b127624dc49a9409101e1e9c032893d0cae019c0d4892e80cf001449b806b127624d402b89412812203c3d38065127a19540868941065224d4a04880f0f4e019449e893f078e10d41104057800a) (ReplayFast.packedGroup 6 0x19248328b211001013e042804f12dd0216119808512da02342f484fd0da6203438480d6809f02140bc804f040615dc0ad404f809e03b43fd8e4f09f21ff47ba85eb12ea1dfc0ce40ed846602144b680d790a625ca042c04f011a021400b408d809e05e4330866b0cd2080c4ba84dd0af23b82027c6cf02f225dc0468979009e007c4b680051cde005c2ea86610cd619a43a8820312ea13749e181671426180c770408d811a027e4b6804380860012046c23301da121c2798a68809f013c4b9406b8ca20572027c2330c9e013c4ba889d0bf219c4101816d153e13cc4b6404f8466032c4b680051cde175497392c7037d005e4b785e909fa1b4c408880d0f5a1c244b782330d9e05e475d8005008625cc4bc85bf1fba005c4bb930727b625d42b1867102763b8200bc005008625e475d86cf0c0a005c8468512808708cc021880d0e120234331804301ae0d2c02780ff00d639bc07b809e80d7198c02180d712ee0d2c027829900d503fe0bc8233055625cc450907f12e9035e406870904661924a37834b003a035c155802c8087010c597897680872a5c4b786830d9e166475d8e4b09ea0844021406b8baa05e47378ebb00d6072206bc233003a16e401688cb12e5027e11085d5005a00744bb82990a95005e75d8e6f069625dc2e6817905321c0c4bc804f24b201ac04f8017039102367ee8972809f08cc02785bf12e5013e4bb82330c92080c20e84cf0b9a198c0bc834b000a39bc2cc8973033a17ac3fe8811101e3eec3d3868b023e0c2c4ba85ef0fae07e4418808d005a0afc2a0804f0cfe0f14411861d0222297a046c2ab05b208d4894405d8d3e00b200ec05d003a0d3c4ba808d04d2035c4b680ed803e03b444e818881db13cc0cb40d7857a088400e834f00ba25d404682692786084494a8972811b17dc0469455111d0236326876b003e144408682031fb2133c24384f309f63e7200ec05d057a088410f801d011a0dec134408d86d208cc152860511764d24406819d1cce09bc0a3808d0f820402046c2a51176203473393b704dd007611982a500ba087c15e8221011a08249a4819d26f22034733826f003a227430293b70201007611982bd0442017410f868306960a940469349033a08249bc880d1cce09bc0a3881106da07d433f8605046e39bc08082810bf2095413b825304fe1bac00e408d846619dc2fb87810c0a4cdc2868101043208dc00c810d27861754267819d011a4d2a02ec64d0a86017401b826906f64da47f08237166a086202ec56b0c9a0d3c02e80d726061fd43d68a531fc225ba06bc34f030601740bc856b0a860af4110834b06160afc160867b01fe09dc1d68a45034a06b407688b90606035c27981f70bfe08e452f844512d9069645782ff033a04cca78859c81ff16e42b585db0c1a06a43ef40ed85ea187206bcb8701da0bfc0f281e1185101760c1834f0b720af4110864d04d2035c07f9007034a092c13b819d03ee017207fc18306961a0c302830b04a603fa0d4c6650ad60af477e87a70a922a240d684cb093e453417f40d78b7215ac32680d6830716e42b5864d06d20dec13480d791c606a4290859a80bb15ac80393030f0a06b43fa826d0f921eb430085a712dd01562dc86650ad6176c35c805d1006200406b87c90ed21e9c2a492fd15124c0c02381cb07ea04bc1428a71105900de10f856b0cc6015401b8233021a07140ce8375030608649ae8a7d0a12204411b87850f920c2c2a28548838b4ddc40887ad0389060e01b823308460dd430089c90b6a075c408938309ea060a0ebc7c90f5a152496c81ad04ee00f20e2ca5b231e08ea02ac64b00e100de2b58533041a095c33185dd0d5e00dc086836f0e963c1486988690352166c0eb8811101e20341fb80d7025e399c55a805526ea0a943c982850fce129c9da83bd08ae478201bc5b700e100a633186050b7219240148037038a1a8c99441c58d060d2c1a7802d0556043c57a89a8805300a401bc80f0c3d00a62b585b90bba198c324878b1dfa1e9c2a492fd26aa2a2498181cd07ee04bc0e286a3129e00dc0d4834f0052035c955883f156907162b585b90cc61a8c3a54041833a198c0e2823312e64a642b6895914b601043ef41c584f62f741b690a900e1065613d820b0bc20a6c104853f136104b61af880d069e43747be8e64818b067409689c3021a03144d1850704822f7494d896702e225e2062c24106e222b44b383530d5e07c42f0827b0b7a39b43289299100640a410b875d1dce1eb43178669032a2b4412c8a5b0c1e0714062412d833a19ec15682b10ea604b2158c96706a60902062d243018a15d2156c69f04f60dec2de896704822e3c40187ad0cfa19ec99b8996848f07d41b685eb0da908fe33d86ec844b3524a128e0083fb3f6473681ea831f063c7f98348801716942d1911300164b220b6ce6f02da190c00284b724b207f400b41d984a619c40ec87fb01824f0c0ce918f005a3a5c4be8283054a4edc9a741d984a626fc104864f28de00140b680c10505032e2b280ca818310d406040cb95ce3c3442940c1818222b411e40c1937e07640ce80cb13860d8415e82090b7e193c432886102ea22a415589b903262bd42ed80c083b3032c4e18361057a08242df864f10ca21842f088a90556064c57a80c1956221ac11287df025e0ffc26040738c0a)) (q (ReplayFast.packedGroup 6 0xae0db883480530d4427340218022080a00cc011115a080a008c021003200a44e182090022129400b8039021a00ac016828300aa06741b5804280ab173c0fb820914861f8413e4039803200840088059004200644df80190042082400b802d041e008400c8283005a082401489c30c920044105819d269226e402a88148053006401082090022005c0148703137e00e40868073005a21c40ce8601105626344d880cb269226e2039c0290e060084008801900b303044d84039804200640148703137e0824008899b003e177c242898d1362076406089b9005a0a0c5b14029821a006401082090022129400b809d064a19d44df8029005a49444388803033a1f241bc9349137219b42ed8657145a23142b192fb05fd00a633a832500b100863358017004200a415182ab005a19441a786a30b1900a64558028804300a40088019002e01cc01c88ab013a1294042802102010216086836f013a084c2ee9473102206b431e87ad005a19d40428ee30ac651dc8b4821f042a17e40b64085856a0adc2128325021a0dbc283809d04261774a3988111dce06b404282f110261c2c152866b01260eb41a590e7033a06e49d180b501bd024e265817b1e92417c0a0852f0d1a121c60a82148073005c039801100520c9401c819d051607dc1bc826d04d60bfc2d4942309dd00e6086836f005a141c1528675064a19ac3ec8a290696051c01c8093060a0adc15a875509dd024e17988aa807300b419284a521c20bfc01c82b503560bac771919d00fd021613b828b14020672039c4350051019600b802d052209e400e8274805319ac00b8073033a0db42f58f03101a1c244088fbb00220434042802913760904928802d11522fe44d68193021e4aaa014c4f90cd6005c039819d06da17ac781880f0f4e00a40168949052200741094029899e19ac014821315122fe4087402980ca01c45fc8028810b19ac00b8073033a0db42f58f03101a0044252808506be00b4015c02b11510216086866b002e01cc0ce836d0bd63c0c4068e6710221e7c00884a5010a051c049809f9cde0852049c14720d21f0410c4085821a07d4a228fdb069600b40158ba680e700440fb8073010a0de49a4806b043e4e7c0d688d914760862042c0730022006400b83790516129427c812d005a50ec454802b04a501ce351801680d7084c01bc037048101060028214802300642528011010a01ac11e825300920104104829b0066270c4df84cf032a1b940ce81752939010603580850022005c0208351012619244dd807314fd0106008801900d6094c02480850482084c01b8175008101ae00c806b041200441098085002e0434a04880d1cce4dd40ae406b8032005c008808500d6024c4d889bf00660d4431388030f5a1f247738fbb0cea043405489b9017e027c0ce911302ea158c552802c813f171c9a2836b013e1f3205fc3510c4e200c773836906f206748358f0f0bf2266a054c66d0aca02a452d8379033902a657b8f19013f2a1c016409386a214da035c01100d6084c17180170d6218ac04281f3003208242ee940910221ef44068e670c5a104427781470d460cd2046c005130d02160088019047624ec4a085b9281213e40f5816b090e2aa453f893d03ce0882008c019094a005c04e823d010a023412b820d041208ec12084cf0126001410a8011033a027c2b1868707c21fb204fc09d0482444c02e40118b92133c27c836d0bd62adc2b890e7048e03e45be880f0c6a0aa415387ed082a105c3d4844d002212b40ed835c812708ec0f984f90c5a193405d802d033a05d410f8f75101a399c351832c811b02142528019013a08f400b808d138624f427c871f0a6e19440168175136a178c44a8073800a01ca046c085094a006404e823d002e1924267808d128221844328033021a07cc2e386270dca13ec40088050e221e9c38584010d1614ac0ed945b02520554464408d8c9200141a3842f0d7102162528019013a08f430280170536088427c808506a224f4410881d0d9605ac0f586490f622a64294852b02ca2fe47ba80a880bb087c02e8070810b0274120822100320a6c038805d17f2087a02ec64b0ace0ff2019c061030d00662528085003229b4042860500ba0dec33d9337006601c202ec05d06fa021400b867b266e1a7c016834f0ca22e3c40087a7011a007c0b4809308990176042810d002e0674438805c810b02143a18212810b1d0c042819d06fa1de44dd867b266e26542a68987011b207c0024085810a023437e8fe1132902362fe80850e862652042c017010a0434056845506d60914252808d06f62f5a046c10d0f863fcc860837b1665021608680ad08aa0dac12284a50df61bf44dd84cf14ca261c75d86e3010a09cc37580bf172e2c8c5e7408588aa09149a587c31fe643044e6407389e62622027c65103f9010e15292930b7e4f044d88a850175005e00b897d1fc2005c4be8723002e25f402189790cde034c4b68073000a190c73785d501ee11f4117881a808725bc00b897d0466010c4b6825d02c5010e4b780430406013c3fb8976809f005c3a1897c8087107400b8eef12f9005e119804f12f2198c021896f002e224c4b64043809e25e4119804312da41943fd8e4f0b820212021c04f008625e2042c04f12f2198c3698f750bd625d40ce8f470406027c02789790466) (ReplayFast.packedGroup 6 0x7340d98f630a860f5c1f883ed16a5014e001801104520e5402985ed072a000c00882290186014c5948d3a80a7242401a8003002208a4105809b072a030c0298b39198603ac8e78f9f11a5014e02985691659014e05380078e8e3ea43a28739012e001c469403580060044114820b01860e5404d8b9119022cac066803503021d1c7d4809723a201dc6368909170500d61ca80c31902000c008822916560334018822b052e0a2c105809b17220e1c00a803f01820bf45c18077012e1c743b880350316321c0e68052806b0e540618003002208ac14b828b007e0304540821d13e6030c1ca809b17223204001801104522cac066820b04560a5c145803f01822e0c03b80970e3a1dc417e8031070e005401a80538e260fc42c4830f062a0b0426a8c07027a32ba01ac1db039a32dc1318c868023000c1bc8035021a0e5400880c319022e542928cb0806b037405c8025295500460018ec5013601d40e681db00a600d40088003072a030c6c88b3f1b1e020451b8bb3014e01dc3a38fa9246602640648d8a81030e5404d8075039a0de40ed8d910006078c06e82a1250e04e203ac0031f1a0af401a801101860e5404d8b91061e1db43b887390e92040c03a80a71daa27f44848b2c80eb030c1ca809b1722000c7c682bd061e1dd4a558025071a0e1c1578035008a0de400881e302b201d415080b901ea27f41468bf3006202245ca4075818603745ca852517ed00d61bc801101860e5404d8b91000600d403a80dd01863e3476294ab057a33cc0128185163e0c3a03ac1cd1d8a33ca01ac0c3072a2ce4001809b070e0e345d180771a7600d40ed81cd1a9e33cc0c590930aaa021c6988d031a4900d60618395167227f469d80450006026c1c3801501ce307401a8d4f00ea0ffc1fd8d43092a349203ac03123de0af48b7403581860e5469d8b39174627f4018809b19ce1c7460c92428023000c0708b6b2955000e1ca8003070e00541b98ba70441000e1b9809b070e0e5400a8011000600d403a82bf115200b203ac07501aa35da03ac909017d00d6001809b002204ac1058387072a00540618075115200d46428bab015205640638b8103021c6c06b40758006026c008820b01a500d615f802c80070bdc04d80110256082c1c38395002a02f400180b7182230aa001c09b072a02f40088297052a082c1c38015026201d41f8800305ca35e42918d7a800704ac01a82bf061e1dbc3a7819b219e000c8f780c7019a2ecc0408b3e8023082c04d8387072a00541c680c319e20afc0e9801105e60bdc17d8cf30196096c8678d430e9e04bc1ae401181360e540618c81024233c40e98387002a0afc105830f0eda1dbc39c874f03360034008811281af2eaca768b3c81a70e1c1ca8015018604ac06982bf03a60c3c3b6876f0e721d3c0cd800d226601fc4698c0681a732145d58bdb185502de15f830f0ede1cbc3a780b6819733c46798c1d14a2090c86740bf990a15a466240b78336433c0068fcf185d02a66788c85175607b4662409b871a0e54061810d0152026c05f80c3072a0e3405b40bf896a0dcc010409b9a16374c0ab8161013502ee25a8020816f342c6e685231b9d02a66488d0b28be05444848cce813724245e34085827a162203fcb71183901ae03f82d700590196302825280bf1fec4028e970e1640cc199404780be0d5c1aa8047021a02a404283a1070e030c0b989c3005a08240198941009e171c401822501ba03042cf85a51e2627d493d91e5137e39240eb89b880bf011c054897d00320684023810d01520a2c1b08299137e08240ce88710059011e0238017021a09dc1a5835506ae017c149802d033a5124408880d0eba1c24027823b03e23bd4038405f86ae0d54086808509ea0e841c380c306960194016805f06e2067403d85dd05c6024c576806a812719448b590670cd22bb44da407b9376084c49d86630c9a2bb42e393ab20cd01961d08172808f021403d86830cc604341b78329015213d41d08399070e030c13b834b1b86347c18f87ab0f5a203473380bb016e18142ee8065008e024c09f8dff028e1a14198859111ed011e3028dc3025609dc3a680c11b0e16d402381cd0c1e183496c80d50802158c0da809b0e32009c38385132216211205bc34b04ee13d41c383a101860dbc68f80bb0f56203438480b70c5a02fc72b86b9028e16d409f80c181ca08b205fc2130526097a05dc36f063e3b9c0fa8e8d02a6096205bc7ab101a399c331834b017611a4196859703e645ac10982990526067a03dc0b704820e84086836f07320e1c6e180c31a3e04ac05b808501b601ec10980bf054a0a9c1898d6d044e08ea05fc4f506960dbc18f87ad04ee11842ee832f101a051c7338b33027e0cb406e85910c1a158c168812323e243841308bc880f7030c1c3839901b6021427a834b021a0dbc18f83a115d6347c6e180b704ee07cc05f817f00f502fe0f9836f063e1d742238ef50bba081a03dc7ad0eba1abc1a583110ede3ea410985dd0b7a4f1c95e807b013102de086808509ea0dbc0968329003200b2032c28b06c201940ce40b59376192433185e30362419a054c34b049202d41d085fd1dae030c0428387012602a205ac3a1070e08fa054c3a10186211a049c8d5240a04fa042c3a1020d01ce068892a80b31bec0e34055a53624ea01cc0b702ed))) (q (q (ReplayFast.packedGroup 6 0x146c0ce93c3043e012c038402b9cde0242013c021002e00b4152810d0ca20d3c4a48b8f10e2200c0ce87ad00a6009c285801f131a39bc010850b1336121400f898d002e051c0148941278626e402589b0804f00b408680171292014c1a78b8f10021e9c40187ad0f9221c40ce85b90ca2008415284ed028e00a4094901d1282165c1b4828b019e01cc013806700561a044dc8c41098a270c4e584c880a700b400b810d10e2067499f8020807f067413d823a80570a2c3008e5504e2053a005c1c300163924889883907c600fc31e89e90f0d008e0fb8053006a01dc03a802f004643b444681cf114e0232000c6050001001e01580068017002c003409ba942001a04cc191000d025e04e800681231814080408da6c6001a045cf51000d000e00180068113179c0034087a636001a042c9ef000d020619d800680ff3d64003407b9486001a03bcf91000d01d651d800680e7181413f406f9eae001a035c605293901a69f4800680c71d0c00340558b32001a029c7b7000d01361f28006808b1c0c003403f8c36001a01ac5f5000d00c62f78006805f173c00340258b9a001a011c621000d0036324865112cd0006006800103390036730867b1d3617fc1bb83a1073a008c7b78271259a19ec99c814b11d201a408c82048003003401783a11e86003401783a1004a052c43d83a7048a49ec0618007022e043408580ad03de000442d4025801a00bc1d08e72801b001c0178031231e0e8c012827b20be39cc1bb83a31e720ea400683f3034600b40b5811c80630e040038025048a19ec01891f50de216ac1598341031e2dfc059824f009a117c5cc4031848a001c012803504f600c4031867b16fe0d5c086803f266e4cec365858a807f018c1ab816b021a2dfc01f850d0d960b7201ac10d000e009401a827b097200ee8c7816a806b001c012827b048a19ec01a803f068a1bfc24381ea806b02948fa8ff2804b00bc122810d004a00d4371803b10da1b7c01fc50f1fe500ee37183a30752417c068400d801a4fe201ac025005e00d41d1905f06ee0ea40684035804a0434122867b007602bc8d98ff2804b04340178245004a00d41c082b31e76063c07440358cf604340228753056600bc371802513960914190802d10b600d40ee803e808b0acc01786e3021a00944e582450cf6463c006802d00620e7401a88fd007f0b0c431815f13fd00d633d9337031d00c61d68e730a1a04d2012c9cb1e920e8c82f813306ee0ea43468f39004a0fcc0d186e7005900be8c7867b1f06001c00f802f00da09ec0f5402f808e39aa012d0450249003e0ff800e80470e0c07e401386e211d2008c64b0755003e012935e801b19ec3a94007800e04340dd88ad042626fc01685011292005c2d6918f12760d4c94d807b0339001e00381710041001e006837b000e26ec33d9337042626840108995231e1534046400d934200b4006810d042613ec010918f137e01540ce400d9342043410984fb0042463c1598aed1cc226fc45589b3069602d2004c1470051001e37d80e28003000479c800303be235c3e38ad51cf9000e0238001000e0024079800305320a4c061819d021a290414383710289002637e9266800f030c010838b01b200240038003053200040108f3925160e2c149819d053a0034035814b259601cc086400d853a0a7c1d38143089639f2004ce730041001e0008003004203c414e914d01a1000e14c829d0002000c1d388ad207e0082001c1af0003000417982fb0dae030c1ca800303c60004003823104ca3b5c0048025251608ac04585188013008c06e82cf2595001e0008387071a001c1b982f305ca3b0c1c38395002a088400081370006078c1c38395002a0a5c00980bb03d211dc00b802d069e0862003c09b01860e540038001070e00541c689cb024e3072003c395070e005404d838d000e03ec0934007872a000400389cb18b1001e00383950a46316a003c9cb0003000c0f1809b070e0e5400a80c317220044105828b052e08a4115821d006a0114000803f000e0564060800d13fa2a0414686330062076c004818b0b2a0bc417c80e700fe03bc0078be307f23b7c342825b17e5003e2ab8091005d00260ed8031008a2e4451b80e700fe00245f1800f17e6100c875400f827a004a004c0310dde1d5c38e8008801b000401a800702b20e540618011052e0a2c01f8003043a08ac11482990416026c5c88387002a0dec06089fd15020a340078a37039a039c03f800d00ea2fcc5f181cd006201141fb84ab116a1c4c037400f8316098c4f94007872a030c00882970516000401f8035000608ac11482990416026c5c88387002a0dec59c80c1006227f45408ba300ee025c38e87830e621cf45628c1d000e353c0068d4300a6044c00780751a620fdc46683dd039a150c2ca8cf280eb01d4237860280eb03bc115833e80a71294801840905de11ac4764001806a000c008822905320a2c10580c3072a026c5c88387002a0dec02989fd00022ce45d1803100ee028c04b84550e3a1cc439e8ac5022a307425280071a9e00348018603253a0f04476400d881e0212003c04519ce34ea000c0450452082c00a80a70e8a1d1c39c87190e5e2b140038b1d164a27c446980b10002003422a8075167e062c17882f90102076c5b088a70c3902067b18b8509a6096c5ae4075894a) (ReplayFast.packedGroup 6 0x25c002810d0a0206c400489ad126e4a6c1a9819d22d62bb42f189a88013009c8c781b10002025c456800d000a0434280800902d607ac82482510ff624cc727889d00ad0026456802d06e6000404b810d00060014736929b06a606643fd819d0fd2393c01a8aed00fe00f404981bd1ede0f147ba85e9029600e44c940058002018c00b8001000a01148464005802e392c4cd89c30c92001475d898d0012145426593e1021900264cd817b0096006a002c9c30c92005c725899b0002000c27a801902f6006c4c6841d000a0134005918f15b60414004401b80c23f3424094108033005c08684f513861924725899b00321074274898d00c217147e6848127c2200c40284cb0f2e1c2c21f852d078a126c24e865f229a277a00cc0171386392c4cd8001000613bc00c801d131a0014043809b0016006c050921d088a00c4947401d821a1924000842b27c2520453284cb01320674100808f10e63f940114019802e13bc725899b0002000c00c801d0902263401280050102026c963800b231e2e0405083cd079600240c687fe803b34d400e80611319006600b84ef021a270c3248e4b13360004001886510c205f40bf8019003a263403093e114ca36a471684d5275d007608680010006009400280812712463c5d78069293e00aa00cc0171c96266c00080030a4a12044c680250102026c4d88069078a527c57740178002000c01089a7002a463c4e1823d1282171c00b84cf03aa158c04284eb0a26527c26188c2802f00848c78032802b025c000c01d004200041339409101a1c2401d918f002e00540b58e6d02e200b200bc01d0076000408682670a020904267944d00e100560009409101a1c2427c801d0042463c1718aa9005241b400c4001803a008400082090b72269c00b817302e2463c11e810d13860a1c01984fb099e005438886e5008e1824036401d803a007c104803b048200dc44e8219023601c201dc00f002e05ca00fc001004d007601d801d004e00048c789c3000a00cc4c6801f090e243c44e89b8807716b4007401d821a14044568009005a463c01d803f127a0d4c00e403f8bba16e4554916b06a605aa01dc501033a006494d816b15510066062893c802f00ec00c8171002d006601d8329003100ee004918f00920674016803b007e2e3c3fd8e4f009e5124086404f80920674016803f001200044a0929913610126004804900022504016803b007e2e3c4018fbb009e2bb44dc404f801200040168af713610126004803f005a00ec5c787fb1c9e0124a0485ad04cd01260008064807f00ec0048001005a082411d8049048200dc038819910fa09dc473803e8097074408640498d52002201dc00900020d2c024804f050e00ec11b8065281220447738e610476067403e8a770f9901261a58009051e012c0048001005a013c143810d0a0242541b88811101a3b9c3848053009208ea029c35302d6225a027d18f0011012e004918f00120004143804b047600b444e810d043e14040e08070809700240008287005a0d4c0b588970ff6393c44e810d065624e201dc02d06a600b4328800904ce00ec54f4049943e0862021c00d0d7100be8c7802080572fac5278d388053003435b4027915a0022011d11d093a131c1df905c803b17742dc80928037020c0fd82231702002497382de80170d84005400f80320022005c35700130074010804b002e00b400e801b069e043401580210012142c27a801d012e00b40868017004e006c4a489c310ca000c1a78651054a00d434083790046003c02481a1009e2504019800b075a200c40088050b8e07cc014810913720c2c4f0875d0f4e1c2c164814902aa017c33286891d72512c900852c801300b40868017003a006c1a7802b00421a04016810d002e007400d89490ca20a940118941001213b200dc0210036010c00d80970482005c1528021021a0824280836f0ac21eac340823b10221e7c011819d0a36051c72a82191d7641a410a40238006008a00dc003012e090400b8021021a142c28682090ac21a0411d801b033a008e1bc8022803708240868219003620443cf84f5054a0152013c01d012e005c01682a500420434013824100a613d4285850d0432082400d8561102208ec3cf802f033a015628d9069028e027a029c04304820a9410485010ac208ec017819d00f2146a017c0c300aa00ba013c01d0042009c025c50d008719e40374027805a043400b894901860d3c328817b003a0a940108027131a13cc232819d005e25040148109028e05bc72a81a6805f00d4017808907460e5c9614027805a043400b834f004e00ae0ce892b0085009e00e80550009007600b802d054a0084086801d02f6009c328894924a2200c402805310e21eb4385819d0056012c0e8899b090a294c2968033278652da025ce551016051c0148940805700844c6801f0a16227472a82891372508c57389fb00d5009e00e802d002e0084086802700560822013c17b0a1a19e48298ee5033a024410c940109fe051c3a0401d804200b400b810d004e00ac104850d0cf201648298241033a193400e85e126fe1df43bd87c90f4e3104a17821e8057005c01682a50042043428085dd088e08ec015850b113a395401b814716ee146c0ce880b16dd00ae08685dd002e1404223823b08c220443d682a504320244242802b028e)) (q (ReplayFast.packedGroup 4 0x904331810d0016086428485e90db620443cf800f0002080403f807b0156241410a400d802a002400282090482198c086800b043214242f486db10221e7c003819d20d20102005c005002a09040868009041214043d58811101e1f243d3800b046e142c44e8071043e1a04008400b894a00244ea8005001208240868501002a09043d5880f0f4e003c0a5814d000a00241048171005a1934226856300a20172004c00100c5001e8c7800e800b0024010918f0002025c005800902f6001c010817100120014126810d0a0200b4006835302d61b2c820400b800e0d2c0048021051e00040038003000a04341a580090042512402d880f0f4e00040038013001601140048021061605c4016800d06a624d4539893c80170004001834b001200841b983b2800f001408685010016171c004802100020054126801702e200b400680432536001c8338803100200942cb85e30eba1e9c4cf89b5109226a44228985089a29cc10d8ef50ade0c3404a9412802f0014005810d0a020004001810d00120084002817111ce067494d802c80270024017400b801200840058015231e24f2005c005021a140400480210d06198c324918f0d9605ac49a86bb0f621fec2958e4f0612004c2d08938800f043400280012536001c0ce4009804e22b4016918f0002) (ReplayFast.packedGroup 1 0x8005000e08ec0048209021a003c005836906e200540ce824100060804836808b15da00b40d6821f00e20b6c9ad400b801a00140048209002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29266 : (runProg 6 (evenMask 217) (s29266,get4 s29266 0) p29266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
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
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h48 h64 h78 h79 h91 h96 h104 h106 h109 h110 h114
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s29266 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1064 117),Z5259,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1837 4),Z7044,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2848 117),(R (R Z7793 u64 64) u110 110),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4106 u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1195,(R Z6154 u110 110),Z1195,Z1195⟩,⟨(R u48 Z2032 48),(R Z7201 u64 64),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4683 u114 114),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1389 91),(R (R Z6657 u104 104) u110 110),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u48 Z2411 48),(R Z7433 u64 64),(R u48 Z2411 48),(R u48 Z2411 48)⟩,(R u96 Z3305 96)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4840 u14 14) u78 78),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u91 Z1592 91),Z6914,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2713 u114 114),(R Z7577 u64 64),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3979 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,Z5539,Z1107,Z1107⟩,⟨(R u117 Z1909 117),Z7084,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2908 u104 104),(R Z7832 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z270,Z4208,Z270,Z270⟩,⟨Z1231,Z6322,Z1231,Z1231⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z7266 u104 104),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,Z3099⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4746 u14 14) u78 78) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6734,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u48 Z2465 48),Z7461,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3380⟩,⟨⟨Z901,(R (R Z4872 u14 14) u78 78),Z901,Z901⟩,⟨(R u96 Z1647 96),Z6944,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u117 Z2738 117),(R Z7659 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3690⟩⟩,⟨⟨⟨Z88,(R (R (R Z4027 u14 14) u78 78) u114 114),Z88,Z88⟩,⟨Z1127,Z5721,Z1127,Z1127⟩,⟨Z1947,Z7126,Z1947,Z1947⟩,⟨(R u121 Z2938 121),(R (R Z7850 u64 64) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z333 u79 79),Z4302,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1300,Z6418,Z1300,Z1300⟩,⟨Z2235,Z7304,Z2235,Z2235⟩,Z3197⟩,⟨⟨(R u68 Z590 68),(R (R Z4767 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1495 u125 125),(R Z6823 u104 104),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2585,Z7481,Z2585,Z2585⟩,Z3462⟩,⟨⟨(R u91 Z958 91),(R (R Z4901 u14 14) u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1698 65),Z6983,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2759 53),(R Z7696 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4045 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1161,Z6022,Z1161,Z1161⟩,⟨Z1995,Z7176,Z1995,Z1995⟩,Z2999⟩,⟨⟨(R u68 Z372 68),Z4510,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1340,(R Z6518 u110 110),Z1340,Z1340⟩,⟨Z2278,(R (R Z7387 u64 64) u104 104),Z2278,Z2278⟩,Z3245⟩,⟨⟨Z714,(R (R (R Z4793 u14 14) u78 78) u114 114),Z714,Z714⟩,⟨(R u96 Z1537 96),(R Z6883 u64 64),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2665,(R Z7518 u110 110),Z2665,Z2665⟩,Z3540⟩,⟨⟨(R u68 Z1006 68),(R Z5048 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1803,(R Z7016 u104 104),Z1803,Z1803⟩,⟨(R u53 Z2810 53),(R (R Z7758 u64 64) u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1070,Z5328,Z1070,Z1070⟩,⟨(R u68 Z1854 68),Z7061,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2878,Z7800,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z212 65),(R Z4120 u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1208 u32 32),(R Z6210 u104 104),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2046,Z7229,Z2046,Z2046⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z487 u78 78),Z4695,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1393 91),(R (R Z6669 u64 64) u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2421,Z7442,Z2421,Z2421⟩,Z3331⟩,⟨⟨(R u1 Z823 1),(R (R Z4846 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1635 96),Z6923,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2717,(R Z7606 u104 104),Z2717,Z2717⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3986 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5584,Z1114,Z1114⟩,⟨(R u117 (R u109 Z1917 109) 117),Z7093,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u57 Z2914 57),(R (R Z7836 u64 64) u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z280 u78 78),Z4242,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1254 57),Z6338,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2194,(R Z7280 u104 104),Z2194,Z2194⟩,Z3103⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4750 u14 14) u78 78) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,(R Z6758 u104 104),Z1447,Z1447⟩,⟨(R (R u48 Z2475 48) u64 64),Z7469,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3386⟩,⟨⟨(R Z915 u114 114),(R (R (R Z4889 u14 14) u78 78) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u96 Z1651 96),Z6957,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u117 Z2744 117),(R (R Z7674 u104 104) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4031 u14 14) u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1132,Z5813,Z1132,Z1132⟩,⟨(R (R Z1971 u104 104) u110 110),Z7135,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z340 4),Z4386,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1311,(R Z6434 u110 110),Z1311,Z1311⟩,⟨(R Z2241 u105 105),(R Z7337 u104 104),(R Z2241 u105 105),(R Z2241 u105 105)⟩,(R (R Z3207 u110 110) u125 125)⟩,⟨⟨Z611,(R (R Z4773 u14 14) u78 78),Z611,Z611⟩,⟨(R Z1499 u125 125),(R Z6847 u64 64),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2635,(R (R Z7485 u64 64) u110 110),Z2635,Z2635⟩,Z3471⟩,⟨⟨(R u4 Z973 4),(R Z4907 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1736 u42 42),(R Z6995 u104 104),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2763 53),(R Z7720 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4054 u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1172,Z6070,Z1172,Z1172⟩,⟨Z2003,Z7185,Z2003,Z2003⟩,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z392 1),Z4550,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1373 91),(R Z6578 u104 104),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u109 Z2336 109),Z7399,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3257⟩,⟨⟨Z718,(R (R Z4797 u14 14) u78 78),Z718,Z718⟩,⟨Z1553,Z6889,Z1553,Z1553⟩,⟨Z2670,Z7529,Z2670,Z2670⟩,Z3566⟩,⟨⟨(R u68 Z1013 68),Z5076,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1814,(R Z7024 u104 104),Z1814,Z1814⟩,⟨(R u53 Z2820 53),(R Z7767 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,Z5388,Z1088,Z1088⟩,⟨Z1871,Z7070,Z1871,Z1871⟩,⟨Z2890,(R (R Z7814 u64 64) u110 110),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z219 65),Z4142,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1216 96),Z6262,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R Z2105 u42 42) u45 45),(R Z7247 u64 64),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,Z3086⟩,⟨⟨Z515,(R (R (R Z4733 u14 14) u78 78) u79 79),Z515,Z515⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z6694 u110 110),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2444,(R Z7449 u110 110),Z2444,Z2444⟩,Z3352⟩,⟨⟨Z859,(R (R (R Z4853 u14 14) u78 78) u114 114),Z859,Z859⟩,⟨(R u96 Z1639 96),(R Z6931 u64 64),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u53 Z2725 53),(R Z7632 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4004 u14 14) u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1119,Z5661,Z1119,Z1119⟩,⟨Z1931,Z7107,Z1931,Z1931⟩,⟨(R u57 Z2922 57),(R Z7840 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z303,Z4266,Z303,Z303⟩,⟨(R u121 Z1271 121),Z6358,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,(R (R Z7289 u64 64) u110 110),Z2220,Z2220⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z4756 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1471,Z6782,Z1471,Z1471⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7473 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3415⟩,⟨⟨Z940,(R (R (R Z4893 u14 14) u78 78) u114 114),Z940,Z940⟩,⟨(R u96 Z1655 96),Z6969,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u117 Z2751 117),(R Z7681 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4037 u14 14) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1143,Z5966,Z1143,Z1143⟩,⟨(R Z1975 u110 110),(R Z7152 u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z347 4),Z4418,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1322,(R Z6470 u104 104),Z1322,Z1322⟩,⟨(R u48 Z2249 48),(R Z7361 u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3230⟩,⟨⟨Z706,(R (R Z4780 u14 14) u78 78),Z706,Z706⟩,⟨Z1509,(R Z6863 u104 104),Z1509,Z1509⟩,⟨Z2646,(R Z7495 u104 104),Z2646,Z2646⟩,Z3493⟩,⟨⟨(R u4 Z982 4),(R Z4970 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1765,Z7004,Z1765,Z1765⟩,⟨(R u117 Z2787 117),Z7730,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4074 u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1179,(R Z6098 u64 64),Z1179,Z1179⟩,⟨Z2021,Z7191,Z2021,Z2021⟩,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z421 65),Z4606,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1378 91),Z6610,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z7410 u64 64),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,(R Z3263 u125 125)⟩,⟨⟨Z722,(R (R Z4817 u14 14) u78 78),Z722,Z722⟩,⟨Z1573,(R Z6900 u64 64),Z1573,Z1573⟩,⟨Z2683,(R Z7546 u104 104),Z2683,Z2683⟩,Z3583⟩,⟨⟨(R u53 Z1027 53),Z5114,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,Z7028,Z1818,Z1818⟩,⟨(R u117 Z2834 117),(R Z7782 u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3975 u14 14) u78 78) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1100,Z5528,Z1100,Z1100⟩,⟨(R u117 Z1900 117),(R Z7078 u110 110),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2900,(R (R Z7822 u64 64) u104 104),Z2900,Z2900⟩⟩,⟨⟨(R Z250 u14 14),Z4186,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1223 96),Z6298,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2182 106),(R Z7261 u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3095⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4739 u14 14) u78 78) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6716,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u48 Z2458 48),(R Z7457 u110 110),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3359⟩,⟨⟨Z882,(R (R Z4857 u14 14) u78 78),Z882,Z882⟩,⟨(R u96 Z1643 96),(R Z6940 u104 104),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 Z2732 53),(R Z7642 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4008 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1123,(R Z5696 u114 114),Z1123,Z1123⟩,⟨Z1939,(R Z7117 u64 64),Z1939,Z1939⟩,⟨(R u121 Z2930 121),(R Z7844 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4290 u114 114),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1279 121),(R Z6386 u110 110),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z7295,Z2224,Z2224⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z583 68),(R (R Z4763 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1478,(R Z6792 u64 64),Z1478,Z1478⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7477 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3422⟩,⟨⟨(R u91 Z948 91),(R (R Z4897 u14 14) u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1659,Z6973,Z1659,Z1659⟩,⟨(R u53 Z2755 53),Z7688,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4041 u14 14) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1153,(R Z6006 u104 104),Z1153,Z1153⟩,⟨Z1982,(R Z7166 u64 64),Z1982,Z1982⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z361 68),Z4494,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1336,Z6494,Z1336,Z1336⟩,⟨(R Z2266 u42 42),(R Z7369 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3235 u64 64)⟩,⟨⟨Z710,(R (R Z4785 u14 14) u78 78),Z710,Z710⟩,⟨(R u96 Z1530 96),(R (R Z6873 u64 64) u104 104),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2659,Z7503,Z2659,Z2659⟩,Z3506⟩,⟨⟨(R u4 Z989 4),(R Z5025 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1782,Z7009,Z1782,Z1782⟩,⟨Z2806,(R Z7747 u64 64),Z2806,Z2806⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4088 u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1183,Z6130,Z1183,Z1183⟩,⟨(R Z2026 u104 104),Z7197,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z436 u105 105),(R Z4678 u114 114),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u91 Z1385 91),(R Z6630 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u48 Z2407 48),(R Z7428 u104 104),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3295⟩,⟨⟨Z729,(R (R Z4823 u14 14) u78 78),Z729,Z729⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6906,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2697,(R Z7560 u64 64),Z2697,Z2697⟩,Z3591⟩,⟨⟨(R u117 Z1056 117),Z5192,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1828 4),(R Z7035 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2844 117),(R (R Z7786 u64 64) u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3877,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1065 117),Z5263,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1838 4),(R Z7047 u104 104),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2857,(R Z7795 u64 64),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z206 65),(R Z4108 u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1198,(R Z6166 u64 64),Z1198,Z1198⟩,⟨Z2033,(R Z7209 u104 104),Z2033,Z2033⟩,Z3052⟩,⟨⟨(R u106 Z470 106),(R Z4686 u114 114),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1390 91),(R (R Z6658 u104 104) u110 110),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2418,Z7434,Z2418,Z2418⟩,(R u96 Z3308 96)⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z4843 u14 14) u78 78) u114 114),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1594,(R Z6916 u64 64),Z1594,Z1594⟩,⟨(R Z2714 u114 114),(R Z7587 u64 64),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3980 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,Z5540,Z1108,Z1108⟩,⟨(R u117 (R u109 Z1911 109) 117),Z7086,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R Z2909 u104 104),(R (R Z7833 u104 104) u110 110),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4230 u114 114),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1235,(R Z6326 u104 104),Z1235,Z1235⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),(R Z7272 u104 104),(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,Z3100⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4747 u14 14) u78 78) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z6742 u104 104),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u48 Z2467 48),(R Z7462 u104 104),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3382⟩,⟨⟨Z911,(R (R Z4873 u14 14) u78 78),Z911,Z911⟩,⟨(R u96 Z1648 96),(R Z6945 u64 64),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u117 Z2740 117),(R Z7666 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4028 u14 14) u78 78) u114 114),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1128,(R Z5739 u114 114),Z1128,Z1128⟩,⟨Z1948,Z7128,Z1948,Z1948⟩,⟨(R u121 Z2943 121),(R (R Z7851 u64 64) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z334,Z4303,Z334,Z334⟩,⟨Z1302,Z6422,Z1302,Z1302⟩,⟨(R Z2236 u105 105),(R Z7306 u64 64),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3199⟩,⟨⟨(R u68 Z592 68),(R (R Z4768 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1496 u125 125),(R Z6828 u64 64),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2613,(R Z7482 u64 64),Z2613,Z2613⟩,Z3465⟩,⟨⟨(R u91 Z961 91),(R (R Z4902 u14 14) u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1706 u105 105),(R Z6986 u104 104),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u53 Z2760 53),(R Z7704 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4046 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1162,(R Z6026 u64 64),Z1162,Z1162⟩,⟨Z1998,Z7179,Z1998,Z1998⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z377 68),Z4520,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1368 91),(R Z6546 u104 104),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2282 106),(R Z7388 u110 110),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3247⟩,⟨⟨Z715,(R (R Z4794 u14 14) u78 78),Z715,Z715⟩,⟨(R u96 Z1539 96),Z6884,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2666,Z7522,Z2666,Z2666⟩,Z3548⟩,⟨⟨(R u68 Z1008 68),(R Z5053 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1805,(R Z7021 u64 64),Z1805,Z1805⟩,⟨(R u53 Z2817 53),(R Z7759 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,Z5338,Z1076,Z1076⟩,⟨(R u68 Z1859 68),(R Z7062 u104 104),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2880 u64 64),(R Z7805 u104 104),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),Z4122,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1210 96),(R Z6218 u110 110),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u48 Z2047 48),Z7235,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3075 u64 64)⟩,⟨⟨Z493,Z4698,Z493,Z493⟩,⟨Z1394,(R (R Z6670 u64 64) u104 104),Z1394,Z1394⟩,⟨(R u109 Z2438 109),(R Z7443 u64 64),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3337⟩,⟨⟨(R u65 Z840 65),(R (R Z4847 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1636 96),(R Z6926 u104 104),(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R Z2718 u114 114),(R Z7611 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3988 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,Z5586,Z1115,Z1115⟩,⟨Z1924,(R Z7094 u64 64),Z1924,Z1924⟩,⟨(R u57 Z2916 57),(R (R Z7837 u104 104) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z281,Z4246,Z281,Z281⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6342,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2198,(R Z7281 u104 104),Z2198,Z2198⟩,Z3104⟩,⟨⟨(R u4 Z563 4),(R (R Z4751 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1450,(R Z6763 u64 64),Z1450,Z1450⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z7470 u110 110),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3390⟩,⟨⟨(R Z916 u114 114),(R (R (R Z4890 u14 14) u78 78) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u96 Z1652 96),(R Z6958 u64 64),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u117 Z2745 117),(R Z7676 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4032 u14 14) u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1134,Z5814,Z1134,Z1134⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7136 u64 64),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z341 4),(R Z4398 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1313,Z6442,Z1313,Z1313⟩,⟨Z2242,Z7340,Z2242,Z2242⟩,(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R u109 Z644 109),(R (R Z4775 u14 14) u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1500,(R Z6850 u104 104),Z1500,Z1500⟩,⟨Z2636,Z7486,Z2636,Z2636⟩,Z3472⟩,⟨⟨(R u4 Z976 4),(R Z4935 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z1743 106),Z6999,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2781 117),(R Z7721 u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4056 u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1176,(R Z6077 u104 104),Z1176,Z1176⟩,⟨Z2014,Z7186,Z2014,Z2014⟩,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z398 1),Z4552,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1374 91),(R Z6597 u64 64),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z7400,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,(R Z3258 u125 125)⟩,⟨⟨Z719,(R (R Z4798 u14 14) u78 78),Z719,Z719⟩,⟨Z1567,Z6892,Z1567,Z1567⟩,⟨Z2671,(R Z7530 u64 64),Z2671,Z2671⟩,Z3568⟩,⟨⟨(R u68 Z1015 68),Z5087,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1815,(R Z7025 u104 104),Z1815,Z1815⟩,⟨(R u53 Z2821 53),(R Z7768 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1090,Z5415,Z1090,Z1090⟩,⟨(R u53 Z1874 53),Z7071,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2892,(R Z7817 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z228,Z4146,Z228,Z228⟩,⟨(R u96 Z1217 96),(R Z6270 u104 104),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2176 106),(R Z7256 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3089⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4734 u14 14) u78 78) u79 79),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1418 u27 27),(R (R Z6698 u64 64) u110 110),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z7452 u64 64),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3353⟩,⟨⟨Z864,(R (R Z4854 u14 14) u78 78),Z864,Z864⟩,⟨(R u96 Z1640 96),Z6934,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u53 Z2726 53),Z7633,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4005 u14 14) u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1120,(R Z5693 u114 114),Z1120,Z1120⟩,⟨Z1933,Z7108,Z1933,Z1933⟩,⟨(R u57 Z2927 57),(R (R Z7841 u64 64) u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z304,Z4268,Z304,Z304⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6362,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2221,Z7290,Z2221,Z2221⟩,Z3158⟩,⟨⟨(R u68 Z577 68),(R (R Z4757 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1472,(R Z6787 u104 104),Z1472,Z1472⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7474 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3417⟩,⟨⟨(R Z941 u27 27),(R (R Z4894 u14 14) u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u96 Z1656 96),(R Z6970 u64 64),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7684 u64 64) u110 110),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4038 u14 14) u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,Z5970,Z1146,Z1146⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7160 u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z351 4),Z4470,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1326,(R Z6478 u110 110),Z1326,Z1326⟩,⟨Z2250,(R Z7364 u104 104),Z2250,Z2250⟩,(R Z3232 u64 64)⟩,⟨⟨Z707,(R (R Z4781 u14 14) u78 78),Z707,Z707⟩,⟨Z1518,(R Z6868 u64 64),Z1518,Z1518⟩,⟨Z2647,(R Z7500 u64 64),Z2647,Z2647⟩,Z3498⟩,⟨⟨(R u4 Z984 4),(R Z4977 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1768,(R Z7005 u110 110),Z1768,Z1768⟩,⟨(R u117 Z2788 117),(R Z7731 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4076 u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1180,Z6110,Z1180,Z1180⟩,⟨Z2023,Z7193,Z2023,Z2023⟩,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z424 65),Z4610,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1379 91),(R Z6614 u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u48 Z2362 48),(R Z7422 u64 64),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3291⟩,⟨⟨Z723,(R (R (R Z4820 u14 14) u78 78) u114 114),Z723,Z723⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6901,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2684,(R Z7554 u104 104),Z2684,Z2684⟩,Z3585⟩,⟨⟨(R u53 Z1032 53),Z5136,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),(R Z7030 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2835 117),(R (R Z7783 u104 104) u110 110),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z3976 u14 14) u78 78) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,Z5529,Z1101,Z1101⟩,⟨(R u117 Z1903 117),Z7080,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2903,(R Z7827 u110 110),Z2903,Z2903⟩⟩,⟨⟨Z251,Z4190,Z251,Z251⟩,⟨Z1224,Z6302,Z1224,Z1224⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),Z7262,(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,Z3096⟩,⟨⟨Z546,(R (R (R Z4740 u14 14) u78 78) u79 79),Z546,Z546⟩,⟨(R u91 Z1422 91),(R Z6725 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u48 Z2459 48),Z7458,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3373⟩,⟨⟨Z885,(R (R Z4858 u14 14) u78 78),Z885,Z885⟩,⟨(R u96 Z1644 96),Z6941,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 Z2735 53),(R Z7651 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4013 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1124,Z5698,Z1124,Z1124⟩,⟨Z1941,Z7119,Z1941,Z1941⟩,⟨(R u121 Z2932 121),(R (R Z7845 u64 64) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4291 u114 114),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1280 121),Z6394,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z7298,Z2225,Z2225⟩,(R Z3181 u64 64)⟩,⟨⟨(R u68 Z586 68),(R (R Z4764 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1479,(R Z6800 u104 104),Z1479,Z1479⟩,⟨Z2576,(R (R Z7478 u64 64) u104 104),Z2576,Z2576⟩,Z3424⟩,⟨⟨Z950,(R (R Z4898 u14 14) u78 78),Z950,Z950⟩,⟨(R u1 Z1663 1),Z6979,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2756 53),(R Z7691 u104 104),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4042 u14 14) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1155,Z6010,Z1155,Z1155⟩,⟨Z1984,(R (R Z7169 u64 64) u110 110),Z1984,Z1984⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u68 Z365 68),Z4498,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1337,Z6502,Z1337,Z1337⟩,⟨(R u106 Z2270 106),(R Z7383 u104 104),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3237⟩,⟨⟨Z711,(R (R Z4787 u14 14) u78 78),Z711,Z711⟩,⟨Z1531,(R Z6874 u110 110),Z1531,Z1531⟩,⟨Z2660,(R Z7511 u64 64),Z2660,Z2660⟩,Z3530⟩,⟨⟨(R u4 Z990 4),(R Z5026 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1787,(R Z7010 u104 104),Z1787,Z1787⟩,⟨(R u53 Z2807 53),(R Z7753 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4098 u79 79) u114 114),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1186,Z6138,Z1186,Z1186⟩,⟨(R Z2027 u104 104),(R Z7198 u110 110),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z440,(R Z4679 u114 114),Z440,Z440⟩,⟨(R u91 Z1386 91),(R Z6638 u110 110),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u48 Z2408 48),Z7429,(R u48 Z2408 48),(R u48 Z2408 48)⟩,(R u96 Z3297 96)⟩,⟨⟨Z758,(R (R Z4824 u14 14) u78 78),Z758,Z758⟩,⟨(R u96 (R u91 Z1586 91) 96),Z6908,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2699,(R (R Z7563 u64 64) u110 110),Z2699,Z2699⟩,Z3593⟩,⟨⟨(R u117 Z1058 117),Z5194,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1831 4),(R Z7036 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2845 117),(R Z7787 u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1067 117),Z5282,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1848 68),Z7051,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2859,(R Z7796 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z207 65),(R Z4116 u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1203 u32 32),Z6174,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u48 Z2038 48),(R Z7214 u64 64),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3072⟩,⟨⟨(R u106 Z476 106),(R Z4690 u114 114),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1391 91),(R Z6662 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2419,(R Z7438 u104 104),Z2419,Z2419⟩,(R Z3311 u112 112)⟩,⟨⟨Z811,(R (R Z4844 u14 14) u78 78),Z811,Z811⟩,⟨(R u91 Z1597 91),Z6917,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2715 u114 114),(R Z7596 u64 64),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3982 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1110,Z5557,Z1110,Z1110⟩,⟨(R u117 Z1913 117),(R Z7089 u104 104),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2910 u104 104),(R Z7834 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z276 u78 78),Z4234,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1242 57),Z6330,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R Z7274 u110 110),Z2189,Z2189⟩,Z3101⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4748 u14 14) u78 78) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z6747 u64 64),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u48 Z2469 48),(R Z7467 u64 64),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3384⟩,⟨⟨(R Z913 u114 114),(R (R Z4874 u14 14) u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u96 Z1649 96),Z6947,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2741 117),(R Z7672 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4029 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1129,Z5749,Z1129,Z1129⟩,⟨Z1957,(R Z7131 u104 104),Z1957,Z1957⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z7852 u64 64),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u4 Z335 4),Z4310,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1305,(R Z6425 u104 104),Z1305,Z1305⟩,⟨(R Z2238 u105 105),(R Z7319 u64 64),(R Z2238 u105 105),(R Z2238 u105 105)⟩,(R (R Z3205 u110 110) u125 125)⟩,⟨⟨Z595,(R (R Z4770 u14 14) u78 78),Z595,Z595⟩,⟨(R Z1497 u125 125),(R Z6833 u104 104),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2623,(R Z7483 u110 110),Z2623,Z2623⟩,Z3469⟩,⟨⟨Z966,(R (R Z4903 u14 14) u78 78),Z966,Z966⟩,⟨Z1712,Z6990,Z1712,Z1712⟩,⟨(R u53 Z2761 53),(R Z7706 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4047 u14 14) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1163,Z6042,Z1163,Z1163⟩,⟨Z2000,(R Z7182 u104 104),Z2000,Z2000⟩,(R u57 Z3001 57)⟩,⟨⟨Z387,(R Z4530 u114 114),Z387,Z387⟩,⟨(R u91 Z1370 91),(R Z6566 u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2284 106),(R Z7396 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3254⟩,⟨⟨Z716,(R (R Z4795 u14 14) u78 78),Z716,Z716⟩,⟨(R u96 Z1541 96),Z6886,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2667,(R Z7525 u104 104),Z2667,Z2667⟩,Z3550⟩,⟨⟨(R u68 Z1010 68),Z5059,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1808,(R Z7022 u104 104),Z1808,Z1808⟩,⟨(R u53 Z2818 53),(R Z7762 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,Z5339,Z1079,Z1079⟩,⟨(R u68 Z1860 68),Z7066,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2881 u64 64),(R Z7806 u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z214 65),Z4126,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1212,Z6226,Z1212,Z1212⟩,⟨(R u48 Z2050 48),(R Z7237 u64 64),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3083⟩,⟨⟨Z506,Z4706,Z506,Z506⟩,⟨Z1410,(R Z6674 u110 110),Z1410,Z1410⟩,⟨(R u109 Z2439 109),(R Z7447 u104 104),(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3341⟩,⟨⟨(R u65 Z843 65),(R (R Z4848 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1637 96),Z6927,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u53 Z2721 53),(R Z7620 u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3993 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1116,(R Z5657 u114 114),Z1116,Z1116⟩,⟨Z1928,Z7098,Z1928,Z1928⟩,⟨(R u57 Z2918 57),(R (R Z7838 u104 104) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z301,Z4250,Z301,Z301⟩,⟨(R u121 Z1268 121),(R Z6346 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,(R (R Z7282 u64 64) u104 104),Z2212,Z2212⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z564 4),(R (R Z4752 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1469,(R Z6778 u64 64),Z1469,Z1469⟩,⟨(R (R u48 Z2478 48) u64 64),Z7471,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3412⟩,⟨⟨Z917,(R (R (R Z4891 u14 14) u78 78) u114 114),Z917,Z917⟩,⟨(R u96 Z1653 96),Z6961,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u117 Z2747 117),(R (R Z7677 u64 64) u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4035 u14 14) u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,(R Z5858 u114 114),Z1135,Z1135⟩,⟨(R Z1973 u104 104),(R Z7139 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z345 4),Z4406,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1317,Z6462,Z1317,Z1317⟩,⟨(R u48 Z2247 48),(R Z7342 u64 64),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R (R Z3209 u110 110) u125 125)⟩,⟨⟨(R u109 Z645 109),(R (R (R Z4778 u14 14) u78 78) u114 114),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1505,(R Z6857 u104 104),Z1505,Z1505⟩,⟨Z2639,(R Z7487 u64 64),Z2639,Z2639⟩,Z3488⟩,⟨⟨(R u4 Z978 4),(R Z4938 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z1749 106),(R Z7000 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2782 117),(R Z7726 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4066 u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1177,(R Z6078 u104 104),Z1177,Z1177⟩,⟨Z2018,(R Z7187 u64 64),Z2018,Z2018⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z415 65),(R Z4598 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1375 91),Z6602,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z7401,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,(R Z3259 u125 125)⟩,⟨⟨Z720,(R (R Z4814 u14 14) u78 78),Z720,Z720⟩,⟨Z1568,(R Z6895 u104 104),Z1568,Z1568⟩,⟨Z2677,(R Z7538 u64 64),Z2677,Z2677⟩,Z3581⟩,⟨⟨(R u68 Z1016 68),Z5103,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1816,(R (R Z7026 u64 64) u104 104),Z1816,Z1816⟩,⟨(R u53 Z2822 53),(R Z7770 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1093,Z5417,Z1093,Z1093⟩,⟨(R u53 Z1877 53),Z7072,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2896,(R (R Z7819 u104 104) u110 110),Z2896,Z2896⟩⟩,⟨⟨Z244,(R Z4166 u114 114),Z244,Z244⟩,⟨(R u96 Z1219 96),(R Z6278 u110 110),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2177 106),(R Z7259 u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3090⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4735 u14 14) u78 78) u79 79),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z6706 u64 64),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u48 Z2455 48),(R Z7455 u104 104),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3355⟩,⟨⟨Z875,(R (R Z4855 u14 14) u78 78),Z875,Z875⟩,⟨(R u96 Z1641 96),Z6935,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u53 Z2728 53),Z7634,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4006 u14 14) u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1121,(R Z5694 u114 114),Z1121,Z1121⟩,⟨Z1935,Z7109,Z1935,Z1935⟩,⟨(R u57 Z2928 57),(R (R Z7842 u64 64) u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z317,Z4270,Z317,Z317⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6377 u104 104),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2222,(R Z7291 u64 64),Z2222,Z2222⟩,Z3177⟩,⟨⟨(R u68 Z580 68),(R (R Z4759 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1473,Z6788,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7475 u104 104) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3418⟩,⟨⟨(R Z942 u27 27),(R (R Z4895 u14 14) u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u96 Z1657 96),Z6971,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2753,(R Z7686 u64 64),Z2753,Z2753⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4039 u14 14) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1151,Z5982,Z1151,Z1151⟩,⟨Z1977,(R Z7161 u104 104),Z1977,Z1977⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z352 4),(R Z4490 u114 114),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1328,Z6486,Z1328,Z1328⟩,⟨(R u48 Z2259 48),Z7365,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3233 u64 64)⟩,⟨⟨Z708,(R (R Z4782 u14 14) u78 78),Z708,Z708⟩,⟨(R u96 Z1527 96),(R Z6871 u104 104),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2649,Z7501,Z2649,Z2649⟩,Z3500⟩,⟨⟨(R u4 Z986 4),(R Z4991 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1770,Z7007,Z1770,Z1770⟩,⟨(R u117 Z2789 117),(R Z7740 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4078 u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1181,Z6114,Z1181,Z1181⟩,⟨(R Z2024 u104 104),Z7195,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z427 65),Z4620,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1381 91),Z6622,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,Z7423,Z2401,Z2401⟩,Z3292⟩,⟨⟨Z724,(R (R Z4821 u14 14) u78 78),Z724,Z724⟩,⟨(R u96 Z1581 96),Z6902,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2690,(R Z7555 u104 104),Z2690,Z2690⟩,Z3586⟩,⟨⟨(R u53 Z1038 53),Z5160,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1825 4),(R Z7031 u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2836 117),(R Z7784 u104 104),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3977 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,Z5533,Z1103,Z1103⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z7081 u64 64),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R Z2906 u104 104),(R (R Z7829 u64 64) u110 110),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z257,Z4198,Z257,Z257⟩,⟨(R u96 Z1226 96),Z6306,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),Z7263,(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,Z3097⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4742 u14 14) u78 78) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1423 91),(R Z6730 u64 64),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u48 Z2461 48),Z7459,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3375⟩,⟨⟨Z891,(R (R (R Z4870 u14 14) u78 78) u114 114),Z891,Z891⟩,⟨(R u96 Z1645 96),(R Z6942 u110 110),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u53 Z2736 53),(R Z7654 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4015 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1125,Z5699,Z1125,Z1125⟩,⟨Z1942,(R Z7122 u104 104),Z1942,Z1942⟩,⟨(R u121 Z2934 121),(R Z7847 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z330,Z4296,Z330,Z330⟩,⟨Z1288,(R Z6398 u64 64),Z1288,Z1288⟩,⟨Z2233,(R Z7301 u104 104),Z2233,Z2233⟩,(R Z3182 u64 64)⟩,⟨⟨(R u68 Z587 68),(R (R Z4765 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1485,(R Z6805 u64 64),Z1485,Z1485⟩,⟨Z2581,(R Z7479 u110 110),Z2581,Z2581⟩,Z3425⟩,⟨⟨(R u91 Z954 91),(R (R Z4899 u14 14) u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u1 Z1674 1),Z6980,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u53 Z2757 53),(R Z7693 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4043 u14 14) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1158,(R Z6014 u110 110),Z1158,Z1158⟩,⟨Z1986,(R Z7172 u64 64),Z1986,Z1986⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z366 68),Z4502,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1338,(R Z6509 u104 104),Z1338,Z1338⟩,⟨(R u106 Z2271 106),(R (R Z7384 u104 104) u110 110),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3243⟩,⟨⟨Z712,(R (R Z4788 u14 14) u78 78),Z712,Z712⟩,⟨Z1533,(R Z6877 u64 64),Z1533,Z1533⟩,⟨Z2661,Z7513,Z2661,Z2661⟩,Z3531⟩,⟨⟨(R u68 Z999 68),(R (R Z5042 u79 79) u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1789,Z7013,Z1789,Z1789⟩,⟨(R u53 Z2808 53),(R Z7754 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4100 u79 79) u114 114),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1189,(R Z6145 u104 104),Z1189,Z1189⟩,⟨(R Z2028 u104 104),Z7199,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4680 u114 114),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1387 91),Z6646,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u48 Z2409 48),Z7431,(R u48 Z2409 48),(R u48 Z2409 48)⟩,(R u96 Z3299 96)⟩,⟨⟨(R u48 Z765 48),(R (R Z4825 u14 14) u78 78),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u96 Z1588 96),(R Z6911 u104 104),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2709,(R Z7566 u64 64),Z2709,Z2709⟩,Z3594⟩,⟨⟨(R u117 Z1059 117),Z5233,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1834 4),Z7038,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2846 117),Z7788,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1069 117),Z5303,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),(R Z7052 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2866,(R Z7797 u104 104),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z208 65),(R Z4118 u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1207 u32 32),Z6202,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u48 Z2044 48),(R Z7226 u64 64),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u106 Z482 106),Z4694,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1392 91),(R Z6666 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2420,(R Z7440 u110 110),Z2420,Z2420⟩,Z3319⟩,⟨⟨(R u1 Z814 1),(R (R Z4845 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1634 96),Z6920,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2716 u114 114),(R Z7604 u64 64),(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3984 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,(R Z5575 u114 114),Z1113,Z1113⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z7091 u110 110),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R Z2911 u104 104),(R Z7835 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R Z279 u78 78),Z4238,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1253 57),(R Z6334 u110 110),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2191,(R (R Z7279 u104 104) u110 110),Z2191,Z2191⟩,Z3102⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4749 u14 14) u78 78) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1433 96),Z6749,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u48 Z2472 48),(R Z7468 u104 104),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3385⟩,⟨⟨(R Z914 u114 114),(R (R Z4875 u14 14) u78 78),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u96 Z1650 96),(R Z6953 u104 104),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u117 Z2742 117),(R Z7673 u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3697⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4030 u14 14) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1130,Z5809,Z1130,Z1130⟩,⟨Z1969,(R Z7133 u110 110),Z1969,Z1969⟩,Z2946⟩,⟨⟨(R u4 Z339 4),Z4374,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1310,(R Z6426 u104 104),Z1310,Z1310⟩,⟨(R Z2239 u105 105),Z7334,(R Z2239 u105 105),(R Z2239 u105 105)⟩,(R Z3206 u125 125)⟩,⟨⟨Z599,(R (R Z4772 u14 14) u78 78),Z599,Z599⟩,⟨(R Z1498 u125 125),(R Z6842 u104 104),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2634,(R Z7484 u110 110),Z2634,Z2634⟩,Z3470⟩,⟨⟨Z970,(R Z4905 u79 79),Z970,Z970⟩,⟨(R Z1734 u42 42),(R Z6991 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2762 53),(R Z7718 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4048 u14 14) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1165,Z6054,Z1165,Z1165⟩,⟨Z2001,Z7183,Z2001,Z2001⟩,(R u57 Z3002 57)⟩,⟨⟨(R u1 Z389 1),Z4546,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1372 91),(R Z6577 u104 104),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2293 u112 112),(R Z7397 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3256⟩,⟨⟨Z717,(R (R Z4796 u14 14) u78 78),Z717,Z717⟩,⟨(R Z1551 u78 78),Z6888,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2668,(R Z7527 u110 110),Z2668,Z2668⟩,Z3563⟩,⟨⟨(R u68 Z1012 68),Z5071,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1813,(R (R Z7023 u104 104) u110 110),Z1813,Z1813⟩,⟨(R u53 Z2819 53),(R (R Z7765 u64 64) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1087,Z5352,Z1087,Z1087⟩,⟨(R u68 Z1864 68),Z7068,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2883 u64 64),(R (R Z7807 u64 64) u104 104),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z4134,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1213 96),Z6234,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2053,(R Z7242 u104 104),Z2053,Z2053⟩,Z3084⟩,⟨⟨(R Z514 u27 27),Z4716,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z6690 u110 110),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u109 Z2441 109),Z7448,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3351⟩,⟨⟨(R u65 Z845 65),(R (R Z4850 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1638 96),Z6930,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u53 Z2724 53),(R (R Z7622 u64 64) u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3996 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1118,Z5660,Z1118,Z1118⟩,⟨Z1929,(R Z7106 u64 64),Z1929,Z1929⟩,⟨(R u57 Z2920 57),(R (R (R Z7839 u64 64) u104 104) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z302,Z4258,Z302,Z302⟩,⟨(R u121 Z1270 121),Z6350,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2214,(R Z7286 u64 64),Z2214,Z2214⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z566 4),(R (R Z4754 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1470,Z6781,Z1470,Z1470⟩,⟨(R (R u48 Z2479 48) u64 64),Z7472,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3413⟩,⟨⟨(R Z938 u27 27),(R (R (R Z4892 u14 14) u78 78) u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u96 Z1654 96),(R Z6965 u104 104),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u117 Z2748 117),(R Z7678 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4036 u14 14) u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,Z5962,Z1137,Z1137⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7146 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z346 4),Z4410,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1320,Z6466,Z1320,Z1320⟩,⟨(R u48 Z2248 48),(R Z7352 u64 64),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3211⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4779 u14 14) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1507,(R Z6862 u64 64),Z1507,Z1507⟩,⟨Z2645,(R Z7488 u64 64),Z2645,Z2645⟩,Z3489⟩,⟨⟨(R u4 Z980 4),(R Z4968 u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1761 u114 114),(R Z7003 u104 104),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2783 117),(R (R Z7729 u64 64) u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4068 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1178,(R Z6086 u110 110),Z1178,Z1178⟩,⟨Z2020,Z7190,Z2020,Z2020⟩,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z418 65),Z4602,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1377 91),(R Z6606 u104 104),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z7405 u104 104),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,(R Z3260 u125 125)⟩,⟨⟨Z721,(R (R Z4815 u14 14) u78 78),Z721,Z721⟩,⟨Z1569,Z6899,Z1569,Z1569⟩,⟨Z2680,(R Z7540 u104 104),Z2680,Z2680⟩,Z3582⟩,⟨⟨Z1023,Z5112,Z1023,Z1023⟩,⟨Z1817,(R Z7027 u110 110),Z1817,Z1817⟩,⟨(R u117 Z2833 117),(R Z7778 u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3973 u14 14) u78 78) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1098,Z5521,Z1098,Z1098⟩,⟨(R u53 Z1881 53),(R Z7076 u104 104),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2898,(R Z7821 u104 104),Z2898,Z2898⟩⟩,⟨⟨(R Z249 u14 14),Z4174,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1222 96),Z6294,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2178 106),Z7260,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3092⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4737 u14 14) u78 78) u79 79),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1420 u32 32),(R Z6710 u64 64),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u48 Z2456 48),Z7456,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3357⟩,⟨⟨Z879,(R (R Z4856 u14 14) u78 78),Z879,Z879⟩,⟨(R u96 Z1642 96),Z6937,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u53 Z2729 53),Z7640,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4007 u14 14) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1122,(R Z5695 u114 114),Z1122,Z1122⟩,⟨Z1937,(R Z7112 u104 104),Z1937,Z1937⟩,⟨(R u57 Z2929 57),(R Z7843 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z323,Z4272,Z323,Z323⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6378 u104 104),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2223,(R Z7292 u64 64),Z2223,Z2223⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4762 u14 14) u78 78) u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1476,Z6791,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7476 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3420⟩,⟨⟨(R Z943 u27 27),(R (R Z4896 u14 14) u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u96 Z1658 96),Z6972,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u53 Z2754 53),(R Z7687 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4040 u14 14) u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1152,Z5998,Z1152,Z1152⟩,⟨Z1978,(R (R Z7162 u64 64) u104 104),Z1978,Z1978⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u4 Z353 4),(R Z4492 u114 114),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1335,(R Z6490 u64 64),Z1335,Z1335⟩,⟨(R u48 Z2261 48),Z7367,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3234 u64 64)⟩,⟨⟨Z709,(R (R Z4783 u14 14) u78 78),Z709,Z709⟩,⟨(R u96 Z1528 96),(R Z6872 u104 104),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2658,Z7502,Z2658,Z2658⟩,Z3505⟩,⟨⟨(R u4 Z987 4),(R Z5008 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1773,(R Z7008 u64 64),Z1773,Z1773⟩,⟨(R Z2805 u114 114),(R Z7742 u104 104),(R Z2805 u114 114),(R Z2805 u114 114)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4080 u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,Z6126,Z1182,Z1182⟩,⟨(R Z2025 u104 104),(R Z7196 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z430 65),(R Z4674 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1384 91),(R Z6626 u64 64),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u48 Z2406 48),Z7425,(R u48 Z2406 48),(R u48 Z2406 48)⟩,(R u96 Z3294 96)⟩,⟨⟨Z725,(R (R Z4822 u14 14) u78 78),Z725,Z725⟩,⟨(R u96 Z1583 96),Z6905,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2691,(R (R Z7556 u64 64) u104 104),Z2691,Z2691⟩,Z3589⟩,⟨⟨(R u117 Z1053 117),Z5190,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1827 4),(R (R Z7033 u64 64) u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2843 117),(R Z7785 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3978 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,Z5538,Z1105,Z1105⟩,⟨(R u117 Z1907 117),Z7083,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2907,(R Z7831 u64 64),Z2907,Z2907⟩⟩,⟨⟨Z264,Z4206,Z264,Z264⟩,⟨(R u96 Z1228 96),Z6318,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),(R Z7264 u64 64),(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,Z3098⟩,⟨⟨(R u4 Z551 4),(R (R (R (R Z4745 u14 14) u78 78) u79 79) u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1424 91),Z6733,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u48 Z2463 48),(R Z7460 u64 64),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3376⟩,⟨⟨Z895,(R (R Z4871 u14 14) u78 78),Z895,Z895⟩,⟨(R u96 Z1646 96),Z6943,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u117 Z2737 117),Z7657,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4025 u14 14) u78 78) u114 114),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1126,Z5707,Z1126,Z1126⟩,⟨Z1945,(R Z7124 u110 110),Z1945,Z1945⟩,⟨(R u121 Z2936 121),(R Z7849 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z332 u79 79),Z4298,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1299,Z6402,Z1299,Z1299⟩,⟨Z2234,Z7302,Z2234,Z2234⟩,Z3183⟩,⟨⟨(R u68 Z589 68),(R (R Z4766 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1487,(R Z6817 u64 64),Z1487,Z1487⟩,⟨Z2582,Z7480,Z2582,Z2582⟩,Z3427⟩,⟨⟨Z956,(R (R Z4900 u14 14) u78 78),Z956,Z956⟩,⟨(R u65 Z1689 65),(R Z6981 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2758 53),Z7695,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4044 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1160,Z6018,Z1160,Z1160⟩,⟨Z1988,Z7173,Z1988,Z1988⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u68 Z371 68),Z4506,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1339,(R Z6510 u104 104),Z1339,Z1339⟩,⟨(R u106 Z2272 106),(R Z7385 u104 104),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3244⟩,⟨⟨Z713,(R (R Z4790 u14 14) u78 78),Z713,Z713⟩,⟨Z1535,(R (R Z6880 u64 64) u110 110),Z1535,Z1535⟩,⟨Z2662,(R Z7516 u104 104),Z2662,Z2662⟩,Z3534⟩,⟨⟨(R u68 Z1002 68),(R (R Z5044 u79 79) u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1802,(R Z7015 u64 64),Z1802,Z1802⟩,⟨(R u53 Z2809 53),(R (R Z7755 u104 104) u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4104 u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1192,(R Z6146 u104 104),Z1192,Z1192⟩,⟨Z2029,Z7200,Z2029,Z2029⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z464 u42 42),(R Z4682 u114 114),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1388 91),(R Z6654 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u48 Z2410 48),Z7432,(R u48 Z2410 48),(R u48 Z2410 48)⟩,(R u96 Z3303 96)⟩,⟨⟨(R u48 Z767 48),(R (R Z4838 u14 14) u78 78),(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R u91 Z1590 91),(R Z6913 u110 110),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2710,Z7568,Z2710,Z2710⟩,Z3596⟩,⟨⟨(R u117 Z1062 117),Z5247,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1836 4),Z7042,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2847 117),(R Z7790 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29266 ok29266)
