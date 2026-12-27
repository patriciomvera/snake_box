import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s29042 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539301) (lf 155653) (lf 155653)) (node (lf 15637749927) (lf 126450682986540) (lf 15637749927) (lf 15637749927)) (node (lf 14698504331) (lf 9298194958719975735382) (lf 14698504331) (lf 14698504331)) (node (lf 1859787) (lf 8560009907512451268628) (lf 1859787) (lf 1859787))) (node (node (lf 10403045515) (lf 138547525812268) (lf 10403045515) (lf 10403045515)) (node (lf 131953274978448) (lf 9298122879135705120814) (lf 131953274978448) (lf 131953274978448)) (node (lf 132506252353681) (lf 124804636852246) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464107210014928) (lf 1153022670414479392) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10256777027746147745798) (lf 963883578881130574) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916399583387) (lf 8855364999165921312826) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126020317460381850) (lf 1022424879901212728) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2072701) (lf 1153035866433257532) (lf 2072701) (lf 2072701))) (node (node (lf 12819112079) (lf 1035953267547095140) (lf 12819112079) (lf 12819112079)) (node (lf 14161600707) (lf 9298239989218691383372) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 6125039685380314759180) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440941))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 1080987063388209196) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027697804) (lf 9298185957018279116896) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315497005) (lf 7231970434992514236436) (lf 7315497005) (lf 7315497005))) (node (node (lf 13892722831) (lf 837768495663366196) (lf 13892722831) (lf 13892722831)) (node (lf 31339638464533) (lf 837768492375031860) (lf 31339638464533) (lf 31339638464533)) (node (lf 981902380672499858) (lf 1022418281220735008) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007267) (lf 6936768495413189017636) (lf 2007267) (lf 2007267))) (node (node (lf 3825475609) (lf 119852807913477) (lf 3825475609) (lf 3825475609)) (node (lf 8389107771) (lf 9298140900131284402234) (lf 8389107771) (lf 8389107771)) (node (lf 1024097) (lf 140754334220348) (lf 1024097) (lf 1024097)) (node (lf 1153061709118554302) (lf 8560226107782356140102) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 15100813465) (lf 1144052852273938437) (lf 15100813465) (lf 15100813465)) (node (lf 47834057990211) (lf 9298140911126400680014) (lf 47834057990211) (lf 47834057990211)) (node (lf 108203214782563847118798886) (lf 7231916387398939181068) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506491))) (node (node (node (lf 1171591) (lf 3359103) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122169894) (lf 9371756733043346669614) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 1022398488668962828) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735119) (lf 1153018271696814102) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456911) (lf 927843786880041018) (lf 11879456911) (lf 11879456911)) (node (lf 134702322458773) (lf 981883680853753908) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038389123694614) (lf 1022421580024102948) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852433461) (lf 1153022671488221232) (lf 7852433461) (lf 7852433461))) (node (node (lf 6107389979) (lf 139647037456468) (lf 6107389979) (lf 6107389979)) (node (lf 1564735) (lf 8412643151291691417676) (lf 1564735) (lf 1564735)) (node (lf 12913288357932669026390) (lf 140754334302278) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3416479)) (node (node (lf 125906229469349) (lf 1008905279020367916) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528773) (lf 1135024762163740756) (lf 4899528773) (lf 4899528773)) (node (lf 13282160193960348811304) (lf 1153035863212032012) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3440975))) (node (node (node (lf 1253509) (lf 5637505029) (lf 1253509) (lf 1253509)) (node (lf 1450033) (lf 9371864819434403758126) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 1022407285298987028) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 1153024869035114522) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403111059) (lf 112159112200268) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 9371972909123995729972) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 140754334040102) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248755897) (lf 140749300285488) (lf 17248755897) (lf 17248755897))) (node (node (lf 499739) (lf 1035947769988956250) (lf 499739) (lf 499739)) (node (lf 4228325425) (lf 9298122895628379537484) (lf 4228325425) (lf 4228325425)) (node (lf 141302345441441) (lf 5903624713299868942348) (lf 141302345441441) (lf 141302345441441)) (lf 3326223)) (node (node (lf 15503515811) (lf 1008918473160097836) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 1144040757645852756) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 6493947549655459119124) (lf 892971) (lf 892971)) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 981902372551442476) (lf 12416589993) (lf 12416589993)) (node (lf 42336231399437) (lf 8412724223781565628506) (lf 42336231399437) (lf 42336231399437)) (node (lf 1663147) (lf 1153011674492731412) (lf 1663147) (lf 1663147))) (node (node (lf 13624369291) (lf 837765197128482862) (lf 13624369291) (lf 13624369291)) (node (lf 1482931) (lf 9371927869829187059758) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966672) (lf 1022418280818081818) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9445818464106941382832) (lf 846764697184600096) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14429659287) (lf 1008919575154917454) (lf 14429659287) (lf 14429659287)) (node (lf 9224218816401005428890) (lf 1008908577555513402) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 794715) (lf 1044959920468590648) (lf 794715) (lf 794715)) (node (lf 1153060609606975724) (lf 140750105591868) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12819030159) (lf 1144039658604183652) (lf 12819030159) (lf 12819030159)) (node (lf 55531042086981) (lf 981897974504915022) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 7010483400919983849484) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408175))) (node (node (node (lf 106501) (lf 3424627) (lf 106501) (lf 106501)) (node (lf 90671650296583557193433100) (lf 1144039658134208556) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232238784587) (lf 9371981940512506298464) (lf 52232238784587) (lf 52232238784587)) (node (lf 16980484325) (lf 1153024868632461332) (lf 16980484325) (lf 16980484325))) (node (node (lf 113811198697611) (lf 963869285229969460) (lf 113811198697611) (lf 113811198697611)) (node (lf 93091568025198314593337364) (lf 7600977391653600460852) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704818709) (lf 1022425977802244128) (lf 5704818709) (lf 5704818709)) (node (lf 2056403) (lf 7010609514903689986084) (lf 2056403) (lf 2056403))) (node (node (lf 10805780631) (lf 125351037140997) (lf 10805780631) (lf 10805780631)) (node (lf 499757) (lf 9298167921729048674362) (lf 499757) (lf 499757)) (node (lf 1024077) (lf 140754334236734) (lf 1024077) (lf 1024077)) (lf 17249067261)) (node (node (lf 11208532131) (lf 810743593928343596) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 8855446074954330406990) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143297191) (lf 7010609501709550452748) (lf 131407143297191) (lf 131407143297191)) (lf 3408193))) (node (node (node (lf 204817) (lf 3473791) (lf 204817) (lf 204817)) (node (lf 105015240155303) (lf 7896044228741662457902) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071971074416656582) (lf 1022424876948422668) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114734831) (lf 6789122479731647971354) (lf 17114734831) (lf 17114734831))) (node (node (lf 14026940557) (lf 963872583764852794) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 1135006070466052148) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 1022431475628900388) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 7674692308155511570480) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 1026938371710943318) (lf 14698111115) (lf 14698111115)) (node (lf 69823216705583) (lf 963882476215369804) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338129) (lf 140752723771472) (lf 6510338129) (lf 6510338129)) (lf 3547567)) (node (node (lf 1026919682161262724) (lf 927843783054671916) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436416069) (lf 1035947767908483156) (lf 5436416069) (lf 5436416069)) (node (lf 16175145191) (lf 7674593210272011567118) (lf 16175145191) (lf 16175145191)) (lf 3244369))) (node (node (node (lf 1384593) (lf 117656670355500) (lf 1384593) (lf 1384593)) (node (lf 3288702993) (lf 9298086850338686091310) (lf 3288702993) (lf 3288702993)) (node (lf 123709085573325) (lf 1022424877485293588) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312604388730732592) (lf 6789140497428692369440) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161240211) (lf 1008918475643289676) (lf 14161240211) (lf 14161240211)) (node (lf 1515673) (lf 9372080995515052818484) (lf 1515673) (lf 1515673)) (node (lf 14564384969) (lf 1130506872374657072) (lf 14564384969) (lf 14564384969)) (node (lf 140753864687800) (lf 1153035866164822072) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 4093911053) (lf 1135026961925505114) (lf 4093911053) (lf 4093911053)) (node (lf 4094107681) (lf 8486484170782192386124) (lf 4094107681) (lf 4094107681)) (node (lf 140752589619360) (lf 7010429357724455305228) (lf 140752589619360) (lf 140752589619360)) (lf 3277079)) (node (node (lf 2751782949) (lf 1144026463994478636) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 8265123247394833252438) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 693635712783958036) (lf 811051) (lf 811051)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 1135024762163740716) (lf 3154485291) (lf 3154485291)) (node (lf 5167947789) (lf 9371954915616207143002) (lf 5167947789) (lf 5167947789)) (node (lf 8389533805) (lf 7231916391796985692180) (lf 8389533805) (lf 8389533805))) (node (node (lf 79174300680324) (lf 95666437783598) (lf 79174300680324) (lf 79174300680324)) (node (lf 1532083) (lf 9371954891426951331886) (lf 1532083) (lf 1532083)) (node (lf 5839167571) (lf 1022425977399590938) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 1153030366995988512) (lf 958515) (lf 958515))) (node (node (lf 1761431) (lf 1035941173053407310) (lf 1761431) (lf 1761431)) (node (lf 4094124077) (lf 1135009369000935482) (lf 4094124077) (lf 4094124077)) (node (lf 8389353549) (lf 1130512370738184252) (lf 8389353549) (lf 8389353549)) (node (lf 1139548161054703804) (lf 1153049060707205182) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 104464343285902) (lf 1135033558861054054) (lf 104464343285902) (lf 104464343285902)) (node (lf 125907840311491) (lf 1144027563506171982) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 8560009903114404757516) (lf 130307497435301) (lf 130307497435301)) (lf 3424565))) (node (node (node (lf 1155205) (lf 3187075) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307602444) (lf 1135039055815114796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232238784527) (lf 9298194966416557129828) (lf 52232238784527) (lf 52232238784527)) (node (lf 1957999) (lf 7674737328758622568468) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 1035926879268028468) (lf 1140973581) (lf 1140973581)) (node (lf 103915996995749) (lf 8265060178308352278580) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775721031) (lf 1044959918857977888) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 1153029267752779812) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 131948912214021) (lf 12416393365) (lf 12416393365)) (node (lf 68723570810925) (lf 9298194943326812946490) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690001999) (lf 124807723860036) (lf 53332690001999) (lf 53332690001999)) (lf 141304358904033)) (node (node (lf 12013887651) (lf 963865983540641836) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 9371981930616901648462) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071983720075411622) (lf 7674701295563557027852) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3178821))) (node (node (node (lf 598057) (lf 95666437472300) (lf 598057) (lf 598057)) (node (lf 105015105872015) (lf 9297996778346138517550) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074416623758) (lf 1022424877082640398) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040911055) (lf 720660609083113498) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674638256168252850316) (lf 1035930177937129530) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416508055) (lf 8265123228703135580212) (lf 12416508055) (lf 12416508055)) (node (lf 118761685827734) (lf 140754334023716) (lf 118761685827734) (lf 118761685827734)) (node (lf 8523800663) (lf 1153024870511509552) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214813709) (lf 1135024762768031830) (lf 2214813709) (lf 2214813709)) (node (lf 12819325103) (lf 1035940071327039564) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 140752723837016) (lf 53332689952801) (lf 53332689952801)) (lf 3227913)) (node (node (lf 10847144904496058220550) (lf 1026922976333217836) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047094345) (lf 1026943867054456916) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388489) (lf 1153024868229808142) (lf 132506789388489) (lf 132506789388489)) (lf 3490133))) (node (node (node (lf 1646761) (lf 125351036813317) (lf 1646761) (lf 1646761)) (node (lf 91882494582086001678942224) (lf 1008901980485746734) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178595529) (lf 1044959918052671508) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347177) (lf 6789194540624220913696) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83418980840614172431630340) (lf 1080976068271767557) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665770) (lf 8043699252721969889338) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008925627905540248) (lf 936845487771353136) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1024123) (lf 8560145037491505184828) (lf 1024123) (lf 1024123))) (node (node (lf 172045) (lf 1035951066443415557) (lf 172045) (lf 172045)) (node (lf 1441185969646010400) (lf 8412724216084984234060) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 827491) (lf 1153002877862707212) (lf 827491) (lf 827491)) (lf 3260709)) (node (node (lf 3288670245) (lf 1008919572671741996) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 9371927891819419615318) (lf 13893214411) (lf 13893214411)) (node (lf 1941731) (lf 6125039689778361270292) (lf 1941731) (lf 1941731)) (lf 3342687)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 3959775243) (lf 1135026961187029036) (lf 3959775243) (lf 3959775243)) (node (lf 114912724033677) (lf 9371981937213971415130) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 8560081965106489327636) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 1080959577006932014) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 9371981913024715604014) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 140752723329050) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 972865486751203360) (lf 811059) (lf 811059))) (node (node (lf 5972893719) (lf 1144027563976278094) (lf 5972893719) (lf 5972893719)) (node (lf 4094124085) (lf 8855401027962940342330) (lf 4094124085) (lf 4094124085)) (node (lf 8389402709) (lf 1044959920737026108) (lf 8389402709) (lf 8389402709)) (node (lf 14093884496544902398014) (lf 1153030369411907652) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 270353) (lf 1144040758250029158) (lf 270353) (lf 270353)) (node (lf 1026930679425286276) (lf 9298122896727891165262) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003056068993060733092) (lf 7674584201973245181964) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359035))) (node (node (node (lf 122887) (lf 3416479) (lf 122887) (lf 122887)) (node (lf 26941189316623) (lf 8043591159733843034158) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364581849158054887438) (lf 9298240003512342544486) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584210991) (lf 140747421237268) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436088337) (lf 1135006071204577332) (lf 5436088337) (lf 5436088337)) (node (lf 101716973625493) (lf 8043708256622689763380) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641470535) (lf 1022413883442593828) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566549) (lf 1153024869840420902) (lf 8389566549) (lf 8389566549))) (node (node (lf 14564139161) (lf 138547391594580) (lf 14564139161) (lf 14564139161)) (node (lf 138551150198964) (lf 927853679062138956) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364451415) (lf 1022431477910601798) (lf 69825364451415) (lf 69825364451415)) (lf 17248952545)) (node (node (lf 55528894341157) (lf 1144009971319816236) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 981902372551442516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498665) (lf 8560172032700990390284) (lf 57731273498665) (lf 57731273498665)) (lf 3260743))) (node (node (node (lf 1253511) (lf 112155286667269) (lf 1253511) (lf 1253511)) (node (lf 8781442908838841073806) (lf 8043699246124900122670) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 1022435872199081998) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040714415) (lf 1153018271965249562) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 1135009369739460666) (lf 10134659219) (lf 10134659219)) (node (lf 104465954128022) (lf 8855446060660679245876) (lf 104465954128022) (lf 104465954128022)) (node (lf 53332287348809) (lf 1022424878693253158) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443580601) (lf 1153030368069730352) (lf 16443580601) (lf 16443580601))) (node (node (lf 4093861909) (lf 1008926172224684122) (lf 4093861909) (lf 4093861909)) (node (lf 17114325167) (lf 8043744298613848326220) (lf 17114325167) (lf 17114325167)) (node (lf 53332287299617) (lf 140754334580840) (lf 53332287299617) (lf 53332287299617)) (lf 3162383)) (node (node (lf 127005338443943) (lf 927853678659469356) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270279) (lf 1144037459110920276) (lf 14564270279) (lf 14564270279)) (node (lf 16175145129) (lf 1153035863346249742) (lf 16175145129) (lf 16175145129)) (lf 3211609))) (node (node (node (lf 9597722763) (lf 131950321729580) (lf 9597722763) (lf 9597722763)) (node (lf 131953275027624) (lf 8043744282121173909550) (lf 131953275027624) (lf 131953275027624)) (node (lf 132505178579145) (lf 1022424877619511318) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314385) (lf 792721501656055840) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 98966046916740) (lf 1144026464464650316) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124557991190806554) (lf 9298077849736501100602) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 137453652033738) (lf 140749300326448) (lf 137453652033738) (lf 137453652033738)) (node (lf 2072827) (lf 891816086621175868) (lf 2072827) (lf 2072827))) (node (node (lf 10805797007) (lf 1135030260326170720) (lf 10805797007) (lf 10805797007)) (node (lf 13356277955) (lf 9371954907919625748556) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 6936669403027247153164) (lf 1859779) (lf 1859779)) (lf 3260711)) (node (node (lf 7046897705) (lf 117653516222508) (lf 7046897705) (lf 7046897705)) (node (lf 13893198019) (lf 9371954913417183887446) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 7010483405318030360596) (lf 1958115) (lf 1958115)) (lf 3391845))))) (node (node (node (node (node (lf 155659) (lf 3359079) (lf 155659) (lf 155659)) (node (lf 11879653541) (lf 131948912214060) (lf 11879653541) (lf 11879653541)) (node (lf 8043708269824413548682) (lf 9298239994716249522262) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859755) (lf 1153009475469443092) (lf 1859755) (lf 1859755))) (node (node (lf 11476787339) (lf 139646432804869) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 8265123225404600696878) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966728) (lf 1022405086678351898) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9445818464107210014896) (lf 7010609512704666730528) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1252047976952643590) (lf 963883579015348302) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 9224227824150620029098) (lf 9298086856935755857978) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510305365) (lf 1022425979412856888) (lf 6510305365) (lf 6510305365)) (node (lf 14020088513050675347516) (lf 972880879913992252) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10403111055) (lf 1080989263820882020) (lf 10403111055) (lf 10403111055)) (node (lf 14161633475) (lf 9372026965513663807564) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 6493974566855176880140) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457325))) (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 1135030259721961516) (lf 12550758539) (lf 12550758539)) (node (lf 1062962225558880396) (lf 9371972933313251541088) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177957) (lf 7674692292762348781588) (lf 16175177957) (lf 16175177957))) (node (node (lf 113811198713999) (lf 918833288956182580) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538661720085) (lf 8264979113515059462196) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973385285) (lf 1022420480244023328) (lf 5973385285) (lf 5973385285)) (node (lf 2007251) (lf 7231916400593078714404) (lf 2007251) (lf 2007251))) (node (node (lf 5972959257) (lf 119855693643860) (lf 5972959257) (lf 5972959257)) (node (lf 4094074925) (lf 9371927876426256826426) (lf 4094074925) (lf 4094074925)) (node (lf 8389304397) (lf 1022424880303865918) (lf 8389304397) (lf 8389304397)) (node (lf 140754603163838) (lf 972891875030270032) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 15100813457) (lf 1144052852743716988) (lf 15100813457) (lf 15100813457)) (node (lf 56630687948871) (lf 9371927887421373104206) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 7674638245168773726220) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522875))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 91277957943850287122169870) (lf 7527109347266800336942) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 1022401787203895308) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735087) (lf 1153024868766679062) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940559) (lf 102260219002885) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 1008905279020630068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 1022424878559035428) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072821) (lf 7010609521500759752752) (lf 2072821) (lf 2072821))) (node (node (lf 12550627475) (lf 981902375437156438) (lf 12550627475) (lf 12550627475)) (node (lf 4228341807) (lf 8855365009061525962828) (lf 4228341807) (lf 4228341807)) (node (lf 12913288357932669026382) (lf 1022435876628267088) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3449251)) (node (node (lf 810740302977712260) (lf 1135006070465789996) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416071) (lf 1144031961552699476) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404901) (lf 140746884366348) (lf 132506789404901) (lf 132506789404901)) (lf 3457359))) (node (node (node (lf 1384581) (lf 8926167084) (lf 1384581) (lf 1384581)) (node (lf 3288719405) (lf 927837186387722286) (lf 3288719405) (lf 3288719405)) (node (lf 62127843418129) (lf 1022413882368851988) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992464) (lf 1153025968546758682) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013723795) (lf 112159246417996) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423310975000) (lf 9298194940028278063156) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12691792317210304249880) (lf 1022418282294476848) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 15638143161) (lf 7010609525898806263864) (lf 15638143161) (lf 15638143161))) (node (node (lf 2214764557) (lf 1080983766262743130) (lf 2214764557) (lf 2214764557)) (node (lf 4228325409) (lf 9371909871923351961676) (lf 4228325409) (lf 4228325409)) (node (lf 141302345375905) (lf 6493920523659648335884) (lf 141302345375905) (lf 141302345375905)) (lf 3195157)) (node (node (lf 15503581351) (lf 1026932871938015276) (lf 15503581351) (lf 15503581351)) (node (lf 14564335817) (lf 1135039055815114836) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 6789095454835348815892) (lf 909411) (lf 909411)) (lf 3440987)))) (node (node (node (node (lf 548883) (lf 3309929) (lf 548883) (lf 548883)) (node (lf 15637815465) (lf 1008923970718318636) (lf 15637815465) (lf 15637815465)) (node (lf 5436448837) (lf 8486511200076538052698) (lf 5436448837) (lf 5436448837)) (node (lf 9224444023323630321834) (lf 6789194534027151147028) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7453250302387237781643) (lf 918829990421299246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550840499) (lf 8486511175887282241582) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906933904) (lf 1022420479841370138) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9445818463007429755056) (lf 1153024869437767712) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1237139) (lf 1008919575289135182) (lf 1237139) (lf 1237139)) (node (lf 9224227823600260169882) (lf 1026922976333430842) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6107603021) (lf 140752723574840) (lf 6107603021) (lf 6107603021)) (node (lf 9445872513900345131196) (lf 1153049060572987452) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 87971266216078) (lf 1144039658738401380) (lf 87971266216078) (lf 87971266216078)) (node (lf 97926090784102505085681668) (lf 1008919572671791182) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644037) (lf 7231844329804901122060) (lf 134705812644037) (lf 134705812644037)) (lf 3457327))) (node (node (node (lf 172037) (lf 3539315) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651620) (lf 1080990361923141676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523139599) (lf 9298240000213807661152) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906676941) (lf 855765299369590804) (lf 15906676941) (lf 15906676941))) (node (node (lf 13892968591) (lf 981883683739484212) (lf 13892968591) (lf 13892968591)) (node (lf 93091568025196665124454420) (lf 918833285667848244) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974708232082422267924) (lf 1022431475360464928) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056371) (lf 1153024869706203172) (lf 2056371) (lf 2056371))) (node (node (lf 12416393367) (lf 125353251864660) (lf 12416393367) (lf 12416393367)) (node (lf 8389107757) (lf 9371954898024021098554) (lf 8389107757) (lf 8389107757)) (node (lf 53332690034775) (lf 1022425980218163268) (lf 53332690034775) (lf 53332690034775)) (lf 141304359002337)) (node (node (lf 11476967587) (lf 918829986595848236) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 9298167932724164952142) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071984270166999238) (lf 7674692288364302270476) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3473729))) (node (node (node (lf 335889) (lf 3506559) (lf 335889) (lf 335889)) (node (lf 97318524477583) (lf 8043618181331607306286) (lf 97318524477583) (lf 97318524477583)) (node (lf 936862535504150670) (lf 1022431474018287628) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175194319) (lf 6936696432321592819738) (lf 16175194319) (lf 16175194319))) (node (node (lf 11879587985) (lf 963872583899070522) (lf 11879587985) (lf 11879587985)) (node (lf 12819308723) (lf 1144013269855010868) (lf 12819308723) (lf 12819308723)) (node (lf 118761685926086) (lf 1022435873675477028) (lf 118761685926086) (lf 118761685926086)) (node (lf 16980549813) (lf 7969840213335401267248) (lf 16980549813) (lf 16980549813))) (node (node (lf 14698373275) (lf 1035945570965700694) (lf 14698373275) (lf 14698373275)) (node (lf 12819325103) (lf 981896874993287244) (lf 12819325103) (lf 12819325103)) (node (lf 6510338081) (lf 140754334384208) (lf 6510338081) (lf 6510338081)) (lf 3383707)) (node (node (lf 1026919682362613892) (lf 102260219002924) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5973286981) (lf 1080983764853276756) (lf 5973286981) (lf 5973286981)) (node (lf 15638257865) (lf 6936768483318561112078) (lf 15638257865) (lf 15638257865)) (lf 3260753))) (node (node (node (lf 1646737) (lf 119852807585797) (lf 1646737) (lf 1646737)) (node (lf 7583703085) (lf 9371873826633658515502) (lf 7583703085) (lf 7583703085)) (node (lf 132505178595533) (lf 936830092997951508) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363561) (lf 6936714450018637217824) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7748434236364146507923) (lf 1026932871938015237) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 7600977394952135344186) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 1022424879364341808) (lf 14564384921) (lf 14564384921)) (node (lf 134155989614776) (lf 7231979464182001549372) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 270349) (lf 1144034161046044762) (lf 270349) (lf 270349)) (node (lf 4094042145) (lf 8855419052257054507084) (lf 4094042145) (lf 4094042145)) (node (lf 140752589553824) (lf 7674512144379207122956) (lf 140752589553824) (lf 140752589553824)) (lf 3293463)) (node (node (lf 3288670247) (lf 113255335444524) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 8486484176279750525014) (lf 5302231115) (lf 5302231115)) (node (lf 614443) (lf 8559982885914686996500) (lf 614443) (lf 614443)) (lf 3244383)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 3959791659) (lf 1144031961552699436) (lf 3959791659) (lf 3959791659)) (node (lf 100344827885064449117683724) (lf 9298185953719744233562) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194637) (lf 7305703368091958116372) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 963865986829303854) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466531) (lf 9371972905825460846638) (lf 1466531) (lf 1466531)) (node (lf 6107603027) (lf 1022431474957811738) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 7969930276531855818784) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 1080977169192976462) (lf 1677910037) (lf 1677910037)) (node (lf 499771) (lf 1144016568389894202) (lf 499771) (lf 499771)) (node (lf 745549) (lf 1022431477239513148) (lf 745549) (lf 745549)) (node (lf 2089087) (lf 7674737355146901635140) (lf 2089087) (lf 2089087))) (node (node (lf 104463940632718) (lf 1135033558995271782) (lf 104463940632718) (lf 104463940632718)) (node (lf 125907840344261) (lf 8043744299713359953998) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229124) (lf 1153009474932572172) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473717))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 1144046255204073516) (lf 1433647) (lf 1433647)) (node (lf 52232104534031) (lf 9371981942711529554020) (lf 52232104534031) (lf 52232104534031)) (node (lf 7584211047) (lf 8560181044298291658772) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473615) (lf 1080962875541815348) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995733) (lf 8855355988668131672116) (lf 103915996995733) (lf 103915996995733)) (node (lf 65427317923927) (lf 140752723378208) (lf 65427317923927) (lf 65427317923927)) (node (lf 1126034062429536434) (lf 1153030367264423972) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 14563877013) (lf 131950321729620) (lf 14563877013) (lf 14563877013)) (node (lf 8389107757) (lf 9298239979323086733370) (lf 8389107757) (lf 8389107757)) (node (lf 69825498701911) (lf 1044959921273897028) (lf 69825498701911) (lf 69825498701911)) (lf 17249050865)) (node (node (lf 8338730055520019054755) (lf 981880382318559276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 9298239990318203011150) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 1153025967607234572) (lf 1908841) (lf 1908841)) (lf 3195205))) (node (node (node (lf 79791760605869320014184452) (lf 98964972404780) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131404458746023) (lf 7600977388355065577518) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071970524325265550) (lf 1022425976594284558) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911023) (lf 8560009910810986151962) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 1080966174076698682) (lf 1204243) (lf 1204243)) (node (lf 12819259543) (lf 9298140896832749518900) (lf 12819259543) (lf 12819259543)) (node (lf 118211594469526) (lf 1022413883576811558) (lf 118211594469526) (lf 118211594469526)) (node (lf 7986798679) (lf 1153025970023153712) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093911067) (lf 1135024762902249558) (lf 4093911067) (lf 4093911067)) (node (lf 140200551866543) (lf 1080976068271833164) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510288977) (lf 127558583386206) (lf 6510288977) (lf 6510288977)) (lf 3260681)) (node (node (lf 11342766243) (lf 1080966172666970156) (lf 11342766243) (lf 11342766243)) (node (lf 7047159881) (lf 1035951066443415636) (lf 7047159881) (lf 7047159881)) (node (lf 15638241481) (lf 7305793436785970806798) (lf 15638241481) (lf 15638241481)) (lf 3424599))) (node (node (node (lf 7379454317793767374980) (lf 125353251864620) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030849705) (lf 1080959575597416494) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353743) (lf 140752723279892) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856721) (lf 6936768493214165762080) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 810731505810817156) (lf 1080976069681348684) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665754) (lf 8265060181606887161914) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 1022435874480783408) (lf 1794139) (lf 1794139)) (node (lf 1040507) (lf 1153025970828460092) (lf 1040507) (lf 1040507))) (node (node (lf 499733) (lf 1035951068658057312) (lf 499733) (lf 499733)) (node (lf 1441185969645944864) (lf 8486511192379956658252) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 843875) (lf 5903633720499123699724) (lf 843875) (lf 843875)) (lf 3309861)) (node (node (lf 3825541157) (lf 1080977167783411756) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 8486511197877514797142) (lf 13758980291) (lf 13758980291)) (node (lf 2056429) (lf 6493974571253223391252) (lf 2056429) (lf 2056429)) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 1144034160575987756) (lf 11745452195) (lf 11745452195)) (node (lf 1062963875027697860) (lf 9298239996915272777818) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7315693613) (lf 1153018271562596372) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961448974183116652550) (lf 1135002771930857477) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 9298239972726016966702) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1022407286104293408) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 1153040262600785952) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 1144027564110495822) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860085) (lf 9298122885732774887482) (lf 68723570860085) (lf 68723570860085)) (node (lf 794709) (lf 1130531062436134972) (lf 794709) (lf 794709)) (node (lf 14093884496544365527102) (lf 936856480941473860) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 794657) (lf 1135039055815114757) (lf 794657) (lf 794657)) (node (lf 1026932878448541828) (lf 9371909873022863589454) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074083391570215076) (lf 1153011673955860492) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391803))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 34637904994319) (lf 8264952088618760306734) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 9372026979807314968678) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735143) (lf 1153049057888632852) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436219409) (lf 1144013270325116980) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025317) (lf 8265069185507607035956) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641372183) (lf 1022418281489170468) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 1153035864956862502) (lf 8389566517) (lf 8389566517))) (node (node (lf 7969822190145161576596) (lf 139646433132549) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138551150198964) (lf 7896134317226884448332) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364451407) (lf 1022435875957178438) (lf 69825364451407) (lf 69825364451407)) (lf 1157564759124345056)) (node (node (lf 88253503491431971867082756) (lf 837768490630152236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489772093574) (lf 1008923970718318676) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243913) (lf 1153029266142167052) (lf 62129454243913) (lf 62129454243913)) (lf 3342663))) (node (node (node (lf 1384583) (lf 112159112134700) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651726) (lf 8265060175009817395246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434569) (lf 124804099981326) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762097385646) (lf 7010609509406131847194) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10403094675) (lf 1144016568860000314) (lf 10403094675) (lf 10403094675)) (node (lf 101167016493206) (lf 9298167918430513791028) (lf 101167016493206) (lf 101167016493206)) (node (lf 53332287348761) (lf 936839988602601510) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443449529) (lf 1153035865627951152) (lf 16443449529) (lf 16443449529))) (node (node (lf 221205) (lf 1008926172358901850) (lf 221205) (lf 221205)) (node (lf 2089151) (lf 8265105227498765598796) (lf 2089151) (lf 2089151)) (node (lf 12986944728738332016672) (lf 5903597691702104670220) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3211535)) (node (node (lf 15503532199) (lf 112155823800364) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 1080989262411497556) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 5903633724897170210836) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277145))) (node (node (node (lf 10403029131) (lf 131950455947308) (lf 10403029131) (lf 10403029131)) (node (lf 1080961229026295952) (lf 8265105211006091182126) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132506252353741) (lf 1022425977131155478) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419314353) (lf 1153018272367902752) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 98966248267908) (lf 1144026464598868044) (lf 98966248267908) (lf 98966248267908)) (node (lf 105016045559979) (lf 9371864826031473524794) (lf 105016045559979) (lf 105016045559979)) (node (lf 137453652033690) (lf 140752723509296) (lf 137453652033690) (lf 137453652033690)) (node (lf 2089211) (lf 1153030368875036732) (lf 2089211) (lf 2089211))) (node (node (lf 12819112091) (lf 1135030260460388448) (lf 12819112091) (lf 12819112091)) (node (lf 13624713411) (lf 9371972922318135263308) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 7674539165976971395084) (lf 1859747) (lf 1859747)) (lf 3309863)) (node (node (lf 11342766245) (lf 119852807913516) (lf 11342766245) (lf 11342766245)) (node (lf 14698537163) (lf 8855464093750886432854) (lf 14698537163) (lf 14698537163)) (node (lf 2056431) (lf 7231844334202947633172) (lf 2056431) (lf 2056431)) (lf 3424613))))) (node (node (node (node (node (lf 286731) (lf 3408231) (lf 286731) (lf 286731)) (node (lf 12416524453) (lf 138546787287084) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 9372026971011221946454) (lf 1679437) (lf 1679437)) (node (lf 2056395) (lf 6493992585651732906004) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 139646903238700) (lf 13624270987) (lf 13624270987)) (node (lf 3959857203) (lf 8855419035764380090414) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 1130491477735243802) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8892402629997261095088) (lf 7674692299359418548256) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118207768879251) (lf 981897977390645326) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150620029082) (lf 963872580610719802) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510305357) (lf 936849884207251512) (lf 6510305357) (lf 6510305357)) (node (lf 141304224719037) (lf 1153040264479834172) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12819062935) (lf 1135032458745249797) (lf 12819062935) (lf 12819062935)) (node (lf 8338874188302428700867) (lf 9372081008709192351820) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598382910851810972958756) (lf 6789122472035066576908) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3522861))) (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 1144037459110920236) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027648652) (lf 8855473106447699329120) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980517101) (lf 7969840197942238478356) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745222795) (lf 927840488210939956) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 8412553066105004310580) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385237) (lf 1130506871300915232) (lf 5973385237) (lf 5973385237)) (node (lf 2007219) (lf 7674638258362913259556) (lf 2007219) (lf 2007219))) (node (node (lf 5973155865) (lf 119855827861588) (lf 5973155865) (lf 5973155865)) (node (lf 499765) (lf 8486511182484352008250) (lf 499765) (lf 499765)) (node (lf 696397) (lf 936853182742134846) (lf 696397) (lf 696397)) (node (lf 1153061709118554302) (lf 140751984640088) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 123156108083344) (lf 1144052852273938439) (lf 123156108083344) (lf 123156108083344)) (node (lf 98530627489893313900199942) (lf 8412724217184495861838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 1153018271025725452) (lf 131407277777095) (lf 131407277777095)) (lf 3350935))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 91277957943850287122137102) (lf 7600896323561772761134) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967695) (lf 1022405085738827788) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449731119) (lf 1153035863883120662) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715085) (lf 102263507550266) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759956) (lf 1026919677798547508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 1022425978070679588) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007269) (lf 7231970450385677025328) (lf 2007269) (lf 2007269))) (node (node (lf 14698111123) (lf 981902375571374166) (lf 14698111123) (lf 14698111123)) (node (lf 8523341883) (lf 9298086866831360507980) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 124808529166416) (lf 1843297) (lf 1843297)) (lf 3482023)) (node (node (lf 1026913085091496068) (lf 1144013269854748716) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286983) (lf 1008926169741606996) (lf 5973286983) (lf 5973286983)) (node (lf 15638257893) (lf 1153049057351761932) (lf 15638257893) (lf 15638257893)) (lf 3490127))) (node (node (node (lf 1646725) (lf 5637505031) (lf 1646725) (lf 1646725)) (node (lf 62125695688749) (lf 8043708253324154880046) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553310987325458780586000) (lf 1022418280415428628) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992432) (lf 1153030366593335322) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161207443) (lf 963882479369502796) (lf 14161207443) (lf 14161207443)) (node (lf 1515701) (lf 9298239976024551850036) (lf 1515701) (lf 1515701)) (node (lf 123709622509769) (lf 846773493613166640) (lf 123709622509769) (lf 123709622509769)) (node (lf 140753864818904) (lf 1153024871048380472) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 4093911061) (lf 1135026961187028997) (lf 4093911061) (lf 4093911061)) (node (lf 4228259873) (lf 8265123241897275113548) (lf 4228259873) (lf 4228259873)) (node (lf 140752589619408) (lf 6789068428839538032652) (lf 140752589619408) (lf 140752589619408)) (lf 3162391)) (node (node (lf 8486285992611741450374) (lf 1080976068271767596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 1144046255204073556) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 6936669407425293664276) (lf 909387) (lf 909387)) (lf 3473755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 1035945568885194796) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 8855446081551400173658) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 6936768486617095995412) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 927837189676056622) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 8855446057362144362542) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609772716176) (lf 1130506870898262042) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974965) (lf 1153025968949411872) (lf 974965) (lf 974965))) (node (node (lf 14429642899) (lf 1026933973664432206) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 1035930175722389562) (lf 1548349) (lf 1548349)) (node (lf 8389353557) (lf 140754334187576) (lf 8389353557) (lf 8389353557)) (node (lf 1153060609606975676) (lf 1153029269497610302) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 104464343318678) (lf 1080990363332509798) (lf 104464343318678) (lf 104464343318678)) (node (lf 97926681079912863791333380) (lf 1080977167783460942) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 7674566187574735667212) (lf 134705812644005) (lf 134705812644005)) (lf 3309873))) (node (node (node (lf 303109) (lf 3252619) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651596) (lf 1135033558256893996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232238784583) (lf 9372026976508780085344) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484301) (lf 1153025968144105492) (lf 16980484301) (lf 16980484301))) (node (node (lf 7600842263877932630150) (lf 1008905281503756340) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025198314593222676) (lf 7896125296833490157620) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 1022435873407041568) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 1153025969217847332) (lf 1859795) (lf 1859795))) (node (node (lf 14563877015) (lf 126450682986501) (lf 14563877015) (lf 14563877015)) (node (lf 1024061) (lf 9298185936127558189114) (lf 1024061) (lf 1024061)) (node (lf 53332690034767) (lf 1022431477776384068) (lf 53332690034767) (lf 53332690034767)) (lf 17249067249)) (node (node (lf 12013838499) (lf 927837185984806956) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 9371954909019137376334) (lf 118211393151171) (lf 118211393151171)) (node (lf 1071984270166999206) (lf 846753702068322316) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3522881))) (node (node (node (lf 335897) (lf 3539327) (lf 335897) (lf 335897)) (node (lf 105015240155279) (lf 8264979110216524578862) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781587041621250719886) (lf 1022398488803180558) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194287) (lf 7010483408616565243930) (lf 16175194287) (lf 16175194287))) (node (node (lf 14027071633) (lf 1008908580172857402) (lf 14027071633) (lf 14027071633)) (node (lf 12819308711) (lf 8043744285419708792884) (lf 12819308711) (lf 12819308711)) (node (lf 118761685926038) (lf 1044959919126413348) (lf 118761685926038) (lf 118761685926038)) (node (lf 16443547829) (lf 846773493277622320) (lf 16443547829) (lf 16443547829))) (node (node (lf 981886983751221386) (lf 1035945571099918422) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564859) (lf 1008918473160163404) (lf 1564859) (lf 1564859)) (node (lf 53332690018385) (lf 124809066037336) (lf 53332690018385) (lf 53332690018385)) (lf 3178761)) (node (node (lf 1368103) (lf 981886979388424236) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 1135026961187029076) (lf 7047028805) (lf 7047028805)) (node (lf 15638257833) (lf 1153018271159943182) (lf 15638257833) (lf 15638257833)) (lf 3342673))) (node (node (node (lf 1384601) (lf 119855693643820) (lf 1384601) (lf 1384601)) (node (lf 7583703081) (lf 963865983540953134) (lf 7583703081) (lf 7583703081)) (node (lf 114912858316945) (lf 1022435872601735188) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192074449) (lf 738678306127511584) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 1026932874152804428) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 918836584202731578) (lf 12416622745) (lf 12416622745)) (node (lf 15101272265) (lf 1022425978875985968) (lf 15101272265) (lf 15101272265)) (node (lf 140753059381432) (lf 7674701321951836094524) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 499745) (lf 1144034161180262490) (lf 499745) (lf 499745)) (node (lf 3825606689) (lf 9298140910026889052236) (lf 3825606689) (lf 3825606689)) (node (lf 1153045214162190496) (lf 666609716973174796) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3326231)) (node (node (lf 3825541159) (lf 963883575726948396) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 8855419057754612645974) (lf 6107537483) (lf 6107537483)) (node (lf 109412288176133264657432618) (lf 1153006176934510612) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 3506539) (lf 1597573) (lf 1597573)) (node (lf 3959808043) (lf 1008926169741606956) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082885) (lf 9371972930014716657754) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194605) (lf 7674638249566820237332) (lf 7584194605) (lf 7584194605))) (node (node (lf 112159649513604) (lf 1008901982968873006) (lf 112159649513604) (lf 112159649513604)) (node (lf 1466515) (lf 8855473078959908634670) (lf 1466515) (lf 1466515)) (node (lf 6107619411) (lf 1022435873004388378) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 936836689732173856) (lf 974931) (lf 974931))) (node (node (lf 2214797335) (lf 1135020364117164037) (lf 2214797335) (lf 2214797335)) (node (lf 8389107771) (lf 8043744288718243676218) (lf 8389107771) (lf 8389107771)) (node (lf 1024091) (lf 1022435875286089788) (lf 1024091) (lf 1024091)) (node (lf 14093884496544902529118) (lf 891820484667686980) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1318945) (lf 1144040758115811430) (lf 1318945) (lf 1318945)) (node (lf 918844288368394372) (lf 8265105228598277226574) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229092) (lf 6493992581253686394892) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178809))) (node (node (node (lf 1351813) (lf 3375485) (lf 1351813) (lf 1351813)) (node (lf 26941189349415) (lf 1144052852273938476) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104501263) (lf 9372026978707803340900) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523751535) (lf 1153030366190682132) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957263) (lf 1135006070465789957) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447589) (lf 9298077846437966217268) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775720983) (lf 140754333990944) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007157) (lf 6936768496512700645414) (lf 2007157) (lf 2007157))) (node (node (lf 12416458905) (lf 131950455947348) (lf 12416458905) (lf 12416458905)) (node (lf 139100906021045) (lf 9372026955618059157562) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701903) (lf 140752723673156) (lf 69825498701903) (lf 69825498701903)) (lf 17249050849)) (node (node (lf 1351717) (lf 1008901980485435436) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 9372026966613175435342) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243941) (lf 7305793435686459179020) (lf 62129454243941) (lf 62129454243941)) (lf 3260741))) (node (node (node (lf 1106053) (lf 102263507337260) (lf 1106053) (lf 1106053)) (node (lf 7010555477762724118670) (lf 918829987132964910) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 936826794463068174) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 1153009475872096282) (lf 17114718415) (lf 17114718415))) (node (node (lf 1543675923) (lf 1135009369000722437) (lf 1543675923) (lf 1543675923)) (node (lf 12819161239) (lf 9371927873127721943092) (lf 12819161239) (lf 12819161239)) (node (lf 1777753) (lf 1022418281623388198) (lf 1777753) (lf 1777753)) (node (lf 17248985305) (lf 7674728336952530599984) (lf 17248985305) (lf 17248985305))) (node (node (lf 270363) (lf 1144031962022789206) (lf 270363) (lf 270363)) (node (lf 17114325179) (lf 1135019264605585484) (lf 17114325179) (lf 17114325179)) (node (lf 6510288929) (lf 17181925470) (lf 6510288929) (lf 6510288929)) (lf 3293449)) (node (node (lf 127004935774371) (lf 1135009369000722476) (lf 127004935774371) (lf 127004935774371)) (node (lf 13490512069) (lf 1080987063388209236) (lf 13490512069) (lf 13490512069)) (node (lf 15638241449) (lf 7674728318260832927758) (lf 15638241449) (lf 15638241449)) (lf 3490135))) (node (node (node (lf 1006739467) (lf 126452763508780) (lf 1006739467) (lf 1006739467)) (node (lf 132503030849681) (lf 1135002771931168814) (lf 132503030849681) (lf 132503030849681)) (node (lf 123709085573265) (lf 1022401787874983958) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057856689) (lf 7010555469509138186272) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 83572884127876) (lf 1135019264605519877) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550600218) (lf 8486421110491804434490) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376087579) (lf 124806381682736) (lf 6376087579) (lf 6376087579)) (node (lf 1007707) (lf 7969876248729490063420) (lf 1007707) (lf 1007707))) (node (node (lf 499725) (lf 1080987064797626464) (lf 499725) (lf 499725)) (node (lf 1441184869865881632) (lf 8855446073854818779212) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1876195) (lf 5903651734897633214476) (lf 1876195) (lf 1876195)) (lf 3162407)) (node (node (lf 7046766629) (lf 1135020364117164076) (lf 7046766629) (lf 7046766629)) (node (lf 14698520779) (lf 8855446079352376918102) (lf 14698520779) (lf 14698520779)) (node (lf 1941707) (lf 6789122476433113088020) (lf 1941707) (lf 1941707)) (lf 3514795)))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 1026943867054456876) (lf 12550791339) (lf 12550791339)) (node (lf 936861435992506508) (lf 9372026973210245202010) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389501005) (lf 7010591491709087449108) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961593089371192508422) (lf 1135002772535476270) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538930286629) (lf 9372026949020989390894) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569923) (lf 1022408385615937568) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 140748226543648) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410069) (lf 117653516222469) (lf 3825410069) (lf 3825410069)) (node (lf 4094124077) (lf 8265123232001670463546) (lf 4094124077) (lf 4094124077)) (node (lf 8389402701) (lf 140750105632828) (lf 8389402701) (lf 8389402701)) (node (lf 115457101795695841518534718) (lf 8560226106682844512324) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6509830169) (lf 1135039056419192944) (lf 6509830169) (lf 6509830169)) (node (lf 1026932878649892996) (lf 8265123242996786741326) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273252903) (lf 7674593209172499939340) (lf 57731273252903) (lf 57731273252903)) (lf 3440955))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 34637770711055) (lf 8855247898978539700270) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644899552838074382) (lf 9372081023002843512934) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 6789122477532624715798) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956877) (lf 1144013270459334708) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 8855364995867386429492) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 1022420480512458788) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564565) (lf 6936804530807277813808) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 139646903238740) (lf 1269787) (lf 1269787)) (node (lf 16912982202) (lf 8043708269816829296716) (lf 16912982202) (lf 16912982202)) (node (lf 69825364418639) (lf 124807858077766) (lf 69825364418639) (lf 69825364418639)) (lf 3187075)) (node (node (lf 88255274414891845003001860) (lf 918833285130780716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489704943750) (lf 1035945568885194836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243881) (lf 7674737324360576057356) (lf 62129454243881) (lf 62129454243881)) (lf 3440973))) (node (node (node (lf 1646727) (lf 113258623778860) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715618958) (lf 8855355985369596788782) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192783) (lf 1022401787740766228) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 7674692296060883664922) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 927853682350473292) (lf 12013707411) (lf 12013707411)) (node (lf 104465954029718) (lf 9371954894725486215220) (lf 104465954029718) (lf 104465954029718)) (node (lf 103971162662587912732344344) (lf 1044959919260631078) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17248887001) (lf 972874282844225584) (lf 17248887001) (lf 17248887001))) (node (node (lf 4093861901) (lf 1026940570734198874) (lf 4093861901) (lf 4093861901)) (node (lf 4228358201) (lf 8486466156383682871372) (lf 4228358201) (lf 4228358201)) (node (lf 141302345441489) (lf 7674485122781442850828) (lf 141302345441489) (lf 141302345441489)) (lf 3244303)) (node (node (lf 11745419427) (lf 963882476215304236) (lf 11745419427) (lf 11745419427)) (node (lf 14027399365) (lf 1144039658134208596) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 6789077440436839301140) (lf 909421) (lf 909421)) (lf 3342681))) (node (node (node (lf 11476770955) (lf 138546786959365) (lf 11476770955) (lf 11476770955)) (node (lf 131953275027600) (lf 8486466139891008454702) (lf 131953275027600) (lf 131953275027600)) (node (lf 132505178579089) (lf 1022431474689376278) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 6936804522011184791584) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237015) (lf 113255335444485) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 927843783457488954) (lf 105016045559963) (lf 105016045559963)) (node (lf 137453651968154) (lf 140754334122032) (lf 137453651968154) (lf 137453651968154)) (node (lf 2056411) (lf 7969930291925018607676) (lf 2056411) (lf 2056411))) (node (node (lf 10805764239) (lf 1144037459580928096) (lf 10805764239) (lf 10805764239)) (node (lf 14161584323) (lf 9298194953222417596492) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 693631314737446924) (lf 1876069) (lf 1876069)) (lf 3375405)) (node (node (lf 11879653543) (lf 123151745450028) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 9298185951520720978006) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 7674566191972782178324) (lf 1958091) (lf 1958091)) (lf 3457381))))) (node (node (node (node (node (lf 548875) (lf 3424615) (lf 548875) (lf 548875)) (node (lf 15637749925) (lf 139646433132588) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921869) (lf 9372081014206750490710) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056363) (lf 6936714443421567451156) (lf 2056363) (lf 2056363))) (node (node (lf 11476885643) (lf 810743599364210734) (lf 11476885643) (lf 11476885643)) (node (lf 3959840787) (lf 9298140893534214635566) (lf 3959840787) (lf 3959840787)) (node (lf 8855378520966094717072) (lf 1022413882771505178) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445818464107209818288) (lf 7969840204539308245024) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1253527) (lf 981897977524863054) (lf 1253527) (lf 1253527)) (node (lf 9224227824150619963546) (lf 981886979388637242) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389402715) (lf 1022431476971077688) (lf 8389402715) (lf 8389402715)) (node (lf 141304224653501) (lf 1044938474623057980) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12819062927) (lf 1135032459349426276) (lf 12819062927) (lf 12819062927)) (node (lf 1613893) (lf 963883575726997582) (lf 1613893) (lf 1613893)) (node (lf 107598678058756990325784612) (lf 6936696424625011425292) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3359023))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 1135032458745249836) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 9298194964217533874272) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 846758100114833428) (lf 16175177933) (lf 16175177933))) (node (node (lf 13892706443) (lf 98964972666932) (lf 13892706443) (lf 13892706443)) (node (lf 93091568025198314593337380) (lf 9297996781644673400884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 1022424878290599968) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 1153018272636338212) (lf 2056419) (lf 2056419))) (node (node (lf 10268893333) (lf 123154228576340) (lf 10268893333) (lf 10268893333)) (node (lf 8389107765) (lf 8855446063959214129210) (lf 8389107765) (lf 8389107765)) (node (lf 1024085) (lf 1044959920871243838) (lf 1024085) (lf 1024085)) (lf 140204511707326)) (node (node (lf 2617548835) (lf 1144052852877934716) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 8486511193479468286030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 7674674273965792755724) (lf 128108608413863) (lf 128108608413863)) (lf 3375425))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (node (lf 97318524510351) (lf 837765193840148526) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 1022420478901846028) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 6493974574551758274586) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456909) (lf 102263641767994) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 1080962874132299828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 936838889090973732) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007221) (lf 7305757426680649449520) (lf 2007221) (lf 2007221))) (node (node (lf 12550627467) (lf 1008923973335646294) (lf 12550627467) (lf 12550627467)) (node (lf 8523341871) (lf 9371873843126332932172) (lf 8523341871) (lf 8523341871)) (node (lf 6510338137) (lf 1044959922079203408) (lf 6510338137) (lf 6510338137)) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 918836583665713196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 1026940568519524436) (lf 7047028807) (lf 7047028807)) (node (lf 128108608659625) (lf 5903624714399380570126) (lf 128108608659625) (lf 128108608659625)) (lf 3178833))) (node (node (node (lf 1253521) (lf 117653515894789) (lf 1253521) (lf 1253521)) (node (lf 7583703087) (lf 8265069182209072152622) (lf 7583703087) (lf 7583703087)) (node (lf 101553901350691461164236816) (lf 1022420479438716948) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510795824) (lf 140747823890458) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013756563) (lf 981896877879017548) (lf 12013756563) (lf 12013756563)) (node (lf 1515689) (lf 9372026952319524274228) (lf 1515689) (lf 1515689)) (node (lf 15101272279) (lf 1022420481317765168) (lf 15101272279) (lf 15101272279)) (node (lf 140753864818872) (lf 1153025970560024632) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 270357) (lf 1135026961791287386) (lf 270357) (lf 270357)) (node (lf 4094107697) (lf 8412697194487219961932) (lf 4094107697) (lf 4094107697)) (node (lf 123709555343520) (lf 6936642381429482881036) (lf 123709555343520) (lf 123709555343520)) (lf 3227927)) (node (node (lf 1384489) (lf 1135019264605519916) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 1144052852273938516) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 7674539170375017906196) (lf 909355) (lf 909355)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1080981565829988396) (lf 1400875) (lf 1400875)) (node (lf 5436448781) (lf 9298167939321234718810) (lf 5436448781) (lf 5436448781)) (node (lf 7584194661) (lf 7010555462912068419604) (lf 7584194661) (lf 7584194661))) (node (node (lf 5167751181) (lf 95663149137925) (lf 5167751181) (lf 5167751181)) (node (lf 12148170899) (lf 9298167915131978907694) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1022424877887946778) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 7674728328156437577760) (lf 958547) (lf 958547))) (node (node (lf 14429642899) (lf 1035941172919189582) (lf 14429642899) (lf 14429642899)) (node (lf 4094124085) (lf 1080966172667183162) (lf 4094124085) (lf 4094124085)) (node (lf 745557) (lf 1022424880169648188) (lf 745557) (lf 745557)) (node (lf 1153060609606910140) (lf 140750239809598) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 104464343318670) (lf 1135033558256893957) (lf 104464343318670) (lf 104464343318670)) (node (lf 97926681115941660810297348) (lf 1135020364117213262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474179749) (lf 720652912501719052) (lf 128108474179749) (lf 128108474179749)) (lf 3375413))) (node (node (node (lf 565253) (lf 3449251) (lf 565253) (lf 565253)) (node (lf 90673421238057828838834188) (lf 1144040757645852716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 9372081019704308629600) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135039063399366860) (lf 7674728321559367811092) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1187857) (lf 1026919680013271092) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 8043699249423435006004) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721043) (lf 124805307940896) (lf 52232775721043) (lf 52232775721043)) (node (lf 1859763) (lf 7674728330355460833316) (lf 1859763) (lf 1859763))) (node (node (lf 10805780629) (lf 126452763508820) (lf 10805780629) (lf 10805780629)) (node (lf 4094074925) (lf 9371972912422530613306) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701915) (lf 1022435875822960708) (lf 69825498701915) (lf 69825498701915)) (lf 17249067233)) (node (node (lf 11476983971) (lf 95663149137964) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 9371972923417646891086) (lf 127007486173379) (lf 127007486173379)) (node (lf 1044962122311188646) (lf 1153024868095590412) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3547567))) (node (node (node (lf 598041) (lf 138547525812229) (lf 598041) (lf 598041)) (node (lf 131403519221903) (lf 8855274920576303972398) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416656526) (lf 1022405085873045518) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17114718439) (lf 7674566195271317061658) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027202705) (lf 1026922978548154426) (lf 14027202705) (lf 14027202705)) (node (lf 12819308695) (lf 9298122882434240004148) (lf 12819308695) (lf 12819308695)) (node (lf 972895731106496662) (lf 140752723410980) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523800679) (lf 8560136023695180660784) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214813717) (lf 1135024762163740677) (lf 2214813717) (lf 2214813717)) (node (lf 17114325179) (lf 1026932871938080844) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018337) (lf 1044959922616074328) (lf 53332690018337) (lf 53332690018337)) (lf 3211529)) (node (node (lf 10846892702916925472774) (lf 1008908577555300396) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973352521) (lf 1144034160575987796) (lf 5973352521) (lf 5973352521)) (node (lf 16175145189) (lf 7674692289463813898254) (lf 16175145189) (lf 16175145189)) (lf 3424597))) (node (node (node (lf 1646745) (lf 123154228576300) (lf 1646745) (lf 1646745)) (node (lf 7583703057) (lf 981880382318870574) (lf 7583703057) (lf 7583703057)) (node (lf 123709085573321) (lf 124804502634516) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363537) (lf 1153011675298037792) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5704687637) (lf 1035940071326973957) (lf 5704687637) (lf 5704687637)) (node (lf 1531963) (lf 7896125300132025040954) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 936845486160740400) (lf 15101272217) (lf 15101272217)) (node (lf 2056315) (lf 855787289602146364) (lf 2056315) (lf 2056315))) (node (node (lf 4093812749) (lf 1026943869269082208) (lf 4093812749) (lf 4093812749)) (node (lf 1441185969646010416) (lf 9371927886321861476428) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1153045214162190496) (lf 8559955859918876213260) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3227941)) (node (node (lf 7046766631) (lf 981897974504865836) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 9298140915524447191126) (lf 6107553867) (lf 6107553867)) (node (lf 1958125) (lf 6051252713483388846100) (lf 1958125) (lf 1958125)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 3959775267) (lf 1080983764853276716) (lf 3959775267) (lf 3959775267)) (node (lf 114912724082829) (lf 9298194960918998990938) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 7969786154746709934100) (lf 8389501029) (lf 8389501029))) (node (node (lf 112159850864772) (lf 1026916381478387758) (lf 112159850864772) (lf 112159850864772)) (node (lf 12550824099) (lf 9298194936729743179822) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 124804905287706) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 1153035864554209312) (lf 974899) (lf 974899))) (node (node (lf 3825410071) (lf 1135020364721520718) (lf 3825410071) (lf 3825410071)) (node (lf 33539064504365) (lf 8265105217603160948794) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510256205) (lf 124807186989116) (lf 6510256205) (lf 6510256205)) (node (lf 14093884496544902529086) (lf 8560181070686570725444) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 270361) (lf 1144040757645852679) (lf 270361) (lf 270361)) (node (lf 8412634141899923931268) (lf 8855401038958056620110) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8707908163813707907236) (lf 6936714439023520940044) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277113))) (node (node (node (lf 1613957) (lf 3391869) (lf 1613957) (lf 1613957)) (node (lf 26941189349391) (lf 6862999539014284247086) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465414) (lf 9372081021903331885156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211023) (lf 1153035863748902932) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957261) (lf 1135006071070359604) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447573) (lf 927840484922605620) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 1022408385884373028) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 1153018272770555942) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563942553) (lf 138546787287045) (lf 14563942553) (lf 14563942553)) (node (lf 12685099188) (lf 9372080998813587701818) (lf 12685099188) (lf 12685099188)) (node (lf 52232909938767) (lf 140754334285892) (lf 52232909938767) (lf 52232909938767)) (lf 141304224686305)) (node (node (lf 55528894308389) (lf 1135002771930857516) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 9372081009808703979598) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 882782499087351820) (lf 57731273498697) (lf 57731273498697)) (lf 3211591))) (node (node (node (lf 1187975) (lf 102263641554988) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 7896125293534955274286) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 1022431474152505358) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718383) (lf 6936768489915630878746) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812127763) (lf 1135009369605242938) (lf 1812127763) (lf 1812127763)) (node (lf 104465954128038) (lf 8486511179185817124916) (lf 104465954128038) (lf 104465954128038)) (node (lf 53332287348821) (lf 1130506871703568422) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580633) (lf 1153029268558086192) (lf 16443580633) (lf 16443580633))) (node (node (lf 1812111373) (lf 1144031962157006934) (lf 1812111373) (lf 1812111373)) (node (lf 1564847) (lf 1144026463994544204) (lf 1564847) (lf 1564847)) (node (lf 6510223393) (lf 140753059471464) (lf 6510223393) (lf 6510223393)) (lf 3326217)) (node (node (lf 11745435815) (lf 1144016568389681196) (lf 11745435815) (lf 11745435815)) (node (lf 14027399367) (lf 1135030259721961556) (lf 14027399367) (lf 14027399367)) (node (lf 16175145161) (lf 882783598598979598) (lf 16175145161) (lf 16175145161)) (lf 3178841))) (node (node (node (lf 1812062219) (lf 131948911886341) (lf 1812062219) (lf 1812062219)) (node (lf 97318457376912) (lf 1144009971320127534) (lf 97318457376912) (lf 97318457376912)) (node (lf 132505178595473) (lf 1022405086409916438) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419347153) (lf 7969786161343779700768) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 810731505810817156) (lf 1135019265209892940) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178115550791936065562) (lf 8855355991966666555450) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825607806998102042) (lf 1044959919931719728) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007675) (lf 1153029269363392572) (lf 1007675) (lf 1007675))) (node (node (lf 10805797015) (lf 1080987064931844192) (lf 10805797015) (lf 10805797015)) (node (lf 4765294659) (lf 9298167931624653324364) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 6493947545257412608012) (lf 1892579) (lf 1892579)) (lf 3227943)) (node (node (lf 3825606697) (lf 1144027563506122796) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 9298167937122211463254) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 6936696429023057936404) (lf 1941675) (lf 1941675)) (lf 3375461)))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 1035951066443415596) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 9372081016405773746266) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 7010609506107596963860) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961593105863934074886) (lf 1144009971790233646) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 33538930286613) (lf 9372080992216517935150) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 1022413883174158368) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 1153049058693939232) (lf 2056437) (lf 2056437))) (node (node (lf 5972893717) (lf 117656670355540) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860077) (lf 8855419042361449857082) (lf 68723570860077) (lf 68723570860077)) (node (lf 794701) (lf 140752723607612) (lf 794701) (lf 794701)) (node (lf 140754603163886) (lf 1153035866970128452) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 6509830161) (lf 1144046255673950320) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 8855419053356566134862) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 6936768482219049484300) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473723))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (node (lf 91276186993368266130636814) (lf 9297969756748374245422) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912858300559) (lf 9372081028500401651824) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927727) (lf 6936768487716607623190) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715087) (lf 918836587491065914) (lf 10805715087) (lf 10805715087)) (node (lf 103915996881045) (lf 9298086853637220974644) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 1130506871569350692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564533) (lf 7010591507102250238000) (lf 7852564533) (lf 7852564533))) (node (node (lf 3959644179) (lf 139646433132551) (lf 3959644179) (lf 3959644179)) (node (lf 16912982196) (lf 8265069198701746569292) (lf 16912982196) (lf 16912982196)) (node (lf 12913153249393756520526) (lf 140752723689542) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3195139)) (node (node (lf 125906229436579) (lf 981883680853491756) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 1080981565829988436) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 936825694615896076) (lf 62129454227529) (lf 62129454227529)) (lf 3457357))) (node (node (node (lf 1187973) (lf 113258757996588) (lf 1187973) (lf 1187973)) (node (lf 8781505959233624260750) (lf 9298077843139431333934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434513) (lf 1022405086275698708) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 846761398649716762) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161191059) (lf 112155823800325) (lf 14161191059) (lf 14161191059)) (node (lf 104465551376534) (lf 9298185932829023305780) (lf 104465551376534) (lf 104465551376534)) (node (lf 12691760790363645214744) (lf 140752723427366) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248886969) (lf 1153040263674527792) (lf 17248886969) (lf 17248886969))) (node (node (lf 221197) (lf 1026940570868416602) (lf 221197) (lf 221197)) (node (lf 4228358193) (lf 8855401037858544992332) (lf 4228358193) (lf 4228358193)) (node (lf 123709622460577) (lf 5682263784414951669772) (lf 123709622460577) (lf 123709622460577)) (lf 3260687)) (node (node (lf 127005338427555) (lf 981896874993221676) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 1080990361923141716) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 5903651739295679725588) (lf 893003) (lf 893003)) (lf 3359067))) (node (node (node (lf 13624254603) (lf 138547391594540) (lf 13624254603) (lf 13624254603)) (node (lf 1080961229026295952) (lf 8855401021365870575662) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132506252353737) (lf 1022435872735952918) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419117745) (lf 7010591498306157215776) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1252013892092182534) (lf 113258623828046) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103916399648923) (lf 8265069188806141919290) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126020317460381850) (lf 1022420481854636088) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056379) (lf 936852082894962748) (lf 2056379) (lf 2056379))) (node (node (lf 12819112087) (lf 1144037459715145824) (lf 12819112087) (lf 12819112087)) (node (lf 13624729795) (lf 9371981929517390020684) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 8559982881516640485388) (lf 57731139018789) (lf 57731139018789)) (lf 3391789)) (node (node (lf 12416524455) (lf 125351037141036) (lf 12416524455) (lf 12416524455)) (node (lf 14698504387) (lf 9371972927815693402198) (lf 14698504387) (lf 14698504387)) (node (lf 1958059) (lf 720657310548230164) (lf 1958059) (lf 1958059)) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p29042 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ac0968bf70a720d1438e88491042202482585a099af25ec03980c119ae14ec2278baa99af2ca44bd834500e609d45478a230d9e18ec26a88110e3a0734423882f05b61f4c07e8cd7202a2fda4e8c8570dc619f42ec90570d5622044e84d11825a0b62670d05710ae19f42ec89d193a2352c2ab8cb499af13ac2788cd182220b6a4e8c1371333032c03948818086011416d485785da415c35385fb0d3e1a0c34086e720a608240678881133201cc7c380470b5a215c4c948819102266601a80371ab233442bf8d3691a30c7c18d88529103033c34f86e70412098482980731f0e17ec35385ad008e1adc30b869f0dce0b8437d86ef0dfe215c4688999062a0d141b787f30e05215e6ac8ce10b3a3502176d0570d4e17ec34f904505da27442e786830d02164c3738209019e00dc0398f8711021bfc690832b062a215a440c5fb0d4e16b402386ff1326236466b83111101335e68d8cd70b3a344282bc5fb0d3e175c340905587c61b92686c0cd00e5274682286ff1a1a3484195831513a1343682286ff165a289c552c3111a410bb682286ff0d3e414c69082ed0dd2343409b836919690bb62e782ed154a2cb41878ade954b0bb42e78327062a2a92829c69f0dca04e4373495f92be257403950518082097a3b7c82d0edd413e4c4898b00e541360618072a097073416d5049827201ca823c53b1731411637f833c824b045c09284bea0830bd482084f6a087125c1c083b486a71bec32b8352a0831e8c3d787e8a06b1bd42979034a07f20bc3e94f3b8c6a14e43688f3aa07b04e4104903b819e01ca81cc7af0f4540de4108808a06b0d1438d503390821e6438bc6f30e2e1a5c17850319ee620d2817c66504c2095a816c5f30bde0d6c393502b819e123403882809f8318547e045a38ae6168a814c6cf0c761c52813c6010d5a13fa812c3a30b3d408e2da8664a043210c3d3501f88d6113280ec32b2037098c1b9501987e2106a7eec3e100e53cb637f901706123cb414b82991fb91d4e3a98052a02f1bfc304822104463caa80ac495097d1d2e3a5877ca027189c34050118c6a1c52409c8130bd9403e324871e9fb71c3435184f88a031bfc358829705323f6c280500d893a009a41bc6ff09f61ac418547418e8220da805c4590ccd40261488fbaa00f04f47fb50058e9620d43815003843a182a800cfd90c153ffe055844e8fbf210c3ef4ffd8de61c6a7fdc3b31e511fce41b88390f511d1e3a387f29e931bfc7a44ff98446051c7e8c34d1fa13fde37f8291069a0c127fac5ff1fe509f67d5878684f309f403482789fe71bfc1a787269fe31bfc0a58f3e9fdf044416f4fed822213427f5c3fd07f2009a7f4cfb91fcf1bcc367863b0e2d3f962bb8651076616c21a9c3530e413f8e1ac87209fc308040fd85949fbf15dc2bd81e49e773cec38a480f8e96203c2f647e78e8e1f9a3f0c8390fc13f762008fdb87fe009a7d9c6ff05223eca7ecc3f707e6009a244c4890fc13f5e13586649fab201c4234fd38af215ec0134fd18dfe0a441854fcf8da214f438a47bf90421efa7e6c62d0e1d3f2e22a844e9f9320dc41c881a8e7b1cf43ac809c9f8f3ccc40c4fc58c6a3f0e37987169f8309ac3334fbf8aea1b2431485949f7b02ac10e835104b53eee08882d89f733eac4204fb78d62134a408c6f31f6d201e41788068f1708541204745902217b22d1c3a30b451d0e2b986310bfa1c5c420884710921d2c3a187451032201c3c585a3048209141cf85e10132112c22a86669f6f08441a382631f6b1c747d382409f670d341814f6b9ed61c727d8c49109793ebe24b811109a51c5637987149f5b085413382409f57210c41a4fa990421e2a7d3c78b104221223a9c8170ea53e9614a86b301ca0b627d1c379076d3e8601a81fb0352071a7cfc0cb03493e7624b84fa9f37037c06e86b29f330a2c1814f9785120b627cac0330d8e03ea7c9c033026201ca7c8c1a903893e3e36382c49f1b011c1bf83f107693e2e1ea83d708353e2632883f10c153e1e02281ff00e503ce06d80f29f0b036c09880f29f070fd43054e9f808e0f6c0394e979d3e198474b4091806202427c0c6f90c521b243854f7f87ca01ca7bec829105e1e727bdc0d901f13d5e37e8f569ef3019c2784f778cb2114a7bac1450292009a7a0c4970dfa3d0428083ff076d3dce421879889131d044224483890601ac2444f718222064a7b7ceeb1b5210347764bdf8a362f7a798c2631e613db637983490c86085438d8f6b9ea20bd27a3c5710d7e186c7a34f69822213327b3c28b05913d960c6824d03153d8e2ba85929ec30d147a547ad909a0dcc3a4c7490f593d7e1ef86e49ebb0a443594f5b8722009a7acc6fd092e3d5e1fd84f89eab1bf47a04f538d76187c19887029e9b1bfc14883028f371bcc7a6874b106a3d143cd8741108a1c6438d868d0bba1c0a7a2c2f30d223d127a8c8451e9f20e43cd4f4d8de61e6442082f30d2e1c627a5c28505e13d26148821d06053d1e0dc85889e8b0bd42f087029e871d6441887c69e830fec79fc4970a013cf6379864304221c5c79dc5ed108a204641c88109e730de41ea86c507313cde1318643068e0dbc38b8f358f4e3cce42188409e63066c19483729e5f1d1c4254f2d89fe1ac41844f2b89fe127424f80269e5315dc32981e30b613c9e033806d0501) (ReplayFast.packedGroup 6 0x1b1c7b3502180be018c82d9021116209dc8395021a0ea416c4438347006e3ab445786b70c2e0cb47f44787a0421e1a83fce471be6055c6c15075a0b6403c45d50338c9611cc22850059e6a0dc27a5c2151e953eae70181571b2525e62e4897891b7236c28b86bb006e3ab402f806304ee41cc7d5889710e6260419383470c3e3fa27d5c61720ea06e4198829b006a0cfc75548db85da403c01b8ead13120bb48078517064e0bb47d586170d761bc444f88db042a0a141a190049f57017c01a80631f56227c13b9032a0fb187c7f48980a0f741cc0e68261048141e60dc8eaaa0ef192c2398686a0eb1aec4288875064e0d1c7f450738b92191c3415033910a098c0dc8ea69f570d3c3904ef18e063eac8194eeb9dd63bc23e1c8210f8541c61a3834511113bae2bf8eeaa0df14e438a506da0d6361c0ab8e4aa0d7053c0b18d78a00b0bc48028798a0c720fc830c74906dd3fa63788fe90e05411626186b29ec306e48304517806e3ab44c3906b0c9a145c2e4899105da418c82e887f0c3616cc2b886bf0646160c3fb8fe3208a210c4d182610f32200c42086f30d9e18ec2d081cd20da095c107821d1ec2235a836c3411fcd41ae83180371d5a261c28b85b3113a416c45b906110fd41963be822a8ffb1ff44108792a08b21fc30d85b30ae2419482288b70d7e0c8c2c187fb105e1e04115820f0426235c834c2910696419e19f8302a0cb186c2d985710d4a1ad436386d90b0622dc3fb87fb0646210c41788030f0208ac2f3821311ae0d4c1a589a305ae1b3c0e685a0a0c721fc01b8ead130e06e482e50618d7e15c430d826304220c8c2c1822b20bf1fec4178780a0bb22dc82dc6c720891c6e131871aa0b33ea43cf4f7d9efa1a72822c033006a0a24822505790861e1a822c2e5058d3cf60dc8cbc8a2f145c01a8ccf0a2e00dc75689871a6a15fc6ab4517806e3ab44c385170d8e24e445b8f3d2089414e32584730d01412e10e834b04bd411643f83231c0d3cf645b81b910fd1c8632487209c0f00cc01a80ef067e381a4bcc6470b59145e1768517201e268a3e9cf730f4d1c6e10882408a2f1c6c48b864b0d0211cc23588f712f2145c49c471b8e3614d429e897912a21f0627386e48e371c6c4bc86410de61f04323864d1322227436783470e3a211c41787d30dca139c79e904a8f831c6c4bc86410d02115423d88f707d6411421b87c1105e1f4c372904b89aa139c4a889390da23ec2822c39f0dca16ac27389911e7b0e8c4a8471b884e151479e864d0d02017c032871b09093cf602f806310fe3cf44c8864704ee1a0a79ec89d0d9e3cf4373832305ca22da79ec6f30dce0b8479b4ead8aea3cf238dc97908d6245c29a864108aa00dc28883e90c1217f4300871b132240a442488210f8610dc21d83a30132254475689871e7b1b142e785929d5b264436785711d5a22741a3887f0c363cf2788c05f00c609da756c357006a00dc12d867d208a3c44786857f1d5941161a0834511ae0a447d98fbb05ca0cfa38dc6410de617242d585ad073e10dc3e287f510961c6c1a381e311391446018803708450bb61768031006e181421186fd208a14444b3850b1271144637e85230a21411e41087fca08b23dc473850d0a23238428889228e7b00e439e4f878c76167a3a8c82d0ea2014a176cf8705d940563fd882f10753e1e37f832d067a34826acc24903c9355626381909a971f5c3b2c8310ec935062778072933304d44cc48279072209c34e4d3785d201ca3b1c8330ec534a61e584e29737141c5cd4cd7978a148c5b24b9b8a2214345a64aa581aa040245cc8b90a5614b42978b9a917322e45d6853717f122e629c853b1729215e5ce853d17d120265f885311745181e299853517250bb642b85c90bb2415c35585fb10121a1c17688810c0e355234fcd370d3e2ddc2858bd68d3f140c2828b548c0f1a7c37488b919ae01cc23b86071549335e2758d28954b1aac3548aa50222134c16d8cd7076d181e1ab86069a6f303c5b68517179934a609b8d290a9632d2694c6fd0df634466178c0f0a722fda45cc4ef0903120403946078d3e1ba469486ab068222e43038d1100e5181e1a086070bf634da176c5fb10121a1c42b85d920ae181c176834111720ba40398d378186096c37d86ff13262cdc1a38a5093270d141a18a9e91730d0435586ef8086011416f42ed90ae17242ec82ed20ae22e417486ee917317ec404868708ee215c3718d29059e355435484cd15491bbe37185710dfa1bec37786a90dfe01cc74f804312d2269c46c8993099e18ec36789530a721254172871d1172211c1428cbf8d7e20a641788290d391d664188758954b1bf437d89d1183e2edc29b8c0693a327448238bee93a314e429e8ba09013215c17688090bb21a7c37482e50afa1bfc19c81cb13a2275455381b9064632fa4e8c6ff06722a944e1830f1a41202640489d10df61bf468dcc1f17ce33862818c2e99af00940f249d1a0ae215c2ec86fb1012269c33e84ef00e62f9c06386fb0dfa307c30284210a162e12404c8570cfa176482b86fd0c0a17ec40484ef09ce35544e885390a76254c5cc80730182113a4e8c96917de01cc29e80c1089e2e82404c6fd1012303c4b48ce09013215c371867d0b9217642d982ed0ae2415c37786ab0c0a17ec37f89d11652309c31d86cf19ae)) (q (ReplayFast.packedGroup 6 0x16aa864c1ad0385431e1bc83b4a18b13b42e586e4a18703bc71350c18c521b2438445938ba6164a85fc62b07263d8a84bc629212d42f623a856ca17708342ed50b98e9e1dec0e750b7826203da85ac21d060542ce7cd80f69e6f186479b475b88d215aa006c00d0eb5425e3648f62a11717d4384506b88d20fc422450418da621244239037207e204c25e85b309aa1bb2812c6570e3d3f6e3e887fe9f6b18b43844f878406072a7a5c6c30dcd3d1610585da9e8302fc0394f3b892e13e279bc3890b010be610a82f89e57195438f444b8bfa112a703c37907711d0e37987428e071afc3814d598536381a552c6f7208126663798f3a90871bcc7da483980b2425a419c295211520c637e8f2a905f1bc47a2482d8de63cda2c9c5750b2520ae3699024904b1bf47ed48118c862042410c0471e8116862b985a0903f059483548178dee3d2a40ac03b1549204e2b98f86901b01146ac4803841226623fcc0c705010bd637b82f48b0315c42c0459f8ae6167a0dec02d037906ee01681ba871b00bc1c6438b805e0e2a1c7c02f071d040601d8100820700ec08140ff807603fa078c02b01e1026e01c809a813b00e404e409f8072027a0e8c03d03a1073e01e81ce874f00fc1d343a5807e0e9238cc6f30e311dfe41c877e8feb20e43fc475590861d523e5c84310051ed640b87b48ef3205c3bc4771902e1dc23afc8170ebd1ee640b87ca8f5f205c3dc4777905a1dda3b3c82d0ecd1e163d787848fab1fd43ea47d18fea1f42405c82110251fee410881e8f2320bc3c847cf905e1f3a3f8c82f0ff51e963d287f08fdf1e9440647dd8f4a1f723e6c7a50f991eee3d287ba8f671fbc405478d8fde1e323bdc7ef0ef51dce3f78772801b20cc006477590661eca3abc8310ee91a76415869c8eab209434e45ed902a17b2029c75700a51d3e3aa80528e9b1d3c029473f8e9a014a006c73f00193dae1a486430de6050410a8f6a8f471e8c3d7884d0e390bc637b82f085f31bdc17c42f38dee0bca17bc6f705ed1c76379871c89ef1bd427b45838ae2160a2c3c5710b0d16162b885848b1315c42c447218df61c82846c46b211941a63139068a107189c8415043808e410a807c6fb201d42c606380909fc315d47f04fa3808e3e8a7dec6591f793f3637c8fcc9f9f19047e74f3f8dfa3cfa7cec6fd1f393e6637f8f989f2307ec7c84f8580663e12079c03301e542be03d809083cb01140f243b9808e0ee21dec04707790ede02383b6876b011c1da43bb808e0eea391c6fb0e451c9637d87248e3f1bec38f47278df61c9a0e2c035038913f637e84fc89f71bf427d430b8dfe0c2a27cc6fd09f113fe37e84fe8e1b1be43864095806202520d9c57b03650e162bc838481f300cc07c40f5806603d2056c041015916c62bb85b09ef700cc7bd40938062024a04bc031012d03de01980f681f700cc07d45958aea16522ccc5750b3116be2bb85ae8b5b15dc2d645ab8aee16aa0e1c0350385072e01a81ca838f00d40e341c9806a07221cbc037072d0e5601b8394873700dc1cd4399806e0e621cec03707390c0e37f8302860b1bfc18243078dfe0c1a184c6ff06113d4e3788f528b2f15d42cb459b8aea166a388c6f90e211c3e37c870e8e171be438547098df21c22756c6231d59409e37e90269fbf01147ef4f39806e3ce2856d0ad04ce09ac4db50ad9536098c51850ab877215e41c086b29e5f1acc0758f2ea153180c11182210d66429e24c849b004d3cbe301860101163f4a3e2ce8b1dca0db476845a18c76168221dc6f30c8210ec38e8f2f0f89429635086e492f315dc0f18978a1471b142e786e4a143186c0dc822aa13f0a441a68feea12b425484ec04709a1426e36786d11801422617490888b271b147af8592a12f04242759096a133190c31d8a96a12b134484a84cca12f134426683d7212b0e041db509387fa029c0455091826e06926a0c4ed1a8141e683c8b550a1e2db2095c12d02561ba2847c4ef0ad9423632583f1089d422e377802101c2079416f508985ce01ca840c16702d635b283ec5d905ce1b9a6c4cd8902e237e283cc5250a262f32834c64b08d61a1a833c2e9020e0b62238c64b0bae11c43404fe38a4e24f2778c21511b70d2432188418de23bc23ccc8bf0a4623123a5c74b0f311e3e35184c50dd11c0e2b887f70f1e160c15385b305c21b9a28bc6b70c2e0d4e378870285db15dc4bc4249a0d200dc756824920b622ba124c51706a6419c37886170d6e1c0c41a884320b6210428b82ed11b60d4c833906911420ce41a282491de50bb646d906905da416c7f1506786560c5442a4fe38c9a3f8c45d4353a0b6145c17688db20d20d4c83c821d21021bc401b8ead115e1adc30b8703106a210c42082490522419a124c3411fce22c42bb8248a0f3416c45d50698536145c193907920d20ce468f50798a2e0a6c46d82ed20d20ce4193864d006e3ab47f1907d20f226244679087868a3bca83cc327006a41e47558ef303720d1442a478390421e0a83ec3270d7600dc7568341049241f419386bb006a185c83c8fe91d5606e443a5079806a41e4442507d931241f443942498c9a17242d6824920e542167558e2905423b92834c8db043a0a6c1769068a10700c401b847b08494206186832b20ea214a810c3a31a79236e28b82ed11b6408283ac033006a) (ReplayFast.packedGroup 6 0x42ec7a28d0aa4b3496464e47b38f661d3a92cc59d1951495e6a88d490ab232ca92ac5b51aad22063578880a4a7154c6555231806648c2928c1a500da04a4927c6af0aee15ec16c82db06ae0792638cccd18e20a84684524d80be01840d2524b826203ea924c3dd0192106424652478aea15dc5ee8be50b6a2f82179c8451e9e0bca620c16702d63102922d22f0dd5490e0be82d8a48334241b68cf6a47f15d42bc923d87be0e6291dccbb0afe340282ac6af0aee15ec036813903ca0b6a810c6a107ca41524b9c149028a3f4a4a3c5f90c021ab42bb80430082011c4b984d308a6251c810890aa47308140e3523781f631ca42bc7131172215a685ccb31a160db467d52359a7a353425b8c80a4671a84384523181b601ec7e9522f8aea15dc916c06f00da176a915cc110a1e2f62914c0690349408629e9020a44f033c24552258d921c42911c6550e4d137e26f8100a44317bc2fb825aa43f1ebc3ed521d86f20e6290dc7b50fb548661fd844ea42f132435952158b4e1b92181c1a903850a5e14b82210605484e2cd82071ec54846230845d14a5483e06380cf083d43a606690e8a41b03142105209808601040c9450182961404904520b87ea13f2904c14b202e0c2a280c6b10a01481e0659090a40b19247f952038c4a1ccc8fc51d385da41cc90081fd23a5480632385c90d0147fe3129175866a45d28fec62522030cd488051fb8c4a47e63618708a3ef189438751f5827a13dc3f3884b1f9d1a2e86687148d131a2c2f78688a3e7189c23d8680905715cc41551f18caa3fca8f7c74122f947b68698fc91fad47ae3978722a3d320f43fd86628a0313fc2008500a3cf125c26551e5893a127c0a5830b0442088c013506f8da241ba7f8cff10296182418551e389ce3da28f0c62d0e21477e3618f5c9f1315dc7c451dda07221347e151db83ca0b5a8ecc5b523af18cc7eb51d582963fda8e9c0cf04ed47467e185e705e1473e135822a9faf18547eb51cd8c4a1c2285ec1a321793d7e1ce83e11ebd472e39b8fb4a39318d41a29150a38f171437551c587463f3c29e88490f8610da8e1c729230d470637d9168a37f0d6c39351bd84260bc28ddc5b304c2199280cc469203146e630886352372149c28a8529148e29bc52a832107ea0d4c34683451f8621147a7882f027a13f28dcc5270a2a14a45378a55236f0fd40a584fca36b0a2c7b382c3026203d23fac7f5103546ce7998fc2a36318ac20d84231ec603242ea85d300e516062da8580a35f0b947cb51ad8d760c6c1a951ab97be30928d4c5d9049201ca36bc6d70d650416010801b020a44d28d3cf9b233d447e1dc83b51f1a447a071c0e501c61aca8d2c7bb0ec1468e3298256a34317bc2fe841e884b10942fa841ca33f04bc07a473f805202dc39f46738bee1824210466d87ca1234339866d0c154676366859a88a3129c1bb838a8897112c228478d8c9e1c9a138c74f0f1a09c28cdc0cf09194666064848aa32f01c403684f0a22f01b488b400981fe00240e7519584fe082410586eca32704d40d2519180d606928c7c5ef0bfa10828c6c07100d2122a1c6c5b507191cf603b873ca317036407a5189819609fc03681a4a30f0d6c3915185818a42428c1d12901ea1b1c7cd5181878e1d428bfc0cf091601c413f517d8c221aec1938352a2f70a2416b4fb782223edc7f751798ca6078c2d651778ff61eaa8bac6cb0e2145ce08f80d5096e04028b8c8ff0a76248a8b7c6e305b945b6073807b05fe05328b5c0e70d6545a614486b2835b06b40e35167840e00847cd82c122cb16340e3516381b603d28b0c58f0731457e3af87eca2bb01ec049515b8eca04028acc295004d44fe89f875ca2af162c1cc47179e663dcc38b51558f521e9c7a78f330e2d454e35782daa2a31bdc349880b0f3e212438b46938d261a648a7cfc3229b3d44178514b87f613fa8a4c203038d451e10281c49fbb00dc7ee5145892e133277ecf031dfa15447434f7d9efa205a8a1c69705e1450603b809ca27f1d9c07f513d80ce02427b5c3131ed544ee1e78d46a273069c0e851378c3e1ae41a947878f0e0dba89ad0a7099944ce35884cca26308541214e0787aa381a0ddc1a7037544be7b190bf1c0d44b61958315064e26ea895c0370062107a7aec6ff1eb944a609980faa24f0a4488a512586ce3a027a0cf4104b5448e0628096a24319440f085b0a23f1944305511d817a025a88dc6430e390aa607782a8957b186455e5119850a0c3c179511780ce09fa88ac34b043a0c2a26fcd4b09bd444e3218a8ca2231b0c372510fa1520c0a886c1e305bd2c06172910295ef2c0422b8af6a1f71b1c87d510b80ce03d2421c6431085442632883b30b55160e0dc86bf0b05441e34b871ca20b0c6c40b510385123e3a880c6cb0e1543fe36186e8a1fb0a4c0f250fb85ca1ba287cc28905ca0b0a877c61d21dd2af61c4858895672acc22b8abca1ef0bfc35950f59d1a0bf472a50f38d9a3d8a878c079004d2a563218a94a1df187c4f250ed8b6616b23aac755106943ae3a8875ca1d3031420f50e780ce1232872c62b0731438e188821305e9438632c860aa1bf0a2c35950dd80fa024286dc13500e543661fa84f8a1af0df41ca50d58c9e1c7a869c61f06560d4a868c6e50b5613541cf84bca19f16cc1cf85aaa19b3ee41a950cb8ca6))) (q (q (ReplayFast.packedGroup 6 0x1944227404d872a4b1c1bd84488097012c71f80d91c1a0384964404b80963b2c02682bd1cae01a400d8ce719d209447cd8e0d02ae15f215ecce719d2038c36a8ed084a3013403680fd0d461a9436380fb01d501461da92b30771012e128804b00a239cc15e85631da10af602681bd80da48a2025cec90096044c70681171d7a014473981bd01a6040a0dec04d041a3b3c1028ea103fe3ad403880230ed61dcc0de8ec50afe4a9414d9270837b49c41ca8399057a03763158594809700ec02680690096034c00d8023037a383406e80df058204043b2873f0afb02446cf41bd80a239cc0de80b51b9605e496441bd837a00ec8ab87690056012c3d887531d8a0134038802307a20f0c7678ec7076e171c96a41bd805600ec026804b0046456c3b891610f621d4c76283d11d9e0804103820d1d6a3a8475e81a7054206f42be92d4a2c3014473980b51b9645840bc8e56a2c3109c06981010eda1e94766853f8a9213d429f515b8ed2455e06981008f6300bc1e4875280a31ec402847b58032004409983e300e51ec606d81551cad013602880db1cae01340aa8e728b170f64039438f80ee4ab2160c3bf07a23b3c6738ce907920e3a026c051003204bc02690790582367a1c7cec522ae1aca160c0db02be395a026c06b00a204bc02681a4838f1b6c7cd404d809a4afc765404d877e0134764805101b238fc0e38ec707aa3b1412880d91c7e046406981010eda1f74766854d094613720e3c051009a3b2406c8e3f096e04641df82c10fae154c270404d80a204bc06c8e3f0032004402680cd25a23b2c0398ec502320efc1f283d71d9e3b1c25b837705821ec425181c68583014406c8e3f01a6456a0e3c05101be03740108ce719d20e3c2be857f1d42071c16086b2855f101423242958832024a026c3e30099094625a8ecc81c703a48b540519c1a01440b38e7280a3383402881711b3d014600d92cc809b04dc06692ba80970abc75e81f91d9e07cc7508ce719d2459c1578ebd03f23b3c0f98ea103da3ad40f380210046339c6748e0d22c23b142c581c722ca15f490d81e5052a014436b8233055e3af40f68eb501c638fc026804b01a6339c67480e91f4a395c1288dcb227e4a82028c2af1d7a00840fc8ecf01c638fc028801b003200440118ecb0f6a3b1c89a92d28f6b129c1bb91730f6a0e3a90dc2af1d7a07cc75081f91d9e00840f3858b0b8a071a36cc13720f1162e157828f1f1d137e90d84dc855f006c00c80110042008c6738ce9052a0abc75081e903ea3ad476784df0b4e4b4c85386d90d65137e1578ea103ea3b3c14a80e31c7e014402680d319ce33a476386d90dc63e6c7658e0d096e137c2538ec50046339c67483e10732162c7cd92cb0d654b561f08398a5a70f6c1dc42af852a079c0108ce719d24b4c15786b30d8a071a969c0df259703a470692c982b6395a071c1e719ce33a40718ebd05a23ad40f781e91d9e4b2475040e3a596339c67481ed03e607e475a8ea101c63b3a968c01900220f7468652cf818a024a071c58d01c54b360628090a597339c67486c701c54b26072802101c60abc8b252c786f20f541ca515f87be13c22a1c0b50862152427a809d22be150a058c20d00e501d603a80b101394b162e786230d051c863968720a58712ec1d252c185961aca32ac6550e494afe2b08ed0a57b036c9535181807e460295dc011003201ca00bc00f002e01ca7cacf9501e90aee7cd80f4855f0aec15786b2a5730f0c2168464a56f03dc7cacf951f354ad623a8d40a56719442d650b7856e42da958c2b71f0901f603e807f0c154abe218809ca2c30f848b0430383f60c0a956c42f01394aae11c809aa55302f40485079806203140394445887e11143054cd7861e0d0c40b4b9b868a084c38b451d86fa0e6a127c24f0a391a7e31190528a3b1a7c66b85190a3a2d2a127cb9b0d3d091e83c85270a2a14a45a54231848e093c305422984521784118458d8b1a3e820e8c03d078e16743a7877b03a14a9e09980f49ef301ac7bc52a583d2069c0de52a38916121431384229eff033c7bf52a180ee026a67fc2bd2495207e40f8d5f02a6359a623cc4702d2054c62142b981f203d415c81330dd532ee0408fd298cb010402b825f04fd31866308cbb19fe0a8c632529f8cc232aa94ec2e524714a6e0938c76a533044c06a80fea52f1abc0c0817d05bd4a369468d330792351a623cc8b02a2311a671d29719fe0dac671529786d20db467351498aea15ec8a4519181ea0b128c5c06f2321319e16282d9024f049c8c54c61a52e319c14e8c60a52f0a7c1508cbca52b1d4c3cb82e2a52704bc06281a4a52332846518367193d344e68985591a294a3e017802d19854a361e883cd1a594a2e945816502a63172945cc67029e322a944c13122c54a1e2ba857907354a1600d80f4a50701e4056528186ae097a93fc769020149f60a78c96a4f7329c0a78c8ea4f3055464b5277885a12c45c352758ac61c22640c5f90c02115422486ad09f2320463d842d09622e4c27a8c74a4e705ec0bb82d8a4e304bc07d526f823212d4936c1011a961372935c7370e1149a635086e6a4cf036c07c526587ba497291cc5750af648e2931c57f194d1ed63da8768a4c31ab4266525f8142113a929d25f24a632b292fc5570aaa350a92ec5750af20e6292dc5750aee) (ReplayFast.packedGroup 6 0x4e4418993b90f3e1e0c11581b521f14ee636382130626438c17b834105060b9463353b7946a2a7c1a19386a1db15cc87653b58e6a30fa7cdcf9b01f14c8e1499322a7670fec27e539f8e6a4e7a9d8c3fb1ffd4d9e35e861326ce3cda9d7c1dd260543e636390f8a75b1cd459b53ab82824e929d4c35722194e9e1ab8fbaa74b0d0c10a82f4a74704440c553a18ae618f4405539f8e5e4da29cec4970d65484e31e880e872300941c89212a73717ac17a53998cb20fec305539780f605329cac39908494e4e0f182d6a72304f4905538f8cb211229c6c0e302994e2e3c1822ca713149457d538784260c44871826b0f3e3dcc3c187a726724e160b58372a1db1b4c41442419f521fec1208665039a43b2806d20b21b205240a2900c872b0f7c1ca536d87e24db29c1c26b06e54df632b83590e4d467620386668b2b46749be8594a7030df49be537f87be159a9bec3e107294dee234937987e210829bbc69910153e0e3138f82a6eb023c310822ca6e718844055371841209da9b0c72f26c14dbe1f784f6a01718dc805536d88d2113a9b5c32914313d6e3668f5a9feb0d3c7fa830aa6d314945c24ebf80fa024a73fcee31d7e0dac73f53678fea19929b2c3f11ffd4d8639a9360a6c7031c04b5361934e268c9b09331202e3f429b0c50f0296307a9afc5ef0bfa106a9a2c62d20313b1e76383089b134d140b38d88a6bb18e43324f5b8c563d8c7ad8594a6b706fc0135359869a3b0a7a4c34b1e914c9e1a89326a6af014c3e684649b134d140ad8e469ad336240b3816b1ad14d166f081551be526e69a289b914654d562928b828763011c1d880268afb0c8c2be5353819242ba9a8c06b21294d3e09382c6a69b1b7c16b534b8c1e16d48ec87f50b054d2622a8424a347078c8d153478a1e2b529a2c26b04c62a7298cd31909f14d0e044807b08414d06292850f16dd4cfe021804103214cf6067828087070e0c2504837829620dc30484fc9fc300947f049b984ce26e20e1d21300e20f840e14fe19fc207920e1c1c30b294cee2d98fd6a67318541165337884a108401b8fd8a66b097c999c0c105013d6e0df8f5aa427166c90981c2a663143c60f532f8c4e192c1f8908d08924aa490e841e9fff19647ff532d87e2189c84692a908414cae03d8094a3233f5c4078818840b0a2c10280db1ece451c1624205851646d40e2806d040a46428ddc65304ae46ec2d653298b661992993c21d1f314c96050844aa647086c0ee81b2a64305441b951738c7245ca98fc4fb09fa127c2008026a63b12741ff84f8a637189c1fa90d926331ab430553178c4a280a98ac32304c6084485051cf8372084c8e7502f8ca645e40f185b3205d4bce41a85e725e54c4e2739311892e3da283dd07b05d94c3e7949179261b0f6c1da502384ce408a985c29106114c2632182670f5a3ff296cc6390c862f92412c70f0bea20926cbc08f065e365a882c331042209947a990a1219b1e1441f4481a19a3f0a23fc47f090140c68d69031220946f614283172379477618991dca353175c8d451b18d8a46c2887c6ff221d0e2e1e5838a83a307bc0e84c6580b63192854c6ff215142ae02390aaa5570f3c96c4fc98c223f228b9c61122e52e6e1888b9a8a8701dc2a151c580ee4aaa082c061020944be32091c48d2718ac89745e38bc61a4a26fc04309bd0e3e05a838ea55f02d495753078a421cfa228c3c508a14c1606392e8a5c70f6c971522587b64892767c3351d9d06ee0f481baa0ab04b482a530385ca45ea415c63d10554c0610181c4a1df184487745a18d9e168240ac1131029204e3678812901b07f440652ff84121fe297ec73522d54aa603c92a8a5f704bc8b1521d87aa4872941c0bd25054be61ad9222a18f0f548634fa387aa3e8a7c8c0351f214bde32c80ab04bd4bd6193826720c645f2147c34f1e990a36147828ca5db4bb45ea861513f94bce7b982f08ba3174485f52f18b9e3ab432392efa58e16aa976c9fd0c3e2f5c39992eca3bb0d140a091dd05e94bb64fe861b17a2187c8608bd68bbb17742f0914ea5d70fd479d504984124122974c203050133fe0988cfe81bb0e5406e8398a43f032404b4cff99fe0aea26ec4b10a9a4ba490f84dca5d312c421683a4a5cf01c4035827ea5cb00ec08c8750a1e7070c87981c4a5c7169c1db52e18c961a1496fc5f5089d4b7627384d0a5b7196422652d98a9a10c423252d7818e42ba968cf4308c94b2e2ff860908a54b2606681a48f6b04cc3da80f486f70dec1ca52c3819a424295fc419258d4ab606180ac9eff082c7bf52a58112021c3055229819a1232912c5a508820eda14ac0c905290a3614680269a1b192c1f886270c15137e0948d0c8717137c1c5521b8e5a403a86fc6ff21bd4796146828f1fd53f2613590d31f92199a8b9c2670cc945ae3618fb4a2cf1a8c37451658af215dc35684cb04bb0f5c1db425584ba17fc12a51618c72090a8adcc3d153e30dc8abc5c522f13e3631492249d9f3e643658ec78bee1c4275ec84d1ff93ad68728420883b1074210862b24391606307858099d304bc07a916301be13fa3d8c0c5215d0b0628482c08ee72f142938c0e8ee31ac48f2476b8c2246b239fc5290a4e2d322e3c091084915f60dc8ea0879305ec27e42c18a2a143c5eb42bd87920ddc21692c284a3112c70392c71f1a)) (q (ReplayFast.packedGroup 6 0x189c80154c1a86e3d449d254bf8c8214ec38a54bb86aa1c8a9ccc6370c7229aa962c83d0ff645ca324c6c50c92164a3d9c7b30b8140f62248b3187b20ee22c9c6230b9e4b1485185930d0240f43734b2581960a02058c3e501612c367e394ba95eb2c349cc8b251662149497e8af4a97b0feca4954bb84d6402aa5cc533296f1b4480854b5868e4c229ccc51b16192cc69cc8b30a8b702ac7ff8f7708de0ee29ccc52716193fbe2d985829007086c9cc40878222196405583571ee20644a2d8fef03ba075ca5a91351fda133404383a90d62096c40182d8a96b04dc03983d907c6112a7f7c3571f6e3fbc97b83ad043e4562a2dc0ab0cb20334065945aa967099c10893388eef0074010814c80131d9c3bb8008a9631b6c26286b29dcf0d9477340f7812a025c99593632246006c03380f71b11502ea0585169b0b36140b88df4a95f456c7da42a9864a0aa2184c0952656088c184501388d6192c80950e1843a4382a56c7fb0f3d528631394a0a0071bfc801450186aa1402365c6f90d954fae19493ea872318ac1c853998dfa4e627c1c6fd1f054aae05a92aaa38b02cc8e2410580b20412a3cc6d128f14a8e84192a2957b1af455e54098c4e50229f6c60327d93cde35e8f368b07186c2c154ab8ac2481aa52c72b294952a674f80730082112a3a1c6cf0e85529e3138682a10342046ff81711b1d5296a5294670bfa1c7aa52c5ef0e3d12161f18484a9470fd43169466a94311ec343549f88d61122a4ec4550841526e292850f155d5266293852516c1525e2878bee8927124c2488bf0a92b18a49fb549381563ddaa48c63708ba198aa47c21505e1402e309900aa91b1174333548b8c6a198aa44c45d170149b608c926c88bf117c21b54878ae21864a42c6f70c86085440554838dee084c30a880aa90311742308b40a8ff1184554547d88e615aa3d0d039109a1e843f384950a721c742f2c5e509ed41de312873720ed51ee9b9879ea11713ec27e86a3211551e6320853d0e3951de321864114d151d623d8688a8e711ec2b55471842209949ba535b8c461b349ad546f8bba1202a33d4670e114a8e3138037006250249514385875a0e12a36c0ef1c5951ae31a8641175151a61fa91e128cf1a8c27c50cf87d6198c8678436a377086c8dd5101842a515a7ccc3351f3217dc88054658dee084c9b9c3eb26e5518e952814ca65f11ac9975377863a084c30a9376a8c33e4416d505fa0be4282967c07b259d1ff60dc85830ffa0aaaa2fc319063a27028a7c3490c8608548a7545d81561964a2dcfff0c12096aa2cc09904bd515e32283eb101d4f161f793c4a42715cc90948db863e084c30f88daa8ab3d2414b81e4a8a70a149ef54518d9a07041634755850a1d548d6544f8c1e202a0e1c1c327ee01caa23d447156145661499158a89b0d143cd544b892e1bf438290f71f3951260478da4a88f2b6422c8abaa88b052c7ce544397361df2786ce2d09523c329add3f726b5510615886b2a00b40147f3543f8a4a2ddaa1ecf330ef950ee2928af2859300d401982c8a87319041f591508d971b2c8b45437868e5082a1ac32928694bbe32392eea86b0cb451154338d961c320e0c1c1037e07927b8c3571ee14bbe2e192ef1ec550c6a038a2104c62a32a17c32d06262ca2a16c0c5232550ae196832515b550a60a59114a84f192c23586848bd31bcc2f448278dee3d3c41354258a1e2c72a11c50f18194236055908ca843190c7e1541f8a1e2fa2a0dc527185d4746321941a905318d430884808d3b0d5c7cb45e98bc61a744149039108e47422f1c5e90bc5504ea098b2b068e2932a0ec191031a02040565001808a1bfc313864d224e08740ee814327da4002a0dc64114cd50661878adaa007193480154178d46134aa0ad2830315504e1a28343152150463658fb4a81f0504552540d902e2a3aa05c7f306e14cb6235932c904f1a6441352a380ca00dc018805f254644aaa04c46b07e2107aa03c26b04ce26d29c6d2a5271950160b78d74a8070d6c7dd54018a4a2d929ffc0fd097d4ff632785aaa6bb099c9ae53fb87be0e729fcc2670c72199a9fbc037006a166a9add35b0b294fd61ad93f3822206429f8c3f508414e2e30f90d304c608449c5883ca7df15cc31e83ef10154fb6148834d1fa2051c37781431fa54fae108826326e94fa630086b2a7cf0d3428044298852199a817c357205d4dde9bb82f6a7cb13549e953e38ca216aa9f0c28d0d654f7e35c86f1092243b29eed31d261d1a662f4869905e14f6e2d993d2a7b31b1c14482e5067a319a8a2c4e722894f5e07e81cd05bd4f5609391aea377077c8dd53d38d8e0b94375430786160c1c145833ea7a31a8c37553cf81de22ea9e6c21d2797052c7e853c9827a3f429b2c46926c91f1e51485b5145d1cf6232873d0f8d456e293915aa78f11547e453c58c8a202a9e1c21304d6438c9909338a78316cc8bc53bf808a011c2d84779839e1de43b453bd836a06ca9ddca1704c62a129dcce0708914ede0d482daa76b06a40f253ad82963fd29cfc62b0b2d3fd61488ff4a6c30d6c3c6515b8e724d8439793ad0dee4ed49cf87350626143c60f92eb180e12449c88a350c2a084c9db823327722ba4360828505ee1e7c3ce878321da473c8ad53b98e5e4ed439a8a3504d64d849d682130c2a0cf49cf850f183e) (ReplayFast.packedGroup 6 0xb84287851b142a1e1c5414ff7868e099c7694c1584420d3408891af067d08860e18291069a1bbc80481111fee3ecc88782210d461b6c2674a018762070c9f6834d0522419c84f900903fe0b840e686ef1fe21b0c8548f5d1fa2126424d8147004e07740f08ce1182a42f41a387871402066c80250bd8a1229ba670c735217930564fe878714e10ec68bb81c327da0d348048111235e0a4483386ef1fe2427c37f83b10d860c0c95b90a91eba3f4424c849b028e009c0ee81e119c21cd436f87331f7e09e470491cd268e26e48868c14a39b0ec4670873522ee5494512510d837203bc7024c15982a140c6114e0995962f845038be526962f72670d09f05220d340e191772012419c0ff8ff1217a33845e7850917b133861d886c3239a338268dc0ef03723822670d09f069a40240ff81c30522419c85e86ef27da0ec43618f5d093242a47e881470936009c0ee8111235e1bfc95b917704f2346c6708adc9a370d3408891af22ee0ec437f81c327da0a4483392b7213e1bbc3618f5d093242a47e881470936009c0ee82791fe226e470d850301de2b52670c9b901de386a1d8d10d22ee070c1a690090522419c84f81ff1fe20ec485e8d1a876344348bb8be705220d347f88c1f22b63382182c33f06090c0620d82468443050c0a381c3213e0d3480481ff060208841d89454a21b1c040e193ed069a4024088829120ce427c0ff86ef1fe24b7c27486e30db642248548f5d1fa212642618147214e07740d480dd25c654a40c8928301864432a94d079019a4432971c0a1264a03340c852df8e02070c1a68111235e0a4437784cd0d460cfc88751f18bde4b7a8bbc34d20120a44833811123e24df43c687230e5e1b848bb9094a17b044496e84e71ed21a8c24c86e51d3e42f497141c38a22070c7a49215a0b60cfa886c425048d39be0198031006a38246cd81631cdd070e088834d052214448868f49213e40240ff86ef1fe20cd436181c3242a00cc01a886d12c2257449188ab269606e407789630e66382290ac5111e920cd490a850f114d4856148834d0dde427c80481ff0a223d2419a86c30386044488692152a51070e030805f002618a40e1521580be00cc01880350a1e24bc495934b037224cc3998e091b36058c0478e6f11c24bf48c94fed92d614344d147878c860d1c13187870e3514461a6900900be04448d78013213e07fc0f282911fe214447f686c32326139c96e87352429144619f82470a223eca7f6c013213e0d3480481ff03ca017c0888fed0b4e54b27f6d09f069a40240ff811100be004c0f2952d0dc63fb2a96d109283954ae131826b113154a64318291069a3fc4287886caa4f14244fd5525869a0a447f88a1b0a06281aa91d1590d6554862eb85d900e5547e234844a80bb017402c84f0a03f192c023804107e2407aa49c3d907c6112298fcfff2a12524a984d31d1eea4c7a77ac2671dea4fe26d8c32503364c226d3c5c90b5536766ce8db1059a369aa8ed51d0a6614e4606551d97ea14bc5f6501d8656187c1a3942104c6084480e88490f0608b60b5822caa37052c84555198086011c269551788d21092a8ac6c7067a0b12a89c39b243a11a49bd92a90895516639a90c08b17011c2c545118c1217dc288474b839a51622f3c3452379091666b874b262908fe12285e7047d544618f82130692543e32188408f431b443d0550d85ae061416d536f892a4dbaa85cfe71faa1682a68d4d1109154261eb83b8aa0f1a441a945a38da6168a9f0c6c70dfa180420093e0a7d31bf49f484feaa0b21247e7550387d6521c42445e989221b442f45501a37a3d44a3c54ff84264772a7ec3fd014e114a9cdc3450a721b4424a8313028213dc3d0939aa89f15c4a2754ad99ae52b49ae54fb84260c7c8a6c34510832104a7d8691229953ee7e1868d108153e630883528bdb15c430c83eb0bd9450e3f3884b0fd240e48a154f7840e07128d9c07d21614076321901d0fe61e9c34691b28fbf0fcc80145e59e661f7c24a85390bca41ba2d1c63d0b4553d67998fc4a8df01ec013539d8c860d1c38e47a38dfa4e7217cc69b0d2a0d243d182f8a5e70d142eec5dd28de4bcc1a954f387ea0f22a78c18d01020642a77c313065a2cdaa76c651277e078c1ab80ab27624ea412a81071efd53ae363803500660b1aa74c46d24bd202645c8808a9cf152c1b951c18d8e46fc2fc91c0a2ef01ac0d2941c9deb45dc1b94e259c4a12a477a54e58a06306aa4fc3f1293d538e34d84f6a8170cb40cd940a8fe7434c3f9901ca9c314545e554df8a2a29baa6ec515179d18fe1ed83b68b3f18fc2cf51018dee4402a6dc62708f616fe1fa841a848718e42df80390485536676b857f1d4d535e1eb856ca9ab0c541a28480a9a72c442928af8a9a3411c79b54cf87d6521aa66d1791501450e1a287189f733ee47fe47199ffa1c642f39142888f1824223825ea7af4f5c26053c5842a4f12398c731201d3bae7758ea8a20f11cc9d8480b8de619041f5880b0f3e212488382f0a9974d94123427d8c6a3ff2121c215062a099c28b827d048553262da882a8b7f099c31c86f10c1e15c418a8343042a145c41e8835107e3ea43fd880b1ee61d243c5913127f24d749d2836f06e607bc05a842b0b7e450409090eaa98f11749fc54c58c9a3e0a9c9c6a52725530e3518f68a007)))) (q (q (q (ReplayFast.packedGroup 6 0x20fc3a4837508a2344a231d0d3219a4c52171c5f90be21a0481080cf211109a62d980a30bf217c435089a7134609a4340868320fa1b9c81080cf1a6d09a605185b30aea30dc2bb8c3d0b7216dc2fc85f10e7230bc2318ae905ca4f4c3e38a930d0a2cd4961819b134a268464f8ca118be047417187970ea609a451a4b358bf217c42d98685185e15d461b82bf258648fc0cd87d8952716cc350846315d24f4c17286af1e7a0b1c51780d9254d28be35785770af60b6440691528fb3498c64d47c7a7a60b9435086af0aea15ec16193010bf217c434292c319c5118e2ba85b30536118c3e39239039e28d41918cbc8f8f0a6c35086eb0f8e45248948c608f8f268c4d38575186e028c2fc85f10d0a0f8c67181372a520334039904d27da2a7c59b82451469118e14d89a308a34fb419d41cf986e06e451a41b79852141c60c40cb8c6618dc5d840a3966a15d42bb81cf01961514051922f21761b8c36f82e5253a0efc1f283db07c24a3c3e38ccf1aa2352469f8d35007e03ec639811f094e34a456587d90fb606dc3ba875308c611423e3c0a3039e15d42bb90bb07c20b9436f86e3245e15d45ee8d511a6a129c91b40a3839e0b9406586a101461f1c372915b0aea15dc70447c78dc228bc6ab40a385ce17e430086af0d4e15d42bb86a11312262c6198bdd22b6355c85284ed09ce35048558bff1a7e16741d18cdf175e3f7c23a80a308990c061a583368197073c1728b350aea15dc549830101961cec2f886a1039e0b9402f93ed066e1c42180c1cf01961b7c37082e905ce2cd41408301034a33345bf87c6999b33dc65889b906ca0d5c6934b7f84d6155464f43019a9e33cc13587c68197073c2ba8577019642ec3718b7b07ca0c040e785770aea0b9459a8a93984630a456e934b1449032e59a85750aee032c61192551851032e0e78b351aae0b9c3e3826b19f60a04065819b196528be94e8ccf0afe48fc69a4301a326495a0e7c6af0d42073c18090bc8cd31ab435786a70d4205fc0bd8f2e8603073c1808a930aee15d439a8669103a201c36e85b3110217e4357857916fe176c031820105ae0b6c1ab810b022226e47e992d3145e53f46664b7f91021abc2bb857b00ca01c4927810b1fa62dfc0c480a523b52dfe038924f0222073c1ed83e50aee2a4c39a8b7f0cd2207440386dd0b6617e4300844d24a633365fc8c2910562eb25bfcb7b245e06925bdc5750aee2cbe03580690bb528be679854719e919a62ba85b3166a15e451792d50cd128be2ba85771452475c61946698c0217c42bb860f16f62cbc20d84550cc619a4319826b145d2dee3078b7b185228bc230826b0cd12dee307863323b2198c2308a24965f2dfc8ec89e89527073c39d87570aee15d42d98b3522b6281c5ee8be10d6e18cc8f647958aea15e496a4757a2b62f9a31fc5770af218fa180c5770aea073c1058f4500d60a020e7c6a10dce2cd41808d530aea1a843758735039e48fc3e3826b0eae1e5465c8ceb0afe066c611479584f21abc1ab8fbb05ae3de40fe82808eaf2cd435086eb0602354c39a81cf247e180435785750be21e5413c87571936329c2bf8c2306ae0b5c0fe8281019e483c5bd8caa8f2b2cd40e787c704d61e5454947c78aea15dc3e347958bf2180c64f95290f292a4e35086eb247e2cd41808d530e6a073c2fc86010d5a15d42bb857920aa26e464f8cb92a5233ac2bf8a291526185466684f119ba0d041108111165e134c18883b71f963bd266ec6af1f75333635785770af601c492781e518e305fc16b41cfa13e073c658875719ee26e42fc86030f2b0d5c12d47578d5e09e4065828106ae075c16b41cf9a120c0466681f30d5e15dc2bd812124820d8c13c8d270466203416d8cdd034e073c3ab879505c60a6c7bd8c70a13f427c9a395298d5e490e0c09242a68f4904658509fa52209e25bdc46116f5354e2fc86010d5a1abc35385770d421b9c37593470e7613b42ae90ab09f21124a94909f1aa554a68ad9454aa4b16d49b3545597862e4429b8bcea68f1a84971c6e70dd6139c39d52918d5e093412582d699c7338c94852df8d5a1584265430186023cf62ba857b26010c061808f3d1a1649a47ef929f8bf2180c1ab924f02fa096a934c6af26e13cf60fd86af05b60b5c0bf8d0a86031abc2ba857b0d421bac1808735038a3e4479e82daa4b732c494f8c9e9e7b01b4038811109e10c0635086eb0c021ab42f8873b0aba13b427c925d06012cd64cf8f3d27da2cd285ed0bd0dd20b5c16d83e702fe496a79ecf3d25c649a496f934724d14b8e79e86af25c60f9c36e925b217a4dc616b817f05b54b8e79e86a10dd24b8c9a3c735185a146c5f252e39e7a1a8437492df8e76491e8ad8be4a39b158484851118c0215d42f8857907ba443e210839aa21b329c6248151191d3cf679e82ef05ca0cda79ec2e50aea30d491c8ae7061e3cf45194cbb81c232ea7a0c5f90c063d047ef50bd8aea15dc35082010dd242a61f385daa13f456c923504d8bf2180c0eb8258a013456c39d500587c6122a7f8c4e722211e1e3c38e0302d635c23c3c1670f0d33860659370982b0f8c8264a018a420b0428d8bcc8f0f05c46c943b1a6622f9a110c34d213e40240ff8c1505221bbc0e193ed0d863d7424c90a91fa2051c24d802703ba419c6708221061a0ec40e68ff11402) (ReplayFast.packedGroup 6 0x1d7430085f104e2069c62492a918a24a84647841b265509de59a8d34836f06dc30085f103d3106c0ad8171191e457462441b7813e07a435780c51892055c0db8c8e83d3027c66c807719d607ac0f8803d16fe00ac0bd8c8f02fe060463c8c51022643ac8e241a78aea15ec1129147198501de03b8c4903d2329c0d3815702f6323a0d3c1e9194e069c04f85f90c06097c67041e980ee058c6244077834e3144104809f19b207c401e8b7f005617e430185750af61a8498080c7198607a42dc92ff25ae09dc647823304be01dc33d8ca702361d443ae809a8cf704d40d2912306a2472c19e45b99a1e42c403d8159191d069e04f8cd903e219ec5bf85b9194e046c66181e90182082413b8233034d19ee10485750af607122dcc09f252d07c669680bb016a02dc6758c511456312204fcb7f1a5a07fc7ef809f017602d4675824b18a1027e04f82d118f2044c2dc802b0ea61da494c409f83fe3f7c11985750af619ec3b4875f03e233ac1258c51013e109c21793011a56330c31f81f51a6507c61668d230aea07c46618fa1056a0d7c68746a7877e1abc35385770d4234bc1e2926114512dfe69683cf251a1b8c6974b358cc21b7c6994ae1895a15dc2bc84b5097634bc5988d2a8cf70b4494c8c788b7300f401d8cd905a231e21e6c1cd05c249a20d3c03d19864a3c0d390b8878f15d42bb83bf078e19ec69943c7877e0f341e385b91a552a4e2b08d34945701e4858467b841619ec2ed4a29a15634aa4ebc36d194d27163d68fe6934b18d431d8a2a932f17e43018041008a097a3e3c7c7008a17e4301835120a21f1e35787c6931700cc2bd85790102036c013497f831203aa45ecc230b6a30b22cec59d19510f4e45e83d307a2350a45ed13b1a9d167664e859d19610f361e683d31a5d2036406941b17b1203629087ef8a362f9a3ecd027049d1f1e17191148f67082499e4797856e492a33fcd571a6a15fc66745c18fb232c2171c143028e3f4a0cec14f190d028e051819d0e66073e2f89232833f464c928419d85c6067c172929d033a073c19c8a35225a17020e7c339039e0cac2e0cd190dbe347a171d3ed05ab3f8c4d142c5988a327c1128c9a836f05dc16f419f8d5e06dc0cf8ce3067e0cf4a7593ec84d3321c644836d190509268ad8bce83a308040f2419f833e06740518a2f03a21a8435782c31ef63184574832d04910746517819f0d5e1a849a7833e836f15dc2bd81b7145e07440fe81e504d20cf40bb912684d3028c0db81d1145e0b540cf819d0c061abc35082c31e9a073c89682499a3219ec68f41cf8aea28d45748b370622073c65e41d1836e28bc3578c70836f028c2bb857b24d206dc124820103a106de357826905b204a492681a500d601a40db426985aa06f492742498bf217c434185630d09074694f81e4836f220493482d51e81067e0cf80a30bf217c40db8f3d0d0906de2ba857b29ed067e05181c9033e06da0e4c6a10dd619e437441b7814606740e486a1036e1b9c33f9240839332c40dbc67d0cf2342a0cec0a30c021ab42bb86a10b6609a412486e70e720b8c0e88797033a13e40db419f806a0f8c44086af019a04dc03981fb26e1067635085b30dd606741f186af0aea3e4416b82db0b7205fc92c419d8aea15ec0e481b50b661a8437583e301461b9c33f86b70c2e1ce435787b3058a0c3428b883d208e162401783cd0146197435785750aee15ec0e28f9103ce0b6c2dc87c7132e170461487ef033e067402947c78f8e0db4676859d19a51f1e66a859d1a051ece0ca82bf19c51e5e3cb85b304921a8437580a30dce074439c92c28f2f028c35085b304921b9c0e8867f05c61bac91f923b0fb20db465c857f19d516de20c839683a30b8c05186a10b66092437387390dd617e42f88685145e04b42db85b91e7a48fc2fc85f10b66028c34288810cba180435785770af607440fe81e504ea4a4403992db29d622ec895897d110a24640dc88f908ae33220e8d23b0b664a3451786af05ae05fc0e845b98aee15e426383b88b6f16cc12486a10dd617e42f880a30d0a28bc09682e30dce1ce432e85770af601c41df83df07b216dc406817f1e7a48ec0e8c1f9251e1f6409085b9007a07446648cc5017216743d941d18afe069c6968d2b017207422dcccb70afe33622dbc5f90be216cc05186850aea15ec0e2923b0b7215fc2db8d228b7333042dbcf9f06c61f62171c0a30d4216cc12482e30dcd11e67a991ad13ad09262d985f1014617e412486830dc20b9494e82690b6e1adc30b82e10b7220f441d90470f2211e445d8327110a24f40dc8ccb0b12129c15645b98d6e16e223cc4790b6617c405185f904921a0c39c85b70d0a0b841348797211211f498347978be2028c2fc86830e721abc377897f0682502a23cc5b30be2028c2fc82490d061ce4342826908f24c1a2dbc5b30be2028c2fc82490d060b8e13485750e72308c28c8bdc849309841708269014617c417285b705c6092439c897d0a3224f22dbc6af0aea22f44c586ef064e0d04228d0630a2d0b8e17280a30b6609a417187390dc219fc13082e108a21adc2db85b9a1a6145c19389c48b6f20fc3a485b715ba271419585b906e916de41f87490d6e0c9c1ba85b7144a16e619f8d128b6f20ec3c8883d0f0606e41148163055911462ba8c2315c228a419386bb21a6)) (q (ReplayFast.packedGroup 6 0xf603b923f00ee499401e409f8aea15dc0e485da807b01dc2ba85790be200f4300910e807b01dc04f925d00d600f4857815502ce3172075c16718d9027e04f80eb01f5034e0aa80d281d703ac9e940ed8d421baa069c16d1915027e0698076807b01dc1cb803d01d6027c05f86af01da15848c9924281db03b405f86010d5a15dc27c818102fa05e42668e0703ea464c2a2856307a617c43508711049a07a435684cd037609c40b08d1484e302dc6408c7c849b07a435684cd192a324463a8c97192606ec08c926d001613720fac6af05b103b630186af017e034c0c08179061606942b08041006e1a84375873506760bac15b80730e7a444204fc077013e0e5c01e81f501da034c0d29287189a17e42ba85630ac2315c62c8c5b26da129490e8c5325be49da0fac0ed025e18042ba85f10af249741cd80f507ba006c04884208377149ca4b40ed8aea15e403587cc81d71e5403b40b781ae49b201ec09f00ee15d42bc8c4f25aa499465883e1193607d40168041006e32ac1e880eb247e32b401e8c9f24b61a9c05d80b70ede4b9463b80d91fa601e416282d1193a09c40dd40b781761f2491f8cad0aa6119c202840f223a311201ec0eb1956010401b857b0af200f405b8c4500f2009c06c8a2f01d601042bc857b006e32ac01e80b7188a01e401380d918ee48fc656855301da0304356857704123e4c1ea8ca90b3a133c25b856717e500f61f080ed01d6327401e8cb119560f4464d81f5005a09343a7877b193a32c40fa8575243a167489c424da47e32b408c929a81d719ec62f80eb023e1d82075c041006e317c65584e30176327c075824d0b6e32ec0ad8c828b6f03b435782de81d703b402085790af600dc03c80270d5a1abc94185b701d6061c16f45b78bf218042bb810d2771138e65883e1193607d40168cab07a216dc3a987db247e317c1e88cad0aa6129427145b78aea00fc2db4761a47e32b2353c6a109aa1baa1f0d29d0d4248fc3754397996601dc353923f0aca034c2ba8579214a0f841cb876103491f361cb87618c0217c4066920c8e7b15ec2bc804100f2009c35686af02fa05e407546a7a4ca01da2dbd21d1951069e2ba85770cfa3d1204fc077034e027c64186070b6e32ac05a923f195a154c1e786a7080a1cf4654842f0fb91d4630b86b71fd11cf605a85771f46109c39e46a78aea15e41cb806b012d181e641815f1889027e03b809f0c0d113602c81a4813f026403b85f90c0215dc2db809f089e3e8a04fc1a7013d034e037925c813f01dc2db80d30d4e48fc42b844d080a027a226c6ad09961abc35093e90c0217e404c844d0ec234e469d87511e864aaa3b0c7611a8612c427a8b928ec302d41c787610f9a152495c48578d5a132c35786a127d218042fc8099089a325464884b11726143c5c347dda5a20e3a353cc970d4e056c63746a7992e058468b8d3d0b6e35141e180b501a615d42bc923f1a9a154c3a887610f9a1194202839707c21a9a3a8c0b522811a9e06286a10126006c85b86ea81a716dc2bb84271f46034a2dbc5750af20f742db41a7834e1ec403b8607a222497213bc55f258507c6303885681a7034c6a2842f1a7907a691a81e9096212d463d41e99a7612ec63f41a783d2026403b85f90c0232bc62f8277089e32ac21885771f46317c13b8cab195e180435684f902e2152462281a726fe49720d3c6ad034e242c26980e103e109de2ba857907ba0e5c20c82768cf7317c13bc171188907a603b80db24ba01bc07a41a78bf2215c8df80a281a710c421a8d38813f15e403b8575073501de04f80d3191e01dc95e8c6881a7034c0aa8ca681a7027c54981a6813f34bc03b8c69024e31e40f4809f04ee034c353867a813f12b425b809e8cf704640d385450b7304043b687dd09c109de03b8c69233e329c13b8155191d09de03b8c69233e09dc65341e983d2329c13b86ad03d2069c2b785f10c02106c27f83cd8e6a091a0f4c5f10c02106c03b8c6925f6467c647801b012a07a21e3c04121e109de03b8c6902da05ac6878c4925622204918427185363dea0fbc51f0a422db20dbd2850121069e0d38c8f036e07a60af8c48836f4aa403b8c69024e069c03b8c692526062a0d3c6010d5a13e4698807718d217e406d812b034e3124918807b0086011ca8c814d18f2114c7f98ae1117225120d3c07718d24bec0b58ca6833f04bc964406d80da458a095c0411315027e69585770af2542203bc0771a0204ac67589d7033e069c62480c50c0217c404f81e8833f069c62480c5033d069e03b8157191e058c65386af24e504ae0958171189104ae03b8d010062031c0d383cd19b201140fe812b145e06dc0948d2d00e6027c8c541a7a5ae49ea095c1a700ee340479e8cc3054207dc08e802b008a07f45179295018e00c435083bf078e04ac03941a7807a00e40d341f780ee34040fb81f319d63cf466141f18af615e4018946e836f02d405c8c5102fa329a0d3cc5119b203b60fe824b1fbd01de03b8167194d01de03b80cd026a069404fc5631a6901de076802b0d5a1abc2bd8579013e336401e81f100ee33ac0f581b7194e046c1b28d23034e08e4628804104e209dc018807912fe009a13bc271036e4432138c07719d6027c66c802b007a07c40f581b7194e046c1b28d23034e08e40c38c50834f34b413b8b7f0ea2) (ReplayFast.packedGroup 6 0x23b43b7896f0e6a22923b7c62f130e22a447687dd0a8a018402f803300620694077808f033635823b0c62f0ec2261c3b788ed11530184032806300be1dec4af87dd25fa140c4b7476f8c5e1d844c387dd0c421dbc39988a5806600c4077808f1ae11dbe353805f006200dc0318281130618d4135866708c225bc39a840d9dae10346d247618d4e00d401b83e10d8a16643e685b3110118be01a80371ea620f43fd876f0ec21b142cd862b0c5d1d863b78f53106a3ccc41e87fb0d4e018402f806300ca260c44085b30ec118be38087dd0d4e00d401b862f0d8a166429185b3110223ca3b7cf53106a3ccc353806100be00dc03180651d5a005c4bc876e910318d47eb4857802e1a2a407c06300c2017c03280170d4e40a438a89910c6a25e44ce47dd8fba416c031806100be019400b86a7114e24e44318f53107a20d48238f33205224bc8ab91791fde24aa3eec8630fba416c45386a7101e24bc4bc9179126616cc31a85830fe220747eb480f8fba416c45381b9101e2384031806100be019400b86a7006200d48148849208e160c2da8933011e1ccc6cd480f8ef64bf4493850912451f761f0892a8f9b00dc4c38ead13391f268bc88748f2b005c8bc902913191dee3168031006e0fd42114779867e365a3b9cf5306a60c7c4504761802e1d823b7d02913011d8681491791301170e2e184228e9f15c465f473d9cd20a8c73e46a7a6fa416c16ac2d5110a24f49e783e1131222ec030805f006600d40dc852511f24bf44be81a5033637ba30cc389011e36822e1c3f1091516de19a907489c7359c6fb81511bc9137619e82c88737233c1f088d684b7185c30f8872802f4df41cd807304b624f4271825b073601cc00b84dd124614e448f459d8ae2203c3be90a089bb02ac1ab8015276252f41dc917903c6137200bc4e301560e6c039801725763dc47ac861889c7096c1cd80730b3a45c41cd8073002a0d5c2e1811109c63ebc2db83b68b87167412d839b00e623fc29e891e8b3b096c1cd807326fa24f212dc357073601cc00a937d04b604442e184e30d4e16dc1db8faf0b3a24644be852d12d516762ce89590a6a2412353c4e709c518660e1814c8b870e6c039825b0386005c95d80ab1ee23d640a645b7a2f2078c8b7459d8a5e14ec48444e38222133484a86b12751096e1cd8073006200dc9be825b09c616dc2e1861928121674353891912d614c4a6d897c8d4f00c401b94090a6614f448294db1211186647c85330a7214f447488e7220e23722e1c39b00e6096c27185b706ae00549be861911f223b429c853d11ce2374a5e80ab077245e40f185b325ee095482d820f043a0984451885b0b8622fa30cc39b00e6096c27185b7002a4df430c930f076a16742ed86a70e7a1d3c29e890f0b6a244a3a7c99f0b6a265239ec033006e1cf448c8995074638cc2548f168e7b00c401b853d120a0fd4211862d0a4e245a353d04f0a7a243230cc357073601cc00a80ab07e24c7c0f186188cfb2214299886e8b6f0d5c00a937d11ca25242db917903c64c3c2d992f70156416c107821d04aa22a443488c904c2170e2c1831720bd16de00a85b707e24c7a2dbc031006e16744a183f5084618b4293895089c7096c1cd807309c6111c47244e3873601cc12d8357002a138c29e85b722f2078c98785c3015618622dbc015006a00dc362859b0bea18ac98f88dc89c74df447c84478c56111a12dc357073601cc00a825b09c616dc05583fb263e45e40f185c30c330a0412a45b787c216dc29189508b6f00541da930f080a00cc9be85b7123226541d18619090e267c22c8e3120b64f3a30cc0371d5916de1f0853d0a46245a2cec59d0a7214dc48c459d8c322552271c67d07c24df47f683e10a72148c4b344478d8a4fda12dc357073601cc00a937d088e0ee427185b70b3a196405592cb04b6098433e85330a7225644ae8961206618eca9289628cfb142c4a1459d8b6e4df41cd8073088e138c2ce89430c3314ec48045b7a6fa0e6c039844709c61bcc00a83b9297a1674480894912960fac1c4861910d216dc90987f71e8e416c45445b7841e084c9e588c88b3b4df41cd8073088e138c2028031006e14f4487890d0712167448984870bb616d478e840f1b71167629e890d071214cc484885d006a00dc82d8739114a06e475844e3802a0ee4018803712aa26544c483890a1625aca5e8919074636d40478884888f0d5c00a91790ca63ca40f1930f088e02ac7ff84dd84aa19f414044cf8e6a47e225bc6c705121e8a233c031006e545a1f0c6c929290b26363828905910f4e39a8ff087374df4020804707360f4c48d8f7706ae0f1a1e9c04726fa0e6c02283571f6e255c29b896d078e13e41e8c04500861ac416f43c7808a010430485fd04bd0e6e0238f29008a0104021839b078e0d5c12a8191241209840ca83d31222240c29c890702960f4446043d3832a14f429d894d128a052c46583d186260d144e243c7808e011402184d30d620d5c16f439b808e0114020865925964a021cbc20107b6169c2ed429982860a6488a430b8df21bfc19d42eb8d46478a168c2d11e3610bc78a42d1886a10c478942c189f20ade50082c10ee509c6018857b0af20f1a12ec6010be2108a126c5770af209720d3c3e5034d07d61bb83a483931de407f407782ce05546319231190d))) (q (q (ReplayFast.packedGroup 6 0xc401a80630ec209fc753870b1b291d8602a8467133a099c164459b80aa119c4ce82c904ce015482d88b70b3621fa33ec1571cb1166e33e805508ce267416486430de6005c02f8031006e018c1088615037209ec4c38ed71b4a33e436287610b36206c47b84090e8919f6385867c8ec300d401b93f70b321834994470b80aa119c4ce82c90e26005c02f806304fe1cec1338761127200dc0198e110e16128c70b476180aa416c45b80ef12711c2e0188035006e1b7436a855d0b3210944c388f70712103c76a467d80aa119c4ce82c9002e017c031827f04ce48540188d9f065221fa291c285229d144616482110c86228c45f90a106921c5c3be446780aa0b2423383470a22098c291943720ba21343a480171e2200cc01883310e660c3470d8da502c60dca291c46700aa41743678467002e189439991d320b622c2233c5110592098c1a3864300aa119c36785230c4a0f8400b8f11006a1ccc8e98ea703722602291c65d13221f341769315039a1df482b871a88cf0b242888323002e3c4413183470cba01544169437109221343c18749262a0dcc3e6873308cd0cc631286c30661144602a876088cf00cc0ca836d1cde0a8470d445180c2017c019803110de06940cd8fab21e90cc6399870a8593416c00b82c91132221c02a889d10a2224400b83e1112e00cc01a8d1b0e6e146c44a42c9802e224432e8017110e015444e83e1112e017c0198035006e018c13f8851037209ac3b741c38b6615fc37584d50955015600b80550c6a144429181c31122416c443801710a20cc438091ed0b66165c44b81b91ab1070e228829100aa144429181c3059253ac18682e129f220fc1a3826720c1070e288852300aa18d423381c28b2f00d401b939e88cf00c401b93c70849070e02a8853038647bc42241c380aa144438981c310d252dc7e7867d08ce21720e1c1c308a3144429180550c22165c3b9905b08a221523ccc527114d1de618d84dc8ee7005c428859780aa184431a80170b2e222418f821320e221022cbc5110a4601543088635006a00dc46d826520b622843b99105107a233c3fd862b2652165a291c6b50d721adc2cd892a8a23148c1a3877900aa005c82d852911461e644228fc50da214444724799a3de0152291c0170a451de600b87790a47222c29188908ef3015430887990d4f0c5426ec3490fb9015635380371d5a01543e4801709ba221c42888970372005c42888870e0200c401a877889bb149c43180550a4e24ac19987c9011e145c41e87830f92084430e8527045e06e4453445191a23bc202ac7c9080a0154228870109b9015602a8011001e00549ad44518a4e005c448828b29d60b843638033006a3d9c18687c908a221cc416808f0d1a4e2a228c347051653ac17086c7006600d47b3830d0a4e1144131886290db191c6d347c98f92149c43147dd842a543a3e4c5270fba1f22407c31f10811f7636388e10b3624ac35b801711220cac131834711b6114446282e1051653aa3e4c61f0a4e005c44888a70c86084435d8331068e210424088c50da2070c48f46a78a4e24ca317c983088e23ca2f3c87f07c221ca00bd05b002d166e01a80370c56166a281c19b1bf5005e2f387dd002e18bc29185028c5f18bc2f380170d4e203c43c85b50f91215e07788b28d4f185c3ee86bd0d4e148c429832706a620f43fd8503006200dc42d8879084a1154a4545038fba216c84192a310de0fd4281886c901f185c38087dd0d7a1a9c030805f00aa00c401b85b30a46214c1938353107a1fec42d842508aa522c43c86790c4e46a23cac6350cc9005e2f388530f2a179c3b0862f0fba1a9c030805f00c6019442b899d0c6a005c8bc85b310ea21244078ffd0da20d144a8822111ad21d63078031006e411c3fd8f370cc64d2447b485790ae16cc3ca85e70ec21f7431786bd0d4e018402f806300ca0a0443c860f002e229443a885510de0d1497e827d29a2216a43ac7dd0d4e018402f806300ca005c4528855068a0c3c142827d0bd2212443487fb1ff6524442e4857a2f21e562f388750bce1d84353863b0bce18bc3ee806100be00c401b806300ca005c8148849208e1fec43c860f0b6a3cdc3318455084a216a3b0d20310fd179e31787610646179c0dc87dd006600d468d87331ab1179e3b0862f0372215c030805f00c6019414080170fba0c8c3ca9137133a06e435385e7131a40a44249047157a23cc3bd92fd12c6140c4ba45e78d4e45e42d985830fee3dcc2f388d3114b08741a591a28f2b1a9c030805f00c6019441e8835208e3ccc2c185b30f29215e3ee805f006600d401b80630cba09ac140876f9d4612a470247618c5e1f7402f80630ec222dc3b78281116609ac42b88a30ef64bf445585031159215e45987dd00be00dc032840507123b5c39a88ad091a118476a476f8ec2480c45b47618c5e1f7435e90d3106a3ccc3b088b30d4e018402f806300ca005c4bc902911611d863ee86bd21a620f43fd86a70c6a47648f693c1116118be3ee86a7006a00dc31788af07c23ab43628599116e22cc2d988530d7218d48f6462f8c5e21cc3ee86c10d4e018402f8035006e018c03283e11d5a1b142cc859b0b8a183443a887f134a1b3c19388568c5f1a9c01a80370c5e1d8440c8f330ede0f8436285990b8a2644367880e8edf18bc3ee89871152) (ReplayFast.packedGroup 6 0x22744ce88f70b2e261c43f85b5048a264446b93fd22ee0ed2018c0130b66003c01a8037006200cc1cd88ec8067003c018840711ba0184479801711161844113917d107a1fec9fc845d11d2099c009805f00c609fc16a8035006e1cbca6c4031802616cc00b805f00c6018413f82d5080e089c01a80370b2e096c018887910a221cc42e826722fa536441e872f0ff6531c4374031802616cc2cb82270d76005c02f806300c209fc16a8407006a00dc0188899111a225c31b952b1f92536422e872f112900c600985b30b2e089c01986390d760b54018803722fa3f2441a910508aa3dcc8d08cd71fe6233a019c0130b66165c00b805f00c6018413f8227002200d44c1952b067e15f2009c061001e089c009803310f23d8431740338026003c1138011006623dc43f8f61088e261a019d2c522f9004e00b8061080e089c008889d1132223435d863723da2142007c013080e005c007888d00c2244c31c8011122e1874113805522fa099c41e87fb0cce1184484915b11fd004e030801700be00c401b8063002600cc13f840c8067101c00780611226005c133888c8027101c00780611226005c446826700be018400b806304fe101c030805f00ca10142438eda801f0b549b0801700c2004c44c845900be01942038405090e003c0568031002a00dc1db82c9006608d421a84111b7d08d600b80610026226422c805f046900ce01884111b79004e009862104220fac16a822700c20044019845908ae26744ba86f11ea620f49d0898d0e5e4352019c05f00c2005c031827b00ca101c2028487001e02b41138031006608dc11282cd1ab900ce310821100be018400b806304f619141f58065080e10142438227002200cc01a8cf11c2a3a9467782a505461d149b9881b107a199c1a9899c802701840088879002621fa166c033006200d46b58d991b460a8411d82391b3908d60328407080a121c00780ad046908de030805f00ca101c2028487006200d401b8eaf08223662009c4590c26017c0328061080e10142438227006600d401b86f10d76004c1a9823708223abc1518e2e846f00cc01880351ad60a8c6cc4235806200dc6ea84111ab9004e22c86130c8a0fac02f806500c2101c202848705aa003c00b80ad044e004c031883d106a1f0c3fd86670cc616cc11b843918aa0e7ca2b93fd046a07946e4423788b2184c0198035047608dc11c945719b634946358cc7059a0a846824407a5f20b5602a82d487371b142cc434f8e5e3caa030c061044f00443cc88b680c3004402a8017006e3ab403089a3113a261c390887f048a0d3c46b4061806e3ab402a801700c2017c03180652436227c827822711090e268de81b91ee61c0a113c6bb08c5004600b805f00c60044203827e8023005c1cd84072a5600441c48031006a3b446d282271d4d101e1c4801123ed0e6e1c4839b066221e21cdc3890062005c42880110066099c7688e1b02de3692008c72900210e26008872907121b1c1cd85ef0e110f860b1814f1aed0e6e38f801087130cdc00882d18e5252ea154cdf302e2360a008c055127a01541f089890a1e25ac3bd82a920b600444be806100be00cc01b81a5279e140a008c73523f60042164c2d11baa375c2168dd280230e2439a92fd07c2015402f801500c60194008893d11c224cc79590d511fe121c49783b70bb611642da8ff11e420e8c48f401180aa005c008889f133e0e2497e88f900be018c442827b04ca0b22008c73521aa529439a83e10022005403180650bb63fc42508f4b0d861be438f87230bf24b021c4c3e100aa018c030805f00ca413ca52895d0a1e24aa164c031006e1862154c05511f20e2449e41c386920854a07405585920aa410a81c304ce0d1c00b805f00c6119c13f859b0c86015401a803720b60e6c2f388530c1e52b466b830f29b21e7c81c915506e61cd43fd884d10de4fe42a8827c87370b24154821505de070c133859b07c2190c30a8311173647243be881907d24ce49fc840708aa0e6c28888ec873700c401b862d083d0aa682d82a90592070c1338347002e017c031846704fe166c02a80370bce214c42a832507364bf439a886310b60e2476b439ba6b2167422842a98652070c30a82c90422099c00b805f00c6119c13f859b0c861bcc0188035006e0aa47508d9f1d8a33941cd81b90afe46441f48409114618b4211439b802e017c031846704fe0b240e1826705520d1c7618055069a0e6a154c2c90386099c1a3801700be018c233827f0b36015401980310d2a0aa42db839a8d2b0b240e18267068e005c02f806308ce09fc2cd8033006222842dbc59d1c3636947fb815705fa39622cec06100be00cc0188735034a35a417e8d888553070c30a82c90422099c1a3801700be018c233827f0b36190c3798031006a00dc7b0931503721674a6c877d0f06365475183e90e0e1cd479987ab0812108c47494e704f9070e00b805f00c6119c13f859b07c20b2432186f3006200d401b89830386234c2db88b310f20c8c108861b1ec206e4a9594d91b2a3a8c750859d0e0e10241f4842311e5070e2cd83e108ce260c36182c90c86416c45986bf19ae0c3c142879f0f3a40e429190470f9e1e4442686951266215c15482ab05c2070c79b88f30ef64bf44b1903512e91c2e30783470c86408c7e38fe68b37166c233801700be)) (q (ReplayFast.packedGroup 6 0xb4017852511e209ac19482290f021fc42c090c111d50ab6156920312610ab639a82ad218224a213dc857109e09ec26a84e7126e253c36983bb13361ce443e84130956261434f86230c9224544d083a30a7a3ec43ea884b0b9e1a049ce864d113512ae49b802d005e1af430d85891fb6218a209c4e7129e1b4c49b84d5005200bc22a847b08e623d448a921b07d618841d189a1082614f43de903f1f610eee27384ed09de135443e865d126e253c24888570da600bc01e802b04d6161448a83bb0746161c3c087cf207e12ac7d886b50a7a1afc4d082790df60aec709458784d600a401688788b0b09ac014802d0b0e21ca13dc8570b0a09ec49b458790921e0c43c42ad855a1fd48ec42ad8c1e217213dc2ad04f6261435e802d005e21f430d85890fe220742c391d91335161e4a784730bcd09ee156894f005e00f413d84b7111109ee362827b25d6222213dc8b5064a23d413d851312c909ee017803d00561bf48f384971f364b1c13d8e20855b0d3c4d0863b005e21cc4248847208e1fec3c88587133616044c282ad0b663f5c43e42ad8d8a0ab243cc32904510ab6016802b27a61bac45a82e10559160635e85808b0f00b401787390d3e192c4c286bd157a161c47a85b323e521ce1a789a1109e40a429c8fe712ca0d143ef88d48d7f14f44d0915b2049161648a88570b0a21e44a78873005a00ac9e988b50d7e1b1437286eb0e5e0b844d08fcf108e1e4449b82ad8d820ab235fd3d3116a26142da899b0e721bb417086bf0e623f3c4d046bf930a1afc016802b111521e6439888713361ce443c488b908e1e44156c3250559221e4398857122a16d44c286c50f821cbc4d086cf110e21243df888511ea4bac49b88898a1e2592442c029005e0fac309845908251616439891510ae00b40178885133622244c2860f0b0a1fdc79987cb1056253c43789a10d9e221a444c857122a21cc36286e50e5e26843678875129e221c424903710260e7c08892dc910f52fc9898964910b1ce444290a31309221639c88850fee1f2c415894f10f3530c3e0487390f226142d9891510ae221c3fb87cb1056253c088887307b64b72443c5b3110b00b401785870d7a24da43fc1a1034601ca43cc5b3122a215c2e9886f134221cc4a7887590563f547e7487382224252437c72f230d21a6016802f1e32163c759475b88d24bac2df8e070eb6482c0bc951e8d3f173c34f44b9896212e42554863805e00ac26a84e7095612444a7485d805a00bc2da858490af215c4c7885d12e24bf447785251259217628d892c90b7185c28b9015005a00bc35b858890af149c496400f801e30523e3c00f0f8d0b8e00782e28cd3003c3344855801e5482429c00f27c1162e007858a90a3003ca914831801e4c22416c00f29d9192600786488b27003c2c94821801e52a2404c00f22b120060078f748a03003c28047fd801e40023efc00f27cd1f7600793ec8f9b003c7ad47c9801e403223fc00f08fd137e00784de8f33003c8f2428d801e0a323c9c00f25691dc600787708f0b003c7bf477b801e25ca3b9c00f23611dbe00791348ec3003c8534745801e4222391c00f1a811c0e00790168de7003c79646cd801e3faa34ac00f1fb11a0e00788308c67003c74f4027801e009a039c00f00e518be17e833a8c33139c8a291e7030a05fca6b8820810f003c04345e789ce1ce42b245e18342423a2dbcfb929f1167632b864f03c9166e00783e3207503fe08b80fe8b330d1c6d842438686090a23cc6c708f10bde1e782f68b2f151440445958dea4f122c6c5272661119e307846688c7186c23145838d5208d2054c459015115fe37f90e0813f0f9404f41f78a1207da17cc64305f10f061f894e883eb0f040fa403787fa00da2bec5790fbd0e1624c83848aa318d49cc45118d8e437a161c6c70585140e18e93c2890f1bdc9bb44798512319a102c6c70409119e319902288c70c3c8e7445f8c6e117a228c62325dd111e366859488731bf498c440d8dfa4c6a204c04518c9101e36391b4876b0df496a439b8d8e16321bfc11301aa12ec003927e85ef153400a42d58e823d3c14291ad0bc20bc2166c6d125e50b2619a8f48858f1b0c38842ab866a3e32153c0470086125c26942a58aa63a52151d0d924164bac863904307ae0f6421287b10acd02c636382c6813b003c05840078ebe1ebc04e8007074909ee3598f5d05120cea12dc00f0dca459c10690da848b0b7487e82d8846f02ac32c904a846b04cc8c1422f85ca1b1c1488f91058d089e31b87fb0f86116486740a987d618dc21b408b8a52147c61740658c2a0844132822a80c72f740dc86bf0c360a14109831700c6160c3fe87f710023dcc3c282f702ae08ba031c31704262f740dc861b0b66018c1228a7700ca1e4c3c1822b239e09845f286250c9a1ccc3414065850a2f7435f829b054e0b8436191790dce1ccc704406397ba186c5f382ef08f20c5c109828503721afc30d883d107620d43c187911ee608bc155815705ed008e00f80230299018602f8e8d06c23a0202fc36d1dcd015608c8100806f087c054808a806b118422c8afe80671ce4a3a4031801e01cc824820b0dcd005e00780cf1efe41243734015823e12d42708d4b1029004e1bf92d280231cbca5d400fa0b6004400b801500ca0184113840705aa003c00985b30062) (ReplayFast.packedGroup 6 0x2312475c7290daa1b7439385ef0cae04b427883df1ec61e0447546578e4e1b8432b91970f1a091211cc35b0471239691f88e8911b22340c548b3884a007c1fb8eb48473220c11c865d1ef240144728727110622cc8d048e59ef21ca4848809711ca2312475cf792122025c19f88c486130a2c18448db82da236a46ec16102ea35d21f0c313065a0ca44ea42a9855205ac0b38d6282a323741f081511ac523a62f886010835239e1b08e7291cb3fd419e411d9b12198408e48e185fa0cf246fc15b1c9d03761ef837d01b916760d4859c91670f7c278812d0319138e4598424847322bc0c7415d89c608e40ae94051bbd23761f08de091b705ac0aa8d7891af05c46c648d5988e234e6518161190523460b58d6a835b080c0d68fa105ad233e07182fd28c5232ea408ba5290211645b848c9a3823dea049c5c70125231646488c502e605d46b048c982da059c0b58d66918b361c0b88df6823b04740b381551bd5047639e815b1ca5046e08d811c9187059c0b58d6e918319846bf48bf82e23642065c635019522ae135826713510a7e9be835b048904961338124853b0a7c6f78df5053a37da1b2c365115522ee30891e90d7653e245cc203266a09e208ec11d1bb6045c6fa48b78cba511c22e947e916b463499e48b387c6170a458c35b032122be05e8079111922b622583f907711cf639e8dfc914708c413c436586da0d9470e411b8236228a455ce0f06c6382a39ecdf30cc238020fec04503fa01ca14fc73d053e0a84735411d823a046c0898e3c9153011403948a7a4461cea452c6cd1eed228e09081151bb9228602080bd00e5227e10182090161227616d8f910b8a514244dc26b04ce26ca2e1c5c3091922662c0889784ce26aa1b5c26106d61f1244ac653277d0dae1b591248fa7197490887d314b5224606b926e911f08943de488da6fa02b2445c57b0be21abc87980b09113032424648878d8a3d8a37dc6fb0bf617cc37c873b0dba1a1240fc42f071e46940fa44e3847205a440f415d82b205746b04239a0da138a002c2390009220e7bc909086ff0f0c216837e8ceb19d4140487d90fa103c2058dba90fb3c7c2088dc090f301a4122467d8cfa369243bc1751b2521ce0ad8e02863f0c7c109861f2a0e0bc22c9c6c50b2521c613589ae90db1b1c2bb9168813b15a42b28135019a0272407c213101d21ae363944090d3187ca88400f8082003a0d8c1b10d650c6e06b83cf0635219e2c78f9090c704dc27847558de21d52166c285061e1aec166427ba2864e6a092c343061e09ea091c12506e2045409184be90bb1fc42b5485b9d1e10446c647f38e26215c3f98a1490b329ec29c8a8290af215c29785331411215e50d852b1425213ea7e802690434c94410481d903a35b40ad8d7c903b057c0b88de88fff010c02282dc8fef48240c9818d017e01ca3fac045040201ca1c4cf871b2d0c5e142831707111c36361870c8fe714e450547f188ea11bc03947d58bea17bc020804708a51f4e546845914cd1f46a1d8b08806b00d457b8b26806b00d4579845d15d5018e5658a0700c62c4a2cbd49303e322e40f8859718211f3e363828b066a3b1a3e5c64b24311ef64ff87cb0f7a4bf44f1852513fd1f2e28d8a1c8f7b27fc2938a268f230c642914781a6063e4435e475b9f2243e23a7c6c705ca1b9a17ac21506920bd235fc3ff10a51af614482e501611ad6857841e8d3f06d417082c28d0318d4109826b068a0c445cd83bb22a220648ce46498d820a142f4462980de439a311c207041a02c2304d31f06ae182436681dd25ed179e142874e8b7316cc0e685a0843f078c10f4589868a3f0c7a891188b0f18ec31a8a94863704642dc42d586360b522c2c21329061e7c17a458184d6098c52e44cf8aea1b1435940338d9e1b44110803318020d3426741eb85c20734a8640338d9e1b44110834d0b0207ac148868d141a434c41e883f1f521d242c2912714fa1fcc13181950066063a2c2c2210d9e1b440a581c88b030cac50641eb8d9e1b440f582210682133e14886ef0d861f747ae877117d614242898bf325fa2d720f5c2910da21b3c1108c01068e29f4a1481c98a2a2faa004c289058500160f580090eba026c0018005039112e6099915e843f19442d883af01560d5c12f821f04362024013810b275112ae1a4911a802f1b0c2e4907324024efc7a586e507c604e400b44778282438a209c86d0b920e7c37284d509790eee109863504d6510c99c4241842a0c5431c82670c2209043cf883d291e0d3e34894f8857307ec9da42ad88ee497a13dc3730fa6205a114c651277e3f941d9811103c253f43b084d2806702641b7823f05c2073416d818905ad00b604a80970036442a014c27b0a2a00a2015c63b20dd00a613d832d04f60ab429385291242237c42b92eb123a0e8c213802d0056216c49486c5005224ec39790d90546127c7598869057238d2014c85725d6247443a8fcf0b6621243c18861005200b4114826104d600cc49842ad8a4e14a449088fd11be0d3c9d98f5908d224ec42d89290c5616fc3ad8e070e7252f4498814b111e184426e88c284f7215c13d82ad07764bf4016802f0056133c2fa86250c5221dc42c88710d7a142c55e85b510d61fdc3ff94a51e763ccc3e587d11106219c81484b910250eee43082ad855a480c39a92fd0052))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4c0c7807904e2009c0d8844485a7062416984530bf21aca336c0b3000a0976954818a836f04cc0db40b384ba00147ce824f0cda073c05986f9046919b637c80b30cda42440938069249e08d2336c0050cda02cc36e86f9046a230492d466d8166001432e83e304ba48a444c80c30a0b049c0c5425d8166141412e8133225203d406f89328a0b1be411a825da47e097219cc0bf034902ce05980050671138e36285d50dcd0ce67ce82b6816700147ce8339016624bc2128657084a21f4498826b13c1134e10381b2891b123444c40b384ee02ca1d9d23d243a12642694339800a02cc36e88f081d3033424540b3800a235a026c3df0099001605992a9016605e400280d0816702cc0028f3b0bea4c74a228497054e47e4429833a8167197400280b3056e1be47a590c123f245ac2f785f10bea17dc22784530cda0ecc59740b3800a02cc0bb878f01a245b436b82b681a34af43c340b389c613a495e8005016605ec8c282b723f2241c9108505126102ce002819105fa02cc8b6807b067a053407486d68167138c06884eb09d24af400283391e9647e448387f50bde17dc05982590fa61cf219cc24f03220bf4212887906721b9a43cc6a31e72134a36bc6f91e9647e42f886d68e7b36940b58e7a80c301844818ed286730ce40c886b586ae0a2444e86bc89c7001432e8483091b45ac15b4005800a02040c18187091a488c9be878d10f202b2246c0050cba1b5439d86dd0e0e13a495e818302f2197424692a90e79123637c80810082030c802848d26a6110c27184d324ba03743b081ab0889001600286b505fe0a2419b46fb889611b482246b582f63eea32bc5090a3e146c5a54005a57a001479d8601263a125c0a486fd0daa14b61538850800b1b54002446d8c0217e4227400588da4cac36e80050e7911b600293f30df60bf447280e3272e00149f986fb05fa195a1b6c6ff21ed00169f98185000a0f8c32e86d50dba11b4034836d088214b439488e08a5b0bf439d86f90e0e4d4c2e1925d27190db61f18069091a0fc41b685ef08a511b600286dd0daa4fcc0c2865d08da14b422092c711620bf439d86f90e0e4e3444583368a5b00149f981850dba442426986b10936061417e835705b6079400e814c88db13ac1f1846d0b1601cc26980450d690db61f1806900b6134c35882db03f6074c06e876100f6170a129c2530a6a14bc5324253951214b4535424d8cba501c4dc852f113500161b6865d0daa0f8c8cc80051ad20aa41b08d84800b197424182b70c5a1be480280af07c646640c2824d09a61ab446782a9000a094c13389439286142428d8a6e92872a0c2878a70849b0bf4011865d09060adc31686f923320edc12688cf0b520014154436582ce0d921b6c65d07c64664154816702d60db46b247d384ce1f4a49ed11f035e014249cd15d0f0d24de74e816b1b8524ce288833c926336940b88e1a925f43041ef890727f523fe47c817111fd24b646185270a2a2e22495ce3902e2370a42bc7f310ae289248bc3572441046e1a383451485024604880690389001608d891702e2376c6f880051b8d24a67e28fc70f29244e2bc85770c0217e481e440f96f22d9429c8b5a8817103c6db840b1b7d103e20784111e35216e489885a918305540b588c11af5249e493815502d635f2493ce5102be363a491c26704d626c2169c18f05a6062a478c561295609dc8c288f1124635ec0b88de6924723040b88de10cc237aa460c8c11aed23c6478815f02b635aa478c15b02be358c3308d6e90e7248c43988f102c2377a491c87311e237da490cecd1e0e198477f491f923e39440ad8dfe923f05540b38de8923b49e4657491b82da055464648eba5ae231246bc8eb11ae35d40b88dde91af057c0ad8d6091a3234446b8dfc91bf1b44291473d855222fc330873d11a3059c468473d855222fc33088d70e79047608e88de9223036c0a648f591ea39ea487c90f1222380a487c167121d230e5c7850f174102ee05a80bb1b9922fe46188bf1c0114061238501067924667bc9004922f356c6b980051b01245682c9130847308e48c34913881e102c6c5491182da38a2487c1731d15243609c84f082c7058c6d2490986fa1282439c17311e2056c72547c590e61f140aa8dec920f109431690c108420fcc1cc4165829e0594730490582a241fa481ce7b06c63b0203bc077193d24066598155193123ae0b3815502d6357a439c1670f8b21cc72a436b864a0ca44dd40b39db63aec7748e451bb202cc475436986d61f1473d83691d81031e063803091ff36946e286611b8123e670d8e3b0cc238da254ce1b09523b5a46fc8f911be37f244cc3e30919141632e94071136141444c48fd818200c247cc16702aa379a47bc5cd00e50c1e183833c91eb386c0a78e5891e73a5c73d48f182ce05b40aa8de48497092c16e48ef85624322476c5a705b51ad635882da84734be411c416f82de05b40ba8d8282df39cc0b58d9e82d305bc35a8d6302d238320b7ce731b0605bc6f9488d87e218b421042398e5e08e409382390266458c7bc82390266069407a801b111923ae08b800484730d6c11c46b582c605946cf4657884a48fc1ef80e3116605349f8931d21c908e647582390cba3de4802919700ba1c9c2f785fd0cae04b403983df0d6923ae7bc8729047223ac8ae817b11c2) (ReplayFast.packedGroup 6 0x30b2335ca0506222c42334c1ab0e7619a20d5c2b706ce06aa2a4c61f29f506ae2a481ab0cf9182e35c868a8357182c2a482b7035619ac406467f84365312335c3450cd6149c4fe92ed1716190440742f18a522782141c213101506ae5fb8c2f03562eac5eb932d287d06ae5118213068a1bf4320950128f22b6c42488451e9e1a64178946505062ddc1fa90fb03564f4a33ecb290cdb149c584447da5da11f2335d32d0e7d182ea178549856e0d9c336835e854b152415241ab8dbe19ac33885cf0586182c0d594f68cdb0c4c194852113a90d9e0a586f286bf19f4336435d86ce0d7c1ae8e7086cf39fc1b38e74854b1ad41528e988cd319a433f45498a8e152c2a48e928d6b15542ab8f228d034cb40f8467f9d3a1554792467d8a8e152c74346758f7a179c4e1466d9d12155478146698a8e152c74d464f8b924f4a30dd0ab1041180e25a8e428b870cb4a0c8b288b832c0c22b8af8836319bc0d8407fa552025490f807f089d16de84090af123d166e8df81110c9e0a7a296ce671b86055c71c45079cce055474e4501942a144c4f044eb96f2144c60844e9956227848de8af2898b142428f8b6a89372e0c22b8bb485430a8411289bc893319bc9af447d89ba29c2220d40d15b509fe5938345185906c633b860a805f0f9c1f18688800b00bc3569519005e0014300877b1e7d001601785770362480c00281cf0e5246ac051863b0d9e088413f8b27144253fc606427f8362480c13f41b1805e18040d84403a0723af21ffc041008e112a1d9c1e1004d09d6139827500e5033e1ab91ae805f0884067921b019e470c017800512ee2f54615850d181a125c19d86bf1e7500be11080cf2386033c002921b07fe2f8c1d9921b005d0ffe1d980cf000a486c28c94e4819f0884067434b8d762b0a067c0cf24060d2a052c7330c4a02921b6c61d09b90d2e1d982b6862f41a436e831685b30d5c16c43178c4e509a181c343291d0c061ab8111235d033e067873b0df21b5418084971e7610041ff852c8603001413f82b1a8462f5213fc00504e3146c101c509179504865ea852516e9033e09082210df208d419b8111019d048615b8f9d02960eca068c345068e293a067c2e50e9e1ad48d740a5a94e1a1c23e885480b73d44255404d8c360c5a017c50717950016002804d00b613a427580cf26c6197413c85750aee3d149038f3d095a0294370802f252211b2017c03d070e15d42bb8579076e00bc46585c102aa31048b1803f82d6310a017c03d070e4a340178d471a0e312c6558d3903f204842088199007d033e01e838711d102966a4803d070e15d42bb86a10cba13a427584411e8a11b433f88ca80b7197400283e3009a033c01e83871e7a17e430186af0be23c9c3d9827903fa170c0db92a901620c0412f404d84fe034436180a50df2016c1018659009a09c405586590df6112c22786b1008e0ff44284203800a197413c40a581a2001490386f9046a09fc9b187870dba1c1c36184e90cba09e405283350606080c158886b0f46131424d90d721e600740a68f648607034405286f9046a1af2118c653271902960688005240e1be411a827f26c61e1c19b944b0cba09e438386c306a24fcc11880a5080612641b688d684ff03448b586dd0c5a13a437c805b000a197413f8fbf04064c1497488ef1166015c18181bf0ec2133a181c05b0cba0014068916b0dba1be4274862d04fe3efc982918f04f20cdc10e8303069622e213fc27f216246cc00f8461a47a4d7a13fc27f0841110602088fc87e718149c640d1800a19741f9936308824df439d9207049e03447ce444187e61974220873b08c201042804461800a1974220873b23124fd2220c0050cba46241f99363049e1bf411a8786817b118405e845d168d0fce97582b6876712dc19d427f87e64e5202dc0050cba0f8c8cd922707e216dc37c862d1146197400283e3244e466c1f881110b6e18b479386f9019e016c3c2859b04063efc1d9842323661104334405b80b6011c7bb827e8b6f197400283e3244e19b4911873b022219d405591170b6d19d613b81908cdb197400283e3244e23847aa82b68b6f033c1f180410b6d19a613c88a31eed16de22194170061118623080bc8b3b04443fb43a79c5a36cc0ab8e6286c719f470d405f80be0d8a0b1c1631c350e36366938e86c73b041b18ed280a74aa48578192807f00fc3a680530eea1eec1bb838d074d131e40482d8898718d42db448d830219a2222c82d22f1105e37a93ee87f3082c33a42ad8c960ab200bc625002d0e16309868085a7192ca4f42cb83f61672138c3f9070902f65d6845916f102ce57a85b5165900160028797000a02cc05e80bf232502f600286e3017a02cc138865d01860b2c24640bd8dc20012059c005016650b413b80bc816702cc00286e10dc609c647c816711e502f637086e311fd02ce32e8005017a02cc088827085973d64975848284e323840c841b19e760ada05ec6db0dc21be40e7870922d617bc2fa848308a6130c9608d5481673e7415b818f0dc21be40e782cb2962062a002c0051f3a0adc05e86f9039e08d40599185000a1f1405ec0051f3a0adc0599185000a06c40db8127017a062a0d8c1b10166461400286dd023906c605991850cba02cc92483e31112105c8cc83850e0a1c1c37c80050cda010c26284c7021a)) (q (ReplayFast.packedGroup 6 0x9fc0568bf9165630bc56e84af096618441cd40ada85e00bc87d833b1de6504c6908d1f015a0ba495b8e29068a2a8c0778b0887371aec3aa40ad805e43ec37686e90b661a9416b9067015a03ec1cd908515b5176e59785db0c660f9422540ad815a0d2e35c834a815b18d423b861129f21a2c41e883b206e1fec3ca948b04c21154a2e80ad0c622fcc5ca842d102518c629e8b8b1576514c5d345fda85e1cec2fe82e506763bcc7849413112a087c987931d03e117f639d802f0dd21b1c19d8ef32726504a2e3cc2d164e2a3446f8ad88b2f4acc9f181e1075e20022aac6c5238d151e19d815c89f70d0c55244b98d821b6a24cd129067621ca242d28b1945053e7148e8b029e398223bc6d10d9e2fca02dc34900b6205a1ccc50314164e6c50a412d908a14543a0812c86d318d488943178a1e3042179c34505e63ff2162d1af06750a069ce943d27d509a6541901d1429092e3d08476836f1dd4a3c412d8a2e3022090cbe90a2a2fda02ec5551b5d00be01782392436470c447402f805e480c02e402f805e0ada06ecfff04f100be7bc8883005e13ec8138583024103060c782cf031500be02e9203257a00bc44188eb02960cf203bc6b929a901760178f79232e0a02017c88301ba017403b8183005e13c4096818b030600bc2788133123e235c06081f083071ccc15b407780ba03744418077005e13c40998f790243409c125407780ba03747bc86dd276613f41fa848510b1017609080dd1106017403b86c31ef20c5c38481330bde17d40db84f10b2e249a03bd1971ef2220c12787c5097204cc07a87b50036171a02ec12101ba465c7bc805d11061b8436e83690af617c4300923f21e609a4211891d030601da134c501012e09a40aa82c486d31cec37c812101ba220c11a83179b12060c48f412182420374441805d1ef21b0c37e8139046a092e46b85fd09f904e635688b282431cec06e88830f8a24042c184fa81bb048406e9203056d037609092030242220c0a580dd005e13c409c833d06d10376090888300ba3de495e831707ea092c37086dd0daa20c427c86b12a1a06a40d780dd09323e0a18bc14b22ba0cf446241218242220c7bc92bd215e4202090c12111064af47bc90af03060aa2090c317257a3de44418121294624e2090c24b0292052c18b86c30df24af47bc805d11061b8436e931d106204848f0862d07ea0c3427c86b107320f8c48c84f1127a200c0968547259618c47c4950d117206a435e4547830e151a318c62d0df204f40c892cb08a60d047c486312a1a07340d48fbf01621bec133877b17b22b743ff80ef1c311dee3a18bf315ea237c56b46fb949a28ec53d86fb15210e662e383df07311dd67a882f482434af48ae8899055222fc468866102410c5e15b8883257a1cec0a5833d121d058e0b18e7a8497028c4a3877a8307215c135877481830c5c88e40ad962e22745954081810203040c1824b0159164601183f303060204263439987ea127406e8399215e164421048b997ea30b48d58b27151a2b64369852291671abc3bd93e8916312249cd48a383b64aca1f9c44b07b2244c0118051166216a422785f507e517ee2fd8605089d227629e8afe911f30ac445c52717a921e66168bf50a7a2ea242dc85b1d8521de72d8e1f02ae36a23ffc8bd185117f637e85f50bfa0fd475f45478ffe131a24dc54709350a867618da91dc63dbc70f82a11d5101be037806709151ece99e87b310d7082c375485b9dd63aa44478da890a70f443a2437b87ba0dea39fc8530e7e4b8242cc5f50bfa1a12429c64b089e4b842e488ac905b17240e84827858e1cea3e9d2192296112c328849d25a64f421aec35d1d06239c73e47a38d76190c345478f9f1609423c2c5c50f991dd6a8e8c2c8ec32164548474d80f6244239fc3db08951cf65dd8bd90a722f12334c5cb0756432a301cd8702be392a2aac16b1d15022e0458b78894b389425184a51c41126e76e85551cf10fb60b68876871318b49f842598192457205ec0bd0935081614984ce83731b1c8b441ab8d721adc35d8ac4805b077c12c4025804a1a842f88711056e00943bd9026804b06ac334802d058e18b4275860306620b1c31685f71f1a14040dc87cf040a009401084a10a2106e6191863504d64c2c09e932b03710c8e6068b750a162f520dcc1b90646144c5ad43238a720c8a0dccc0915a22d940dc838902dd0c8e24a85e520de1df442287e109ee17ac1f68b7115620c8c8504603858e0cc431684eb0a02180c0af873d065205041dd8c0c8c071404301873d963a144c5794603868a438c81c884d0c060e14207827c8c072fd43d08c0c805b19a40d58f8d058e0cc42fa862d0c0613fc24f851d10e600b407a88db0c523c9c42d816f13c209ac5ba46038e7a06ac7c682c70c5a4cac46281270c051cf60d582c70c5a17d439e84ff10e6127c07c473da4ce4cac46246fb8da21622334c1ab0cd20b1c2fb8fb28deb50dc52546db850a0c3c41345e78dee179a334c66906be146c19489ca8daf18b4163466986260d7a301c28905ca518487c41ab856e0d9c33481ab0e760adc36b832d1d162034782866d068a1b6c42286030a4e2eea301cef30da2180ca358fc28db73d3c3a08155105d180e9d98f09030a180a36bcb29185e30ac1898e8b02d60eec51146bf8c2218d4a7d46b5817a) (ReplayFast.packedGroup 6 0x902017c08b015a0b44017426986aa1c942f791f8805f022c056802f0e5243ec13f40ad815a486c04540ad811602b40c4d3ad056d04b69eb85a2815b022c056812186b60a2498191af05ca46fc09382cb016102b604585c306b64df43c680ad0242222a056c35b0f1a4df40568bf716522b6c5478bd7184e0a1424886c121da1e7466b41218cda0d2c3088353106a3dcc41d81210a4e2b0a090c12119ae29ea090c28519ae29c49ef8a8a815b1bc437b8b288117048404580ad241648aa056c121015a052c915408b824202b427584b3011504860c480ad052e0bc4313917505f60624178802f052e0c5c056828b0dfe11dca1a82690f8e087414c83510afa400c88a8d0d07d20fdc1e3813d02422fdc1978c0e8243048428a8b9d1f9e04b42e787cc84d30c242578269181e2a3c24a8211068e098ca1b822d9092211442687830fc21d241b984410bbe08b2134c51504d111de17d82f1005e062414b831703e2423423b42fb85e20a5c36380ad05f60cd48f042fb815a0a5c145942905e200bc0c4831705f613a425c8a8f0a4e29c2274ca230a4e27f225cc811039a0d3498142fb85f614f425742fb82960fd427f86ad106e1bfc27482fb0e0612e448544e99a1a2eac2938b8a85e3062414b80ad23fe02b40c4829705e2093a257cbf71416407453d44779a221fcc80e876085e300bc18b828b285247fc17843178c9e11da178c14b27660c5c424878305e212bc80e852914b50bc61788a22865f125427b87e710963f3c814930f174d0a5e0c49203031202b4017942b067e13a41848501052e048434086d1065e25ec547802504c60d1ca1b81950f590a5e3e3829906a2400c14b83c70d291406056824f09d30cfc8ea44b98296407c37944af96ee4fac547440f908a1f849e484f6862f474418b8fc2865f187c28a8ad10f462a0a184ca230a2a28520c4c0ad095e0624184862d22e90c260568189095e0cd4993943104f20b8c18485010652367c047840f1d990b8e19a91d4831312bc05682e309660622171c4b9056212e425780ad09d20b8c31a85b90b8e41bc42487830bd20cbc2f2832f224e3f44a18820f02be4ce22f4c50f13f9171e5e28a1501de09ac1a68291224e419c13c8a8301f60d1c70742e385c613a6561850f15a10b8e09e85c702861b442dc832f0bca256c17184e88bcb185431a8539092a41bc2f288450a1e1df440c87e109ee09ac2f583ef0cce4ce45c58455011a2232274c6c323be12841c0839109d23024794934b1815171e4fe850f142916e62dc850f0a262d322dcd4011789167e2d9892889d328545418c09286e50f498a44b9815a12bc259c34d0fba477c1e88770895f02b415b8369869a20da18bc341106d05767828e43096a3c22056c0ad24060574584942502ba02b45938b17005e273c18b8615165609ac36888cd27a616cc494834128264c0c0ee8830862f1b0c19b91e10fa105761b48bd902ba0c5a1b4c0ad24060da21ccc31304f50da60ae834505620da47e2827d0da2507c39e4369868a2124422884d0f061f847a7874907310626a0f8bba82bb02b4901815d015a1b0c0178c2d03120fd48f08a25066e0da430a9413152211f49ed935c88fb206c4118f4f0efe1d24281418997b214945bc415d82ba480c056415d815a00bc0ae81890d8611f45fa8b5b070a282a0c4c15d015a00bc361818908fb0fd48f0833706d30d5c14493d3235e419c37781270d7a1e042c78772831305740178189068a0d5c9e993030b6607340f1950b184a287c1c28b7283130624a2f8369050a1b041a285e886d32ac456c83851381089e3098226859f124425c415d815a00bc1b494130d8605745fa8a7b04ce0c4c10a91550e2e0dbc40c82e10dd616cc4408a0a82bb1b44a09836902ba3f0c4248845109a1e0c7a78749059e1b441b494131f8621147a7831327220bd20c4cbd5169a0e144fe415d8da2504c1b4815d0e3a2124422884d0f063d3c3a48189059f2a3428189b483131b441b494130e3a085413c9431108607340c4828905ca4c0ca8682db02fe049c6c44189842a21147a788490f06517c274881726ea27020aec15d151a26d41c28a5a82bb50c413c853d015a1b0c368941306d21be4017847d02ba0a2417293d31f8621247d4878b2262073404c93032a1a0b6c3e9817f024e0f94444890482bb00bc19b945f1d86339c7658f9b096a38fc0c2817f03120b3c0ae921f0fa511f643c8b3f04ce184c3c8892927b62aea220c15509ed092e0a0824a85d305049b7427f866e1c32056c67d015a00bc13f8bf7185e2f5c24886d105d20d5c4bc8c270c760d147e18849108a40dc25c8adb27a616e498142e98da22a3c1a494211092211482390371e9e0ba49e985b30b9e17246108c271e6e21d42cf8b7717560e7c16942e98b86110213fc80d05d20c841ab827e85d302b401782e926064f4c2e7833d0eb50ba605682e912f211dc1a2834b064211f429392ec88fb177424082850c762b5a174c32104ff149c23e40ad805e02b41748b2b06ae30b4617861106822a44818827f15b90ba633e942f015a0d041748c2b17ee1b447e288451e9e00bc1ab834104fe1102174c2e9064202b41ab8bf5005e09fc2e342e9864202b41a0861109ba0d5c53d91b90da253d441a427f8e7643ea056c73b285e17f401790fb06763c247798f051a3a))) (q (q (ReplayFast.packedGroup 6 0x149c5a4407780ee06dc12fc52714ed06de03b83210546097a091c349036d01de39c8077058a048c1dec5290af90c5e1d1904080ef01dc162d0d907ea11eca3986a30d6215940d183c920fa1bbc391407780ee14a45a342a38a7a149ca268529027a482c52a425f8a4e298a091c3210a4e1374434853d0c3a3db409e920b13b501de10a83210da2190c1a4852709ba508438b861d108a20d47a7882f027a182a00ec02f10de00742f5801d024601dc6018b1b21360d147e28849108a21347a787830e92140c5084077803a048c03b42578a2a032e2938bb880ef121c05985e90d9e184431d807729f627e2059c52717790076091801d016630f45db89a1166e30fc10280cb183d08161d1863d0da615cc24a853707de0c243f287e30f8640dc81f843d086e117c41584bd0982197c22d85bd25ca165420b875d0432026a065c01d0166048c065802e837f1bf417281b921f6160c19e910281972f9c8ad94ef176e30f41d18525263a2e141de83f52416032c77d83c902ee0b12065ce9102ce05542b48e35257a3992059c123003a16c42ee85c3062e02cc19085270356201406541ab92823d3c3a0876b0a2e53e45658bdd0d220c0c4188a77037e4c8a065c6d30ae61bf405194c910562f742d980cb051206e417293d30b065452065c9410dfa1844565839b091e081441840b38a4e2f8200ec123035600745998bb318720e8c29e8fcf10ea211c2d9903f06260d143688be31f62192426a93d315c900760d58123003a00ba040c1dd04ae020412f401d819611845818af5074614f446c902910ea21242d980b30f8602a457c90d90f92482c24f801d0f9a0f8427f40cb81960a8c4e886d10e2a2124422884d0f061d247a787e1068a4e6c1fb42d5a1f608d458042a3891214f47e78849108a21343c187c31e9e1d2416a83a301520c4c19e8ef90546279c1a2850285ab12247e7884d0e9221147a788490f060d142818a2c8357048c0d58af50c761b4418c8611065a13a429e83a31f9e21d434588470b661a3c35c86bb207e2a849f284bc8357048c0d582d50a2a120216ac3210196184428a84dd06960d5c9ec82d486971b4453784b914c906ae0d58321069614f4293944d0a5211da0d5c0cb0355182e9058b3883570c8430884dd035614f47e788450e8246e4286c357065f0d1419e8eee83571844368807729f627aa091c02f02460cbc0d58bf1180e14345e141ab83562fbc2fec50f178106ae0d581e38a2a2fb20d5c1ab0a2a2c520d5c611064213742fe86350c220d5c0f19157260606ac1a9883d0ff640bc107914c8bfb145453c432f865e17ae60385018a4e2f0a197c32f18062f0458d895317320c4c1a285eb0a022d822f5c6410c2650e41078215299a2a042d985c506ae468c5fe826126cd0cbe19785e98a4e2efa2f2c20f205d0cbe19784868a0343643e482a32416140435881e12a1a1b7c2d744878a4e2c12197c32d0c6a184426e834510820cbc107868d29f220f43fd902f0487149c5364123805e048c1218bb7166e30fc31b85e5183e05041f783090fca1fa481c84871469179612189a717ce456c29285011709177e7b983430d324402121c2430bbb149c58942438486170a2e3c5151839170e28a85b98a4e2f3a121c2430b63149c5f24501a1b2482c15187c90d6207842d7950d0dc60272121c5290afa0a8c293920b0292436424f8611127625043e4850114ee0d0c121903117ba1e14565457d8a4e2d5a18bc5271721048e01783170245118659082278a1e2c42091c6d1024623645818b331622190429e871510921fec2878b21044e2be486c87c924160a8c24f849d003a140452883e111b213fc3c284608a03194c0ef85b088c352d40ca8b2d0c1e4fe49ae84550b66159c23085aa89ff2c4419d8aa724ce430a113c7fb0c26116411393f90ca62942091c123068a230ca3c8849108a21343c187e11e9e1d241848c1b07ef140c50c412386260d140918bb31f9e21244228f4f07ee2e0486c920b093a04f49d2930f15350fde32085e328ca28c2091c34506261b447e28849108a21343c18f4f0e92140c244812313ce482c151813d274a3ca44db41238a7a1b441a28fc5109a1d24423903f10921fec3e187bf0bc60fac3098459110a089c054900b28720fdca45843b0ca609b41378219013629d43ae849102464602244c6d1068a3f144248783109a1d244228f4f0a0627d2215c48906110fde1a287fb1f52085413393f9290a10ac8b0431787ee0c5a274c52715f90c5e18c8317095f14542938b068633149c5874317895e0c5c19683410c6a18443688347063214f434586b9015a455c52343198632291225cc53d0c150c5e31a8297106a3ccc7e78317068e29148bc85b323da2722257c6d11f8a21143a08297065a20a435c80ad0a52231c2e2883115da007401087cc88ef04f49058b5287ef0c8436883450a2a0fdc23b84818a4e2f2a23bc6110c6a120440786b913f50fde19086d1065e0d2c29e879b027a482c29383c78a522d4a1a5c52717190cbe9ee82d08633078c98142d5868a145436883191f9e211416a852715810c6619083170bba0a142938ab6862f1ae435d8ab6861314dc17442fb93a22b4c1208a8685e32b4c3c88a8685a30c843088fc509ba21143a091b8852f45f42938aa084830c6402d40ad8d721adc585408b8686) (ReplayFast.packedGroup 6 0xebc2b5860507fa202436a938d0d66062c072838280b719449df822708de041c43f805a820f19449df81d480b7089c23a846f04be19449df874503fa01cc083813b00b6110c890883080b70fec37e8651277e114c0c583af028a0524933880900b5097e32893bf0f26075641885cd03aa4aca12bc8010d05089e32883fb08920eac1d792190142029c9df8745101207f43918073020e3d5c16d85a727a107f62e688a283b307f497b40a386ae02ac99f818f014606420e4c1d90b9a16b2015c1c9153e2a5c5408a87116200aa0e4c1c9044e30f41628c37187e1e7c3fd8466844f085484c909b23b9072660f8c1318361c2c60b41af83920d0c1898227275640e40d7884d18023f9c603422783920d0c60f8c1b16da426c17882670c26167c9e941c9950e144c52f41af82821e842898b848053007497c8028832f041c0d0818c80530074017802900631ce401840b388e602ac8f883ff0e72178439f847104e900c6a3e81a1034611cc2b283ff10aa13b482986890e8a00c48f886a5248502b632583c10c4e11cc1ff87390bc246a4809408b8e461b92014c029005e00742ee8319065a12bc1fd808b15ea02cca7c82970d7202b414482e50a52231c9d9931d10622bb4a86931f035e18ac0e691b908720d1c13387428167022c57a8077106a3ccc36794370a4e291a045c08b0da2121a045c4af0aee1bf40458297051206e424f849d00b5022e1fd86350c2220f441a87fb1e663f141a08197048602cc19d832d043e18d4a1b8a47146e03bc0458e290886178407d41978ca24efc7ab86b1276620c42cb81e126990386070943714910386368906f0de9028e01180e10c11022e32893e3089216cc22a88ba8053007401780290116028c9b2824707f64c74a2d40a3832e140405181c9037e170a0f1c62321510726190833b1a3a072454e8c3b17ca2b9c1a186d309220a8a0e4c611039229dc54c8a4109221b4c1cd41c98c220d0c81885271595065e1908345032e0d5c19e8ef2832f0c841138197059a17a4367861109ba29f20cbc1c9032e078a113c6d1059a0bea045c01d0052194410f82270115090e32893bf0d8e1d3c87d90c50b9a21fc3c9856a811716c4045825e844f194412185770da2089c0df82fa8333174c2ed40b387f619449df921908a6115423a83d70cc61d142d992b30dda076c3914029803a00bc0cc828100520e6405981c903c6095c0cbc3450d9e0b42059c197059a1b3c0594281803a087c3288199048717a4045824283330074017828103320e6603b94ca83df144c5ab4199805206640f786d1035507be17d81aba2b653720ccc1970da20b320cbc321084e456c5f28a7725b224fc5f081ab0c22099c1a187890f52206c332878b06e6199c29481ef0b7606640cb9356859b0c842c383451f86149c168884514e63d3c9d9813d05e90a06328821f059a0a0436883990a2a2a22140c21f0ca20bec14043998116171a17dc34505a21454542901d142d0b3610f86510dfa3d5c358849f093a0a0402d86d1044d016e32893bf0aee0b9402d8235024e4f4c16d85a703c2213a140d15b17ca022c53b4227868a0b341688527158d087e44a821e80ef0d5c7ab86b1093e12741e884450c11016e19e8b00803b00bc00e8731003a00bc02d80770502089c6038bb7183e2cdc29b82e90fc612544d3864d0e7225e40e18c3d0b262ba436985e7186d089e17d822705f605044e88399173219041f783bd8626450ca7182f2873327441cc42fb93a22c84189850c8503016c257851505f60a021b6c52916dd0bee1ab83210e720cf484341c386ae46bc3a781270b9e1e0203bc02f003a016c03b846100ee00bc00e805b03862a7c6038bb7183e0c243f49039058b53bc9d541c3803a0b140a089d105f62e6454083ef05f20c4c0e142fb8da20bec197c3090fce212c1a2947885f73dac53442c593a200bc5f78a870da20bec5d0873906261b4425588451e9e211c81f8849206e1b1c1a4948f0d361d3c20985b31056305a140c05b0b7101de017801d00ee016c257407780b601dc2e142578a2a2fc203bc05b04ae0c8439c86d1125a19041a282cd1f861454293884515821d043a785170b9e2f1a02dc07700b60a041b694d28503016c1b6807707ee016c03b836d06ae0a04a4c8bc085030ef429e8313065d016e03b805b166e2c6c5818a510da214f41628af90502275202dc07700b60b141fbd36917cd016e39c82c507ee103402d85251781016ea3b84170626016a20bc53d0da229d4248834528f221244238845206e40fc1678a3f0d8e1d3c20985b310562a5a02dc53d0da20fac10a83490956016c42488451f5240dca438f4f0d32202c306907b082e1d3c2d9882b0b9e30c220bcae306762b7c1d18ead218e3be2206cb6114be2d54368853d06261244255805b1092211c55a9037207e1b1c3a784130b6620ac5be43f7858a0ef65c7852516890a8e37b82850d823df203bc077077a0db415143bd80ee121c2ee86d10a4e291c80e89ca854714a42938aec80ef0a8c03b836d0a5206da151c07706da0a8c1de436d8c9a189c1fa847b081a108410d90dd00ae1f22151c739058a14a4151853d0a4e0c84471944d027a056c41885071c7200848cf42a38a4e2ce203bc077058a0a8c2948a5685470b1403b82a30a522d8a162c73905890a8e190836d036f)) (q (ReplayFast.packedGroup 6 0x16c5f04077a68207bc5e740399746143c5c8400d805606fc0c3800d00ee00e404d850f0e6a070c5f6409b8a1e026a091d0fb235e13549ff409b8922190439a92fd0d8e0a6c189834528f221244228f4f0d32048ca3281c3142d00e6320873525fa0d1401c853d28f210ac4fd8b4b17960c4c1a282130c42193400b880b0ae62f2203bc7350386026a006c187005608cc39a92fd0e1a0c34006850f0a4a0d144ef83bb02be4e1a006c63503a6086403b800d16950756312926a830f06fc015873525fa5164845932b030e075429288fb042d07564a08216830f422c09e870d061a480c8fc818703aa2d7c2928bbe83ab480c0ea821b068a51e44228f4f21c621ec10b421b8a4a2d0a0eac60d17b62d4c5c693170ae20d1429e8282830f422c09e91f90c1a1c34186863503aa086410d83450bc6061c113826b0b0a11f421442278a4a277210dcb3b070a27b210cc9f9070a2d220ead08b0da207541a28fc51092211442687831e9e1d24281885f042f20c40f5c357275d075629e8345030d074e4f58385167104fe3208076807301dc5dc400d8626184c1a29439042e086422c83eb0c6a1b4429e8fcf0876212401c87bf110a003409f828705e506fe39a827e81372e7c5cb89f3068a092a03bc14107de14ec1de4065a392199c04683e92939016e794930f070221b2006cfcf10921fec3e1853d0da21164054900b08760e84137800d013500ae015807700b601940df850f150a29e45328313068a1cdc368864128f221244228f4f059e1a6451c941114b251944d941bf94c629bc1978a6c80b701dc01581d503d6124c0e4805b0c5a50440df86450a1e30745f8821b15a906fe2878ba280b707ac0df831300b6142c18981d31435086e1a182150dee0a143608cd70f3e1e747d490ed20f630620dfc1bf168d07ae5c88bc3179e2f9418487370fd21f9c81c81eb25fa2d5a0f5cbcf02822e4432282150dee17b45ee8f81061a4e920ead2fd00ee00ac39a90c103aa07ac287852516d62d6431286d10a7a1c2412086c7155d07ae1a4821503d605041f7853b05f20c4c55241eb86922d2c5dc8bc72a0651e20eac1d51672144c5c441d58a1e149459e41d3a7d618842ef877c8247211c81f853d0da22dac557841305ca0c5c5b44077a5fa01dc015920314e6149452e4077805601dc091830d03922092091c02b00ee048a0e4c737248d048e10a86f70e6a480ca2c908b17062ed461a813d274a19142b8947b146501de39a920328b2422c189813d05ea1e7c3c1807702462d7ca678bfa80ef2d0c9f589f280574bf401540659512143c53b402b80561cd4032831300ee016c9a08513179d06fe5d1850b172101962a8806500ef01dc289852514dd01de52c850f14a901961a2865d04fe09e4386830d042a01941339155224601da032c2670626197437c827919f643ec1448235027623d2015c55100560194a3494a321b2482c18687050d6252bc53b813b827a099c1a193a50f3e3dcc7d487a71f5a07ac1b740658056154439a945923f2422c18985f50bee04f427c86b100ca29842928a7680cb1bdc10a8343274a1e7c3c18fa91f5a073409d806507d651c4a2787bc80cb23ec4f48831277a019209dc9f727d62d1a015d2fd0cba1cd4386908b061a04f4995827902760d1401581870a7a295c1c289b0830f3c3c0bd8936805700ac529413b86920bd47b987a704ce01de9c28da480b708545a38b6f16c6050424a83ef0a6e13ea015c385135900a610a834922a1007600e92f9005200ac00e802f00b62c449b28af900ee142c590405b805200ac59b802f003a2944a69805b015a2cca02dc02b005e0074014805b15ea2c443858b2d030e18ac23485bf027606be70392a92a3d016e23483f1162219441e0906b0756016c0c3c50f164100ae00e92f9005500b610d802c82d3196433481c910fd00ae00e802b073200ba0a2c39705ad04ee8c784251c0e41aa060c77703c9016e90590af083900ae017801d005611a4123802f003a00ac237847507f6016c2b182771eae0f24429916680b700bc00e802b0052016a050c47509de11bc3fa8f570d6220c4269879280b711bc234847508e6016c05090fb067604ec8a591670e8a0104060413ba32a43ec12c9267215a05a2050c46909de4ecc7ab916304b21ab446281bf0675016e4c9846900b615743ab93b31eae426484d8fc3027a096435186b1108a3d3c87180a10b661b7ca8681cd2a1628b2050d3d30dd60cec92588c4805700bc00e8029014205142b28145027600c40d183ff00b613b4391874509c600aa0a2c13b006206840d183ff00b6158401581af07e21dcc0a281498baa3f7209dc56b0062016c015813b0acd051636283ff0dd61a4c85f93250e8904ee362803109de1b74370813b093242b419e831304f2012c07a8b0082770ffc1f981870b21028600e802f005202841ff81450aca068c1fd84ed0e463d5c1e48853027505164c983fb07fe016c37b875727663d5c98e83c92132426c7e1813d029205dc0bc848f098e211c42291af23e2112c36f8f4f1c0e438c44386748143007401783ff01420b9c09dd3b31eae20c435881d32a19028602d856707fe1c8c992931d1661016e050805b08d2091a050c0a1020f19449df81fd10fe03961d585cb27c502862b3805b0ca24efc2bb81fd0e460284992844f23e2) (ReplayFast.packedGroup 6 0x3bc71c40a986d21bfc1a687dd0522307c543834715a6419c95b946d1799019e016806706d216345e740a3a7aa1af2047c3a30f8640dc21e874b0b45019e016802700ce0da4068808f0a4e2ee44fd86d10a7a3f3c869901d108e1a3c537903f06a2048a047c83d106a40dc7998fcf069a1f7437f93030e9e43ec11a81cd045e16cc2e285a117d5019e033802d06d216e2033c02d06d2032c03383691f9e149c0548ac080cf0cfc8ea80a2804f00b4017808f004e019c3ab84f313a203cc2fe83ef051612547e78845109a143c3f0874909ee110409e8161222a281453a809b868e406a038c329092a51dc534906f068e0844131822c80cf1454013c08f005a00bc033875705160da45d08bef13a2286403887c705320d4488a81471f9e21243fd864112d21ce404d8c1b16da185413587950b661f3460991d9182e194c2d5851123760e0401340719f9e21343a4884914320ca4543834704c60dcc39c8a870f06286460d816b2965019e016802f00e2456c5e791b70a52019a038c02f005a023c068807102d10206326828b222a4c9c1a88299043a1f1c80187fd0d2a06cc15a808082d30da40dd8bb880e31904196828b1f9e1b4442488450ff61d0428b852700e22f1c4fd89250c3e40741a582470532445439c814717964cec3e64071a36e50a439c8527065a43bc0388529237240744ed40d186d224b2047c02d005e023c0688757067e13cc4e88187159e05a455f4187864a13cc4e8833f01e605a4508834d1e922a041a382631d861ce413c4169892a3f3c1f788450fc2401c27b40f389e6230a070c4951f9e0fbc20740d1805e00b428a808f867e4754047832d26d5023e19f91d5011e307c39c80b39432306c135834d1e922a1c13c83471d85023e8ea82490146190404789bf159a187c368853d0d161ae456040a98d7621143a090d30a4e27ea047c73901523d2404740a98d76434c8be8a1681472e4c4f786d1203a3d24532409b87d63f3c42487fb0f861ce460d861308b202a489793f929160e7c60b8a870b66432a047c83d106a3ea43fd8f331f9e2b345f68a790d7618441a3826727f2130c97a8431069a0a44170823f039a0b5a038c3530d720f1a033d15b16ad014659e808f13dd00e67bd80f300ce5072016c00d25f20076016801d037e00e4017801d001a00b40df805101a22bbc04d8513162900e601c80b3164501460df802f003a003401680d10136028c055807108e6189483b905320660ffc13983db00a101c6006802f003a06fc01680d10136061c0b480d10136028c0558659030e01fc0e1832904d6023c6d78da5066e1b1c03840a3802609e405180e102d32c3c2858b1e81c31b4431a81c301c209ac4248ee10f0614e49f58a4a814709e457889c70b0214e4770409b81a20fec7ab93b32182519c0e4851d265618943ea816901360feca3387d51eae0724351887d0f0e11d40e9409b84f22bb44e38581095101c604d821f00e2028a0c3c18715e1070e4e6850b139501c67ff8071115902ce2878b12805b003497c802f003a0034016850f016501c60388b24813711bc23a80a3013649d2059c0b3005e007400692fd03de00b20dfc02f0e6a0072059c0b3005e0074006850f005902ce017801d001a004c05940d1a8220cdc7e640b3805e0074006802d25fa02cc10c8bbe81670c4c29c827a814318d42c4402d805a004e23986250e6e41dc82983ff0025014643f947c805b014401680a1037e14945b54051805a02847ab86a303aa0144a57935480a33d5c35181d507f61cd497e91f928b207242f787d51ebe01fc0b4878701a20f24786402d814200b45e589250c4a1cdc83b90530027082c8298473016611c48e985e110aa208400982ac805b0fec7ab93b3263a1a8c356813d03aa2f9449a8bbf10621b4418994c114e602ac32c94bd2762516c40183d708ea00b40ef83f900a106fe31683f108d24d149bd92a90f1e547a050d2fd037e1cd437c81c301420764055865d23f247c423a846f0135076632e889b04f233ec87d874f0372160c9c084a8814307640508f5707f61cd48fc94590a3a07243ea81690cba09e449184a883b34c743168469268a4deca89839325520942050d3b31eae0fec39a92fd23f25164386851d265617dc3ea830d02d2072405041d388de157c12d40a18cba09e405089b9095107263568ce90b0615a2050c6d1014105a698e83fb02d102869d9813d298218d41a28fc31092211442687831e9e1d2428189ab21f61d3c050887c8387070c5e18bb91eae1a8c39a8fb50431070e39a81bf2822070c5e789fb070a2d2a0e1c3fb27664c748fc813d26561f540e18169a7624c7c12f81690ad1070e32e82790626070c4dc8b572892281a0e1c6d12982070a051c21f0145070e52a8385135d026e05585f7122e0d5c79381d8801b0074017802b001900e658994a327110036006801d005e4bf401c8afb0a4a2c4a01cc03925fa026c28981878a1e2bb204dd2fd01362c142928aee81374bf429e809b160e1494578409b8e6a073c97e86c30df2422c995892b234e24da01cd2fd15fa1494575400d803a00bc006802b8e56461a006c01d0df200bc01581bf030e003404d81c9282200e49a086f728aa2f3c5e18a0716ae0ba41f7805b042618843f293a117c1026e36386f90072026ca57807681372f3c49d8bc3040a)))) (q (q (q (ReplayFast.packedGroup 6 0x2840a1862d02d20b1c17f819b0a8a250c4fd87c70d863d741358615091e0e0c1ba86670afe0b8409e418782d2028429985990a3614248938a6e82d312cc05041638c524b22050c163014203da0b1c62d066e0b1a0a5c51b1609051e28f850915e101de2848076825b1ac424783a30da640fc403812c827b154c22e84bf14c603f416c40a182960cdc05086d7016614cc192851f0a12131457889df0c6a0eec142815f05e502860a383370d86478428f851b014e4ecc5a98aed0da204f40504147828e052e361833723c202a20a3c3370d8647840a3851f0a362ce20a3c0a71f9e21243c1851b0a3e3e345a98aed13b6118c5a74123850a0392083c5090a362ee207bc51f0a362d22079c5090a362b0200bc7330c8e005a077ceff0ab23a22072c3490806523a070c45729110346017802d004e0d543958654819714842848ad28167147c2848b6e8153146c28f8aaa8117148404540a78a36147c5ab40958c4e11ac80f83f10dfa1f2c169932f014e15d436285d10722173c49e8256811f146c2908ac90f222c42045c51b0a3e2d5203bc51b179d01461f384f08027009c045802d005e004c0e790c12a361bfc36192fd24063e6c03b8051012a14ec287851316a6276c13580f71255014602880a90166526c29280ef16d62d9c135808e81672f2c5dc80f3169502a64ef852513f502560548095015b086c5c6409584d602b42928aa9012a2d02047c08f1a3502b62898b388153276428589ea812b346c077808f9f0e386a028cab913de2e7c0288b8901de09ac70d93631ae1022e0178735004d01fe03f816b02aa35da03fce4702be360a033c06702ce05546f140679c92056c6fa40619b0a059c0b58d648027009c0168013069a3b3a009c02f005a009c39a834d002602b40338013011e022c047801304f21bfc03f8ff9012a0d340308f850f0d023e00982790dfe01fc7fc8095069a03940cb80fb074e0d8c2968347011e14e405440ad869a019c37f807f0e6a02b4059808b82f206840d182910fba0d34361927323be041c17383d110a6066404540b38e6a1bfc03f80ad24ce1cd437f807f04f226e47fc809502c502b613c89b91ff202541a6819701f60d8a055c58113c902061318a0e80ff01fc04040a9924629fa047c89b150902063168469268a06bc9bc407f8ca218b4234936d1f124aa4339402780664be40134067843a3ef432c840900cd01c61a394211f4e1c6a033c279053208dc0eb81dd267a019a019c02f005a009c019803080cf1b347ff4033869a0a2c37f906726061bbc03387390065019e363874f21f6090c10083e70fe2186a019c6c7069a1bfc17287dd1f4a0a2c3778f5d00ce00cc055860903d60e044524033869a019c981808103823e42018c033005e009c0168071069a20dc018808e80e300bc0168027006602cc038865d01a201fa038c9a7015230fc0568071048d02a6054865d15d20c9406540b3806600bc013802d0e720d3403388370eae01fc047cc1b0a1e2f8a03fc34d052202a484d8305028620dc37f807f159e30045f78a81064a1c2c1338347286e2ff442686c5099e1d24289836f16c20b8431582d71fc2128203fc34d05221bfc3ee9067256e20dc0478ad3147e14e41a3807f02e638aa047c34d106e0cfc13c90ad064a3b3429c80b280ff0d1ca5a81671c5501c619f8366806701c4017802700660cb403f4033824600b4070808f005a02a40194123805e00b40138071065a01fc28a812280ff11cc32580ad0bc203ec19f807f028b36bc0b88e288247048c1a89365106e0db2091c32d019503960a593b281c3009c038802d005e034632893bf069a0a44083906703fa2172065c33f04f226e47684071805a01c4054c35105220cfc85a4071805e1ce40168071011f14541a682910dde1f7c240407180e200bc016834d106e06ac019c02d00660d3441b8515065a023c2938a6e811f0d1c41485270d762b02038c02f005a009c39c80678ca24efc072834d0522419c0fe80670fe21b7c2e281451041019e7fc93e32566019c1d581db0286042c3fb4067a7c64acc1d783b280b700440164027805e00b4008805b00ce02a4033805b0bfa019c02d802d004e125427989d1011e0fbc8fa9126804f019c02d8027005a00bc05480cb0a1e2f0428984f313a201c40688a5f02460382068c4f313a2144c03883ef0da212549ce8845109a1f843a484f7088204f40b0814701a1048e23d85ff0446048a0a3c47b1ff23f442ff81238ce642c4a5040d18136279a065c4f313a2032c5408c03068e099c1a680d08197125403883ef215a09e40658a9b136e18541948fcf1da233e4422884d13321f843a4820f09ee110409e837306820c1a065c4950da201c485683ef068e4e74422884d0fc21d2427b844102c20dca054c4f3076101c603889f4811f13cc4964081869a028a033c51500b7009c01686ff00ce0da460f8ba117de25a44e880a90516032c3e3821d05320d4488a81471432016c04086c7183e1b444b48c1b1f9e212442390370ff640fc44085b30f9a304ca648c170ca64344247851080b7286460f8ba117de2db41f581230c9a2e8432089d117de016c60b808f2a09048e60f8c1b01e72c347e740cb86d2307c4e880cb150d034613c8ed281970d1c1a68f0e81530da460f89d101520a441a887c715a61bfc83392b7179a) (ReplayFast.packedGroup 6 0x1cec15386c310a100d60188013288a3e74933803500c21cd419d40619f3a23140bb9144806b00c40098f9d25d609649678196806301849388061004e004c018873b014206ac41380350116021c11480bf030242440474035804e00c439d81ab00c2209c316912302c6004c1108095037a2c940318107020a02f401a834510ee0d5c03b9431049a14d40564063804e00c439d81ab00c2209c316912302c6004c1108095037a2c948c58f8d073a072c0bd8179122e030437086df094a216c031941302360d1c129840a8183004c1108095004e0a8432b9412811f044426686b1037a088409e82df01820492034c8ed0dd5014e26880470edd00c603080130ac615840d081a30e6a091c0888f6909a21a8c023803101e60ea406187450dd500c603085610026044426880471ed21a8c0d181a100621d141ea801300c215840348111034606847b486a300621b7c39a892d0442023c1238563094a03e4029818106ae09e408689211b9610c4764405380a61092018c4d1008e1bac0ab803081e710949af92a926d9030e0a483b480d3004c39a816880c3004c03080f3023a048c06180fb225203247bd84d100d2062a061c0051ef60634061806909a106367bd818a824703cc46b92a901e6070208ec0130196018400980f311ae070488e8469024503ce030802701e61cec37c86c30356209c0d685f10c5a231431490b281e7499c07980610aba004c462818d272e00640c7410d81f2099ca6f8a7481f353845f140f381e61cd431740f380c21574009818d02190186013819901e60184439873b0df203e2030c0f300c20664013873b104e06b437c86c30be2231479390b281e701840cc802700261cec37c8705000a019c08e80f311ad04760d7801300c2047410481112666064208ec11d035f0bf419b411d8332004c002813c80cf4bfc43587f880c3019c03088c524ce03ee46d88dd0c0501860308199004e0c2c39d80f98d8603ca030c19900260014152806711a20aa40cc81b30cc222fc36f806106c206fc6b4406780ce06bc43980f901f6006c89e40678332004c0028199004e0c2c39d86c301e606640d780670dbe04740d9c2710561019e1528199035e019c6c48361037e06ca0e0c193031506fe19b8351286106ce1b28e4d02b637e20d7c199004e06ac0d6c73b104e18b499541ab8026088419b41998026065e2738566821b4cfc08894f1021901a6221806883270444009418f80f604320c6c221002504363bb876f021a05320c4c4d10b4a4f420c3c577046105a6110833a82af172c47b41238222048c0c6413d822244cc7dd4125a31606f409a859c824704441ab9414820b397471181571b5503ce92580fb225249147cd40bd817a1ad2047c325011d032e07d80f922520412054c54f0a9a3a1204ac31306d5022e316816323e101a61eb848a80731314191403189a2425426683db27a1009e00992f906b604449be8031283a1cbc013403186b61e3497c811100d601a484a86e10b35009e1ad878d25f204440de859b0dc24d448c940138026461c01c8013004e00c41868095275a023ca3480a8806300c439480128063009c01c80130196022c013819b0072004c396803102464be42a2848301e63a12091d37d0a8a05ec0b1918902f2488c0798eed1d92373c455823b1479022e0098039004e022c065c33b275a032a045c123004e066c009937d0e5a3a242a2835b25f2061c1ae88b525ce445c74284f10115048e01880270026048c0bd878d0e4e4df42a285ef037a05dc1229193018a03349f841238062009c009817b0e4e17fc2f7937d0f1a15140de8177051e0914419814d232603349a140779cbe389c0ab8dac8063004c9be813d00260d6c009937d0e5a009c2a29189007200c403b8123020e42b44558519158d048e06288af034a04a40c940f38a8a22dc5594095804e00e40794027802600bc395802680ef3dec0978339032500e6091801326fa0254394802703361cbc3968077064a0d6c97c91bf027a00e40c3816906ba0a7488b917f25ce4c140d691a109e204920c3c72f0e521b841af816983120cea09ec01325f20d6c0c7818d1fea4a0c7bd8546824b1b142c786ea8247004c8df835b0f1a025439781bd00ee049414f812902460692092d19302470314066918e820f38346cf81571cad038639782b6812b461c009408b8a9a3a1a03bc07700261ca4134827e80ef009c0cd8325002601dc04a808b275a0cec9be852101c22c6c6018125150103862a2848301c23bfc2988107160503862e080e1020f2ecc0928a68812b486c009408b83ee009a03bd2f9002500c645386548027004c018852100ee004c3f7803080ef004c01880770115023e189832d154d022e290851b159101de04580130062023c2998076811f004c018812300260cfc8ea80130062151409e873b012a0c94290808f02d2041a047c6d102d2004c018851b0a42023c53a416987ea0d5c0b4867f09f20f4441841698af215ec8138997100104f6009833f064a3c22091c545056d041e58d8a8128ee048a045c013011600c203bc5210a362f02009c0770025028602b844c80ef480c050816900ed02860b480f3014205a408340a18a36028409e4143868e026c79a9420827b05a410140a182d2195c36894b9108e21343a4903f10921fec29985990c6a0c9428d81870a12)) (q (ReplayFast.packedGroup 6 0x9e41948ed1066a00b20b2c0f70a8a00b40db8b6123fa004a0b1c7391d5a133c851837d0729058631a826b0c2a0d141098b9b22aa20649c185570ccd03de07b8b5a82b33d3c3a0834f0605055e2a2802c80a30a2487d874f20ce01420a9c83f0e9220f43c1822b0d3e0dba0a7c19b06e61ea43d38f4f1e661c620a4c013003a0a2466840b580261f3c00e4007816a10bc003414591364eea09ec4730ad902ae2c08897015504e6133887082571b2422840e781f6004a00cc01901cd049600c82d482470064401411d80321b2a08dc0190361043e00c81b8821b00649c641078032518a082c0190b0503ee00c84b681eb006411a40f380324a9203ec01900f9038e00c80e281e3006415d40ef8032071a076c0191f2903ae00c921681cb00648d340d380323e92065c0190d65014e0878052818f0a2416d405b8a8a016c01940c3a7a6004a059c01919fd02a600c8f5c8053190c014409f8c860392038c64300e1024626a849a81170ffc1c6406180c2022a036c1110d3900f631c803c80d70c441dd40618e6a02ca02cc41506f500fe30f880e807b0d0c7d64027969e1d445a8400589ce001200cc027003209dc01e8019004e03d435785750af600fc370801301e60b0a01ec01901ea00f40cf8019004e03d40028059007f17c401380f50032481c2fc86a10d0e019c3738b7b212100f601380f5000a006401f803d00b33de48e6403f803209dc013403d8032009c07a92070bf21abc2ba85f10aee1a84343801300ce078c3734019803200f401392bd01a6234a00cc027007a04cc00c83e301ea0014278403d81ea180435685f1007a0b1c160403d804e03d400c83e3000a24348cb86af0aea15ec0e280b10025006601380f5007a0e1c2f88019007e001495e88e9058e1f6201fc0270032016495e803e80b31abc35086ad004e006495e93e9122603d401e838711d2247488e81f11192062a00cc02701ea004c03580a90026009c35785750af6016403d806100310166013891301ea17e435686af0d424fa40838059003207c47f98729067901ae0028b0080c31b8404880b08033004c00c874e80b332bc93e8c6e8033018401386dd01ea0064035800500b22352035c02700c204cc1f380f509e1006601381330dba0f9c37180f50bf21abc2ba85f10aee1a84035801909e2031c00286870586081c854406ba252009a030c0270dba1b8c2fc86af0aea17c42bb80130c4602c48548f3d0d0d009e07a802700c2067c350806b00ce1baa035c02701ea00f41c386010d5a17c4035841f024e133401785770af24b4c09381e901ed01ae07a80612526009a033c2e50025018601380f500c204ac03380ed00d601b404f406b8d5a494c0614067804e4a24030c06101da009c09380ee80c3009c033879711a9009e3578061004e49cc03080f5007a0e1c30086ad0be215dc2bc86a101d601ac02b80bf019a43a423683b7099600bc09c8656804f1abc2ba857b004e03b40658012804f1abc35086ad27d2009c03080f50bf215dc2bc80eb00d6015c05f80cd08da0edc40e84cb03e2123439340eb81ea464a013c06101ea1abc2ba857b0d4250b437480ed004e032e31181c50161018603080cb0151030e236863f099600ba060c4a701e1019e17280c080c303ac05480f5007a1a8481380c30946480c03381b300c209aca9389fc81eb17e42f8854501ea139c082811b01ea4af407d803e81eb046c350810d003203d42b186e5013a1ba207ac11b01f615a401f873901e9043608d85450d5a159409387350e5e043208dc0fb007a0e1c30086ad0be213e421180a9023615848fc8246823703ec054803d070e18042f884230d5a13e4350811b24ea091a08dc03d070e18042f884230d5a13e41e6856481f7046c07d41058ac2041208dc6010d5a13e401e8387023a1cd42ae811a823b139c2a285f90be2041638f91f9006503ee06580fa81d703ac65640fb807a0e1c35686af0d424fa407d8735020a158c08dc8e9048d04362668032820b03ec39787350d5e1a8435693e90a8a00f41c385f10ace091c80c9165006503ee2a285f90d5a1a8438f86e50dd2083407d80c5026a041431984cb0065041e242928b1906056462f4105a5fa025a07dc5f123f2409c2fc85750aee1a84372856f0dd20f940d390bb2942091a01fc03f0c0d03d68b19289245e03b202cc6a1257a4a2437440198032016407a40f9923632140b08ca481e706f40e2403f82aa00fa077c6af249e080416d40e78d56039ca3140cb807a0e1c995935311d1030e81382b680bb0fb402e40a9988219ea050c14f01520284701406198c6067464f401380c2009c009822104fd030600980c300f6044411093110181030e009811104b903063bb80528167139c87f408b8d861c3c00286e880c3064c009816900c2022c01380b30179022e045801302d2009c487408b8116004a05ec14502ea05cc6b840b3804e49c43d880ad815a05840b98dec815b39840ad8e288117022c89484cc815305940ac8e548143054c6f6407780ee3b6a047ce1b02ce39ea045c6a30d521ab47cd40779db2373476b881f1cb101860658012804f004c01386fd092e4c4479d931d2a32180420086d510a1009e013873900c1018e2d381d080c3060c0134035816613aa018cefd015203ba013c03100263cec2008601006a4c7424b86fd004e) (ReplayFast.packedGroup 6 0x1454008c01d00f2004419e401d8022470c0238545013a2f2c09e801c813b011c97e8b4b23862f3c0088b07070a27ea023c08d23862f3c0088b070336004c4fd804716960e149018bca808f01e44fd91c3179e00445838345061a011c5e5801717921b3c4e2814304c229bc32683570512419c04e4047a386011c5e7407993f602bc5e68079179e1ca43864079815e2f340088b07016a2f2c1c28079169502d60578331179902be0088b07016a02ec4fd8731179e21a4057854881772f2c05a8011160e27ec13586bf179e4df413c872f000d026e30883150686099c04d87a910360dcc2ab93f881370c540ac404b85961c9a023c63500222c1c1a28311042609ac8aa819b06e500460608a6f0022011c1988bcb04ce004c4fd827904220ca430a804b080e06d411587830f560ca400387290e6a2f3c046819b0135011e009828b002203045378bcd065a27ec13182110c3e011c5e78347203a054c3468352808f030490280e1008d004600980bb0022031619a80128023004415b4047828a011a060c0c126fa2f3a060c71300264c9c05dc335179a088405bc521006502be0578a6e816b1c0415b40af8c7619045e4821f1711017e9ea8b008087010c02f40a5808621fa012c0430049027602180a48133010c99b409780860272049c0431061021e02180868123010c3cc408f808641e2040c0430e8901f602186cc80e7010c039400d86aa0032021c043002501e63168056808b2e6c40c88808087011402182e5018d01de31b948c80eb09e44dc800680d7020453f406581223b742a58e7680bf1b1c14680ca80b3036c08340578c6a1854135821317360c44035881900c900de03e8036809f099c023c279000d01068568006801f00147bc4007800e017a005c2b30195001e770800b1c8201e40278edf026e016472c80d7000e373402080bf001e162c0398edb1db20f7c25d8ed7057a1eec3b68102800f013c76f800b1c82001c02384ad09763b641ec8862808f026402c804f1dbe011c1f183df07b201da023c00b1c82016472c80d7009e3b7c09b807919fa011c0398277015e3b6c21891410eba1d9c0808815022e386c76080ef233d011e02c800b1c82396406b8007008e015c76c843500ea1da404791931d8101d63af87af00ea0e3c0fa8da51db6025c76b4059816a05e46e680591db610c405d804f1dbe002c7208079022603541bf8ed9008e0f6436c8da5227e01d202cc17b1da605e46e6804f1dbe04dc0058e4100f203341f1858b115201cc76c8eb704aa12ec11e8fb71125013e005804f1cb205ec02c81351f2e004a02cc04f1cb24bec02c404f801639040498edb000e067c0274093896a153418d405982f63b4c0bc8dcd0016390425a84d500f2386c06a82f71db6033402c80731152060c75b8255047a224a047c00b01fe390203cc05f000e06f202cce1b077e0f8c1ee83d71dbe3b5c76c811f06ee10d425883a50f6e1d8c0b380c08017001c09481a5001605dc0628362801703648cf400780be001c72081771cb2002c027c15b1c35012601680331f32004a005c08f000f017c0058565016e386c09780591cb2002c76d85451dc2057c6d280c5000e3b640278049095a01e472c8dcd02e6150a03cc58b00f20324049404f9db610c49548dcc8093035c29f87eb0fda1d9c3dc875f0202013c024914108ca3734202911c800f035c1e1842d097614fc3f587ed0ece1ee400381011b9a0124157911c81930de41ef83b903fa431a05bc05902b6396202cc059016b4bec70d405982e21ec46d2401581c64e5a005c5450abe3b8476f8119096a005476b84a30796224472c926d00160e2c2028411259e369200ac0151c36056c72c805902e2369200ac0c90029016620c92ce802b3b842af8edf0a8a3b641e280151c364bec77085450abe3b7c76c83c501fa134425a8e5901ae13d405b80550eda01643d284fd0a821c4c05a81ba80bf017c73d40c9a5f64afc72c815f1b49023e0938e4080bf065404781551cb205b476892b1002605ac6d2805f05fa1d34770854b01f600b204bc0c90832025a0c7caab064e009a09ec13d0e720bac3e0413d831e175c2ec85c909ce1ce443f813d0ada20e423f418f89ce060a0c6c0050dd5060e021909c82a30d0c48a8302811b02345848221005d04ee1459428811b060c5ea816715860a240c685b3011a0d6c17293d31f7608e2046c18317aa06342d9818f17a216d45e9917914e2099c10a816715861d3c39d86f927a62f641a28635051227f413c806b0622023409d915506e603d40a8418f830606342d9816715861d3c39d8bd517b218d49768fbf036a27f4109831104d62e6c832418d82ce2b0c14482e5031a500c017418d82ce2b0c172818317aa4bb45ec8345031a0c340c787951252206c34b86d11e9e0c0c5dd806d14e1063e0c18bd504d627f20c6cbd902ce2b0c172818317aa06341338a7106ae11e20c6c18317aa18d4976879510322e6c4fe418b81ea3e3a0c1c18b17b21cb40c1818b83160c8497684dd14e225e45e9863b0a9227f20c5c16715862f5c31287330e1e00bc00290fa8307403c5ec4175844205920b9c713016a00ca0b4c31100d609ac99090e282cb03dc0db8b610e6a05a40b281b716c2059c1648aac82d3055c07b41678536004a0b2c16500262d7c52b81b716c2277413280f70a8a))) (q (q (ReplayFast.packedGroup 6 0x286361801d018a478204bc01d236e017422e800f0a661b4480888490ff6025c053851b1395007600e80a700ba009425980a0803b003c02e85330da2404442587470a3e11740cd855b09ae0072053c0a700ba146c28f801c814f029c055805d004a146c4f540ab8d86478417783370156003c053834500ba117436191e1061a14cc3689011109a1d24425874705362194430819b029e0dc42ad826f04da136c26c92948157146c02e40a78c5a015c00740a18a3e2baa00bc51f0a36005a02ec09100b9003e048800f00b9027e097812725f61fda007d1c3001d013628d8b8c801f003c00986c723c2029a007c013004a024405383f52822480c007918b037a53cc27c804d0d620e24833808e801f029c90192eb07ea0094048800f071201bc04f84fd22c6146c84085311785003e053920307ea004c012809101420a9427e800f215d02868cc83e507c64f4a04fc51b17210276048902b01b90096901801327660fec0128177079246ba012d2f90026000c7ab86b11eb20094383809c804b000c04886f9004902760488f59005e066c009809327663d5c97c82c7024609e404e8065054a26e402d93530a66363c840851b057e04e47368225140502760488105001e42bc2db82a9137214cc02d402580f2009204dc7290135025619b8095000102460098735000501ee37f92030026000c19a87cf1d9e0a2c03c9175012218b497d91631e4e18a4993807b054a50c2048c335160101ee17e816f00f644f4076406b87c201aa039c44b0bf61b1c17282892156218c03440438d8e04a40be817f09be112c2fd80430512042c98190ab03c216a4039404388960eb436384c9021203ac0bb8043011e024422785ff2125026e001827e812f18dc7e0408d8cd60c5419589ca80fb29cc1318a0280171b1c005407383fa01f403980bf089d01e6370818a806f196401b40778d8e43ec33c86ea80e307fc0fd82c280d70cf4000405d81ce00ba029c4a10239008600d802100a5012618691e10091010613c8040800701742a29433066a1b1c01684e707a6025c001405d80ba1b1c384862500d60d5c13c80070a3e50c2035c05d0d8e1c24312941106ae09e4055800680bb430437c805c80c3306c293801080bb43ec07a878080b7248c035405586220582022c28900890036068800c806f03cc01b4047808e00ba024c04906420c74518404993a60ccc599403b8d521332001c0050dd100060018001015a1ec405e4003921e00060008d21233e037c087927080033a2c6908f090002153c07a8f04800301c42b4804902ba3c2401784d11d163c140248e43022a00ec02e81551cc201ec030829507aa3c0405c83cf09c21f5c3ed87590eca015400080030ea64abc0f3805b1ba204c445040619e0a3bdc251808c809301dc7458f090a96044403b8061030a461c024407782ee049c05640719a4203d202dcee503e6016c7554061824e028202dcee503da07e475c88671e1501362b180e8808f004c14482e52805011643691791e52011c10f8381261900a60148157148e143c0738a4a8057066c19493828053293428d8a46804f1514a8e8c1d0a56301200ec01700562954133801d16ae197413c800713b618540148aed068e009c5aa86350e6a023402288491f521fec38d888100ee07342d98b3925662d443858079169d0116046801d16ae00ac52a8347002e09f47f394b916a201140b2402b804e2d540148aed0592004a014c017003a01345ab4027803a2d5c0148aed0442007438080b6803b00740158b54803b1c04013801d0e02009c046801701364df452a402780b6009c046802b23d61cbc86a8619048d00ae013802b0119009e00b937d14aa15148e18b55013600765768355106e093a00bcb532436004c5ab806116aa00a4576828b13b6005c00e8a5516ae0184038834716aa00a457686ff16a60cac0b1802680e301c4046406196a6189437c801d14aa2d5c1a3801706621ccc186816715560cd457689db04c60b9487d806101ea2d2435e82b9029214cc0a7401d80262d4c00e8aed013a2d540148b5706b21c8204ed20316a5007609d8b53003a480c5aa40718a422d5200bcb53002e486c5ab401793b625e452a801715da0bb40e681750da201c200bc01716aa00a61a280af108a3f9c5a8802916a6027404f8b4e80530d1405788451fce2d4440d8315005218d430891731082179452a40af868a3d3c3a080ae809b00a401e89da808b02341148535167100f631a804480530d140148b510d9e00f45a98fc5108a21347a78749019500f64ed8029013a00f45aa8733169e02ec2d983450e9e0134555403d868a0c540134029807a2d3c0148b53002e2d5404fc6170d4e02d2014c03d169e16cc3078029018e2d52014c03d169e183c2d980c1042a18d41a2802915561d3c39a89db011a0c448aa8f308053099c31a830f050a148c0148151013e1b44219816504522ce201ec5b3068a02745a980c916aa425c96391790b5e29540e6803d0f123ea47a787ab019705a44ed40c9813a2d4c30880c78d4e03068bc8a5481771b0c3638aab013a2d3c1a28b55031e185c3bc80b592f2295204ec09d108a0d147f392f116a102761a28f4f0e8202745aa80af863e276a04ec12b16a20d147f388451e9e0c4c1a2920316a618d44ed821322aa05a203cc2ab0025011e08893a8803b) (ReplayFast.packedGroup 6 0xb9487c80f50023007c02080311f220092002c013051200142f98011024a01e402b80c2802300142f98011205a00aa008c12500250016097819f00ce049c00240098056012c8bd4005802600240028f96801b06a400282dc8013004c0048f9f0022004c00482891f2e0d5c16d82b900be0032000c02b0001003e43780528017002c956808300b9003602380388017021421f92ac800b1b1c1ad800b000a0d5c00d8545069a00a400c82e504ce005400b800f13960034346901c802b005c35c82e50a8a1b1c00a800d8c2253e441e87fb0f2a16cc001800c803700ac1a68019806a00a200bc037162500161ab835b001600142a2800d000a4c4c1a680230a1e005a005c35b05de002c01f802f007e0d6c00c83570036018200cc0190a8a0d6c1a086c70c6a0bbc5cd803d06221e9c2d9836f05c2000c0164019807e0d6c00e803f0a1e006200ec053003900be1ab802e801700ac005403f86b600fc177800b0056014c2e1403f8c6a0d0401f83570c22149c177800f09ba26ba002c65d0009001e90d80068087010c00340418082001a01ac65d0069007e00f80068007197400140378cba00da030c65d00e9017e416800680bb046c003402f8cba00ba02dcead000d00ae32e802a80b319dc00340578ce2001a027c66f000d011e323800680731a1400340358466013a012c04d0291007e172807680371cbc01a400d801a00ca003c01b0a2a00e400f8007004a2f92003c01f0e26015c015800706ae011c9e6809480af1c4c029400784f2001a012c1210025007e293801b80ae039c02c801f003621bc012405980b2009400dc51b0035016638985450065015e01c850f0a2a006a02ac05509da068c04040458a8a02942728032800f011400340558dc2220c17282210129014e2a2801301f600ca026c221006501261a6805e808f03ec0284045827201f2021c4730acd010636285cf0dd500c601380150061000e00192e28073000c030403780064022019c003006500d60018756805f000c856402b80061cea013c003067900960018c2a8047000c590401f800630fa00ec0031431006e0018be28033000c502401780062c4200ac00307c1004614993b6801f000c046400b800601aa002c0030e760102001c003012201ea001c00306ae003a001c0130d8e002c37c8003001e05fc07282890d7a0b945808cd1000a0ae403484d0801f0044088800b8122000c0de918b0016003c00b812902ee023c04f8014802f002c008d1af0025003e008800b8006002c048918b002605fc0c080730006004c36386f901ca000c0bd8015259a006c00f800f00a6004a00ac0912386003c0f8881c8023000c04881bd2316004c02191ae8017000c04880cd232606f48c584df033e09dc00982890d7a46bc16d81a91f220d5c2aa81e48007026c007801100261b1c37c80150022003c0098003003a1ddc011800b003223140128707002e420400986c7001e024437c82a5000a2cc40f880e30115006600893530032009600e800b001e480c13c82a91372051429790808033004c001801d00224d4c4628707001e480c0488025055222d499e86590032227a012c01d00224d4c0058025210204440134025819e004a00ec00b0022009400e862d2406003c04880390a12147c0a3803500aa277a012c011005600bc0129203012201bc8b1402f8056002c00792030cb209e4032850902890096152800a802f004400986c7001e1be40c3400b801e0044011877700261b1c04886f9005e0054005862d021a009431680130d8e1be407192030132011438887b30552004c36392b1024e063491284d08017005c008800f00261b1c37c8091005e00543bb804501861b7c01b812700163e34a7b91330585002e0489203002200dc8b18127002e003c01786f900261b1c00a804501861b7c011870700160afc0868447031248b201bc0170122003c008802f0df2004c3638015008a030c36f80e3029a0224011877724062314383810d0092155401b806d0cb500de04892030df200dc04e804680930244017801324061be4a7b80b10d62132c2d283db076e3d1401b8047a8620aa2022c00500562312013d203001e024442b826b004d004602292030022004c46b93050d79011600892031e4e004c36386f901e100460088d8900fe4aa428240118022480c007809103650046008826b2406003c022819b1caa011c284814500921ca450d4049868a0d5c726404784d6011c022401184d60114023800f02820042023c50900910116901800f012250c450a89cf008e0112024d203001e27341358b1e808b02440178a25027e021c4f8402b8df203d2012c0132406024401783012861007600786f900b1005e00180128023146c008400f802603ec00982e3003a005c02e800f004a18b40a580570a3627e2012c05d002e024428f80f6803b004c07d800f003a0d14189801300ba005c9018025172e14d40a7805b03d6024a00ec013002e480c07382e31631005e00e805d2406146c501805d001e005c01584b32406007436180490df2066c36881431f9e211c00985330a3629cc0228357021e04b45ef4017803a005c02e402b80ba480c012804d003b003c368805d0a6612b401280910c6a4044424884d0ff61d24053801d0c5a0fd404b80a1002627247e08fd7005611542d9834108360a249e9906722bd)) (q (ReplayFast.packedGroup 3 0x8841a6801300a20014009802b06b60b9400480a2800b000c110834d00261bfc14486c705ca0da4054906701a62424078805b0f01000e013800180262c0400982890d8e00042a2800f10de00cc026811100060014010803b233e02cc2b4856700864e9c02c804f001604349d14005800221bc2a28013051203d495e8005004a01c402280f8800b03d495e805501f1000e000886f0a8a00cc088801305121b1c17290f900064b7401293a7001a018a000c013000a001c172800100560d6c23c4001a1f6041407a91c1196a05b40004007802601240098005000e43e41728011000a001c00a813322c603e200ac0050026) (ReplayFast.packedGroup 0 0x4001854510de013401340038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29042 : (runProg 6 (evenMask 217) (s29042,get4 s29042 0) p29042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h78 h79 h86 h91 h96 h106 h111 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29042 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),(R (R Z5152 u86 86) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1917 117),Z5809,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2747 117),Z7080,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4184 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5283,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2076,(R Z6222 u111 111),Z2076,Z2076⟩,⟨Z2906,(R Z7443 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R Z515 u15 15),Z4518,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1481,Z5538,Z1481,Z1481⟩,⟨(R Z2347 u111 111),Z6502,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3158,(R Z7758 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z739 79),Z4674,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u65 Z1700 65),Z5703,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z6780,Z2581,Z2581⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z5174 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1974 u110 110),Z5841,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2763 53),Z7129,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 Z316 79),Z4258,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1302,(R Z5330 u106 106),Z1302,Z1302⟩,⟨(R Z2131 u106 106),Z6306,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2932 121),Z7502,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4557 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u14 Z1510 14),Z5564,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u46 (R u14 Z2364 14) 46),(R Z6568 u64 64),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R Z3259 u123 123),Z7821,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u79 Z791 79),Z4729,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1776,Z5730,Z1776,Z1776⟩,⟨Z2635,Z6821,Z2635,Z2635⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3880,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1151,Z5207,Z1151,Z1151⟩,⟨Z2009,Z5958,Z2009,Z2009⟩,⟨(R u53 Z2820 53),(R Z7237 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4380,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1334,(R Z5374 u106 106),Z1334,Z1334⟩,⟨Z2215,Z6366,Z2215,Z2215⟩,⟨(R u57 Z2956 57),(R Z7642 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4588 u106 106),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1553,Z5657,Z1553,Z1553⟩,⟨(R Z2424 u15 15),(R Z6652 u64 64),(R Z2424 u15 15),(R Z2424 u15 15)⟩,Z3331⟩,⟨⟨Z905,(R Z5081 u86 86),Z905,Z905⟩,⟨(R u4 Z1822 4),(R Z5759 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2691 u60 60),(R Z6873 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4149 u86 86) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1182,Z5257,Z1182,Z1182⟩,⟨Z2044,Z6114,Z2044,Z2044⟩,⟨Z2878,(R Z7361 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),(R Z4474 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,Z5407,Z1394,Z1394⟩,⟨(R Z2267 u60 60),(R Z6448 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3097 124),(R (R Z7686 u64 64) u111 111),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z4630,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u32 Z1611 32),Z5678,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2499,Z6733,Z2499,Z2499⟩,Z3390⟩,⟨⟨(R u91 Z958 91),(R Z5131 u86 86),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1860 68),(R Z5782 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),Z7056,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),(R Z5157 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1931,Z5817,Z1931,Z1931⟩,⟨(R u117 Z2751 117),(R Z7094 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4198,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5291,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2080,Z6250,Z2080,Z2080⟩,⟨Z2910,(R Z7450 u111 111),Z2910,Z2910⟩⟩,⟨⟨(R u79 Z526 79),Z4526,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1498,(R Z5544 u106 106),Z1498,Z1498⟩,⟨(R u46 (R u14 Z2352 14) 46),Z6526,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R Z3205 u110 110),(R (R Z7767 u64 64) u111 111),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u79 Z748 79),Z4690,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1729,(R Z5709 u106 106),Z1729,Z1729⟩,⟨Z2585,Z6784,Z2585,Z2585⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3837,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1097,(R Z5182 u86 86),Z1097,Z1097⟩,⟨Z1979,Z5846,Z1979,Z1979⟩,⟨(R u117 Z2784 117),(R Z7136 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z323,Z4278,Z323,Z323⟩,⟨Z1311,Z5352,Z1311,Z1311⟩,⟨(R u46 Z2154 46),Z6322,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2940 121),Z7522,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4565 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z5570,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R u46 (R u14 Z2368 14) 46),(R Z6600 u64 64),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u65 Z840 65),(R Z5057 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,Z5734,Z1796,Z1796⟩,⟨Z2658,Z6839,Z2658,Z2658⟩,Z3615⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3884,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1160,Z5226,Z1160,Z1160⟩,⟨(R Z2024 u111 111),Z5998,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2834 117),Z7296,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4386,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1339,(R Z5380 u106 106),Z1339,Z1339⟩,⟨Z2230,Z6378,Z2230,Z2230⟩,⟨(R u121 Z2977 121),Z7646,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4598,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1568,(R Z5663 u106 106),Z1568,Z1568⟩,⟨(R u46 Z2456 46),(R Z6670 u64 64),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3339⟩,⟨⟨(R Z915 u86 86),(R Z5104 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1831 4),(R Z5763 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2697 124),Z6965,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4154 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1196 32),Z5266,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2058,Z6138,Z2058,Z2058⟩,⟨(R Z2885 u64 64),Z7400,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4486,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5417,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R u124 Z2276 124),Z6456,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z7722 u64 64),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R u14 Z666 14),Z4644,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u32 Z1618 32),Z5682,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6739,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3427⟩,⟨⟨(R u4 Z973 4),(R Z5137 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z5789,Z1871,Z1871⟩,⟨(R u53 Z2732 53),(R Z7065 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),(R Z5163 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u46 Z1942 46),Z5822,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2755 53),Z7110,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4214 u106 106),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5297,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2086 57),Z6266,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2918 57),(R Z7473 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4536,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u32 Z1502 32),(R Z5549 u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u46 Z2356 46),Z6544,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R Z3209 u110 110),(R Z7796 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z4702,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1744,(R Z5716 u106 106),Z1744,Z1744⟩,⟨Z2605,Z6791,Z2605,Z2605⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3866,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1102,(R Z5188 u86 86),Z1102,Z1102⟩,⟨Z1986,Z5855,Z1986,Z1986⟩,⟨Z2806,Z7152,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z335 4),Z4294,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1319,Z5356,Z1319,Z1319⟩,⟨Z2194,Z6342,Z2194,Z2194⟩,⟨(R u121 Z2944 121),(R Z7545 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4573 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1518,Z5579,Z1518,Z1518⟩,⟨Z2406,(R Z6618 u111 111),Z2406,Z2406⟩,Z3298⟩,⟨⟨(R u65 Z854 65),(R Z5064 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,Z5746,Z1805,Z1805⟩,⟨(R Z2665 u123 123),Z6850,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4122 u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1172,Z5233,Z1172,Z1172⟩,⟨(R Z2028 u111 111),Z6070,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2844 117),(R Z7304 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z384,Z4404,Z384,Z384⟩,⟨(R u91 Z1375 91),Z5390,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z6400 u64 64),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z3011 57),(R Z7651 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4614,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u79 Z1593 79),(R Z5667 u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2463,(R Z6686 u64 64),Z2463,Z2463⟩,Z3353⟩,⟨⟨(R Z941 u27 27),(R Z5109 u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1837 4),(R Z5768 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2704,(R Z7000 u64 64),Z2704,Z2704⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4165 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1205,(R Z5270 u106 106),Z1205,Z1205⟩,⟨Z2062,Z6162,Z2062,Z2062⟩,⟨Z2896,Z7423,Z2896,Z2896⟩⟩,⟨⟨Z464,Z4497,Z464,Z464⟩,⟨Z1469,Z5524,Z1469,Z1469⟩,⟨(R Z2290 u106 106),Z6471,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7739,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4653,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5687,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6747 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3493⟩,⟨⟨(R u4 Z982 4),(R Z5141 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z5795,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2738 117),Z7069,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),(R Z5170 u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1963,Z5831,Z1963,Z1963⟩,⟨(R u53 Z2759 53),Z7116,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,Z4238,Z281,Z281⟩,⟨(R u121 Z1280 121),Z5306,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R Z6290 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),(R Z7480 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4550,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u14 Z1506 14),Z5555,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u46 Z2360 46),Z6562,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R Z3234 u64 64),(R Z7802 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),Z4708,(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨(R Z1762 u106 106),Z5723,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2610,Z6800,Z2610,Z2610⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3875,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,Z5200,Z1135,Z1135⟩,⟨Z2000,Z5864,Z2000,Z2000⟩,⟨(R u53 Z2810 53),(R (R Z7171 u64 64) u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4308,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1328,Z5365,Z1328,Z1328⟩,⟨Z2200,Z6354,Z2200,Z2200⟩,⟨(R u57 Z2952 57),(R Z7596 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4582 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5653 u106 106),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2413,Z6630,Z2413,Z2413⟩,(R u124 Z3307 124)⟩,⟨⟨Z882,(R Z5072 u86 86),Z882,Z882⟩,⟨Z1815,(R Z5753 u106 106),Z1815,Z1815⟩,⟨Z2670,Z6861,Z2670,Z2670⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4141 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1178,Z5250,Z1178,Z1178⟩,⟨Z2033,Z6082,Z2033,Z2033⟩,⟨(R u117 Z2848 117),(R Z7342 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4416,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5399,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2247,Z6418,Z2247,Z2247⟩,⟨(R u124 Z3093 124),(R Z7672 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u14 Z658 14),Z4622,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u91 Z1597 91),Z5672,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2472,(R Z6712 u64 64),Z2472,Z2472⟩,Z3382⟩,⟨⟨Z950,(R Z5127 u86 86),Z950,Z950⟩,⟨(R u68 Z1853 68),(R Z5773 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2710 124),(R Z7026 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4174 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1230 u86 86) u96 96),Z5277,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2068,Z6202,Z2068,Z2068⟩,⟨Z2902,(R Z7431 u111 111),Z2902,Z2902⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4510,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1473,Z5530,Z1473,Z1473⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6489 u64 64),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7751 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4666,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1689 65),Z5692,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6769,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3503⟩,⟨⟨(R u4 Z990 4),(R (R Z5148 u86 86) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1909 117),Z5801,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),Z7073,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),(R (R Z5153 u86 86) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1919,Z5812,Z1919,Z1919⟩,⟨(R u117 Z2748 117),(R Z7081 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4185 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1235,Z5285,Z1235,Z1235⟩,⟨Z2077,Z6234,Z2077,Z2077⟩,⟨Z2907,Z7444,Z2907,Z2907⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4520,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1495,Z5540,Z1495,Z1495⟩,⟨(R u46 Z2349 46),Z6506,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R Z3180 u64 64),(R Z7760 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4678,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1703 65),Z5704,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,Z6781,Z2582,Z2582⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R Z5176 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1975 u110 110),Z5842,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2780 117),Z7131,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z317,Z4266,Z317,Z317⟩,⟨Z1305,Z5333,Z1305,Z1305⟩,⟨(R u46 Z2147 46),Z6310,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2933 121),Z7504,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4558 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1511 32),Z5565,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u46 Z2365 46),Z6570,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R (R Z3260 u111 111) u123 123),(R Z7834 u111 111),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨(R u79 Z793 79),Z4730,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1782,Z5731,Z1782,Z1782⟩,⟨Z2639,Z6823,Z2639,Z2639⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3881,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1153,Z5223,Z1153,Z1153⟩,⟨Z2010,Z5966,Z2010,Z2010⟩,⟨(R u53 Z2821 53),(R Z7256 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4381 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1336,(R Z5375 u106 106),Z1336,Z1336⟩,⟨Z2217,Z6370,Z2217,Z2217⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7643,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u79 Z637 79),Z4590,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1555 32),Z5659,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2425 u15 15),Z6654,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3333⟩,⟨⟨(R Z911 u86 86),(R Z5086 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1825 4),(R Z5760 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2693,(R (R Z6882 u64 64) u111 111),Z2693,Z2693⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4150 u86 86) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1184 32),(R Z5258 u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2046,Z6122,Z2046,Z2046⟩,⟨(R Z2880 u64 64),(R Z7369 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4476 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5410,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R Z2268 u60 60),Z6450,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3098 124),Z7688,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u14 Z663 14),Z4634,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u32 Z1612 32),Z5679,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2500,Z6736,Z2500,Z2500⟩,Z3413⟩,⟨⟨(R u91 Z961 91),(R Z5132 u86 86),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1862 68),(R Z5784 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),Z7057,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1015 68),(R Z5158 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u46 Z1935 46),Z5818,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2752 117),Z7107,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z225,Z4206,Z225,Z225⟩,⟨(R u121 Z1268 121),Z5293,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2081,Z6254,Z2081,Z2081⟩,⟨Z2911,(R Z7452 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4528,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1499,(R Z5545 u106 106),Z1499,Z1499⟩,⟨(R u46 Z2353 46),(R Z6530 u64 64),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3206,(R Z7768 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4692,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1734,(R Z5710 u106 106),Z1734,Z1734⟩,⟨Z2600,Z6785,Z2600,Z2600⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3841,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1098,(R Z5183 u86 86),Z1098,Z1098⟩,⟨Z1981,Z5848,Z1981,Z1981⟩,⟨(R u117 Z2785 117),(R Z7142 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z327 79),Z4282,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1313,(R Z5353 u106 106),Z1313,Z1313⟩,⟨Z2160,Z6326,Z2160,Z2160⟩,⟨(R u121 Z2941 121),(R Z7530 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4566 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1515 32),Z5571,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2402,Z6602,Z2402,Z2402⟩,Z3293⟩,⟨⟨(R u65 Z843 65),(R Z5061 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,Z5736,Z1797,Z1797⟩,⟨(R Z2660 u123 123),Z6842,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3617⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3885,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1161,Z5227,Z1161,Z1161⟩,⟨(R Z2025 u111 111),Z6006,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2835 117),Z7297,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4388,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1368 91),(R Z5381 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6382,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u121 Z2979 121),Z7647,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4602,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u91 Z1590 91),(R Z5664 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u46 Z2458 46),(R Z6672 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3341⟩,⟨⟨(R Z916 u86 86),(R (R Z5105 u86 86) u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1833 4),(R Z5764 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2700 124),Z6972,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4157 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1197 32),Z5267,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2059,Z6145,Z2059,Z2059⟩,⟨Z2890,Z7401,Z2890,Z2890⟩⟩,⟨⟨Z436,Z4489,Z436,Z436⟩,⟨(R u124 Z1435 124),Z5521,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 Z2278 124),Z6462,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7733,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4646,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u32 Z1620 32),Z5683,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R Z2504 u110 110) u111 111),Z6742,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3428⟩,⟨⟨(R u4 Z976 4),(R (R Z5138 u86 86) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z5791,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2735 53),Z7066,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),(R Z5164 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1947,Z5826,Z1947,Z1947⟩,⟨(R u53 Z2756 53),Z7111,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4220,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5302,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2089 57),Z6270,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2920 57),Z7474,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4538,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5550 u106 106),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u46 (R u14 Z2357 14) 46),Z6546,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨Z3211,Z7797,Z3211,Z3211⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4704,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1750,Z5717,Z1750,Z1750⟩,⟨Z2607,(R Z6792 u64 64),Z2607,Z2607⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3868,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,(R Z5189 u86 86),Z1129,Z1129⟩,⟨Z1992,Z5856,Z1992,Z1992⟩,⟨(R u53 Z2807 53),Z7156,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4298,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1320,Z5359,Z1320,Z1320⟩,⟨Z2195,(R Z6346 u64 64),Z2195,Z2195⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7551 u64 64),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4574 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u14 Z1520 14),Z5582,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2407,Z6622,Z2407,Z2407⟩,(R u124 Z3301 124)⟩,⟨⟨Z859,(R Z5065 u86 86),Z859,Z859⟩,⟨Z1808,Z5748,Z1808,Z1808⟩,⟨Z2666,(R Z6855 u64 64),Z2666,Z2666⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4126 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1173,Z5247,Z1173,Z1173⟩,⟨(R Z2029 u111 111),Z6074,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2845 117),Z7305,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z387,Z4406,Z387,Z387⟩,⟨(R u91 Z1379 91),Z5395,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6402,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 Z3013 57),(R Z7659 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4616,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1594,(R Z5668 u106 106),Z1594,Z1594⟩,⟨(R u46 Z2465 46),(R Z6702 u111 111),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3355⟩,⟨⟨(R u91 Z945 91),(R Z5111 u86 86),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1838 4),(R Z5769 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2706 124),Z7009,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4166 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1215,(R Z5273 u106 106),Z1215,Z1215⟩,⟨Z2064,(R Z6166 u64 64),Z2064,Z2064⟩,⟨Z2897,Z7424,Z2897,Z2897⟩⟩,⟨⟨(R Z487 u78 78),Z4498,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1470,Z5525,Z1470,Z1470⟩,⟨Z2295,Z6474,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7740 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4656,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5688,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6749,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3495⟩,⟨⟨(R u4 Z984 4),(R Z5144 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),Z5797,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2739 117),Z7070,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R Z5171 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1971 u110 110),Z5833,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2760 53),(R Z7117 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z302 u15 15),Z4245,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1288,Z5308,Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z6294,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),(R Z7482 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4552,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1507,Z5557,Z1507,Z1507⟩,⟨(R u46 (R u14 Z2361 14) 46),Z6564,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R Z3235 u64 64),(R Z7805 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),Z4713,(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨(R Z1763 u106 106),Z5724,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2611,(R Z6805 u64 64),Z2611,Z2611⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3876,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1137,Z5201,Z1137,Z1137⟩,⟨Z2001,Z5865,Z2001,Z2001⟩,⟨(R u53 Z2817 53),(R Z7172 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4310,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1329,Z5366,Z1329,Z1329⟩,⟨Z2207,Z6358,Z2207,Z2207⟩,⟨(R u57 Z2953 57),(R Z7622 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z595,(R Z4585 u106 106),Z595,Z595⟩,⟨(R (R Z1549 u78 78) u96 96),Z5654,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2415,Z6634,Z2415,Z2415⟩,(R Z3314 u96 96)⟩,⟨⟨Z885,(R Z5074 u86 86),Z885,Z885⟩,⟨Z1816,(R Z5754 u106 106),Z1816,Z1816⟩,⟨Z2672,(R Z6862 u64 64),Z2672,Z2672⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4142 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1179,Z5251,Z1179,Z1179⟩,⟨Z2036,(R Z6090 u111 111),Z2036,Z2036⟩,⟨Z2857,Z7353,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z418 65),Z4418,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5401,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2249,Z6425,Z2249,Z2249⟩,⟨(R u124 Z3094 124),(R Z7677 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4624,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5673,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R Z2479 u64 64),Z6716,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3384⟩,⟨⟨(R u91 Z952 91),(R (R Z5128 u86 86) u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1854 68),(R Z5775 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2715,Z7038,Z2715,Z2715⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4176 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1231 u86 86),Z5278,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2070,Z6206,Z2070,Z2070⟩,⟨Z2903,(R Z7433 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4512,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1475,Z5531,Z1475,Z1475⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6490 u64 64),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7753 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z734 79),Z4668,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1692 65),Z5697,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6773,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3505⟩,⟨⟨(R u68 Z999 68),(R (R Z5149 u86 86) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1911 117),Z5803,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2743 117),Z7074,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),(R (R Z5155 u86 86) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,Z5813,Z1924,Z1924⟩,⟨(R u117 Z2749 117),Z7083,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4186 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1242 57),Z5288,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z6236,Z2078,Z2078⟩,⟨Z2908,Z7447,Z2908,Z2908⟩⟩,⟨⟨Z523,Z4522,Z523,Z523⟩,⟨Z1496,(R Z5542 u106 106),Z1496,Z1496⟩,⟨(R u46 Z2350 46),Z6509,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3197,(R Z7762 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z743 79),Z4685,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1706,Z5707,Z1706,Z1706⟩,⟨Z2583,Z6782,Z2583,Z2583⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R Z5177 u86 86),Z1088,Z1088⟩,⟨(R Z1976 u110 110),Z5843,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2781 117),Z7132,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z321 79),Z4270,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1308,Z5334,Z1308,Z1308⟩,⟨(R u46 Z2149 46),Z6312,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2934 121),Z7506,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4560 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5567,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z6577,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨(R Z3261 u111 111),(R (R Z7847 u64 64) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4731,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1787,Z5732,Z1787,Z1787⟩,⟨Z2645,(R Z6828 u64 64),Z2645,Z2645⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3882,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1154,Z5224,Z1154,Z1154⟩,⟨Z2013,Z5970,Z2013,Z2013⟩,⟨(R u53 Z2822 53),(R Z7282 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4382 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1337,(R Z5376 u106 106),Z1337,Z1337⟩,⟨Z2219,Z6374,Z2219,Z2219⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7644,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u79 Z638 79),Z4592,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1557 32),Z5661,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2454,(R Z6662 u111 111),Z2454,Z2454⟩,Z3335⟩,⟨⟨(R Z913 u86 86),(R Z5087 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1827 4),(R Z5761 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2694 124),(R Z6883 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4151 u86 86) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1186,Z5260,Z1186,Z1186⟩,⟨Z2052,Z6126,Z2052,Z2052⟩,⟨(R Z2881 u64 64),(R Z7382 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4478,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5413,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2273,Z6453,Z2273,Z2273⟩,⟨(R u124 (R Z3099 u123 123) 124),(R Z7696 u64 64),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u14 Z664 14),Z4641,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u32 Z1614 32),Z5680,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6737,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3422⟩,⟨⟨Z966,(R Z5134 u86 86),Z966,Z966⟩,⟨(R u68 Z1863 68),(R Z5785 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),Z7058,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R Z5160 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,Z5819,Z1937,Z1937⟩,⟨Z2753,Z7108,Z2753,Z2753⟩⟩,⟨⟨Z228,Z4210,Z228,Z228⟩,⟨(R u121 Z1270 121),Z5294,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2082,Z6256,Z2082,Z2082⟩,⟨(R u57 Z2914 57),(R Z7460 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4530,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1500,(R Z5546 u106 106),Z1500,Z1500⟩,⟨(R u46 Z2354 46),(R Z6532 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R Z3207 u110 110),(R Z7775 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4694,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1735,(R Z5713 u106 106),Z1735,Z1735⟩,⟨Z2601,Z6787,Z2601,Z2601⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3854,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1100,(R Z5185 u86 86),Z1100,Z1100⟩,⟨Z1982,Z5849,Z1982,Z1982⟩,⟨(R u117 Z2787 117),(R Z7144 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z330,Z4286,Z330,Z330⟩,⟨Z1314,Z5354,Z1314,Z1314⟩,⟨Z2189,Z6330,Z2189,Z2189⟩,⟨(R u121 Z2942 121),(R Z7538 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4569 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z5575,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2403,Z6606,Z2403,Z2403⟩,(R u124 Z3295 124)⟩,⟨⟨(R u65 Z845 65),(R Z5062 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,Z5737,Z1802,Z1802⟩,⟨(R Z2661 u123 123),(R Z6845 u111 111),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3886,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1163,Z5228,Z1163,Z1163⟩,⟨Z2026,Z6030,Z2026,Z2026⟩,⟨(R u117 Z2836 117),Z7298,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4396,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1372 91),Z5382,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6394,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u121 Z2981 121),(R Z7649 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4604,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5665 u106 106),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2459,(R Z6678 u111 111),Z2459,Z2459⟩,Z3351⟩,⟨⟨Z917,(R Z5107 u86 86),Z917,Z917⟩,⟨(R u4 Z1834 4),(R Z5766 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2701 124),(R Z6981 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4158 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1200 32),(R Z5268 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2060,Z6150,Z2060,Z2060⟩,⟨Z2891,(R Z7408 u111 111),Z2891,Z2891⟩⟩,⟨⟨Z440,Z4490,Z440,Z440⟩,⟨(R u124 Z1436 124),(R Z5522 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2285 124),Z6466,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R Z3103 u123 123) 124),Z7735,(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z4648,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R u32 Z1623 32),Z5685,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2505 u111 111),(R Z6745 u111 111),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3430⟩,⟨⟨(R u4 Z978 4),(R Z5139 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z5792,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2736 53),(R Z7067 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3808,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),(R Z5165 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1951,Z5827,Z1951,Z1951⟩,⟨(R u53 Z2757 53),Z7112,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4226,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5303,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2095 57),Z6274,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),(R Z7476 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4545,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1504 32),Z5551,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 (R u14 Z2358 14) 46),Z6550,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R Z3232 u64 64),(R Z7800 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z758,Z4706,Z758,Z758⟩,⟨(R Z1760 u106 106),Z5718,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2608,Z6794,Z2608,Z2608⟩,Z3581⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3873,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1130,(R Z5192 u86 86),Z1130,Z1130⟩,⟨Z1995,Z5859,Z1995,Z1995⟩,⟨(R u53 Z2808 53),(R Z7157 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4305,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1325,Z5361,Z1325,Z1325⟩,⟨Z2196,(R Z6348 u64 64),Z2196,Z2196⟩,⟨Z2946,Z7568,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z589 68),(R Z4576 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1533,Z5583,Z1533,Z1533⟩,⟨Z2409,(R Z6626 u64 64),Z2409,Z2409⟩,(R u124 Z3302 124)⟩,⟨⟨Z864,(R Z5066 u86 86),Z864,Z864⟩,⟨Z1813,Z5749,Z1813,Z1813⟩,⟨Z2667,Z6856,Z2667,Z2667⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4134 u86 86),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1176,(R Z5248 u106 106),Z1176,Z1176⟩,⟨Z2030,Z6077,Z2030,Z2030⟩,⟨(R u117 Z2846 117),(R Z7306 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4413,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1384 91),Z5396,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,⟨(R u124 Z3090 124),Z7661,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z4618,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R u79 Z1595 79),(R Z5670 u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u46 Z2467 46),(R (R Z6708 u64 64) u111 111),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3357⟩,⟨⟨Z947,(R Z5113 u86 86),Z947,Z947⟩,⟨(R u68 Z1848 68),(R Z5770 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2707 124),Z7010,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4170 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1218,(R Z5275 u106 106),Z1218,Z1218⟩,⟨Z2065,Z6170,Z2065,Z2065⟩,⟨Z2898,Z7425,Z2898,Z2898⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4505,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1471,Z5527,Z1471,Z1471⟩,⟨(R u46 Z2299 46),(R Z6482 u111 111),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7743,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4658,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5689,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6764,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3498⟩,⟨⟨(R u4 Z986 4),(R Z5146 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1905 117),Z5798,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2740 117),Z7071,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R Z5172 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1972 u110 110),Z5834,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2761 53),Z7119,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4246,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1299,Z5309,Z1299,Z1299⟩,⟨(R u121 Z2126 121),Z6298,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2929 57),(R (R Z7487 u64 64) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4553 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u14 Z1508 14),Z5559,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u46 Z2362 46),(R Z6565 u64 64),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3237,Z7806,Z3237,Z3237⟩⟩,⟨⟨(R u32 Z777 32),Z4714,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1764 u106 106),Z5725,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2623,Z6812,Z2623,Z2623⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3877,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1146,Z5204,Z1146,Z1146⟩,⟨Z2003,Z5868,Z2003,Z2003⟩,⟨(R u53 Z2818 53),Z7191,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4312,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1330,Z5369,Z1330,Z1330⟩,⟨Z2210,Z6362,Z2210,Z2210⟩,⟨(R u57 Z2954 57),Z7633,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z599,(R Z4586 u106 106),Z599,Z599⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5655,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2418,(R Z6642 u111 111),Z2418,Z2418⟩,Z3318⟩,⟨⟨Z888,(R Z5076 u86 86),Z888,Z888⟩,⟨Z1817,(R Z5756 u106 106),Z1817,Z1817⟩,⟨Z2673,Z6863,Z2673,Z2673⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4146 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1180,Z5254,Z1180,Z1180⟩,⟨Z2038,Z6106,Z2038,Z2038⟩,⟨Z2859,Z7356,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z421 65),Z4470,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5402,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2264,Z6442,Z2264,Z2264⟩,⟨(R u124 Z3095 124),(R Z7679 u111 111),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u14 Z660 14),Z4626,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u32 Z1607 32),Z5675,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2497,Z6725,Z2497,Z2497⟩,Z3385⟩,⟨⟨(R u91 Z954 91),(R Z5129 u86 86),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1857 68),(R Z5778 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),Z7042,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4181 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1232 u86 86) u96 96),Z5280,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2072,Z6210,Z2072,Z2072⟩,⟨Z2904,Z7434,Z2904,Z2904⟩⟩,⟨⟨Z493,(R Z4513 u106 106),Z493,Z493⟩,⟨Z1476,(R Z5532 u106 106),Z1476,Z1476⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6492 u64 64),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7754,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4670,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1694 65),Z5700,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z6776 u111 111),Z2560,Z2560⟩,Z3527⟩,⟨⟨(R u68 Z1002 68),(R (R Z5150 u86 86) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),Z5805,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),Z7076,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3787,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),(R (R Z5156 u86 86) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1928,Z5816,Z1928,Z1928⟩,⟨(R u117 Z2750 117),Z7085,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4190,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1254 57),Z5290,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2079,Z6246,Z2079,Z2079⟩,⟨Z2909,Z7448,Z2909,Z2909⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4524,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1497,(R Z5543 u106 106),Z1497,Z1497⟩,⟨(R u46 Z2351 46),Z6510,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3199,(R Z7766 u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z745 79),Z4686,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,(R Z5708 u106 106),Z1712,Z1712⟩,⟨Z2584,Z6783,Z2584,Z2584⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1093,(R Z5181 u86 86),Z1093,Z1093⟩,⟨Z1977,Z5845,Z1977,Z1977⟩,⟨(R u117 Z2782 117),(R Z7134 u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4274 u106 106),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1310,Z5338,Z1310,Z1310⟩,⟨Z2151,Z6318,Z2151,Z2151⟩,⟨(R u121 Z2939 121),(R Z7511 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4562 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1513 32),Z5568,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 (R u14 Z2367 14) 46),Z6594,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u1 Z814 1),Z4732,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z5733,Z1789,Z1789⟩,⟨Z2649,Z6833,Z2649,Z2649⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3883,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1158,(R Z5225 u106 106),Z1158,Z1158⟩,⟨Z2016,Z5990,Z2016,Z2016⟩,⟨(R u117 Z2833 117),Z7295,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4384 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1338,(R Z5378 u106 106),Z1338,Z1338⟩,⟨Z2224,Z6377,Z2224,Z2224⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7645,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u79 Z639 79),Z4596,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1562 32),Z5662,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2455 46),Z6666,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3337⟩,⟨⟨Z914,(R Z5103 u86 86),Z914,Z914⟩,⟨(R u4 Z1828 4),(R Z5762 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2696,Z6886,Z2696,Z2696⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4153 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1191 32),Z5261,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2056,Z6130,Z2056,Z2056⟩,⟨(R Z2883 u64 64),(R (R Z7396 u64 64) u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4482,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5414,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R u124 Z2274 124),Z6454,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R Z3100 u123 123) 124),(R Z7704 u64 64),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z4642,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u32 Z1617 32),Z5681,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6738,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3425⟩,⟨⟨Z970,(R Z5136 u86 86),Z970,Z970⟩,⟨(R u68 Z1864 68),(R Z5788 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),Z7062,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5161 u86 86),Z1023,Z1023⟩,⟨(R u46 Z1939 46),Z5821,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2754 53),Z7109,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4213 u106 106),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 Z1271 121),Z5296,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z6262,Z2083,Z2083⟩,⟨(R u57 Z2917 57),Z7462,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4534,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u32 Z1501 32),(R Z5547 u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 (R u14 Z2355 14) 46),Z6538,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R Z3208 u110 110),(R (R Z7795 u64 64) u111 111),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z4701,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1736,(R Z5715 u106 106),Z1736,Z1736⟩,⟨Z2602,(R Z6790 u111 111),Z2602,Z2602⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3861,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1101,(R Z5186 u86 86),Z1101,Z1101⟩,⟨Z1984,Z5852,Z1984,Z1984⟩,⟨(R Z2805 u86 86),Z7146,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z334,Z4290,Z334,Z334⟩,⟨Z1316,Z5355,Z1316,Z1316⟩,⟨Z2190,(R Z6338 u111 111),Z2190,Z2190⟩,⟨(R u121 Z2943 121),Z7540,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4570 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u14 Z1517 14),Z5576,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2404,Z6610,Z2404,Z2404⟩,(R u124 Z3296 124)⟩,⟨⟨(R u65 Z849 65),(R (R Z5063 u86 86) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,Z5742,Z1803,Z1803⟩,⟨(R Z2663 u123 123),(R Z6847 u64 64),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3966,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1165,Z5231,Z1165,Z1165⟩,⟨(R Z2027 u111 111),Z6042,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2843 117),Z7301,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4398,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1373 91),Z5388,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2239 u123 123),(R Z6398 u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3010 57),Z7650,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4613,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u91 Z1592 91),(R Z5666 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2461,Z6682,Z2461,Z2461⟩,Z3352⟩,⟨⟨(R Z938 u27 27),(R Z5108 u86 86),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1836 4),(R Z5767 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2703 124),Z6995,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4162 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1202 32),(R Z5269 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2061,(R Z6158 u111 111),Z2061,Z2061⟩,⟨Z2893,(R Z7410 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u14 Z459 14),Z4493,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1447,Z5523,Z1447,Z1447⟩,⟨(R u124 Z2287 124),Z6469,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3105,(R Z7738 u111 111),Z3105,Z3105⟩⟩,⟨⟨(R u14 Z669 14),Z4650,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5686,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2506 u110 110),Z6746,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3491⟩,⟨⟨(R u4 Z980 4),(R Z5140 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z5794,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2737 117),Z7068,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),(R Z5168 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1954,Z5830,Z1954,Z1954⟩,⟨(R u53 Z2758 53),Z7113,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4230,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1279 121),Z5305,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),(R Z6282 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),(R Z7478 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4546,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1505,Z5552,Z1505,Z1505⟩,⟨(R u46 Z2359 46),(R Z6558 u111 111),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R Z3233 u64 64),Z7801,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u32 (R u14 Z770 14) 32),Z4707,(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨Z1761,Z5721,Z1761,Z1761⟩,⟨Z2609,Z6796,Z2609,Z2609⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3874,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1132,Z5194,Z1132,Z1132⟩,⟨Z1998,Z5862,Z1998,Z1998⟩,⟨(R u53 Z2809 53),(R Z7162 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4306,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1326,(R Z5363 u106 106),Z1326,Z1326⟩,⟨Z2198,Z6350,Z2198,Z2198⟩,⟨(R u57 Z2951 57),(R Z7577 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4581 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z5586,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2412,(R Z6628 u64 64),Z2412,Z2412⟩,Z3304⟩,⟨⟨Z879,(R Z5071 u86 86),Z879,Z879⟩,⟨Z1814,Z5752,Z1814,Z1814⟩,⟨Z2669,(R Z6860 u111 111),Z2669,Z2669⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4136 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1177,Z5249,Z1177,Z1177⟩,⟨Z2032,Z6078,Z2032,Z2032⟩,⟨(R u117 Z2847 117),Z7333,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4414,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5398,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2243,Z6412,Z2243,Z2243⟩,⟨(R u124 Z3092 124),(R Z7666 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u14 Z657 14),Z4620,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5671 u106 106),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u46 Z2469 46),(R Z6710 u64 64),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3359⟩,⟨⟨(R u91 Z948 91),(R Z5114 u86 86),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1851 68),(R Z5772 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2709 124),(R Z7013 u111 111),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4173 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5276 u106 106),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2066,Z6174,Z2066,Z2066⟩,⟨Z2899,Z7429,Z2899,Z2899⟩⟩,⟨⟨(R Z490 u106 106),Z4506,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1472,Z5528,Z1472,Z1472⟩,⟨Z2321,Z6486,Z2321,Z2321⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7747 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4660,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u1 Z1663 1),Z5691,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6767,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3501⟩,⟨⟨(R u4 Z987 4),(R Z5147 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),Z5800,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),Z7072,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R Z5173 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,Z5837,Z1973,Z1973⟩,⟨(R u53 Z2762 53),Z7128,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4250,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1300,Z5312,Z1300,Z1300⟩,⟨(R u121 Z2128 121),Z6302,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2931 121),(R Z7488 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4554 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1509,Z5562,Z1509,Z1509⟩,⟨(R u46 (R u14 Z2363 14) 46),(R Z6566 u64 64),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R (R Z3258 u111 111) u123 123),(R Z7807 u64 64),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨(R u32 Z778 32),Z4718,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1765,Z5728,Z1765,Z1765⟩,⟨Z2634,Z6819,Z2634,Z2634⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3879,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1150,Z5206,Z1150,Z1150⟩,⟨Z2007,Z5871,Z2007,Z2007⟩,⟨(R u53 Z2819 53),Z7228,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4374,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1331,Z5371,Z1331,Z1331⟩,⟨Z2212,Z6364,Z2212,Z2212⟩,⟨(R u57 Z2955 57),Z7634,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4587 u106 106),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5656,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R Z2423 u15 15),(R Z6650 u64 64),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3319⟩,⟨⟨Z899,(R Z5080 u86 86),Z899,Z899⟩,⟨Z1818,(R Z5757 u106 106),Z1818,Z1818⟩,⟨Z2678,(R Z6871 u111 111),Z2678,Z2678⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4148 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1181,Z5256,Z1181,Z1181⟩,⟨Z2040,Z6110,Z2040,Z2040⟩,⟨Z2871,(R Z7359 u111 111),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z422 65),(R Z4473 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5406,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2266 u60 60),(R Z6446 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3096 124),(R Z7681 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4628,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R u32 Z1608 32),Z5676,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2498,Z6732,Z2498,Z2498⟩,Z3386⟩,⟨⟨Z956,(R Z5130 u86 86),Z956,Z956⟩,⟨(R u68 Z1859 68),(R Z5779 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),Z7053,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4182 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1233 u96 96),Z5281,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2073,Z6214,Z2073,Z2073⟩,⟨Z2905,Z7435,Z2905,Z2905⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4514 u106 106),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1479,Z5535,Z1479,Z1479⟩,⟨(R Z2346 u110 110),Z6494,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7756 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4672,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1698 65),Z5701,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6777,Z2576,Z2576⟩,Z3528⟩,⟨⟨(R u68 Z1004 68),(R (R Z5151 u86 86) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1914 117),Z5806,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2745 117),(R Z7079 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29042 ok29042)
