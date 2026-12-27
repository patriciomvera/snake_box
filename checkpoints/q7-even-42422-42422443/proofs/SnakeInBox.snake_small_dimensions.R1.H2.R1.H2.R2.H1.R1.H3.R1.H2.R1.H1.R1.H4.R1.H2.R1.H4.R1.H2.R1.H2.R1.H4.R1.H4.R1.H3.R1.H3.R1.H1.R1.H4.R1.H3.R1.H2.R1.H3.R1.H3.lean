import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s18936 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1035941172919189582) (lf 548869) (lf 548869)) (node (lf 15637815465) (lf 9150611993433217990732) (lf 15637815465) (lf 15637815465)) (node (lf 136903762043033) (lf 103365233573926) (lf 136903762043033) (lf 136903762043033)) (lf 3277077)) (node (node (lf 1006739467) (lf 1135001672419213340) (lf 1006739467) (lf 1006739467)) (node (lf 1515671) (lf 1022401787338113038) (lf 1515671) (lf 1515671)) (lf 107598678076771388835266596) (lf 3342681)) (node (node (lf 10182836929063844724740) (lf 3892740126) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 56630687948871) (lf 1022413883576811558) (lf 56630687948871) (lf 56630687948871)) (lf 7315497005) (lf 126450682527751)) (node (node (lf 18144022454295) (lf 94566456180780) (lf 18144022454295) (lf 18144022454295)) (node (lf 16175079631) (lf 8560280119092047478796) (lf 16175079631) (lf 16175079631)) (lf 2040053) (lf 131950321729582))) (node (node (node (lf 1335435) (lf 1026943869403299936) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 1080977168723214414) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 68725987057741) (lf 127555966140476) (lf 68725987057741) (lf 68725987057741)) (lf 3244321)) (node (node (lf 81000833945388945089052676) (lf 131948912001052) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16711622809) (lf 1022408384810631188) (lf 16711622809) (lf 16711622809)) (lf 62129454243941) (lf 3391851)) (node (node (lf 3825410069) (lf 1008918473160097822) (lf 3825410069) (lf 3825410069)) (node (lf 5973286981) (lf 1022420481854636088) (lf 5973286981) (lf 5973286981)) (lf 7449927759) (lf 3892559877)) (node (node (lf 10625756950164750401552) (lf 8456142894) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 712787) (lf 6936696429023057936404) (lf 712787) (lf 712787)) (lf 2039929) (lf 125351036878853))) (node (node (node (lf 122887) (lf 1135033558256893957) (lf 122887) (lf 122887)) (node (lf 6936768500368374268044) (lf 8855473106447699329120) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8523620383) (lf 3375413)) (node (node (lf 79174434898054) (lf 1080981565829988380) (lf 79174434898054) (lf 79174434898054)) (node (lf 68723570745373) (lf 15234940950) (lf 68723570745373) (lf 68723570745373)) (lf 9150666052579048063144) (lf 3219847)) (node (node (lf 32437673631771) (lf 117656200593438) (lf 32437673631771) (lf 32437673631771)) (node (lf 13893214411) (lf 15235334214) (lf 13893214411) (lf 13893214411)) (lf 16175145137) (lf 138547525812254)) (node (node (lf 125905692598437) (lf 1035951066443415604) (lf 125905692598437) (lf 125905692598437)) (node (lf 1098999269854691524) (lf 87970996813846) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 2072701) (lf 123151745236997))) (node (node (node (lf 1187975) (lf 113254932398108) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 1022398488668962828) (lf 132503030833297) (lf 132503030833297)) (lf 123709890961569) (lf 3195205)) (node (node (lf 1187981) (lf 126452293746716) (lf 1187981) (lf 1187981)) (node (lf 13356277955) (lf 1022418281220735008) (lf 13356277955) (lf 13356277955)) (lf 1958115) (lf 94560953008133)) (node (node (lf 33537051025421) (lf 1135039055815114782) (lf 33537051025421) (lf 33537051025421)) (node (lf 13758931085) (lf 6936669403027247153164) (lf 13758931085) (lf 13758931085)) (lf 2023651) (lf 1026915281966759980)) (node (node (lf 3825541159) (lf 1008923970718318650) (lf 3825541159) (lf 3825541159)) (node (lf 1108004270019068054) (lf 103364428267546) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3211529) (lf 1026932871938015237)))) (node (node (node (node (lf 286731) (lf 1008923973335646294) (lf 286731) (lf 286731)) (node (lf 3959791659) (lf 1080976069211586636) (lf 3959791659) (lf 3959791659)) (node (lf 16711885001) (lf 108863462883376) (lf 16711885001) (lf 16711885001)) (lf 3211543)) (node (node (lf 10403029131) (lf 123151745138716) (lf 10403029131) (lf 10403029131)) (node (lf 1368215) (lf 1022408384407977998) (lf 1368215) (lf 1368215)) (lf 9003074085041039229092) (lf 3539291)) (node (node (lf 10256524826167014998022) (lf 136347495333918) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 98531217821735768226848774) (lf 1022435873809694758) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16175177901) (lf 136347495137285)) (node (node (lf 2214846487) (lf 9150503889449974857772) (lf 2214846487) (lf 2214846487)) (node (lf 16175079629) (lf 82472901722126) (lf 16175079629) (lf 16175079629)) (lf 2023543) (lf 8926511150))) (node (node (node (lf 1597603) (lf 1035953265466703877) (lf 1597603) (lf 1597603)) (node (lf 103915460059301) (lf 9298167937122211463254) (lf 103915460059301) (lf 103915460059301)) (lf 16980386013) (lf 3162407)) (node (node (lf 112711552868493) (lf 1008918473160097820) (lf 112711552868493) (lf 112711552868493)) (node (lf 11584825526706189451290) (lf 1022425976996937748) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 66528037642341) (lf 3375473)) (node (node (lf 5973155865) (lf 112158642372638) (lf 5973155865) (lf 5973155865)) (node (lf 1646791) (lf 15235219512) (lf 1646791) (lf 1646791)) (lf 16175194343) (lf 117653515780103)) (node (node (lf 2617548835) (lf 131949851967534) (lf 2617548835) (lf 2617548835)) (node (lf 14430134467) (lf 90169885884436) (lf 14430134467) (lf 14430134467)) (lf 13872496543863466033208) (lf 131950321729588))) (node (node (node (lf 1171591) (lf 1135043453861691397) (lf 1171591) (lf 1171591)) (node (lf 8707709974640019669132) (lf 1135030259856408672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1040463) (lf 3178809)) (node (node (lf 1140973581) (lf 1026943867054456860) (lf 1140973581) (lf 1140973581)) (node (lf 1548465) (lf 1022413882771505178) (lf 1548465) (lf 1548465)) (lf 9150666052578913616040) (lf 3441021)) (node (node (lf 10403070090) (lf 1117015860944044062) (lf 10403070090) (lf 10403070090)) (node (lf 13893197963) (lf 15235481688) (lf 13893197963) (lf 13893197963)) (lf 958547) (lf 94561490010117)) (node (node (lf 1026915284114751620) (lf 1117018059967332404) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1098999269451923604) (lf 6936696432321592819738) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 1711436585126035516) (lf 131948912001029))) (node (node (node (lf 1187973) (lf 126450682544156) (lf 1187973) (lf 1187973)) (node (lf 1466419) (lf 1022407284762116108) (lf 1466419) (lf 1466419)) (lf 827491) (lf 3211591)) (node (node (lf 1543675923) (lf 136347898544156) (lf 1543675923) (lf 1543675923)) (node (lf 8338874188302428700867) (lf 1022435873407041568) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1663147) (lf 9060073500)) (node (node (lf 33537319477269) (lf 138546921832478) (lf 33537319477269) (lf 33537319477269)) (node (lf 5302181903) (lf 6789122472035066576908) (lf 5302181903) (lf 5302181903)) (lf 1859795) (lf 1116987274514333740)) (node (node (lf 7046766629) (lf 126452293746746) (lf 7046766629) (lf 7046766629)) (node (lf 1777753) (lf 96767761055776) (lf 1777753) (lf 1777753)) (lf 3326217) (lf 1035940073407561804)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080981567239487574) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569476931722) (lf 8486466157483194499150) (lf 94569476931722) (lf 94569476931722)) (node (lf 1558296054108602394) (lf 103366441533496) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3326231)) (node (node (lf 11476787339) (lf 138546786975772) (lf 11476787339) (lf 11476787339)) (node (lf 66524279119913) (lf 1022435872199081998) (lf 66524279119913) (lf 66524279119913)) (lf 1892455) (lf 3391845)) (node (node (lf 14429642899) (lf 117653516009502) (lf 14429642899) (lf 14429642899)) (node (lf 7896134315035445444742) (lf 1022418282294476848) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16980484301) (lf 138547391594524)) (node (node (lf 2080563215) (lf 963864886713696300) (lf 2080563215) (lf 2080563215)) (node (lf 16175079569) (lf 6936696425724523053070) (lf 16175079569) (lf 16175079569)) (lf 8523800663) (lf 112155286732805))) (node (node (node (lf 172037) (lf 1080989263820882020) (lf 172037) (lf 172037)) (node (lf 97318390243469) (lf 9150621006130030886998) (lf 97318390243469) (lf 97318390243469)) (lf 794711) (lf 3375405)) (node (node (lf 918828891447050372) (lf 112158642372636) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33539064504349) (lf 16845537300) (lf 33539064504349) (lf 33539064504349)) (lf 136904835916005) (lf 3482023)) (node (node (lf 14563877015) (lf 1117005965339246622) (lf 14563877015) (lf 14563877015)) (node (lf 14564270277) (lf 1044959920737026108) (lf 14564270277) (lf 14564270277)) (lf 1657386792662171752) (lf 123154362794014)) (node (node (lf 11476967587) (lf 8456192052) (lf 11476967587) (lf 11476967587)) (node (lf 14564352149) (lf 103364025614356) (lf 14564352149) (lf 14564352149)) (lf 136904835801273) (lf 138547391594548))) (node (node (node (lf 139271) (lf 136348502573176) (lf 139271) (lf 139271)) (node (lf 1450033) (lf 1135032458879664228) (lf 1450033) (lf 1450033)) (lf 8523538463) (lf 3309881)) (node (node (lf 3288473613) (lf 1135030259721961500) (lf 3288473613) (lf 3288473613)) (node (lf 1450145) (lf 1022435873004388378) (lf 1450145) (lf 1450145)) (lf 909355) (lf 3359103)) (node (node (lf 10403070090) (lf 1080989262411497502) (lf 10403070090) (lf 10403070090)) (node (lf 51132458639373) (lf 15571116136) (lf 51132458639373) (lf 51132458639373)) (lf 811091) (lf 94566925942828)) (node (node (lf 88859811084653856798556166) (lf 126452293746740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973401623) (lf 8117306067439661121562) (lf 5973401623) (lf 5973401623)) (lf 1139548161054572732) (lf 138546787074053))) (node (node (node (lf 1253521) (lf 8455962652) (lf 1253521) (lf 1253521)) (node (lf 33538930286629) (lf 1130506869958737932) (lf 33538930286629) (lf 33538930286629)) (lf 1859779) (lf 3375437)) (node (node (lf 5570224147) (lf 1008900880973791262) (lf 5570224147) (lf 5570224147)) (node (lf 11953940559313576148996) (lf 16845635616) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8389533805) (lf 3892543493)) (node (node (lf 51131384602653) (lf 927836086473228332) (lf 51131384602653) (lf 51131384602653)) (node (lf 13893165199) (lf 90169349013516) (lf 13893165199) (lf 13893165199)) (lf 8389599349) (lf 8925954094)) (node (node (lf 11342766245) (lf 138546921832506) (lf 11342766245) (lf 11342766245)) (node (lf 12691900403601495359512) (lf 120957017227296) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3260685) (lf 1117004866700378188)))) (node (node (node (node (lf 1597573) (lf 1135024762768031830) (lf 1597573) (lf 1597573)) (node (lf 33538393350157) (lf 963883578411368526) (lf 33538393350157) (lf 33538393350157)) (node (lf 6510321693) (lf 107764756545596) (lf 6510321693) (lf 6510321693)) (lf 3490077)) (node (node (lf 7453250302387237781643) (lf 125351036878876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515689) (lf 1022399588717477908) (lf 1515689) (lf 1515689)) (lf 9076870068535266394310) (lf 3408231)) (node (node (lf 2214797335) (lf 136347495383070) (lf 2214797335) (lf 2214797335)) (node (lf 8486466157489704943750) (lf 1044959919931719728) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8523751535) (lf 8925855774)) (node (node (lf 53328528777233) (lf 1035922480751755308) (lf 53328528777233) (lf 53328528777233)) (node (lf 1080987069697327248) (lf 5903651739295679725588) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 2040055) (lf 117656670355508))) (node (node (node (lf 1220741) (lf 125353252077668) (lf 1220741) (lf 1220741)) (node (lf 103915460010125) (lf 1135024762298269782) (lf 103915460010125) (lf 103915460010125)) (lf 6510272591) (lf 3522861)) (node (node (lf 43433863667727) (lf 1035941170838618140) (lf 43433863667727) (lf 43433863667727)) (node (lf 68723570860061) (lf 1022425977131155478) (lf 68723570860061) (lf 68723570860061)) (lf 136904835899593) (lf 3408249)) (node (node (lf 12416458905) (lf 1026938369496236062) (lf 12416458905) (lf 12416458905)) (node (lf 15638143177) (lf 16845930564) (lf 15638143177) (lf 15638143177)) (lf 16175194345) (lf 131950455947294)) (node (node (lf 55528894341157) (lf 1035940071326974004) (lf 55528894341157) (lf 55528894341157)) (node (lf 14832836757) (lf 5903651740395191353366) (lf 14832836757) (lf 14832836757)) (lf 9187586568371679461560) (lf 112155286781957))) (node (node (node (lf 335897) (lf 3087253532) (lf 335897) (lf 335897)) (node (lf 11216124826914660876304) (lf 1117024657439916144) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 6510321697) (lf 3506491)) (node (node (lf 11879456911) (lf 1117018059967332380) (lf 11879456911) (lf 11879456911)) (node (lf 12416589985) (lf 16845586458) (lf 12416589985) (lf 12416589985)) (lf 1958125) (lf 3473791)) (node (node (lf 51129505521691) (lf 1117019159478976542) (lf 51129505521691) (lf 51129505521691)) (node (lf 100344827939107644646129676) (lf 6936642381429482881036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2023669) (lf 963864887183458348)) (node (node (lf 1035920284480454790) (lf 136347898544180) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 119311441649815) (lf 6936804518712649908250) (lf 119311441649815) (lf 119311441649815)) (lf 3326211) (lf 9060728890))) (node (node (node (lf 1646745) (lf 963864884028997660) (lf 1646745) (lf 1646745)) (node (lf 93089501971846011145191444) (lf 1044959917515800588) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 107598678076773038304280644) (lf 3178841)) (node (node (lf 14161191059) (lf 117653515911198) (lf 14161191059) (lf 14161191059)) (node (lf 125907840344261) (lf 1022420480512458788) (lf 125907840344261) (lf 125907840344261)) (lf 7315693645) (lf 125351036682245)) (node (node (lf 51131384569869) (lf 1135001672419278892) (lf 51131384569869) (lf 51131384569869)) (node (lf 16174932173) (lf 103363488743436) (lf 16174932173) (lf 16174932173)) (lf 8389566517) (lf 117656670355502)) (node (node (lf 11879653541) (lf 9298167931624653324364) (lf 11879653541) (lf 11879653541)) (node (lf 16711885015) (lf 103365099356196) (lf 16711885015) (lf 16711885015)) (lf 3260687) (lf 963883578881130574))))) (node (node (node (node (node (lf 90119) (lf 1117005966212005966) (lf 90119) (lf 90119)) (node (lf 15637881001) (lf 1026932873683042380) (lf 15637881001) (lf 15637881001)) (node (lf 15101272265) (lf 101166881374256) (lf 15101272265) (lf 15101272265)) (lf 3293461)) (node (node (lf 1812045835) (lf 94566456066076) (lf 1812045835) (lf 1812045835)) (node (lf 12416508055) (lf 1130488178395004942) (lf 12416508055) (lf 12416508055)) (lf 130307766132933) (lf 3359067)) (node (node (lf 10182836931263069331460) (lf 112155286732830) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 98530627489893313900199942) (lf 1022418281623388198) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175177957) (lf 131948911755269)) (node (node (lf 18144022454287) (lf 7600977387255553949740) (lf 18144022454287) (lf 18144022454287)) (node (lf 15101190289) (lf 120955675049996) (lf 15101190289) (lf 15101190289)) (lf 16980549861) (lf 136348368306222))) (node (node (node (lf 1597579) (lf 1035951066443415557) (lf 1597579) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 1135020364251758670) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 68725987057693) (lf 120959567364166) (lf 68725987057693) (lf 68725987057693)) (lf 3277089)) (node (node (lf 81000834017446539126980612) (lf 136347495383068) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1414163272303001642) (lf 1022413882368851988) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 66527500755045) (lf 3457387)) (node (node (lf 5972893717) (lf 1080976068271767582) (lf 5972893717) (lf 5972893717)) (node (lf 7047028805) (lf 1130506872911527992) (lf 7047028805) (lf 7047028805)) (lf 7449927727) (lf 8925954078)) (node (node (lf 15100813465) (lf 8456192046) (lf 15100813465) (lf 15100813465)) (node (lf 1761491) (lf 8117288049742616723476) (lf 1761491) (lf 1761491)) (lf 66527500640313) (lf 125353251864628))) (node (node (node (lf 188423) (lf 126452763705446) (lf 188423) (lf 188423)) (node (lf 8707709976289488486564) (lf 1035951068054077536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 712783) (lf 3424565)) (node (node (lf 927820697673220230) (lf 1117010363385823260) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16980091053) (lf 1022405086678351898) (lf 16980091053) (lf 16980091053)) (lf 8855486620552901755048) (lf 3375485)) (node (node (lf 2080612379) (lf 1026943867054456862) (lf 2080612379) (lf 2080612379)) (node (lf 13758980291) (lf 16845946950) (lf 13758980291) (lf 13758980291)) (lf 1085498367919587504) (lf 8926511134)) (node (node (lf 774711505958748292) (lf 123153758814260) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 990910679371776148) (lf 96767089967126) (lf 990910679371776148) (lf 990910679371776148)) (lf 1711436585663037532) (lf 125351036928005))) (node (node (node (lf 1253511) (lf 117653515780124) (lf 1253511) (lf 1253511)) (node (lf 16174686377) (lf 1022399588180606988) (lf 16174686377) (lf 16174686377)) (lf 15101304993) (lf 3260741)) (node (node (lf 11879587985) (lf 1117024657037197340) (lf 11879587985) (lf 11879587985)) (node (lf 13624713411) (lf 1130506871300915232) (lf 13624713411) (lf 13624713411)) (lf 1958059) (lf 94566925828124)) (node (node (lf 51129237069837) (lf 131949851967518) (lf 51129237069837) (lf 51129237069837)) (node (lf 14832738445) (lf 7969687071156861091852) (lf 14832738445) (lf 14832738445)) (lf 2023635) (lf 1035922481221517356)) (node (node (lf 7046766631) (lf 117656200593466) (lf 7046766631) (lf 7046766631)) (node (lf 9076770979996205891734) (lf 8117450182627737239578) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227913) (lf 1026932874152804428)))) (node (node (node (node (lf 548875) (lf 1026938371845161046) (lf 548875) (lf 548875)) (node (lf 3959808043) (lf 1135019264740130892) (lf 3959808043) (lf 3959808043)) (node (lf 16711884953) (lf 118759067680816) (lf 16711884953) (lf 16711884953)) (lf 3227927)) (node (node (lf 11476770955) (lf 125351036829724) (lf 11476770955) (lf 11476770955)) (node (lf 2023575) (lf 1022413881966198798) (lf 2023575) (lf 2023575)) (lf 8707908163813707907236) (lf 3318163)) (node (node (lf 84023517438318590189256710) (lf 138546787024926) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 118211393167559) (lf 1022438072832983078) (lf 118211393167559) (lf 118211393167559)) (lf 16980484325) (lf 136348368306204)) (node (node (lf 2214846479) (lf 918828890439909420) (lf 2214846479) (lf 2214846479)) (node (lf 15101173905) (lf 5903651735997144842254) (lf 15101173905) (lf 15101173905)) (lf 8523817079) (lf 9060728878))) (node (node (node (lf 7158066364012550996100) (lf 1035953267547095140) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1008923972731666518) (lf 95119232770189) (lf 95119232770189)) (lf 139103322218701) (lf 3211559)) (node (node (lf 774698310208405636) (lf 1026932871938015260) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1414162721943142426) (lf 1022438071625023508) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 66528037642313) (lf 3408241)) (node (node (lf 10268893333) (lf 963883575726948382) (lf 10268893333) (lf 10268893333)) (node (lf 14564270279) (lf 1130511271226540092) (lf 14564270279) (lf 14564270279)) (lf 16175194319) (lf 117656804573214)) (node (node (lf 2886000675) (lf 138546921832494) (lf 2886000675) (lf 2886000675)) (node (lf 14430134419) (lf 96766955749396) (lf 14430134419) (lf 14430134419)) (lf 136905775456473) (lf 136347495333893))) (node (node (node (lf 1237127) (lf 1135043454465704056) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488437388) (lf 1035953267077333092) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 647199) (lf 3211577)) (node (node (lf 2214731791) (lf 1035951066443415580) (lf 2214731791) (lf 2214731791)) (node (lf 1548449) (lf 1022418280818081818) (lf 1548449) (lf 1548449)) (lf 909421) (lf 3473789)) (node (node (lf 10403070090) (lf 1135030259721961502) (lf 10403070090) (lf 10403070090)) (node (lf 1679437) (lf 1044959922884509788) (lf 1679437) (lf 1679437)) (lf 958515) (lf 94566925893676)) (node (node (lf 1026915284316102788) (lf 125352782102580) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1098999269854576788) (lf 7969714100451206758426) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 14020088509751603462204) (lf 131950321729594))) (node (node (node (lf 1253509) (lf 131948911771676) (lf 1253509) (lf 1253509)) (node (lf 3959857203) (lf 1022408384273760268) (lf 3959857203) (lf 3959857203)) (lf 843875) (lf 3260743)) (node (node (lf 1812111379) (lf 138546921832476) (lf 1812111379) (lf 1812111379)) (node (lf 1613893) (lf 1022438072430329888) (lf 1613893) (lf 1613893)) (lf 9224444023323630321834) (lf 3489890309)) (node (node (lf 51129505521685) (lf 963864884029014060) (lf 51129505521685) (lf 51129505521685)) (node (lf 13893198023) (lf 6936696424625011425292) (lf 13893198023) (lf 13893198023)) (lf 1859763) (lf 1135001673023848492)) (node (node (lf 3825606697) (lf 1135039055815114810) (lf 3825606697) (lf 3825606697)) (node (lf 53332287348809) (lf 7969840204539308245024) (lf 53332287348809) (lf 53332287348809)) (lf 3178765) (lf 1035940073541779532)))) (node (node (node (node (lf 1138821) (lf 1117010363385823237) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 8855401038958056620110) (lf 1417261) (lf 1417261)) (node (lf 1810525) (lf 107764488110136) (lf 1810525) (lf 1810525)) (lf 3375389)) (node (node (lf 13624270987) (lf 8456093724) (lf 13624270987) (lf 13624270987)) (node (lf 1405154423310975000) (lf 1022438071222370318) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 57731273252903) (lf 3424613)) (node (node (lf 963853893275631750) (lf 123151745237022) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8486430125394151096454) (lf 1022425978875985968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980484269) (lf 8926511132)) (node (node (lf 1318945) (lf 8486511174787770613804) (lf 1318945) (lf 1318945)) (node (lf 1080987069697327304) (lf 90169483231246) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 7986798679) (lf 112159112134708))) (node (node (node (lf 303109) (lf 1117018059967332357) (lf 303109) (lf 303109)) (node (lf 130304007577765) (lf 9150666042126304673878) (lf 130304007577765) (lf 130304007577765)) (lf 794703) (lf 3440941)) (node (node (lf 918828891648401540) (lf 963883575726948380) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 68723570860085) (lf 1022405086409916438) (lf 68723570860085) (lf 68723570860085)) (lf 136905372803303) (lf 3424627)) (node (node (lf 10805780629) (lf 1135020364117164062) (lf 10805780629) (lf 10805780629)) (node (lf 15638012101) (lf 15235252284) (lf 15638012101) (lf 15638012101)) (lf 13577312605488510992432) (lf 126450682544133)) (node (node (lf 12013838499) (lf 927853678659469364) (lf 12013838499) (lf 12013838499)) (node (lf 14832787605) (lf 8117450179329202356244) (lf 14832787605) (lf 14832787605)) (lf 1121531563521933528) (lf 138547525812276))) (node (node (node (lf 204817) (lf 138547391611004) (lf 204817) (lf 204817)) (node (lf 62125695688749) (lf 1080990362862747750) (lf 62125695688749) (lf 62125695688749)) (lf 8523472927) (lf 3359035)) (node (node (lf 3288604689) (lf 123153758814236) (lf 3288604689) (lf 3288604689)) (node (lf 12685090993) (lf 1022438072027676698) (lf 12685090993) (lf 12685090993)) (lf 811051) (lf 3383707)) (node (node (lf 18143888236565) (lf 1117018059967332382) (lf 18143888236565) (lf 18143888236565)) (node (lf 12249124504285601153092) (lf 5682263784414951669772) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 811059) (lf 918828887084204037)) (node (node (lf 10847144904496058220550) (lf 1117024657037197364) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 48934106488855) (lf 90170288537626) (lf 48934106488855) (lf 48934106488855)) (lf 1139548160517701820) (lf 138547391594554))) (node (node (node (lf 1384593) (lf 94561490010140) (lf 1384593) (lf 1384593)) (node (lf 33538930286613) (lf 1022425976460066828) (lf 33538930286613) (lf 33538930286613)) (lf 1859747) (lf 3440973)) (node (node (lf 10134659219) (lf 1026915279751708702) (lf 10134659219) (lf 10134659219)) (node (lf 13758931139) (lf 1022408385884373028) (lf 13758931139) (lf 13758931139)) (lf 7584194637) (lf 8925954076)) (node (node (lf 33537050976269) (lf 963864884029063212) (lf 33537050976269) (lf 33537050976269)) (node (lf 16040714383) (lf 96766418878476) (lf 16040714383) (lf 16040714383)) (lf 8121131109) (lf 112159112134702)) (node (node (lf 11879653543) (lf 8486466156383682871372) (lf 11879653543) (lf 11879653543)) (node (lf 12691900407449987383320) (lf 91270471270436) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3162383) (lf 1117004866834595916)))) (node (node (node (node (lf 1138823) (lf 117656670683222) (lf 1138823) (lf 1138823)) (node (lf 59926672416781) (lf 8855446074954330406990) (lf 59926672416781) (lf 59926672416781)) (node (lf 8389369933) (lf 108864268189756) (lf 8389369933) (lf 8389369933)) (lf 3522845)) (node (node (lf 1155085) (lf 131948911951900) (lf 1155085) (lf 1155085)) (node (lf 1515673) (lf 1022401787740766228) (lf 1515673) (lf 1515673)) (lf 9076870068535266394278) (lf 3424615)) (node (node (lf 3825410071) (lf 138546787074078) (lf 3825410071) (lf 3825410071)) (node (lf 4899528773) (lf 11811971120) (lf 4899528773) (lf 4899528773)) (lf 7584211023) (lf 9060073502)) (node (node (lf 10625473221738958618640) (lf 1080958477025542188) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1080987069697294480) (lf 6936669407425293664276) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 16577781975) (lf 117656804573236))) (node (node (node (lf 1351813) (lf 125353386295396) (lf 1351813) (lf 1351813)) (node (lf 130304812884133) (lf 8486529217773582450784) (lf 130304812884133) (lf 130304812884133)) (lf 8523620439) (lf 3457327)) (node (node (lf 81604190059559036492267526) (lf 113258154016796) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538661785629) (lf 1022435872735952918) (lf 33538661785629) (lf 33538661785629)) (lf 136905372803273) (lf 3424633)) (node (node (lf 14563942553) (lf 1080981565829988382) (lf 14563942553) (lf 14563942553)) (node (lf 1663051) (lf 1022435875957178438) (lf 1663051) (lf 1663051)) (lf 16175194289) (lf 136347495153669)) (node (node (lf 88253503491431971867082756) (lf 112158642372660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564237461) (lf 6936669408524805292054) (lf 14564237461) (lf 14564237461)) (lf 1121531562716496056) (lf 112159112134714))) (node (node (node (lf 598057) (lf 3489906716) (lf 598057) (lf 598057)) (node (lf 11879686313) (lf 1135039055949430896) (lf 11879686313) (lf 11879686313)) (lf 6510288929) (lf 3522875)) (node (node (lf 1187983) (lf 125352782102556) (lf 1187983) (lf 1187983)) (node (lf 103366442483872) (lf 1022407286104293408) (lf 103366442483872) (lf 103366442483872)) (lf 1941731) (lf 3539327)) (node (node (lf 15944730714125) (lf 1135033558256893982) (lf 15944730714125) (lf 15944730714125)) (node (lf 12249124504285601103884) (lf 81373255860236) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 2007267) (lf 963864887317676076)) (node (node (lf 1384489) (lf 138546921832500) (lf 1384489) (lf 1384489)) (node (lf 135804250415255) (lf 7231970438291049119770) (lf 135804250415255) (lf 135804250415255)) (lf 3416479) (lf 927853682350473292))) (node (node (node (lf 1646761) (lf 1008900880973791260) (lf 1646761) (lf 1646761)) (node (lf 93091568025198314593337380) (lf 15234859020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 107598678076773038304280612) (lf 3211609)) (node (node (lf 10403111059) (lf 123151745138718) (lf 10403111059) (lf 10403111059)) (node (lf 15369609413) (lf 1022438072698765348) (lf 15369609413) (lf 15369609413)) (lf 7315693613) (lf 125353251864604)) (node (node (lf 85837127663781805736280076) (lf 94566456131628) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13893214353) (lf 8117450174931155845132) (lf 13893214353) (lf 13893214353)) (lf 7852564533) (lf 123154228576302)) (node (node (lf 12416524453) (lf 1008918475173527628) (lf 12416524453) (lf 12416524453)) (node (lf 14564384921) (lf 107763145932836) (lf 14564384921) (lf 14564384921)) (lf 3178773) (lf 963883579015348302))))) (node (node (node (node (node (lf 155655) (lf 1135020364721520718) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 8855473095452583051340) (lf 1400875) (lf 1400875)) (node (lf 16711950553) (lf 103365904662576) (lf 16711950553) (lf 16711950553)) (lf 3326229)) (node (node (lf 1812062219) (lf 3490037788) (lf 1812062219) (lf 1812062219)) (node (lf 16577405079) (lf 1022405085873045518) (lf 16577405079) (lf 16577405079)) (lf 128108474179749) (lf 3440987)) (node (node (lf 10268876947) (lf 113254932578334) (lf 10268876947) (lf 10268876947)) (node (lf 98531217785703672605851654) (lf 1130506871703568422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16980517101) (lf 131950321729564)) (node (node (lf 2214846491) (lf 7896125292435443646508) (lf 2214846491) (lf 2214846491)) (node (lf 16174932113) (lf 6936642382528994508814) (lf 16174932113) (lf 16174932113)) (lf 2072821) (lf 138547391594542))) (node (node (node (lf 1335443) (lf 1035951068523839584) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 8412724221582542372950) (lf 97318390292645) (lf 97318390292645)) (node (lf 68725718491165) (lf 120960775323736) (lf 68725718491165) (lf 68725718491165)) (lf 3195173)) (node (node (lf 81000834017453136398098436) (lf 138546787074076) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1414163272303001626) (lf 1022418280415428628) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 66528037642343) (lf 3539307)) (node (node (lf 3825475609) (lf 1117004865827602462) (lf 3825475609) (lf 3825475609)) (node (lf 7047159881) (lf 1022438074040942648) (lf 7047159881) (lf 7047159881)) (lf 8523735119) (lf 9060171806)) (node (node (lf 15100813457) (lf 112158642372654) (lf 15100813457) (lf 15100813457)) (node (lf 1728707) (lf 87970862596116) (lf 1728707) (lf 1728707)) (lf 13872496543863466164312) (lf 126450682724357))) (node (node (node (lf 319495) (lf 1135039056419192944) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 1080987064327864416) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1040471) (lf 3473717)) (node (node (lf 113259362508934) (lf 1135024762163740700) (lf 113259362508934) (lf 113259362508934)) (node (lf 16912982188) (lf 1130491477735243802) (lf 16912982188) (lf 16912982188)) (lf 9150634525732254580904) (lf 3391869)) (node (node (lf 3959660571) (lf 1035951066443415582) (lf 3959660571) (lf 3959660571)) (node (lf 13758980235) (lf 1022438076188426328) (lf 13758980235) (lf 13758980235)) (lf 974965) (lf 9060728862)) (node (node (lf 8412490009117514285188) (lf 1035953265466703924) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1098999269854691476) (lf 103364159832086) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 1711436585663037500) (lf 125353251864634))) (node (node (node (lf 1384583) (lf 123151745007644) (lf 1384583) (lf 1384583)) (node (lf 16174686353) (lf 1022401787203895308) (lf 16174686353) (lf 16174686353)) (lf 15101272225) (lf 3342661)) (node (node (lf 1319057) (lf 1135039055815114780) (lf 1319057) (lf 1319057)) (node (lf 14161584323) (lf 1022424878290599968) (lf 14161584323) (lf 14161584323)) (lf 1859787) (lf 94567060045852)) (node (node (lf 51131384569883) (lf 1135043453861691422) (lf 51131384569883) (lf 51131384569883)) (node (lf 8707854107422429315212) (lf 84671790792716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056403) (lf 1080958477495304236)) (node (node (lf 3288670245) (lf 123153758814266) (lf 3288670245) (lf 3288670245)) (node (lf 1108004270018969750) (lf 120956614574106) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3260681) (lf 1026932874287022156)))) (node (node (node (node (lf 286739) (lf 1035945570965700694) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 8265105228598277226574) (lf 11611234467) (lf 11611234467)) (node (lf 9150593986187843141784) (lf 120958090969136) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3277079)) (node (node (lf 13624254603) (lf 126450682675228) (lf 13624254603) (lf 13624254603)) (node (lf 1107986675349635222) (lf 1022418280012775438) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 9003056068993060733092) (lf 3514795)) (node (node (lf 10256777027746147745798) (lf 8456142878) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 127008023044291) (lf 1044959919260631078) (lf 127008023044291) (lf 127008023044291)) (lf 15906676941) (lf 136347495137287)) (node (node (lf 2080595991) (lf 7896134299634698403884) (lf 2080595991) (lf 2080595991)) (node (lf 16174915729) (lf 6936669404126758780942) (lf 16174915729) (lf 16174915729)) (lf 8121147495) (lf 3892740101))) (node (node (node (lf 1089541) (lf 1035953267681312868) (lf 1089541) (lf 1089541)) (node (lf 103915460059277) (lf 9150611998930776129622) (lf 103915460059277) (lf 103915460059277)) (lf 16980353229) (lf 3227943)) (node (node (lf 918813498284261508) (lf 1117004865827602460) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1548349) (lf 1044959918052671508) (lf 1548349) (lf 1548349)) (lf 66528037642281) (lf 3441009)) (node (node (lf 10805780631) (lf 1008919572671741982) (lf 10805780631) (lf 10805780631)) (node (lf 15638012103) (lf 1130522266342981692) (lf 15638012103) (lf 15638012103)) (lf 16040911055) (lf 123154228576286)) (node (node (lf 3422871587) (lf 131948912001076) (lf 3422871587) (lf 3422871587)) (node (lf 14832836819) (lf 101165002326036) (lf 14832836819) (lf 14832836819)) (lf 136905775325369) (lf 136348368306228))) (node (node (node (lf 1368199) (lf 1135043454599921784) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 1080989263351119972) (lf 26941189316623) (lf 26941189316623)) (lf 1040415) (lf 3227961)) (node (node (lf 3288473615) (lf 1080987063388209180) (lf 3288473615) (lf 3288473615)) (node (lf 1515697) (lf 1130506870898262042) (lf 1515697) (lf 1515697)) (lf 893003) (lf 3506557)) (node (node (lf 1269906) (lf 123153758814238) (lf 1269906) (lf 1269906)) (node (lf 51132458688581) (lf 15235514460) (lf 51132458688581) (lf 51132458688581)) (lf 974947) (lf 94567060111404)) (node (node (lf 1368103) (lf 1080990361923141684) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 8117288053041151606810) (lf 1761367) (lf 1761367)) (lf 1139548161054703836) (lf 136347495383045))) (node (node (node (lf 1384581) (lf 136347495153692) (lf 1384581) (lf 1384581)) (node (lf 1466531) (lf 1022413881831981068) (lf 1466531) (lf 1466531)) (lf 1876195) (lf 3293511)) (node (node (lf 1812127763) (lf 94561892663326) (lf 1812127763) (lf 1812127763)) (node (lf 55530505183301) (lf 1044959918857977888) (lf 55530505183301) (lf 55530505183301)) (lf 1941613) (lf 8925904924)) (node (node (lf 33537319477261) (lf 94566456082476) (lf 33537319477261) (lf 33537319477261)) (node (lf 13893197967) (lf 7969714092754625363980) (lf 13893197967) (lf 13893197967)) (lf 9224480056518695862450) (lf 94566926499884)) (node (node (lf 7046832169) (lf 131949851967546) (lf 7046832169) (lf 7046832169)) (node (lf 66526963769431) (lf 8117414157129253093408) (lf 66526963769431) (lf 66526963769431)) (lf 3195149) (lf 1080976069681348684)))) (node (node (node (node (lf 1204357) (lf 1117010364258517078) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 9150548944137946316878) (lf 33538393350181) (lf 33538393350181)) (node (lf 6510321741) (lf 8117540271112959230008) (lf 6510321741) (lf 6510321741)) (lf 3440925)) (node (node (lf 11476885643) (lf 3892740124) (lf 11476885643) (lf 11476885643)) (node (lf 1405189058262794264) (lf 1044959917650018318) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 108203214782563847118798918) (lf 3457381)) (node (node (lf 1253401) (lf 126450682773534) (lf 1253401) (lf 1253401)) (node (lf 8486466154191170060422) (lf 1022435874480783408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906480301) (lf 9060728860)) (node (node (lf 53328528793629) (lf 1008900882987483180) (lf 53328528793629) (lf 53328528793629)) (node (lf 1008919579920498832) (lf 96766553096206) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 16712130791) (lf 112159246352436))) (node (node (node (lf 565253) (lf 1117018060839911524) (lf 565253) (lf 565253)) (node (lf 103915728511117) (lf 1080981566769725526) (lf 103915728511117) (lf 103915728511117)) (lf 1040481) (lf 3457325)) (node (node (lf 1171471) (lf 1008919572671741980) (lf 1171471) (lf 1171471)) (node (lf 33539064438813) (lf 1130494776001740822) (lf 33539064438813) (lf 33539064438813)) (lf 132506789404841) (lf 3473779)) (node (node (lf 12416393365) (lf 113258154016798) (lf 12416393365) (lf 12416393365)) (node (lf 1777865) (lf 16845865020) (lf 1777865) (lf 1777865)) (lf 1657386792662171696) (lf 126452763508766)) (node (node (lf 1351717) (lf 963882476215304244) (lf 1351717) (lf 1351717)) (node (lf 14832836805) (lf 107762072190996) (lf 14832836805) (lf 14832836805)) (lf 1121531563521933496) (lf 8926511156))) (node (node (node (lf 335889) (lf 138547525828732) (lf 335889) (lf 335889)) (node (lf 11215841098488869093392) (lf 1117019159881777254) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1843297) (lf 3391803)) (node (node (lf 9731956877) (lf 1035953265466703900) (lf 9731956877) (lf 9731956877)) (node (lf 12685090977) (lf 1044959918455324698) (lf 12685090977) (lf 12685090977)) (lf 614443) (lf 3408255)) (node (node (lf 18143888236557) (lf 125352782102558) (lf 18143888236557) (lf 18143888236557)) (node (lf 12249052438445024641036) (lf 5903624713299868942348) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 679987) (lf 918828891043889196)) (node (node (lf 15503532199) (lf 1135039055815114804) (lf 15503532199) (lf 15503532199)) (node (lf 5839052823) (lf 6936768489915630878746) (lf 5839052823) (lf 5839052823)) (lf 210015244697710) (lf 138547525812282))) (node (node (node (lf 1646737) (lf 94561892663324) (lf 1646737) (lf 1646737)) (node (lf 31339638464533) (lf 1022435872064864268) (lf 31339638464533) (lf 31339638464533)) (lf 1876069) (lf 3457357)) (node (node (lf 10403094675) (lf 94566456066078) (lf 10403094675) (lf 10403094675)) (node (lf 125907840311491) (lf 1022413883442593828) (lf 125907840311491) (lf 125907840311491)) (lf 7584194605) (lf 112155286536197)) (node (node (lf 51129237020685) (lf 1008900880973856812) (lf 51129237020685) (lf 51129237020685)) (node (lf 1071970524325265550) (lf 101164465455116) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8121131061) (lf 113258623778862)) (node (node (lf 12416524455) (lf 963882478899740748) (lf 12416524455) (lf 12416524455)) (node (lf 15101272279) (lf 96768029491236) (lf 15101272279) (lf 15101272279)) (lf 3211535) (lf 1135019265209892940)))) (node (node (node (node (lf 1204359) (lf 117656804900950) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 1008919574685155406) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241755165) (lf 118759872987196) (lf 6241755165) (lf 6241755165)) (lf 3178785)) (node (node (lf 42333143965709) (lf 138546787024924) (lf 42333143965709) (lf 42333143965709)) (node (lf 2039993) (lf 1022405086275698708) (lf 2039993) (lf 2039993)) (lf 9076870067985174806694) (lf 3457383)) (node (node (lf 5972893719) (lf 8456192030) (lf 5972893719) (lf 5972893719)) (node (lf 5973286983) (lf 15235153968) (lf 5973286983) (lf 5973286983)) (lf 7584210991) (lf 8925904926)) (node (node (lf 87046200935750735069642768) (lf 1116987274044571692) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1080987069563076752) (lf 8117261028144852451348) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 2023655) (lf 123154228576308))) (node (node (node (lf 1613957) (lf 1080990361923141637) (lf 1613957) (lf 1613957)) (node (lf 130303739076749) (lf 8855464099248444571744) (lf 130303739076749) (lf 130303739076749)) (lf 8523620431) (lf 3211569)) (node (node (lf 81605370651179753903570950) (lf 1008923970718318620) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 68723570810925) (lf 1022438071759241238) (lf 68723570810925) (lf 68723570810925)) (lf 136905372803241) (lf 3449251)) (node (node (lf 14564139161) (lf 1117010363385823262) (lf 14564139161) (lf 14564139161)) (node (lf 5302231115) (lf 1022438074980466758) (lf 5302231115) (lf 5302231115)) (lf 16175177961) (lf 136348502523934)) (node (node (lf 88255274414891845003001860) (lf 963883575726948404) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16443449493) (lf 84672461881366) (lf 16443449493) (lf 16443449493)) (lf 1121530463204868280) (lf 117653516009477))) (node (node (node (lf 79791760605869320014184452) (lf 3892559900) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879686289) (lf 1135043453995942008) (lf 11879686289) (lf 11879686289)) (lf 53332555800609) (lf 3350935)) (node (node (lf 10805715085) (lf 1080990361923141660) (lf 10805715085) (lf 10805715085)) (node (lf 1597507) (lf 1022408385615937568) (lf 1597507) (lf 1597507)) (lf 1941707) (lf 8925855751)) (node (node (lf 33537051025429) (lf 126452293746718) (lf 33537051025429) (lf 33537051025429)) (node (lf 14832738501) (lf 82472767504396) (lf 14832738501) (lf 14832738501)) (lf 2007251) (lf 1008900883591462956)) (node (node (lf 2751782949) (lf 1117004865827602490) (lf 2751782949) (lf 2751782949)) (node (lf 1108004270019068102) (lf 7969840201240773361690) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3383707) (lf 963882479369502796))) (node (node (node (lf 7379454317793767374980) (lf 1035922479140667420) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 93091568025196665124454420) (lf 1022398488803180558) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 107598382910851810972958756) (lf 3227993)) (node (node (lf 1220629) (lf 138546786975774) (lf 1220629) (lf 1220629)) (node (lf 8412634141899923931268) (lf 1044959919126413348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8389501005) (lf 125351036682247)) (node (node (lf 85837127663780156267462668) (lf 1080958476085575724) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15101190345) (lf 108861046964236) (lf 15101190345) (lf 15101190345)) (lf 16980582645) (lf 123154362794030)) (node (node (lf 15637749925) (lf 8486529206778466173004) (lf 15637749925) (lf 15637749925)) (node (lf 136904298930391) (lf 120957285662756) (lf 136904298930391) (lf 136904298930391)) (lf 3195157) (lf 1008919575154917454))))) (node (node (node (node (node (lf 155659) (lf 113258624172110) (lf 155659) (lf 155659)) (node (lf 3154485291) (lf 9150621000632472748108) (lf 3154485291) (lf 3154485291)) (node (lf 15101272217) (lf 107763951239216) (lf 15101272217) (lf 15101272217)) (lf 3162391)) (node (node (lf 9597722763) (lf 3892690972) (lf 9597722763) (lf 9597722763)) (node (lf 1466519) (lf 1022407284896333838) (lf 1466519) (lf 1466519)) (lf 9003074085041039229124) (lf 3473755)) (node (node (lf 83572884127876) (lf 123151745187870) (lf 83572884127876) (lf 83572884127876)) (node (lf 98531217821732469624815622) (lf 1022425978204897318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175177933) (lf 131948911755271)) (node (node (lf 18144022421519) (lf 8486421102795223040044) (lf 18144022421519) (lf 18144022421519)) (node (lf 15101173961) (lf 5903633721598635327502) (lf 15101173961) (lf 15101173961)) (lf 2007269) (lf 138547525812270))) (node (node (node (lf 1597587) (lf 1080987064797626464) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 8855446079352376918102) (lf 97318390292621) (lf 97318390292621)) (lf 15101305037) (lf 3260709)) (node (node (lf 112711552835723) (lf 8456192028) (lf 112711552835723) (lf 112711552835723)) (node (lf 1414163272302936090) (lf 1022420479438716948) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 66527500754985) (lf 3285391)) (node (node (lf 5972959257) (lf 1135019264605519902) (lf 5972959257) (lf 5972959257)) (node (lf 13490512069) (lf 1044959920468590648) (lf 13490512069) (lf 13490512069)) (lf 8523735087) (lf 113258757996574)) (node (node (lf 123156108083344) (lf 123153758814254) (lf 123156108083344) (lf 123156108083344)) (node (lf 1728659) (lf 8560027921910960783380) (lf 1728659) (lf 1728659)) (lf 13872496543863466164280) (lf 131948911951877))) (node (node (node (lf 581639) (lf 131950321844336) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 1117015861346893920) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 712735) (lf 3522869)) (node (node (lf 1187857) (lf 117656200593436) (lf 1187857) (lf 1187857)) (node (lf 1548473) (lf 1022407285701640218) (lf 1548473) (lf 1548473)) (lf 9150666052579047833768) (lf 3416479)) (node (node (lf 3959676955) (lf 1080987063388209182) (lf 3959676955) (lf 3959676955)) (node (lf 13893198019) (lf 1044959922616074328) (lf 13893198019) (lf 13893198019)) (lf 958563) (lf 94566925844524)) (node (node (lf 1026913085091496068) (lf 1080989262411497524) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1098997070428668052) (lf 120956346138646) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 1711436585662906428) (lf 126452763508794))) (node (node (node (lf 1646727) (lf 125351036698652) (lf 1646727) (lf 1646727)) (node (lf 1080961228892078224) (lf 1022405085738827788) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 123709823844512) (lf 3162439)) (node (node (lf 1450129) (lf 131949851967516) (lf 1450129) (lf 1450129)) (node (lf 14161600707) (lf 1022425977802244128) (lf 14161600707) (lf 14161600707)) (lf 1859755) (lf 8925855772)) (node (node (lf 18143888187405) (lf 136347898544158) (lf 18143888187405) (lf 18143888187405)) (node (lf 1695823) (lf 6051252709085342334988) (lf 1695823) (lf 1695823)) (lf 2056371) (lf 1116987273641295877)) (node (node (lf 3825541157) (lf 125352782102586) (lf 3825541157) (lf 3825541157)) (node (lf 1108003719927611542) (lf 90170691190816) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293449) (lf 1035940071326973957)))) (node (node (node (node (lf 548883) (lf 1035945571099918422) (lf 548883) (lf 548883)) (node (lf 11611234443) (lf 8412679181188222074958) (lf 11611234443) (lf 11611234443)) (node (lf 761883) (lf 127555160834096) (lf 761883) (lf 761883)) (lf 3293463)) (node (node (lf 10403045515) (lf 131948911902748) (lf 10403045515) (lf 10403045515)) (node (lf 1515577) (lf 1022425976594284558) (lf 1515577) (lf 1515577)) (lf 9003074083391570215076) (lf 3375461)) (node (node (lf 14429659287) (lf 113254932627486) (lf 14429659287) (lf 14429659287)) (node (lf 127008023109831) (lf 15235072038) (lf 127008023109831) (lf 127008023109831)) (lf 15906676909) (lf 138546786828293)) (node (node (lf 2080595983) (lf 8265069181109560524844) (lf 2080595983) (lf 2080595983)) (node (lf 16175079625) (lf 84671925010446) (lf 16175079625) (lf 16175079625)) (lf 8523800679) (lf 8925954100))) (node (node (node (lf 106501) (lf 1080989262411497477) (lf 106501) (lf 106501)) (node (lf 103915728511141) (lf 1026938371241181270) (lf 103915728511141) (lf 103915728511141)) (lf 138553499295948) (lf 3309863)) (node (node (lf 7527046280383705464964) (lf 1135019264605519900) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33539064504365) (lf 15234924564) (lf 33539064504365) (lf 33539064504365)) (lf 132506789404901) (lf 3457393)) (node (node (lf 12416393367) (lf 1026933971449659422) (lf 12416393367) (lf 12416393367)) (node (lf 1646789) (lf 1022438074309378108) (lf 1646789) (lf 1646789)) (lf 1974385) (lf 123151745007623)) (node (node (lf 11208532131) (lf 138546787074100) (lf 11208532131) (lf 11208532131)) (node (lf 14564352197) (lf 8117414150532183326740) (lf 14564352197) (lf 14564352197)) (lf 136905641107641) (lf 138546787024901))) (node (node (node (lf 1630343) (lf 136348368355448) (lf 1630343) (lf 1630343)) (node (lf 11142328842871013457958) (lf 1117018060370149476) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 8523538511) (lf 3277113)) (node (node (lf 2214731789) (lf 1117015860944044060) (lf 2214731789) (lf 2214731789)) (node (lf 1515681) (lf 1022425977399590938) (lf 1515681) (lf 1515681)) (lf 892971) (lf 3539325)) (node (node (lf 1269898) (lf 1035953265466703902) (lf 1269898) (lf 1269898)) (node (lf 42336231399437) (lf 16846127196) (lf 42336231399437) (lf 42336231399437)) (lf 974899) (lf 94561892663301)) (node (node (lf 10846892702916925472774) (lf 1117019159478976564) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973401671) (lf 87971265249306) (lf 5973401671) (lf 5973401671)) (lf 1139548161054703804) (lf 136348368306234))) (node (node (node (lf 1646725) (lf 138546786844700) (lf 1646725) (lf 1646725)) (node (lf 1466515) (lf 1022418279878557708) (lf 1466515) (lf 1466515)) (lf 1892579) (lf 3342663)) (node (node (lf 3422740499) (lf 963864884028997662) (lf 3422740499) (lf 3422740499)) (node (lf 11953832472922519257092) (lf 15235022880) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7584194661) (lf 9060122652)) (node (node (lf 51129505521677) (lf 94561892728876) (lf 51129505521677) (lf 51129505521677)) (node (lf 16040714439) (lf 87970325725196) (lf 16040714439) (lf 16040714439)) (lf 2007157) (lf 8925904942)) (node (node (lf 7046897705) (lf 136347898544186) (lf 7046897705) (lf 7046897705)) (node (lf 12691792317210438467608) (lf 103364830920736) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3244301) (lf 1117004865827602437)))) (node (node (node (node (lf 1335429) (lf 1117010364392734806) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 9298122896727891165262) (lf 26941055082509) (lf 26941055082509)) (node (lf 8389402717) (lf 120958627840056) (lf 8389402717) (lf 8389402717)) (lf 3473693)) (node (node (lf 13624369291) (lf 112155286732828) (lf 13624369291) (lf 13624369291)) (node (lf 11511308765289616048152) (lf 15234875406) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 131407277777095) (lf 3539301)) (node (node (lf 1677910037) (lf 131948912001054) (lf 1677910037) (lf 1677910037)) (node (lf 8486466157489772093574) (lf 1022438073504071728) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7584211047) (lf 94567060045854)) (node (node (lf 53328528777241) (lf 1026915281496997932) (lf 53328528777241) (lf 53328528777241)) (node (lf 1080977173958426768) (lf 103363622961166) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 16712130775) (lf 113258623778868))) (node (node (node (lf 1155205) (lf 1135032459349426276) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 9298276023513268551766) (lf 130304007577741) (lf 130304007577741)) (lf 794655) (lf 3506477)) (node (node (lf 43433863553039) (lf 1026933971449659420) (lf 43433863553039) (lf 43433863553039)) (node (lf 68723570860077) (lf 1022413882503069718) (lf 68723570860077) (lf 68723570860077)) (lf 136905372803301) (lf 3252619)) (node (node (lf 14563877013) (lf 1008923970718318622) (lf 14563877013) (lf 14563877013)) (node (lf 1908937) (lf 15235317828) (lf 1908937) (lf 1908937)) (lf 1657386792662138928) (lf 126452897726494)) (node (node (lf 55528894308389) (lf 1008918473160097844) (lf 55528894308389) (lf 55528894308389)) (node (lf 16443482329) (lf 120956211920916) (lf 16443482329) (lf 16443482329)) (lf 1121531563521802424) (lf 9060728884))) (node (node (node (lf 598033) (lf 94560953024540) (lf 598033) (lf 598033)) (node (lf 11216124826914795094032) (lf 1135033558391292006) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 6510321753) (lf 3473723)) (node (node (lf 10805715087) (lf 1080989262411497500) (lf 10805715087) (lf 10805715087)) (node (lf 12685025441) (lf 15234973722) (lf 12685025441) (lf 12685025441)) (lf 13355938164704931299370) (lf 3441023)) (node (node (lf 33537319477275) (lf 1080990361923141662) (lf 33537319477275) (lf 33537319477275)) (node (lf 12249124504285601153036) (lf 6493920523659648335884) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 13651122103079349665842) (lf 927836090164428844)) (node (node (lf 15503515811) (lf 131949851967540) (lf 15503515811) (lf 15503515811)) (node (lf 119311441748119) (lf 96767358402586) (lf 119311441748119) (lf 119311441748119)) (lf 3195139) (lf 8926511162))) (node (node (node (lf 1384601) (lf 927836086473162780) (lf 1384601) (lf 1384601)) (node (lf 33538661720085) (lf 1022438071088152588) (lf 33538661720085) (lf 33538661720085)) (lf 57731139018789) (lf 3490125)) (node (node (lf 12013707411) (lf 113254932529182) (lf 12013707411) (lf 12013707411)) (node (lf 13758963909) (lf 1022418281489170468) (lf 13758963909) (lf 13758963909)) (lf 8389501029) (lf 123154362794012)) (node (node (lf 51131384569877) (lf 1080958476085526572) (lf 51131384569877) (lf 51131384569877)) (node (lf 15101190349) (lf 7969840193544191967244) (lf 15101190349) (lf 15101190349)) (lf 8389566565) (lf 113258757996590)) (node (node (lf 15637749927) (lf 8412724216084984234060) (lf 15637749927) (lf 15637749927)) (node (lf 14564384969) (lf 101166076067876) (lf 14564384969) (lf 14564384969)) (lf 3244303) (lf 112159112544332)))) (node (node (node (node (lf 1204363) (lf 1026943869269082208) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 1026933973194670158) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8389369885) (lf 120958896275516) (lf 8389369885) (lf 8389369885)) (lf 3211553)) (node (node (lf 42334217805837) (lf 8456142876) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622825) (lf 1022407285298987028) (lf 16711622825) (lf 16711622825)) (lf 1908841) (lf 3359083)) (node (node (lf 2214797333) (lf 963882476215304222) (lf 2214797333) (lf 2214797333)) (node (lf 7047028807) (lf 16845766704) (lf 7047028807) (lf 7047028807)) (lf 8523735143) (lf 9060122654)) (node (node (lf 10625756950164884619280) (lf 1135001672554086444) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1728595) (lf 84672327663636) (lf 1728595) (lf 1728595)) (lf 2023639) (lf 123154362794036))) (node (node (node (lf 1105927) (lf 1117019160351539302) (lf 1105927) (lf 1105927)) (node (lf 130304812884109) (lf 1026943868799320160) (lf 130304812884109) (lf 130304812884109)) (lf 6510207007) (lf 3309873)) (node (node (lf 81605370723237347941498886) (lf 1026938369496236060) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 68723570810909) (lf 1044959918186889238) (lf 68723570810909) (lf 68723570810909)) (lf 9150666052579048063176) (lf 3187075)) (node (node (lf 1269787) (lf 1135024762163740702) (lf 1269787) (lf 1269787)) (node (lf 630859) (lf 1044959921408114758) (lf 630859) (lf 630859)) (lf 16175177905) (lf 138547391594526)) (node (node (lf 125905692565667) (lf 1008919572671742004) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832672917) (lf 6936696430122569564182) (lf 14832672917) (lf 14832672917)) (lf 2072827) (lf 117656804573242))) (node (node (node (lf 1106053) (lf 112155286552604) (lf 1106053) (lf 1106053)) (node (lf 16174686381) (lf 1022395190134030348) (lf 16174686381) (lf 16174686381)) (lf 15101305049) (lf 3547567)) (node (node (lf 11879456909) (lf 1117019159478976540) (lf 11879456909) (lf 11879456909)) (node (lf 4765294659) (lf 1022413883174158368) (lf 4765294659) (lf 4765294659)) (lf 1941675) (lf 9059942428)) (node (node (lf 51129237069845) (lf 1117024657037197342) (lf 51129237069845) (lf 51129237069845)) (node (lf 15906480325) (lf 5903651734897633214476) (lf 15906480325) (lf 15906480325)) (lf 2056439) (lf 1026915279751708677)) (node (node (lf 3288670247) (lf 112158642372666) (lf 3288670247) (lf 3288670247)) (node (lf 972895731106496662) (lf 8117414153830718210074) (lf 972895731106496662) (lf 972895731106496662)) (lf 3178761) (lf 1008918475643289676))) (node (node (node (lf 1138699) (lf 1116987273641295900) (lf 1138699) (lf 1138699)) (node (lf 12416606359) (lf 1022399588314824718) (lf 12416606359) (lf 12416606359)) (lf 107598678058756990325784612) (lf 3277145)) (node (node (lf 10182728842672787832836) (lf 8456093726) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1630279) (lf 15235055652) (lf 1630279) (lf 1630279)) (lf 8389500973) (lf 126450682527749)) (node (node (lf 85837127663781805736230924) (lf 1135001672419328044) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16174932169) (lf 118756651761676) (lf 16174932169) (lf 16174932169)) (lf 16712114405) (lf 125353251864622)) (node (node (lf 12416589993) (lf 8855464088253328293964) (lf 12416589993) (lf 12416589993)) (node (lf 123709622509721) (lf 96768163708966) (lf 123709622509721) (lf 123709622509721)) (lf 3227925) (lf 1026933973664432206))))))
set_option maxRecDepth 524288 in
private def p18936 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c46284b9380723112412c039188d19de0448c4283b301340ec4315809e0c5218cc04f06310c4e02783128623013c1884317809e0c5a0e2c03b038902c601b80b0815b00dc05642e988e20ba2083c039020d1276237849c8227012c08940c580920312060c0490181030e02480c2815f00dc05740b3806e02ca244c46d09111236236848c893711bc24d449988de12620e1c03b0385072e01d81ca838f00ec0e341c98076072217ec03d05f9122e236848a891f11b424745d38b7e174a2e6c5bf0b990eae0268676843300f46274215843208545b840938182024404984ea87530ea41d5802a9003139c272809918e51f1e2ad85610b651e7627d81b9043d1dee02783de8e7f11cc27381c704891cd608787348b7b165c2c083f90b6d16ee2dd85590b791cd620083de8da7006c00e814a8d47082c329405f8e7e017c243c03700760ab41a68c9b0f1e0af43a8434d84be092a02fc03d090e0d3427f805f0ede1e8c3c782070aee1ed4329c5270da1017e01e848700be1dfc3e28c2b0ca61b4c3618c3280bf16642bc84ff0372017c3b8826b04120a8c32986d30b02336a31dc039007a334202fc1b9002601a402f80c1053a005c01d806d0c762fe40ec82c918c518ee01d8b9319aa0b245f9824d17e917762ee8652869b00f4243834d0c761dbc3d1878f09ee15dc105871d0dda11040a0879d054e0e2432987930da61a8a31dc63b0af200f424387470ea21d8461584f718ed18ee2bc803d090e00dc01d825f048a318c10284e70c761dfc38c86e70ee213dc220826b05461dec32983890da61dcc351c6c3084a172a31dc599007a121c351863b0f891a8e293846909ee31ac3e387351856110432b88250d620e241c086a30fd230dc4004c6b89ee15e4635434d8f6a00f424388390eda097c6618c63093e0d344214cdb88d21a3c320847b04f6127c14785b499b315dc27b85c48cb711bc32d4cd78c8a18d6358863499ab00e401d8cd397f22ec413a8c1099a310141e14c2b841630aa32dc4b30b2a330231dc527007a121c105826b0546195c32d86b10cbe18ec36d8c75105612cc6608ccf98c60734128824e999b2e945b7815b179d31fe0dc8bf898c712cc294854296d706e45fa46d18b8a318c3684b618a462dac0ad8bc88a47054c0b38b60869b13dc2348579006e00f43eb85230f12082c13582a30676194c369868f0d8611e42e58413069a0d943fb4c7798fe194a635cc770b89148e3eb8789041609ac151852318d5332e13d86958d2a1ac432246338d261af4319473f8e7e11344294cc983722be2663c1dd161932c6658805c998b017465880a4998700dc01d854309c60912660c529093532fe14e85990b69121e236857f096e121a3abc4490ead32f61fc83dc99771ac434a47df886a1f7a65cc51f0929178e35b85e300b932de34986bd0d9104be097807c994b19e4303c6bf0c0d038e09c80e28c170674652860a996b19ec2fec6c10bf932ce4bd82b3130132c665085e0995f18840d04cad824a193a655c3d506d21fea654c0e9021528362f68431086610d450c45ed8bda28742218a2a8bdb11142248a0c81f303e42f64391872201f2359c6bd0d66155a653c61d0be71afc2f9467d8cfa329635b8620992311146484ca3853a16da650c6c10bd9327e09d80e381c601f264ec04b009a0a3264dc2b705661d2a64cc0e500f920862228449141d207e40f882100f9325e1f985e580ba179433f426184c201f241dc839107601f264ac0db00f9324e09e807c829f0fe41f0414d829e007c0a64c918892285a647c26504c601f21e5c209056e0a9a1e1c3c30aba0f2a633c5bf18cd32360a2841d1881322e32f865a8d3b1ac434e4c6b89ae31ac32b46d18da2194c2a7c5d50a9e0a8a644c3990d85321e18084948b9f14142e74c85866601f2641c5e500b9193631086b70c9932060fe84c68ca31a2c3284c7d87ea31f22eec5dd0c611b1635184d68bb7176c3624c7f8bba1b0c2e24c7d87460f82341c6d30d0531ee2c283c487cb0e941d3802a87bf0f942b183de868f0d241a3802a98f3170c63bcc6d18eb163c28f85d48d3f11bc296830f0b36127233bc46f08e6076231bc5dd0d3e135a1a2c6770d1a18da1a1c345068600aa34dc69b0dad31ce2388473005519d6358867498e310ac28885d298df1b1436386aa98db318c368469b8d7a1a6a350c6a109ad31ae35886a298d3097c1214c67885216142e64c658d06318e36986c298c31ac431d4c5f8b320a742dc464f852a017432785e58d4e179262ec2e10625316e01d81f1035e071a62cc5fd01f31b0430f40f781f203dc2b64c578b3e044a62ac03904de041a629c039026a01f2628c1af0389313e236847105f9313628685070985312e296834109d5312602681f500f9311e07a8106988b03d409a8106988708e4055c0370155189636086248ccf1afc3334387870e01f2620c2a905431554208429f853e0a8403e4c3f866e01f261ec6330ce630b426a835887331b4c3294393872601d41cc4c2d8a0230b2613c4690af613ec6134c3b8b7e144c2c282c30b9d30e62368486986f0cf426b45d18b7e174261ac46d05f6123a619c57909fe0af42e24c318b0216da617c6d50cab1b1c32a4c2d813e088a615c26b054530a62df85ce984f06e424046a18d8e1a82260c6d30da112fe25f807b0981) (ReplayFast.packedGroup 6 0xe643204acb95962b1c13a8a9a95cb11dc5724da98232042a35ec0d30d79369e0238043157136962b0856907c123765a88b490b462ca246bc46d08de237425188d69b470aa426a84109b4311b423981fd038d086636382188d4f01a403980e101ce1a9a377c6ed0dde01f2374c6e70dd201f26cfc35d1b1b0cbc17e4c9d8ac215ac64e48e38072363246fc46d08de236447184a111bd367619780e106c20e726cdc36107813666236846f00ce01942614d8f96962bb40ac816b1b1e2b5455680631049365e6cb8a7702ce2aaa6cbc16b02de2982466c8cb094223326c7cb4b02b2363a6a4c0e11a91067e2f1819e9b2b097435f4d9381c20e520fdc1fb038d353608f81e31a9936465708adb04ea2a726c7cad5169605ac0b78aad14f2363607a808918e5362e236846f1b1301e403b84c29b0f14642c585d493c3111421a89e08bcb17941f74d858cbe19fa6c1c0f3020d198e331867e833f18840cf4d81835e070a363c5850d8d35fe09981069873123c0fe8c389afb04dc4124d5f8ae6357a6bdc0d719bd35e629f853b09d531962c285ce8b2711ac2c946b998ca10422d2c5c30d7216926bbc4950b4a0bfc1f483dc9aeb1b2c34085309ae70c3c2cd83dc90b3113442c4caf8bc632ba625c46f189535c617584789adf16043634c358b0e30d231ecca10c7935b621685d29ad7175426882a29ad3169c33786ac9acf14146334d658c6e18c26b1c1fd039535861e083c30ac60e9c448ccd10b6d2216448888b0af622122d9c563074a16cc6adc33305f922466ad88910a16358463388889ac310d44494d5d84120a8a2e8c5850ba134b66ae86d88cd719ac35546d79a5a1b5a6afc4a908f1357634085329ab715e44424d598af20acc2e24d5785f60f221c9c393073a036c1ba4d5588ca069a0ddc2750375354e04380d50181354609883d90225353e07481008907143c244435f89060d7c17e4d4d819e00bc02180e90bbe17f40db40a582ce029229cc337073a14f429c84ea836f059c07f405b81d6054c07f40598bd217f402d805901fe040c00781b705e1352e31f86109a930d8c1ce4d478ab2158c1e24d4582761032518c4a11461350e18f85e28aaf1a742ab4d4181d203fa69fc0ff1a3a1a4a0d9c1b3038d34f6142827f0ad934ee04480ac8beb020405e80a1194217d269cc081017d34de04380d50185153e26083990a9d34d62b58561051934ce2ea8d31985e0a8a697c1f9038d22a620d841f1151321601e8c84956b01140218ab49a5b19bc2d34d2b810a02f2694c59d09392c2659d8b0909262d1a34dc58f18ea1a6c34846b5864e1ad2693c1a90375349611881c49a4707ac35e4d21813e05fa68fc0dd016534762fe86089a37023c0a54d1981aa02ca2f8c5f10c01345e19f83589a2b320c33f83f08b9313f42e44d1381f6044a0dac1b505d6123a688c5131a1f0b0c6144d0d8a5a166c18784989a1706e42bd847a9a130acc6154d018b323402683c29d0afa16da682c4cf0b91340e14e85bc9a0316046514cff868e13aa67ec2b911cd33ee043802a99c715e46714cf9893e126a67bc2bf13d715e42e349d599ee275415889ea99ef0afc15c89ac99eb01cc03b81a699e70e8c1e24cf182820a9211dc23b09d533be287848e99db08241534ceb89ee15dc2e14c6b8c3205ea258c4b118d531b663685c499d306cc0e14ca9885632a2673c3a30781339617e83c0988f03ec6234ce3857e172a32ec2ef0cba0172670c50b0b06173217cc50d05f230e266fc08f018133762be86bf067216da66dc581081216da35cc5db0d71335610184c299a304d40834c6b8a1a31aa662c46d05f60f1c661c0f7020d095e2f0862f04ad330630385d89973109c17d83a307ea161c1e04ca98a221732646c08f0185321e13582aa98f3108463bc4fd0b8531c6286858718d70bec61c4c578416315a62ec50b18cd315e15c85cb18a33224153473f81b60312363c511085a1732362c0e5034d1b060fc81ca8d7f15f42da425d8402130a12dc25d04b601f235ec5e10c5e096235dc4f718f11ade10582aa8d6b0b8418a46b18af6336a357c02f1989024e02480928d4f11b439f46a5867e32322c9c593190d148e0b485228d27010c654469188d632e21a6c5090699038e0ff80e28d1b02240a4447988d211e224ac46b092906f601981bc837700cc0dd42ef806a0bba178c03505e1028e01780a2814300bc05040a5805e0292086c0430219042e021810a8213010c08441018062040205dc041017502fe02080be817b010405e41d1808a07420e9c04503a5073e02281ce820700c408140ff806203fa182c04706090c1e02383068607011c1814309808e0c22335c6c70d21198e35386628c4f1a9c31345f18d4e17c22fcc6a70bf1197e353866a8c5b1adc31645ff8d6e17fa323c65f0c8d18e632f86388c37197c30d46198d1a1862345c6b10d891a0635886ae8cdf1af435d46438d7a190a332c6bd0d25197632e86648cc31974340463f8cba19ba317c68b0c7d18a6345862e8baf1b042eb45e98d8219822f3c6bf0c51155e35a855689af1a9426b405d8bd201722f0c5e700b9177e2f0805c8bb3177c02e40118bb200422ebc5d7002111ee234847a88ff11a423f447d88d211f2240c4690901313e2378cc08b9f16fc2e74c478096315a622c04f18b930de2df8c7097e7)) (q (ReplayFast.packedGroup 6 0x31b2732c20b1cc1398e28485429cc30a8c64485ca895f14a42574e5f8a26174a715c4a91c5536f61bc8dbc9cbb13c42e14e5b83fe314a72cc2171705395e09c81a69cab00f401b83649ca700940a444af8a0612ba713c33d1c4d394625284949c9f11bc25f8b508c6713bc1298d0b0c661e726f1c0891bc53936135827c8d2b06e4685869504f91906135820903720aa4320827c994b32940be4e4b84d6162c699c527041634ca724c2a90d1f0e643474e238caa3572257c4af0a850bd671182f505d1194e15b820909fe194a723c445126d314662885c69c8b149c2ea4c4f8b3a313a496c92d089a112c50e4e43972e062c5f7492d929a11244964e41972e06445e24dbd80de00f401b80691b792d7e0b98b5e9c7f00f401d848e9c7b171c323c6470d9d38ee2bf8e189c7332c46f844998b2a126224ec04d009e127271bc4fd067e0d5a71acca7033938ce0be827d0c861852718c58d092938be23585210d15135620884d5054d38b628d85309b471a0c1cc8da29c57357c335c66b0a6133e66308681049e14cc0e68cf89c5313742748248848300ec01b82408443027c28082209c4f14043454e25867e104206fc0df0165388e027830d005538862528a4a9c3f28842218a349acb027c6b24e1d89ea088270cc48f1872070a26bc33f09ae1a2c64586870d49384604480b09c1b127c299438787160e1a36bc6d71b0d34b628c84ef1b0e12a469644d18d86134470c4ccf999e196a150c52704161a2c32b868705420aaa6b2c253040e35941104d699ad214ca636cc6d0ba90e461c783909b7735646448d0899e309ac1588cf09abb09ac1578d5c800b047c0024cc58b0e3312177c32105dd36e608f8db889370c6c24d45e183c61782000c047000116ce08f8dba875f0ebc2d94e09864a3822305c0ed0c15375622c8dd49c0f047470843f3864a0fca702c1211c0d198e025866281470344051430586460c120dbc11f036d17d606485f48377079c0dd48a9882e22a26f3c1fd1bcd37460fe8e0c86bf0cdc1af432d865a38123a2c12b0e89349e1998dd083bb077469346a789b61a9a6afc4ef1abd164e29085929a73032469c4d2583f23492258c57f09611a4e08b86928d23163c3484e1b83e607626e4c0871b9135b62888d6c988b0c9c6224bf380762fca70cc3990545132e26584cf1a65385e25b857f197d324e0ff8c92815f0bf401180ae9c2b03840594e138b0e12326f3c3331bcd38461e980ed021936166c283ee9c1f010c08e85e2891315fc2444e0d890a071a705c0eb0246057c07f4e0983de04a609485e287e704a42d183f29bef037c6fb4e0784ea040a07cc0f9034130fe07083631a7502ee0c180ba812f080461f4095812e02542754e05892e0dbc1894e0381b60e5264cc52b0682141c275435389fa0cfc20d83528cc704b464c42ef8cc60bba700c0d9012537fe2be8ca89bfb11c423785690ac20f746fdc3290625286650c8941088624d250cc4470896286206bc0d7191937e615882a49bef02240554df589e235626f9c20f0131350608b8d40811b0c4404683149be302046f84c358a1a30d26f8c0c9014108ae11584ea9bdf0ca41b883109bdb320c311819c95e70384579453d8a7a1322149c38d05f9092e13a82928483090426f824a9bd704346f4cd4b060d371e09d8dc69bcf121426246638cc60fba6f2c32d0629378e06e80ac9bc30d841ca4083810602826eac11f03123752305c1190302182c0854ddf840601f26eec0811893032405e464d8336193414a413d827a31226edc287051615b26ecc32b0621375e30f81a09bab03a46dd40d5810e0354056474581e6044a3a1c7450e8601f26e9c0471a85197600a801d00f90b8e17182fc8937011c16f865c811b14b424d405b823e016a045c08b011a13aa002c0310342187c31085fd0bc6001407f4dd1890a0bf26c0c1f11b0128ce0188a32860b0b7c24983048ba310a42e84dcf8262344a6e6c8611b9711244384dc981aa02aa6e3c03701ba01f21b6c36d06e613aa6e2c31b05be0c0c6e1c2ef0bd219a2051c217014519f60ce867d07dd1786022831f09261784314c62903a532d609180ff196a0fba149c1e7052506f60ee81a9037937061d183f90b020f1a6dfc11701d206340af8d3e8003197c64180010605067e069819e9b7b0e6c1ca850706c936ee0b58db9833a316407f4c3f81ce30fa5a9c0350642320a05dc0850175148e2918b5302ae2d626dbc3d3157d029606780a49a5f116c5a348cd811e31ca464c8cd11912c866db8af7164209dc5524d0f8a26156c6874cc78ad2156c17583c6940f045c07481089393128450349c788da11bc4e2c9c5139212944e348cf919e331c57e4a339906180407f4a31807600dc1244a2d88da11cc69749d388da11bc5198a311459273e4e989ce9b6f36dc5538271153d36de139827515f12bce1b180ac919f07a40f18af29197232c4674db5803601840564db3808a01045444b0196022c640ef8b0c960307b40f18b009b6318340854daf91ae2d426d6c24d1529235e236846f11ad36ae23185cc994b186432c48df821632941f748d791be235c25284a911a9274e25089d29b0703246414c5b8256360a520c47318b6071c03b8d831a6907ee236847303f5232e236846f1196128c4644a3d947a28ec2548a40947b128c2528a3c8c83) (ReplayFast.packedGroup 6 0x13842a14319851e169c039846d08de094432482d304be3a9418c8997057a2cca18cc6ad0946245418c89988d5b26744f78319857a0c62324c49f196d169e2ad849f08da29442378a57094632fc52e430188de11cc70d8d3482272b9456d40738ab6044c039849f197e266a039cb510602317c039811314a636842d38c5b1641179e1578af88b4f11bc23684bf055a0b2c2b08da118b636444f4846d0986343c2d385e7032a28fc4d386331329179e44188db0c66224a2d3c8ff12aa18cc47a44c392d223ac0ca8a4886030c04237846d097e01cc08984db0ab6276c6878d0712f626c466e8c290b9a082415683b90596243444f89a11d32094c32b8aa315be18d40b38e1c8603156c65f8e4e852b29440dc899e80e701cc62f8cd714a628d42b0855b0b6e27a41fc88d313ca25346e7814115ad01ce7108cd7093e28d42d08c5f022613c4236846f08aa01cc19c8cdb1652130c58781db03fa33d457f8aef060206a409282ad052a336432486cb0bce1a0473881d280e7044c7108cd700e6362c24f86ad09e211bc75588e10a2e169c2984eab89e2108c67586cb0d02115423781a715d20654738895c9c43335c0398d8b08da236c7108a3f12aa069c0ca8aee9c4328d462f856113d1335e51a8cb78ab632fa51aca350225317e089829d146b266c72746ad87d228d435683e90ac2156c2db8c5e88f332dc23c4c5f88de11b425f83e9146a2d42529c0751a6928d6089855b093e317c4cd46ad853a393a2d3c6ab0bb61ab433285690ab615dc67584790826169a13dc26b056609ea510caff163a085c53d49a995fe2ca413a8aae80eb07dc1d5407388da11bc03a80730985266e237899b0952128452a499b88da11bc7108a4e845f11b4239822f0d1307e40e2431984d615ec10481b90f3a335c13d42cd86620f120dbc007036d044e2368a4d08de294c27384db08e6266c08989ed059a0b6c14c8689038e0c62166c9a908da29342378a530ac2156c1668eaa8d130a3c14e895f13ae15cc25182af04d61a224d4c46f08da12fc4cd8113053a0c06237846d097e15842ad82db0b6e0ce412e411388de294c2b084e109ca15ac23684710ab63ab425f8d8b053a26a44b18cdb0b6e0a3419c84c300e63ac40898111146a379418083751441044e4b184e109ca044c6a883fd06ea291421f8a209d63258c060801f02260ff4757c43714893ab61638eac919b03ec4664ead88da29342378a530ac2156c755c5b512be33f62518b5093370b2c4cd4cdb8ac211b4237855b097e07dc2db83390985266e0c98eab19fa27b44af8ead13361584273846d09b611bc6d0824319b609724cdc49f08da2934239899b1cbe13ec4eb857b164209ac15780fd0d293ab60c98eab19fa257c2b0855b0b6933f64f6846d149a11bc52984db0ab6168425184bf166230a467e8a5a9d5711b4526846f14a6139c26d829d097e257c0fd89d709462bf457681b905aa0b6418cc24313350c06237847106ce02e41808319151d36b66d68b0c9d530cd41cd4633840e18ca753c3370da13a964ec89cb09462742751cea3179e058c5b74ea382b205bc5b24ea187460f8a64ac3351929396653d8aaf02ce2bba5f3c039006e00ec5d48b7102ce2f9a402c44910092ff601b803b17fa39646064e5589fa15c42528d7518ed365625d84bd00f916962b885a499bb0a742cc8cdd1b291266259849894530afc74d4647857e33dc323827c944b012c02783e684db167c136856c89d328945158a29144e13dc28c8e2a811702b405985090115137e27484df1ca93a7e21a843712cd08ce15a809f046633b235ec1eb0d7930b61358c2c99db0ad4676495f94b211344af45458a4e151274ec41b18ed329665282a89a630ca418a4a4784d615e47304949948e11344a4435b84160a9a1aac35b099a0d52368c46f08da13122a2c6d10a8a152c69845458baa15143684e9b89e217126b5c26b1ad5399e20d85ca9cbf07f40e24c89884a13f46714089811200aa268c2c31cbd132e2658e6709a217121e5c2b70796322466c4e99840e050415a82a69d2f05041544d778b1a35da74acc0708ee2fd2749c2ff0d23128c3484e91855a3362747c4a90a613a3611180d1043d24c62248930986319d430b49598942256224ac69d092916962c684f1094a16924f4c4051861169e17583c084af095c0f581ed0b4d245648a89e89bbf0cdc6ef4915889a2452745c5990b713a2616185ce9d0f0fe4683414f8746053a729c0211ca537de11a8df69d0b15f42e64e83866200f402480d919253a060998824987b027c2808c3c9cff007c73ec071020d39ee19083529a2f107468b43a587860e9417e4e7981d228ca73bc33f0d15393e2368e4e9b7b0e246de4d0b89f6342a683c5991a0d332e19f841506ad1a2627d8d0b0372332a342c2b1056a25ea1cac3350729134e34286890d66322c26982a89ceb142c71f4e73895238b2738c5170a6139be4ad84a512c131ae2cd8c6a996f32dc2e14e2785c20bf2279c4f30a6937e628c85308c7b149471342558c7a095249ccd0d127133fe2958cfe91bf047446f4c2d828a37e2201c3c50792100c17e41af835e37420dac1b5185939b61f0859b188939ae1d183f51ae538960a2841d1c4931ae18783e6846731ac32c4225844a08cc2754e6982c22dba17ac3a906860bd40154e678996))) (q (q (ReplayFast.packedGroup 6 0x11cc5508a9903b207d408d8aa498d3317c144c2891541317e54085610ad20eec1ee4c57822e39e2570c26114f52a76238846d06660bf42e780e504ba01de03b81a684bb1584236846f0ab60e2423284bf19aa16da094c46d08de097205fc31d025101d6236846f08e20cbc13082fd14ce0d2c0178081019202842f785eb0be602fc54e807515ba093456f825d8a82097254ec5ff00822bb418f8c5715d20eec54e8d4115660a04570812103de178a62bc31f0082382457081fb15b607a4707828115652cc62b0856907ba2a04565ca9f116529565a283d315790b362b4846d08e2156c16682fc80ef11b4238807900ee01c409d82f705f919761308b3685ef15a42ad82f7078a04cc32e810684c311b4238832f04c128365068acb14a92be659e83d515792b2e2b4855b15960f14572c46514a12b2e2e78b3688f315dc27b8478953f2a7c1e783d115712a7e59d83d515752a060968d1294ab283459b8a9d08da11c419785cf05fa2bac1b0817514cd29460728a178276069a506cb37077e2d3459b83bb08da11bc238832f05fa28341bb8389188a37f45288ae915ce0da41e78a0f1422284c20f84ef0a2e285c7158dff142929466fe84db0ab636ac039841f192128361dd8a511419294e09986c494a30eec05a856109c213942b4846f06ea1ad462d83e0941b37f45064a4b8ac215a4025804f07c528f60248cfa93f304dc19a840c915f11b42378a3c915303cc6394415915222bc20a48d189b6292a457c419083a27e220ac8a911a210544574a4f86c63852525c55b0b9929262b4855b0781268602489a0946b11bc2388d30945f33d41d5408988e611c401b8088849704841254a1f83da374a4f7c2030b623a9a4f3c04503c6177a4e5c0cb01a62a2a131c4e109b6098c03a8542934f07dc75349a3894612844af49a1807211cc238808f01ea00aa4cec4f109ee29324cdc147028a21c230ec61d033526664c089db13620ae444f498193020afc15889f0930323ac15988a692db10143e3484f98b631f22d3c5a715cd210e1b38c448cb30c7c18e8b468b9f11b42388d9e8b4f2b742498aec86332d4458784931681044e5a88b3708ee2bfa05cc11315d901ce2ad80730172173c421831900e602e42ad85cf1086294c62d82c909b6173420982ad08e6343c23681c90596213c4bd89a11362227c4868e990282196430c896d138606542d3817a92db02e46b38072909f01cc05c855b0b9e0b2c4218a5318b611cc687846d039236444c0884f13ce236c4b68954930301cc05c855b0b9e210c5298c5b08e6343c23681c91106260447a896d82820534565484f80e602e42ad85cf1086127c15684731a1e11b40e484fb0d4e06e468588a713462a7c34b820702ce18e631c82229087138426d82c90a851ab61328cac8d4f342c3478d5c898b0ce4262468984063a9a262c2010da10a5623684730d1102e605c82950633080c14e8ea6852b02e4039829509c2136c1698542852b02e418c807308da2cc40fd8afd0d4e131414a89da898b131465946a789ce136c63444c5857a0adc4d8440388da11bc10183330989090e5338adf042e2b6a0f9c1f3075502e605c82d1017201cc270856908da136c238855b0a8603945298c5b025a069c23184028173090c05c82130589130e58884c315ed179e2b4855b1c2a0d8c6cd44c3842e29ba132c1e703d62bd2131c46f08e6098a05cc243063202e44ed826512f50f2e333830284cb01cc12f89b108da272c2bb84f7113e0ab403985690ab6213c4d0890d14a6082c0a08c5b054e315c32b8413197635c41e440b98d5a01cc27384db04ca27c44cf825f048a23ac4278a5318b636444d5896909861a9c0a08381071234dc5118d3b01722a02131c26303b10996356807304ca097c42783cb1346224c0398a5318b6364447f819519e2269c64583890d9e32244d243cb89ce136c356807304be091404d8037063211b41e589e7114e13dc2f3841306c6338c4ef86cb0cea38da2f3c46d114e01cc2b484710ab6363c5298c5b1b2224740ca89e508070e2420143cb89ce136c356807304be091401b8c9d063211b4237847308e2342432b8c8b0d3a1b3c1e58a4b11b632245018363014e0de46c7802b143e294c0888593145d0f2e748824284cb0b14121c6ad193a0c64039856908da156c121830104c6097c13283cb132e267c3b6897b12da260427b8b2104160acc0958a471662323c2098c8506720f021e5c0730486097c35685e713b626c415b8b328487139c356846d09b6090c42185e713b6272c4d8890d0796050444f45e788da26644f882950bcd26662368c33057a1b0c57c8399037235744f34843932e267c4bd896d130213dc6dd46ad80e611b423986ad00e6138426d8da10a8519262b0855b0b6d0c662ad849f197e0c622d3c4e709b6026c1228adf15b6364410b897a84c30d8417e41c588da11cc01d81f904c2071218ac46f08e20f6418a4319893e01cc27084db0a8611b42d38a4f10720c6424f899900e5169e18c849f00e611bc42186490b4e29544ccc99911b91ab60fc825f0389169e32485a7094601cc236846f08e6098c12f81c50d5a0b244f782b719923a924ccc3010262327419a8c8e909f138426d85429087210c251884e8d5b26742518998852700f42368471065e0a4c14f43198632192624f84db00e6) (ReplayFast.packedGroup 6 0x1d45a481270cba11bc0ec847f005e07d405a82890012073c65841f580ea19742368471166e0cbc17e8b49017600f40ff81d908fe00bc0e381270cb20eac0fa85e30bde00220ffc0bb0096007464e81ff03f60972004c0bb00ea2d24093846d08e22cdc19782fd0696197401e846f03b211fc00480a10d6a01fc6d2811118e5071e2368473038d002601780a11be2002454a8a890bc22a3a0fac0bb00ea2d24093846d08e22cdc19782fd0696197401e84730092036c0ec847f019e08640e3c1db038e233a0ecc5610ab613a20d5c0bb00ea2d24093846d08e22cdc19782fd0696156c32e803d0ac211bc06981f50356012406d80b50cb207641d5821908fe13a614f85b8843300bc2f185ef014201fc06041d9817611bc59b81ab016a19642b4855b065e0f144d081f500ea034c5a4812708da11c417e834b0cba076423f8219008e1bf4380870d09462cfa10cc02f08da1abc2f18213042e17bc5f98083158d06ae59b832f017607d403a80d31692049c236847105fa0d2c32e81ab0512076423f81cf043111fe53c8a770557117446b8389119507662b0855b03b216e2146c46d08de0de41bb88c8851311b4238832f05fa11bc02380410dfa1c045478a95094231141bc8706839f0c940e78a94843300bc23685e30d5e17bc10982171be22fcc54341f583da07940f58afd03f62c9a0e7c46d08e22cdc19782fd069601d42378659188a0d9c0fa41ab80ea034c12880bb1692049c2368471166e0cbc17e834b0cba2c046d981ab005e073c5868a89064a38e20e7c0750cba11b42388b37065e0bf45a480bb035600bc6d982511602034c093834b039e2a54549832508ba32ba0e7c02f08de37c412685ef0bd6178c2f98659108634e20d5c46d08de29e453b8a5f14d61174126888b111a22242508389111d02ee03a8b49024e15a42ad8b37065e0f1432e8129100206b40e780bb14d6297c53b8a6d049a117410c814d14c902ee59b832f025201d4093846d08e20bf41a580bb162e06ac54541df831606720e7c1ad0ad2156c1e285610ad611bc02480b505120a341ee8744835b013427440bb80ea049c2368471166e0cbc17e834b01762c2c54481ab88ba03e46f840bb966e0cbc24f846d08e20bf41a5807503be19246f8824d0bde17ac4458887110a18b42f981cf017606a40d581ad05561a3c23f464988da11c459b832f05fa01d42b0856b15261174324828918b60a32324cd9907121bda274c9a7051219220fac18b0be90766237847303ea0762201c40315a6054c555440382b205ac54d43e3809622a2149c57b0d290a26199846d08de3354149840284bb01d4065846f166e369435a86590c46369c130828904ba29e453a8a7714c629cc534845d07a607a42f2425d966e09841448075019611b4238832f05fa0d2c6f885ef04ba178a0ffc46f166e0cbc6d286b50cb2369c236847105fa0d2c2b4855b078a098403a803d08e607ec14483e30092036c4d0802b18a601fc0ed81ff09d2200606980cf14d913a631184e90bbe328405087c794ea117453b46598cb22cec1928b3e8c47049c08c8aba89d3320c2ef8623194206740508a63030229921f1c2891b4e2a545488a93150e297c53f8a8f064a049c22e81e9019e0f4c2f243ab808e011458342f794aa2cf2144c033005e29a212ec1db0756233a10cc1831c6a02ea101cb471b6e2cfa0f8cabf063e2ae20b1c46f138e07c44d184a9139901de07688de80eb01d403b8aee817f080c6294077966e15a403b80bf0ab6173c1e28261152e26845a68a7b02c62b5a03bcae500ed02d61b88c4480ef2cdc03b80b508e211b42ad85cf06660bf4094826101ca158427384db08de08642db84bf1bce0de41228a2110ed0866236847106660bf410182f683e311bc4e789c6818b22bc4a440b58f8e2cdc03b856908da11bc238855b065e173c17e83c5016a0ddc6228dfd0e8a2a7c5078a1119fa285205acb37065e03942b08569016a0e6c54b837107ba11bc59b86b5065e15a42ad85cf078a08643e38745169a2a7c0628949082e28da062cb37065e086423684e908ae2d2205ac32f0ad2156c2e783c5026600f427084db0a862a5c0248c8e80ef2a5c0728367018901d659b8a0d00ea01dc59b80b50ad2173c2ad83c5017f039423280be816b2cdc130846f06ce311405a803d03e2012c0798c5f100107c659b83bb08de0d9c62285690ac20f8c2368471065e0bf426d855b153e07c46d5838904ba25b40398525051122de18c880e851322fc46288c1118613dc71541f1953e15a42b083e3086622f203bc46f06ce31141b48ae680eb283459b807500ee11b42388ae7064e0bf41a5826114ce17d40c7814d158501de59b846d08de11c419785cf01ca0bf40f8807706ee0e2412e88b9116e25b44d18b3e83e311b4238832f05fa11bc622837701ca02fe2e7807680eb283459b8075153a02fc1688b1c817f2b842368471065e0bf41a58df10bd617cc69c85ef0bfe3284064802f008202d42378473049a0a246d681d903ea07c40ed8b2715fa02fc7028b4707762ab2144c0e50b9e0bfc2b4855b063e07b42ef828901fa0f1423280768513098401e8b311596012c40080f305112b2e64283bb065e3694236847105fa03942e7807706ee2b2a598c46d08e20cbc17e80e50b9e31a464283bb00ee0ddc5984c8588de)) (q (ReplayFast.packedGroup 6 0x27ca0dbc00305d6139426d836508c62bba0d5c45501a200240298057000606ac56f8ae700ea07cc16f83d30b4e361418341ab80060bac2b4855b0343118c1e0419780060bac524413d87a203b40c688de825304cc0d34083998e000a03fc2d90601002602b8003019e032c004808314be01d40f98a7914d602ec53982df092601fc531812914ca03b40c0813d060e352c6d4413d81760f545394129800602ec53982df134229840c483d51bd21a4a03fc0cf0106002403a8a790196297c0f98a6b017629cc24981290092233403f4129800611b4237803b025220aa03fc083019e00240658a5f03e629ac03a8a79017629cc2498049000615842b4846d08de299403f803902561d141ee8c95030a07e44a7812988ee29a203fc0cf0106299400480cb14be031c094822f0182020c06780090196297c0f98a6b14d206a4001807514f2298407580bb14e6124c16f805100ae00d403f80110c7e0c142218306825329945308153050228b4590818510b5020e0658083152d03e6649830081770dc405240b58ad20f22052c46f08e237ea041c087018e030203ac337025100fe16f83028013034c4e58801010e00245798b168013034c40089cb0092104c00182eb0ad2156c1e488e3081e2b22001c003166e00241da8b4c800701d422c8002800f07b40f781e9032e2c42001c075036e047c0188003166e00241da83bb059a0d2c13088011b2e00fc04180a50c3e18840038a6d143e29ca052c075166e00241dd83b504c2365c0018801036e047c0d04083807e2cdc00483b507760b342378c450d6a0de41bb83f9018900fe03a8b3700120eec1da82611b2e000c40081b7023e020c01f8dd700ea2cdc00483bb076a365c0018801036e047c166834b0bfa001c0818a6f04ea3684534403f80ea2cdc00483bb076a09846cb8003100206dc08f82cd069600fa041c075166e00241dd83b504c2365c0018801036e047c166834b13de00fe53c8dd7000f32842fe80ba80072cdc00483bb066200f4073812900062ab40038aa9007e07bc0f18aa5027a2a82003c65d166e00241dd800314c20ed416681ab069601d42378c45016a001c1b38a7d030e17d201fc07500062cdc00483bb007e2a94092865d14c2033c017833102522ab404181ab008e0c7c657403f80ea197459b80090776000c53080cf005e0cc41da82cd02522ab407381ab069600f47418c9314fa012c01f804f1be22a6455485ef0232350a001c083166e002419883b507760b3432e812900ea11bc00180cf019629e452f80b503e63a0c5398a6b145a29bc2498a6904ea27041c4840502c5000e0d5800300ea047c04180f8800f020c59b800906620ed41dd82cd025211bc62286b5062a0de41bb83f9018a2afa001c083166e00241da83bb059a19740d5846f03ea07640018a73051a3112001c1f503b2029403a811f039e2cdc0048331076a0eec166812903560d2c01e81c71be2028403f8003000e28cc6ea81f100960c5463980fb159d07c623781f1016a29fa0fac1cf166e002419883b507760b3432e812903560d2c03a803d14f2071c6f88ad5152a01244668dd5157d07660238075023e00c459b8009076a0eec166865d01ce06ac1a58331007a0c7c0528c570bbe28cc2fe80070142298c516804b14d2324c7028a6e814b2cdc004865d01ce0cc401e81ef03c60294537813d14d5029659b800906620ed41dd82cd02520d2c03a80a504260a540f988ce839f2cdc0048331076a0eec166865d025206ac1a58075155629dc5a581f5023e033c59e8047063e073c05080a5000e084c0f98a33052a233a0e7cb3700120ed41dd865d00ea29dc0678aab023e020c0d580f88107197459b8009076a0eec166834b00ea06dc0e78a77019e07d459e81d901062b4a0facb3700120ed432e8a7707760b340d5834b066211bc62280b5062a0d9c5498abd032217d20ecc075166e00241da865d039e29dc067833107760b340948b4b036e047c01881ab06960c7c0ec8a931be217bc65085ff1ba6279c6a081ef16162af41418b2483b32cdc00483b50662197409481cf169629dc0db8075007a01240f988cd1616353455e41cf88b201d20e3c0cf0107016c2f88082836f2cdc00483bb155d06b618f8c8283572cdc00483b5077601d46cb81ab1bee06b45558171154d06b659b8009076a01d40b58169165d06ae59b8009076a0eec201807480132cdc2e78008833311b42398b011a4a233a0cbc1fb15e9036606c8cde817706dc05040a38bbe3284041c155010501760758a32801301d42b4855b0cba0f1400480bb0f8e05bc0aa8ad31726028c00480750176065c0cc81950ad2156c59b83c508de00bc0b78155168a2d2c5928ad3064a168c0f789a1152601040408e0900ba17dc3308c4907e20d9c6228c5b05ed02ee00485690ab60f1403a80bb005e033c0b78155168a2b4c09389a117262a4c592804101462d2c19285a303de325a051c075001205bc2b4855b166e0cbc1e2815515a62684549808117262c94067846d08e20bf41a58129035a368458b8b0b04ca2bec126821704aa028a05dc65d14f500265a48b37065e11b423882fd0cba01d401e846f08e602ec0d581ff038e076423f80cf0012386c58c82ab162d071e236846f01ce0e341c58b19162e11744644009966e00f4197846d08e20bf405d81c703fe) (q (ReplayFast.packedGroup 6 0x163c1278835039a20aa00bc0b50a4e017c1038037007600f427d801703ea03e40dc812916e20d3c5fd40f9816a081c29386ed0f1e07c41104017802e004c02f8213016a149c10382110b7e0de407c84fb007606e40948bf515fe0cec6bc41f5816a081c29387930f761e740f8c54f0c61017e00c805f18ca00dc01d834d0ed502ee282857d1851017e00c80bb0ed614240f8805f109507c600c81a98fa606862c582ad016a0064699826b0f6102ee1618505055a02d4293874b0ea2082c1358c2b1a66195c2c5858f18c21da46678762816b02d43c080190f0a31943b780190f0a02743bf80bb0e8e06e40358069006e00ec036806f16e21b1c374809f0ee502ee00c82c30f0902d63b780190f0a02743bf806b00d201b4037851909de02d40dc87470dd202ec161806900de01b403586e90a2602743bf84691ada28c43b9820509ae1dc205dc2b10ee102e61618240816b01ac0348015002600ec036806f0ee21ba40a8814517a500b62be8d108033006421a844d0e59006600c80b503f200b205ac0190b02161c05a8427076e1fc40fa87e2816b006405a802d83420ddc05c4019803200b42b78e9c805b006422281f91d3a15e43cc40198d961a0400c84f10a3200ec01e802d1c26161c71f849f03f2143c29981f104a606a2016c02d017607e4222879883e311143bc40bb8d961a0400c84f10a3216043d18e8f0f5900b622687190d8611341cc8d090e45006601687a90af21e0400c84fd0e0a0afc35187ca805b076405d8289003213f401681ff0ea207c43e241ff99361a8a0f8c4690a4e13f410381ff0ca61b2c3c78cbb0c6a1a2c15e81b9184e0d3c111402d803213f401686dd0ede1d1c3bf877103e20af461981b9041209ac36586c9197618d4321866f184e342c10f8e8d04f609f417681ef0242095c32740bb8a12006427e80bb05120a3424386a2851b00dc01d828d055a0d32146c2890176149c284801909fa1704636858b0b220a3402f8814851b00e401e8dc10f9d0a262bb8579055502ee05d801883e300e401e858b0b221e0c6e0877881771dbc2bc850909fa00dc01d825f090e1dc4122826b040a1b9c2128e60803302ec14480190f2607643f184f70ee636ec3dd401986f21d5c00c84f706f201ac034806d00de07641c487ff087a207a00cc37901f200dc01d857900320a3436a85db0b86171420982ad1c5236f200cc03d06f200e42c585910b1e07c46e0801900de0c44406852909310a2605d87ed0f521d9401d8c35106213dc234828884c3082c2a241f18fe20de40f840bb84c20a5405d87810ca61f2a05dc1d901760e243f887e303ea0fd40d040bb81761f7a14ac5710af21eb2130c2950aee15e413082ab83b21e8a14ac039007a0a546e08599053a20444f4843b104d0a562e0805f0a0e1dcc32987ba851b39142ea87730a4a0de43ba42898f02149c01b803d0a2a1f2c1058d090566291c32b84130d160cec1b2426190621fb42bf825484bb1dac04e876084ab00ec01e850d091d093628c8532845f141474241c7807600f40e34219885218ea0e6c1cd0cb507fe61985c5056e1e3a0fcc039007a0e8c1fa83c683eb15cc01c803d0786104c21487f5088a13dc2e187dd08921b2c1d187db0d3a0f1c73585590fd23a4c1ee41f18892200a05dc3790175076601d803d0b0e140c24741d1831a2e1a0e7c2bb028a19020e3c57f19dd06de5ac8ba102aa2e6a0d5c7c5013a1f4a0d4c4450eb1068622287dc825311a431b86310f3903e62248796817710d422487fc817302e42228443100d02e640d84490ff102de04f8712816b00e401e83f5078502762c18e7481130224395844f0e4d022622884530ff501fe1938e26808300bc0208d8280ab0ec41de856c80a7229c226885c80232b0400182eb0ad2156c008805308c601fa029c01100a6031c00182eb0ad2156c04480ab1c2a007c1b1809d0276015204ec0530bce02260088089018e285a044c1971a1e014c042c363085d01fe23283c080ab041c1e44051816a000a008c00901122b0c076809d00122b0c0298037018e11b4239807f150a03340428adf1a4a01d456d81f30022013c51a832901f23692008c00300122b9c16f8aed00a2015401a8add0b4e06a400885d70c7e18ac18280b703a10226029800900060bac236846f08e602ec044807f009a013c54280cd15be349403a80b90b4e20b205dc00300a630fc07a80b585d6156c05a409d80a6007c579800915d6103c561407f806e11cc2388a3c80a729ec0d0807f00a603440048adf018e04a4041405383e60c0403a807f1b4a28d4004805300ae0154001809d05b22ba456e85a715ce0b7c1e983071bd619b40068628813b0c0400482d9156501fe0d08a7b01a203240638335035604ec03f8a8b009202ec04e839b038e06dc00980c2838f15842b483e71a8906de27084db1b2a150a04ec00300fe29ec06880c9151602ec58982df156e015c1b383d5060637143348351013a17f458b8d4107722a8a03fc07f0357002457741a194f60344064800900060bac27284db08de06840d58465146a117c5598adf15ce2bac03a81f307aa0d442d3836513e506ae2b0856908ca2a1405d83e6834315842b483e114f60344004800305d615a42ad8a35036e071c0d581a11565071e001846f15d22c54231807503e62a7c5a28b0906a2) (ReplayFast.packedGroup 6 0x4c071424d8026323a120c013068d08860098342843f004c1f2402b802600aa03ec01300f9086e009829e842f2de410b8bf88213046c08441cf8af6073a01bc26b006d08662778e72842313ec149420788e609b2102c579145108061578200816b036c05a403f863600fa100c57b0c8107fe01a849a83f315741d741f580260ce41008c9e83b3064408b80e907aa02e46d841cd857231420e3c01305f60e9c1f28343014e0d920d5c14106b506a662a805483430e8c1fc809682a3109463b412f824e04942d4412986ce10cc49640f98026377a051c02f0145030e0c0810a817317e432f80bd00160c0a05bc2df06360bc205ac371018502761d185971979025e2c083c480bb0abc104826b037215ec27d86cb0d921b0c65d86350c860e64613821f1d1a088c13d827d05520c8c0f5815b02420172037cbb102ce2de2036c11d02363052035c11d021501a600980e7012e324c2da405f8a0612dc244403d8026012c09740378af20acc73240158af23972009c0130f121f5c105801510a600f4159826b006e211c278871300da356201dc4f11b7500de009803703b220e201bc069007a017c00a80130fae0b14105826b002a004c42984f70af60ab401b803b0a12097c389824500d6172c036c6c307320514154406b802a004c4298413084a137c3fb406980261e2202fc03d002601ac034806d00de017c0ec883a80bf00dc01d834d00261db400a8853057a31fa01ec0130f6900e66028b73043a2fd200ac013002a1b1c3fb401580261ed404e8839006e00ec01c8847002a1db40dc80b716e100e61a5803900d201bc297839c8073086404e8039002601b4035806900de20ea01cc09d00d601a4036806f00721e0c3748d67099200f43638772807b359c3c084a9006e107463384290a262e0404f87468073359c01c801308d22964277851d0e161b1c63385d10fe2144c156833f1aca1da201cc0131ace211c2c285d10952344415687b50c661db200cc51318cd005e27d8128802b097c05c4013802a006401680170f5a1f3c00982b10e15004e05a8015003200b400b82c30a2628c43e7809d106a004c4af84ef09c6081412082510f5a149c0f88c2b0b12163c32b8cf9107d006600b8015002602d4293801900be1d943b484ef0afa00e43a8820b0a9e1aa465f849f1bf100e607c801700be1da405a8013007200f413881a081f3017c0a886e280bf02d40098039007a005400c820709f606e40e681fe807b1ea4129874a8073004c00a806900da099c01c8037007600f43a58bf517562dcc10e86ed01f205d43c9842d17f900f6034801300da099c00b8039007600f43b48bf5175609d414e8c02807b02d40098015003201a4036826700762daa00cc06900da099c04e8039006e00ec41887610f46094c5fa8bab16e6006413a8c0518060b5437d816717d1006601c8037043a09dc5ab401780da004c0378015013a1684264858b016a006401c803b007a005c1288253017209743a8874b0ae612a40f886d704e209cc5d3403d8b16004c05a87cb0f5207c41588704802f005404e858b016a006469681ab0f4607c415886fa802b00643d88017002a004c034803b00da00f41338bf4807b006402f884b002e004c42280b50a4e00ec01e8d2d1b0e20dc36c850f0d02122c24f853680bf005401c803b00be06a45d4405f816a01a4009806d00be099c00c8845038e20dc27780170a4e1f4c105854f0d5214d20d4c27303430a740fc405f802e005401d8bf4802f00640098845016a00e401e825104a61dac12082ad0341005600c8013108a02d401c803d002a09440d4401580321ec400c80b5002a082c3e940158032004c4228017002a1dac0e3883709de00e401e805f03ea1aa41268477176a09dc13a8c1905a6304a0fac0b50a4e006414e87d30a9e09c40fc405f8032004c4228017002a1dac0e3883709de02d42938039007600f45d58e9504ee14cc3e9854f0d51005600b80190026211405a852700d200dc01e806d0426081c27a81b904ce20dc6038b73163615fc00a82550d561fd41a786a0802f00640098845016a149c01c803b007a212c2c581f51756017c00b876b0f6215d413a81b91ad220dc24f8e12802f006400b884a83eb0064009884503ea34b441b41f580d2004c03682670b16006442280b5007600f4287848f09161ec42b7849f0fa607c413886d68353094c3b58241055a1ec40d0c7d3034207c442585911b82206202fc0190026211427a876b002f06a41204015807600f471f848d09da3832009c01900be004c3d8801500260064388805f006e00ec5b8809f0fea0de44024015837207d2009c01700be00e401b81cd0422085c5bc8b5b002609d41638b74802700dc00a80130dda1e3c38e814902822d92108c05f002e073405a8207006e00ec5b88bf9043607fc37682cb17cd07fe04e80b50a4e054437d86f303fe09ac2a781f10afa16243584151806e00ec5b8803917520054009815b02a22f4a0ffc0b50de6392c38541cd806e00ec10a401780be005c0e682af05761bca0fcc03900762fdc13b8bac839b1e3c00b805f00d601a4036806f056a1bba00bc019002e07340fac1d9106d07c61358d32839b006400b87b100be00ec0dc81cd05922fd20e6c03b17f1005e05a852700be081c04e8019002e1e8c0d58d5d04d6195c6998c610b16))))) (q (q (q (ReplayFast.packedGroup 6 0x23b40a1887481d70ad416940bb886e10d42188940805b0ed468340259a0e08bc16680eb004a031c0ca402581760b2c16482c70b56094423a802d1ac612ec0eb822f059a0a7407582ab0b42104c01282ad0afa16fc0dd8233041209b46b385bd075a0c5c15382970cae0a8c134856d0006098c1d58e1505da090c35684c2854f26fc21889bc852f13ec234833d0c7a38bc4e8426d84660aac10482c7093e03ac16681d7136626e413686570d3a164c4da83fd136e10f44dd426d859a02ec44b82ab055a0a9c0a08902846700b414e80eb12e2359c2de8975087225ca0ddc2c704a200b424f81d7059a0a7407582ab0d4e08cc34c8d670b7a06ec32b826d09f20a5c4c7843113190a5e19e82970866264a14bc5931c5e082c4b5426d9306261c2c98984846719540ddc2ab058e127c12886a7005a0a740758d670b7a30b443d8879087221da0cac45f072903ae14e857d197e0dfc117849f097a0e1422f81bb01d60654205826d0f3e16f4218879a832b127c12882ab005a1a9c205826d0eba1b940ca871683770b3412882ab005a06ec3538755081601f20ddc2cd136e1e5403e8401136a10ec4dd40eb81760b2c075822f07722e92075c22f08be0e141288475005a358c24f80bb059a38541bf82ab0b42104c16580eb03761a9c2de840b04da1d74218875a8377102c25e826d0dde027c3a640eb96d22d9c09081e704ea0a5c32585fd0c4a040400680eb037608cc08142cd885a08ba128ce17059a236c01682a90556094432b8675059a08bc28282d518ce28fa16ac2d5085a280a16ac09f0a02332a166c02d05520aac0eb82cd05aa359c21a8a3a85ab02ec156822f08d6147c21a82d3085a359c4fb42d38412140426b42cd8412235444c846b0a3e1b1c6ae88ab0cae140473b42c78afa32fa155c2ab1ace340c4f2843113c50aae6b38d0313c107c615881f08553265c22688f2851f086c2de4289805e0344641427d8086381c18e8cc084f30ca41b88e0284a3051467641d7817614140eb42398aaa0a920ebc5950966318c16986be839b051420f81cc839f0cfc74e841b0d7104461d18110836b075425a8c4e81270cdc1c940918b3a14b424e869f061e34340eb81f702221594128834906ea0cdc06d809100fa024c29c87350a1a14f2088cd0d0d3e07dc0eb830f0b3a14b424e83dd18d60444098824104f60dd20bec435126901c604f86750c6a06d41aa4033843e0ba2012c02500e20ab40178031006605f4378878d0f82073c67186cd0c3205fc0ca8720839f13dc27887c31c2e1f220bec07100660ab40be86eb0af238f411c417d80e200cc1568145005e00c40be86170c2a186c65d86430d9e0a2411c87a11a0a09e42a585cb1c2e13c43d34033855a00bc01980310e1e1f443d7826b039d09e60178031194908e62bc823880e300b46b7857d0b7e0ab401a8003006600c403887b90de21e343a787c1187a190c21887bd0b2e0e8c2de856d051e09a413c4071805e00d4018827d00e21e443a481450a0205f46188d1684fb00bc01980350dea1b8419f85010412088c1a2835880e300bc01880710c2a05140be407184d600cc018864300e209f214fc41b0b910a4e27e8292851300cc01a84f705110a56070839684232d745bf83d316f9073e0a280711c6500961468211004a20cc14a8813039e212465c87ef09fa0a4c33a86cb1d3a15e43d54295888e1cea149c02f006a0cfc20d835884230844146c4051a0108e6019803105663932108c025039e212427b828d0cca1b2466c8025039e21243e682b90e11073e0178033006a073c62e883304221fbc2158c3709a21eac1568767184e1f3427d8697041218e2108c1cf18ba20cc27c85850ba23444156870904721d9a0e7c1cf042200b423584291ace319c2e88ce109da0ab43e1875f105e1be4104851709ad08466ff8c5d0fc1073e0168dff039e13e427d8752839f00b40178035039e08443708d170ce619946b382928423073c2e882ad042208e60198035083a30f43328239090201c43c6421188ea359c10841cf805a37fc37a875300621e440e787b8842300c438186f10dd61be4250826b04210a4e11c87a7006600d4250847c804b00941498841052a35b43f3841d0dfd0a563d280250526210414f857b1052142c6338294853f0ab40198031053e09f41358914853f191465d829f10520094209829319c2210214fc0250526210411c84ef107a359c14ac6ff0832208a012c0250dfd08e601980350af61202012c025122a0ac43d24025805e00c401284cf099a24540a2817d0c261a0c1cc8c4080e3152c2a4802f006205140be8da30c2500960388549005e00d401287e7067e0d643388683052a1042012c56f052621042888d6d085a0094414857b0f490096017803500620bec61a8b7b176608e470c8021004a39f46214071852621040178033006a00c414a817d0c2e32ec33a84811a2e20a43f38d6d085a0bec61a8b7b17662f8c41280710ced0a560a18732852724541498823006600c43d28579056609ac13e86430d9235646fa84fd107a0e243f342938dfe2454019803108461e942bc826b0c8d0a360198035051315dc240401380260f8a13dc013192909c600988cc84db004c6ca4267802633fa12ec01305e9096e009838684af004c1c842558026198a128c0130751093e009825a81c7) (ReplayFast.packedGroup 6 0x34741d443af8ae20eba0b8c17108a1099e010801b003e083c133448786521352155c6c705550576243815d099a2e92261c4c3172113561b18d9289a70c6c1908b3a898b0afc15c8900845b08b4162411b8bfa046a155c58519c233920b6c0f50d19055e0a2891882ab0554155816d02ae2d8a25dc4c5010505de0bb84ba843f087c26444b799ea0b6a0b1c1c902c511de06e8e568833106423b4403806200d45da417782ee39a45e7417782ae05b45b24165896e134c0bc817716b5057e0af840302ca05dc5cf44d396f205d45d8415f97c22ec40af8c1e899f316c2cf8c7c870f30fc1a141639c9e26a40b1415d870e05745e744cd82ae2e7a264c2fb0b0e0f1a201cbb717ca057460f416b97562fa40b58c0c82a72ac456c815315e102c636380b0868f0e8c26443078832100a16fc2df0636370c183423f98b6053a116c22d047e13aa160c5590aba0f8215dc34705760b020aacbeb02aa2f72048c46f01210946128897a82ab05545bb44c998b60ee41f044c3970a054c5c644b99b82311404e4223837213ec11143af894a397463783ae85830ae416044b58b0a3a221a3c2bb096a26ba15dc2bb05620afc4bf42f98afe12e417c40b389de0d1a058c0b11cfe02ca25ec57113b215e452e44118d060e64352426d89ea122420e833f013e09b2075c33f01d60ad420842a1828a0cfc20e84110541126622284988823151c20844bb97de2de40aa8be0896f2e0c60f8173176d12d615882b512f112ce62d81d88937162c0f844118aa215342a984d30821073610581cc8933112450941c78a2a071a11cc23909a9123e28682fb0b0e3862246c4a91a15122e60e83d1178912261d08e24890f2ec45f7815317c111465bc8451183d0e2e1bc8db486b73914617835a82d30e2c0b48c1e890b2f845f7838702b22ec41dc8c1e8907138451a83748483286c2218a26806709040194481828a279223fcbc9031a2efa1d2c3a518f511f629f853b1c0111ee05a80231bdd11de20f894a88d303a446f445d994e34aa1a7c50f069d11460b78bee85cb0b946c6444f984a2f1c1e98c228857158c1e042a7914a2274157888082e30a9c0b68171170505a61c58bf102d22eda211c98113620ae44ed440d93aa226c47282b311410af64be82bd13590bd606582f48537150416d429985360a6403e42c1858225ba106c2b7057a2252015c20d0055100e20e89fa880327ec04f899487fb347c5c14319863220b20b3c16717550f960c2818b15050f8e737896481731a4c05c860c818703b4061417d82fa0e521e4c0fb0d190ec66a085fb05ef181c17b417d886e11344694129825205f449641df8196077a061c11901850ebe2788e2c8753045c6a742f7822e0bda138c04904e101a619a80688147033c051439b8a2e39521cac871086a21921c6c43712590d6606d8ea8862f034c0f58316868f19ac23d423d8b0e355a0ebc1d7118e110c45d423b84760e320e0c1c1047908561ca8215068e2e8c0ab8b9c868f0d1c0b28b98842b0e541ac816904290e561ca8ba1068e2eba1cac35917da054c5ef439187222f3c0c68bc0872306141c843939d462fc45c1815517c90e364e48a00869b0d345f4438b87160e345d2438b82d60e2a1a7c1bf091d028606780a085130c7c144406f80de2fba0eccccd03b20d3c5cf439183122ef21c6c17117610e2e0bb8bee82cf059c5b9435982ee0d1c0af8bc882730d6409c8bb702b22e7a1c3c15302d22f821acc13902a605ac5f2413982722f3a1aac15b02ba2de2123c515048d0d3e0b38b64868b10741a2423580ce018c206418f845233a206fc23501bd06060c78181171e061c5de418383fa33a20c0c18303022e221a6cbab02a62f5a1a3c16b02e205645cd4345883e249a1a1c14d036d085e26d84e506c908560ae8bcc836f085c0db821516be2e6219ec12503fd092626d84e704910cee26d84e7048d08ee25484a513f908a6114823a8337054c0cd4333826e330a11ec587090508ae11e822a806700cc015419b8336316402d43278af23a6a18bc1250c9901ee03d81ca862b0ce464043118622254c252894e862312a44ac4305963e2c742b642fd86c2349a0cdc11f03350bde074810c85eb02f42f9861c835b011c0d642ed81c20e72174cd491b3a0cd41e342e38d260b5668e8d4085a70cac1ec82cd82621032163c3f91d150aae5b681611795085e0db816d0a4508560ae816116a906de5b081b683b305540a98b5a83a30da40ec418f842a063c0e84215971606445dc40398072085410b42a797e205e45b7413997e2057c5d240f98272039407c427b88da143c275405d8d9632ec02e8d0a83f3012413d411b823603a41398100838706c40e14097864a049c22d85e4812703841978de0805b049c33e40258d8e024c62e8429080a00b401281f90b76025c66880271b190a8e0a28916845f266c48e40939d0e02ea016c57d085210146b040258d8e00942be82a31ab607e4013829d005a10a420289e9078a16546c48106805b1b1c151833305c601fc012809309b200b474240bb817608bc4a6844714550a8e0168ce0852f12146b1426d8d0e19d41ab4269809a07dc03e426387722242128c43512e9090e1c1837d00f908ce26e84d90092013c1ba422f889a391a10ec44d1b99075e2228449116506ee10e84770551053e2cb814e832b)) (q (ReplayFast.packedGroup 6 0x53404b8121074635cc0e2859f18fa0f741b8828703d215b462d81990b0e1b2c004899d0cea0cfc1ab809b03b107a61f28ac48243025c090842303321b0c3418399088e08e44f141d79432113422481cf888a24aa0e2c92912ce258c0ddc39b12b9066625e8e5d141232244eb41978416321a062c4491265029622680a510d5021606288e88107021404140a590de029443640eb828a03aa0c3c44d0225058e0db80d50985056e28f84a31aed04ee1068875056621ca09ac449121d04864a0896912ce24a41d08571012e073a089c447147103ce0a2823881bf113443740a58ae23974364866f0d961a7443880830a3211241d188611ae6029443440c5889a112c45d8d7307362382039c58d00e50296252859f1aed01d603a8968812f050c1174087800604d46614085889a111c463408390c611144384075888a24fa039c5171ca1014623f818503122eea009c58b0b2224f2008c0031bb5002650189a51412282c4dd89df09de00da003c11d04f9000e008800302761b1400184650021000e00180730105000e577800700060bac042821701c2004419a807500e610140528051026e27e4471807d03b611641e6800900060bac0038217069610142b0856908de11c4062809706f205646fd8acf07ce37140ff801301e60da4092808719a22a32052c00700060bac042821700ea014447180a5081e2b52052c40500e6021400889f908da11bc23884bf06f237ec2b0856918b60f9a028c00700a10216003807300ea234420a4073800e101400182eb00e6013402784cd010a0d2c10b8aef033204840fd8248810b01cc08980df000602941a88a7b00e6101426684db09c2018402784e500920dd40338397010a150a089c4e1009e139402483750ad215845128405099a012c55f8a9519562cfa06fc5690ac2289420284cd009e0134025800708de2d2c5858b3d15f2124a052c40508da11bc3f987eb09461f92039c00711a2029403a84e100220cd426d80df0702150c1fa8407038a01cc00182eb08da044c41040df81be000c1758007042e0144471840f15ad037e272833500060fd406f835114f60a5406a848281bf101406f8e4e814b2bbc202846f08da12fc0088381014a3a9c0ed89ef00ea01cc1fa8121192210940eb41218012000c5a0833d1651037e202846f08da08ec4ff89a31409030e07481871b7101d60038b4c8023065c003c4050ac215a4003806700ea00442308a251a8901d60038075010500460038a4b080a1334027804d009611bc0084085809a11b42398d250491020e20284cd009e013402585610ad211b42378a25046a2a7c40b88091016203c2518d2f0b4d01d62028007099a013c026804b0ac215a42378a2508be004654f88b6800f001c0088561068e02ea003c07509b6156c614800705ae020a03ac0c3010a020c0038a2d05ae06ea003c40509c211b426d8473000e343c03a80df0a86138c0b140df8022001c03a8d0f080a11b42378473097e397c26b81e880eb343c52740078106004404280c3080a000c01a856109c215a42b584db0ab601d42a184e300e60c145578b5114f62ca41918007018a03440ad8121088210f421d8ad7145e2c3c02285e3190617dc3068ddd0d262a5c1388ac08187020c008840519ea3a9a041c08301be07cc0618a2d037507ce164808281bf293c68780848187101425d4097880a232a041c01109c215a426d855b012e037c2a180c301060ba419d40df880a11b423784bf0d120a6a04bc0970022037c72c8074812f101475381fd0d12025c6878a4f135239645108872812f101475381fd00e6104c04284e709b6091472c8a21012d0216008808483d3139c26d82451352288412840c396a2101400182eb08da11bc08982771389025e202846d08de0aa4440887f10fa15c435d408388da11cc0e44075880a138426d85431b5d004606180e7010600441c78e5b049a04ac18040118106030c03a845f08c6158423784730022237470d8319068e01d42028a350e8a07cc54f84df13a62d1a008c0830186039c03a845f08c6000c01a81fb1cb60ca457f81f318b6004454f8aef16922d440f480968187101423180830406117c26d8381014a134c270854309ae37f422a814d0e8a030a101c45f08c61014236846f097e080c13284e305b50996214845f08c6080c1d584d9080a11bc23684bf08e6099226cc4e708da136c52082448757139c26d84d884072bcc043801f187e1014237846d097e158466888dd12be316c1a38181146a0c44101893c8107117c041426583920eaa061c5690ac20f8426e8011000600d423784711b4237941328da7153e17642f2860715d22aec0618ad089b307ec26c44ed88c61b1218cc31903de078c5814319964e0784586424980060bac236846f02260c620ddc249000611b45998b5114f606ec57f427796662abc13b8afe89c707ec1d544d9848a0b121d5c4e709b6091400182eb08da136206fc4e10ad2156c1748363149e037c73141f383e60eaa269c4d300050996276826503ca2bda26ec62309c5101626e840507f202ea26fc003064215842b483e10022137c51a8a9e89bf000c01a8d15024e137a276c2651621101620284dc89d3112449544e395d2137e08e8ab289bb15842ad8ca28927124c40744d98226288415444d789c2136c3448542899b019c03286d088a3) (ReplayFast.packedGroup 6 0x23c478894b09fe1cbc02f894300ba3562047c8f10102252c43282b5041225242b882030d861a0c1cc808f0d4a2482047c3791259020636388f11242140443282b5054223ea03bc1590c1500b62ac842a801f003c5f480af178600b403b818d17ad01de0078be9015e2f0c01681911af62e52016c00f17d201dc0168a53175500b60078be9005a30140408b7302e6216c13982cf180502060168c05001e2fa403b80af178611dc60180e90212046c304402d801e0b2c5f4400f805a2f5c0078b95011e036c060400f81de2dcc049802d17ae003c60582390476020405e8bc301f63544604836905e902f60778b730102003c605824507722eac06780930476030c6a082e30bf617cc21c80bc81e304dc623828700a903be0168bd7027e00b461f8bd6812700b45eb800f023a302a016c16f047601dc016816b10ca00b422c8c0c805b003c60583b9175608ec0cd400f8326003c1e683d117861d14016834d0792059a016c45b047601dc432400f88b60fa411c823b00ee24dc0078c0907be0c7409e802d07de033c065867916e62e5433380931a6e301c1b3803e801f116c03b823b05fe219403b823b08b624dc1f48239163605ac09e8bc30206053c4a483b3077e0f8460385890b360c844a6894507de237c33d800f01de03c42f482f10d2215cc2ab410382d6064c081413d82d6064c62d810382060d3208ec16b0772040e61f816681170bb46c9836f0115024e03b80931b3a14ac11640af80ee025609686c480ef055c05780771786316c5d5812318160fd403b8bc3012a2a0409f8be8815f02540578be9027a072206ec0cb08ba077a057c0af08ca302a057c077178602bc62d8baa815f02bc03b8281178502be04a8c0d180602bc7058bd701ba01dc5e180fb02061a345b94103812a30340ba810304e60b2c60240dd812a0fa423340af87d202542338c03023a2dcc22a86050cc20fcc60786010c4e01dc5e1812d01ba05b419b825504d2076c0fe8bff17ea011413a81bd16a6077423a8c0704260d84057416d80ee2f0c22a86050cc2015c1f783cd1502055e5eb813d812a08ba08ec4550c0a19841f985fd0c3e180c328811d00ae03241f78b95079a11ec1e78c08823b303c04a8c0d02ea01dc5e18455027a04745f4413d8476067208ec33704aa07f41258bf4816b07bc0d64095812a117c605409580ee2f0c02583e908c6002203bc07717d2092411d845f18160f4400482250e5501de22a846508c6302c606811d07a201dc603832102da04f45d58bd7049a237c00782ef06960d446f18b7280ef119460583d108c6303422a8b1f00ee0b841288bab1b7e05b45eb8325049e303c5b9835f065a05d404a8157032202d45ca425188c63034740840f17ad093e1b08de280ef119460583d1023a118c606845518120c740b68bab049a01dc1278b9511be0fbc1b4800f079619e203bc45508ca302c2318c0d18120c740b68bab049a0f4403b8bd6849f03d468d424d831a3a045eb416d87a203a42348cb5032205d40b6424997d2091609f8bd7045f103c60641c9827e2f5a0b7c0cf019605b61178b72827f04fc1408bc3027e2e4c5d5823b140e2eac0b582d4827f064c0b5823b02da0b6c156813f10ba394c13582a519161b3c36d816f10de3364193886710d612bc4348c7510e105be67084d10392219c5b5885682db05ac11d885a82d730340c9816b02b205bc5eb816d16e508ee11d8189178508ee0c58185172a2f5c07d8d1a84732c7c09381250232047c6058c0317862eac11ac745050a09fc1de83d7022508be6a98b94845b2c7c07083610115000e5798a4f1a921354284800282530e3409441a5834a068c03e413b857604ea115c00908cd03de07b826284531144349422580961dea10ec9f5089a247a10bc26b04123a5a106c5970b020e8c089420b90b2224a101c4ff0b8907fe21486c70b0a173428981ff029a3854232839283ff0fd4041415d91ce1134435402b841e00aa09dc13b054d055e08e80e91a7d025e4cd8097114d050e22f800881b3036416d40df823e37b2052c49f125e24e4188400988520022042c1430545008e0a1815680270e1c0ae40098012004c06f88ea8027109c00484130106004c01183810439008e14680a4802721c401183810025008e43888b10746239c14680848027112c45d4009884e004c00480230135043e0a181451235008e1be83810706008c1d1828f1cd6167c1ee82ff089a256c1f1869a802700244b4810f0025000e001826683f7000c66141a9800606a20f9c00308f9063e001818e83d3000c11541c5800608a20dac003066506ae00182248333000c69e405580060152045c00301150256001809482a7000c64c413580060db207bc00301ed048600184ea8227000c2b6410f801225a44f88a0b08260df41c0838314b60a3452e8113074639ac52b851701d6267c2cf829918fa0f7408782ff049e01cc16d869913560ab432a81aa813711340624023889a01d2009c44b14450026213828d0012004c22689310b16008c0a281348047112448784c506b623da009c013074600240a6859f18fa0f7408783290136095c0da831300462bcc259409b852a12ca009ca190013000c146814d0826002400983a30b3e0f741b5836f068e054c0ae822d03b1004e2268013088a244415c814506b623e2004c0030702))) (q (q (ReplayFast.packedGroup 6 0x1a417f831d07de19e433d8667194200fc1818c19001600a4000809d129100a65f7834b06c20d745bc8171014100061e68005183a0c74034800d17de049c22d83ef0cf2199c18182dd007e3064184867f0052000406980cf019630145bc80e7172d00a60ed84a7005200f4610800f1a4e07945fc40479c860172002c00d17de2cd4023800501a6033c0658c0502122de2023c00d17de2cd4092811f182208d45d84005816a0f6460d804707ae0f6c1e68069001a2fbc59a800508b2307c1dc83b5076e2ec40098c190806044c01f86690cce17a42ec80b703b6016423a81b317f1001605a8095026200345f78b3500ba390c0c281f917c2076c0788bb10026001205ac3d918360254006831b18320eec009817c8157033c08d8b7880232cd40084095801a040a046c0d3019e032c0468c0516f22e5c1bb80e680d301a4006801b015501a604a80ab001a006c62d800d00262fbc6e7806917c102ae0558c5b06ce00342f6843f00260062055c00d17de025460e845b00ba390c0c28be10502036204ac36707b2306c1b4873f172d023606780cb16f234dc5cb404f88b2116c60f83b9183900e61b88c1a801b02540468039025a118c0278be118b603ec623868d16f2059460e84631762048c1e1807d07460bcc1a5806106ee0f746fd81db01ae12440ea8b97180237c42f785ff0c5a03fc00681d2811b2a045f08095009f118c2078c1e8073119404a402f865616c42d6828303320b9c04640299822079c0558bf8800f03941ce852f01aa2de41b88c1b07aa010c1b38b3501da0634085860f0c1a18bc32f803f1832013c60881f316f200bc00780d103d602d412c8007184200e40148c1c809f03040278c21001e07b414440e79a322cd4113823701cd046e59a80d301963014084cb9701aa372428a822701cf04d469b40ab982207840f78c01035e3082051c31d0642306c1708c1880430de463880210b0e0bec0518565078e0ce42868c39098e102c02540a380fe01e4010850d0b0e0bec61c837718e230d40e18153098e370405d407f8a1a161c17d8c3918e2012e19b837b009100861bc8021077210b4286858705f630e46388c3506960cdc1bd8363098e012c0248115025604cc2478d8100fe2ad41628e5302762cb45718b23160a2cac5668a7103c20c84051407f986a31c40c18377041a02ea010c50d0b0e0bec61c8c7106820d941bc80e101560cdc0108e3b098d01f61d1807e80d3061400c403d865e039c01e4029866201a46e8829703fa00a40d8807d048e349a081c3f5003503e66378218802f228c43f809311b2082400b825304150026231800881df10d4226805c81d70d0462681208123024405d40b3841e0d2409040198416006443780eb0d8621741cc8d0910b500660be8429004a00646b3886a803321b400c8ce110cd0066438851910b615d400c8857095206e405940eb872a0a3443685711b963a74430837710bd021e2cb85810b7a021c0d0401b803608aa071c01b034900ae00d802a8187006c0a1400980360022060c01b01f102fe00d821e8067006c01940bd8036090a044c01b038d01f600d8dc680d3006c0fa4067803601a2032c01b017d018e00d825c80c3006c12d404f8036038a026c01b0441012e00d8c528093006c03e401d8036086a009c01302d1006e00e804900360522024c04900ca012c026846301de0b2c2e9404d82060192025c06500c601840d38065009a013c025846508c60f7c3a0872b017a03aa032c04d0186018c030801d0036041c38f80650e4a019c161811a80cf013402487390e8202f427880370e35019606181b7042a0d8c6da404d809e012c02683df088e113440e404d80c601846aa80c08093013408e8465009a0184061806505960474084804f0036012402583df0712118c0568e4105721efc061804f009603ac0bc821080cb0474026806300c2013c025806500ce11941c083df01121d0a08ec04d0207018c03081a6809b006c00e814b009902f620f80c2809b0134084806300c201940338103055a02f43a187370e4a163c38f857904d6132a081c0490096040c0c081090e4a1cf42b8871b039a030a081c0c300c6018400e8049009601940338107036e0e2c14681810206017421e8742823702ac0ec4109821200943a0844d10a9042608487d50f0e1ecc42688550b1607c40614109803a006c0a481090e4a11343ec410982121c6c3c5844108a61df41c08776821304243db844d0e3d04260848851089a1cf2084c0c300c6018403280670212126c3a1410980c60184024804b1ace069c0c041038092012c0c0872681df018403382330a220e5a075c04f0096113a061c6df089a1c52060c6d3017b01240258180809b013c02685291a5101fe6a38cf307860f742c3807e815f343434f81f70b3614b424e809107fe090a049c9d9089a2422047c3df05820e8c7368ce6810301445e48c5b0316058a02ec8fb10ca02044a58913057201742788261129902060128949129a162c4328913120e07c447d405f883a03aa02ec94d128e017402f850904be318c05d8081047e12e2040c731070a0dfc147405f80ba251c25a891310ca252c15c805f1292252c2b888650832171a02fc9070d860e6426089491296219448982b90b1635aa02ec9471226023c04082c500ba0a7470b86c1096e072a02ec9070102) (ReplayFast.packedGroup 6 0x33ac23c86cb1b8a1252013c04f0481007e07080ad003e009c2038106804f0384056801f1afe119a001c003004d011e00180468017000c00540778006043a03ac003133101c6001840c80df000c1a2406b800624ca034c00311f9019e001896480bf000c4b4405b800623aa02bc003123501560018960808b000c52d403980060b1201bc00312150036001800d1219005e2178003802e000a014c4fd084200da00bc5851952002462e81ff002e01541e24027804e112c04d8a22804f03144b440258032015c4b3402384d615d4359401783fe10a42338133004d000e0778003004a220c011820b04a6147401e88a7002e13cc71186aa804b000c16185d102f9008e01180031ace05f2011c8e70007005c0228023002e0d2c4f2858500ba0c1c0018a450a0a3a244e18685132a100401c8029041228fc03886568007008c4f280170006265402f826d0a2e146c5158a4302222872001c023029a025c02e89e50006005c1a582c301020ac44e140038326009400b80030826008c1a589e50b0a344424089950802082415a817b0822184a012c045002d008e01185851a2210dc47a4023802e000c109809f012e05345278b64802f005c3638a0318ba1b1c4fd86c70045005e00b86c713bd005e36380171ace27ec011c4371251005e00b86c7116228244dd89290282008c61d898a804709ac2468209055e392200bc6c7004a005c74f8948802f161468880250ba210a40ff8c5d01260ab400b800300b6053401189dd1402249410081b9007203f40ba8bd100f60e9200bc5d1055a00946b3895f18ba161468888ad11d2146419f801680b7009426880031311016662d813880af03bc02b842900061b1c49240578126259420f82bf19ee1b0c341839901e6246202ac2e50785013e21984311425011e0c38074808b10a40014041808211342238990808323d422288ee804312c4010403f861e02bc1ef403d913e113400c400389a20d2c0018193007a000c0c9814d0725009e2c285bf03f6009c197802c807b38440588138800710740014039841200a42ee8222800700e40a6809f00062f9201cc34b07fa2fc2013c107004e0e9c155400b858a002a018c29d0b32340c4f480ba805f02440944029855e085a004c45f0011004e2b3818e802310242058048801b24741598968801704ec000400787ea023a002c3f503ad000e0a281948003000c00080ab17dd00060018007172e033460280c916f2015c0058c1d00022f140028bb101d2045c2458e4100d61844330800d183e293c11882d919a608a2006c45707dd001e6a9800316f203441688c048007001c5cb800d08aa002c60e8001178a00145d880e9022e000c0088c1b0916390422d845700d62fbc60f86090c1a184407284870bfa19841148b7900520fc402082911cae3042008c007172e002c60e8001178a00145d8831d03a1000e0038001001630745e2800318360f4c1b38b97000a2ec40088e410171000e1b38007172e003422a800b183a00045e28005176203a459a83290916390422b806b183e18342fc8ddd00062de2008c007001a002c60e8005176200045e283eb00223904171400780163074003831d00721cfa003c00b183a003422b8c1f08b62fbc000848b08aa2f140028bb1022e00bc1b383711836004c01f8c19065e0d740038d7b17c1004e0058001091630745e28005176203a408b8031008619a433385fd0cf203fc08083f10026304414885d8805f00145d88001178a035c69b8be106aa0634171402980022f140028bb101d2045c00880fe801b002c000848b0019004e1678028801b0034008800b183a00045e280051762045c1f782f70cf100460058c1d00022f140028bb101d2045c19083250146306461080130182043430485fd0022334c1d440119a4e0bf41ae8164801b004400580010915002e006800b005e2fbc046845500022f140028bb101d2117c2d98c1e801b0034017c465001500a60028d5300dd00460008bc5000a0ec45d8400d97de00040c48bc4801700140be8a5100250016002800b1d022f82005c0050266103c2768c1e800b2fbc0278005001635f4242400b82fa00141fa8bef000a00045e281890232002c006802701ea37bc6ec8be1090a2e5c1b380dc801b001409b8106801700141dc8c1f17de02340008bc518360f5403b8d7d17c1001600d8001178a2fbc0c4805c800300043a2800d00260014006801b02f90016145800d17de00040178335059a023409880290022001459a8045033a00f430f85fd000200345f7805b00150116098800d17de2cd408f803d83522ec2017c4090b3200a40088005000200345f78b35007a0a0c13f85b1003a16bc6008c21018e00bc02a804503c6306c5d8831f0062037a01ec5990b4200a4002800d17de304418b8c050b0204c40334011800200345f7845508b2116c60f8c1d066a0b342c083ad002100a6000800d17de0614005cdcf17c10016000800d1b9e1212000c029012a000460d8b35065203840458029000a002c1b18c5b078500a60068bef000a307422d8095024e0f340058c1906420fbc33c85f30002306c0348b7900520dc406d88b5191a05da014c069001a2e5c7218ddc8017003404a800b06c20d740b8817c8017000460d809504f202540068bef000a307422d8046800300345f78005183a049c22d8095079a)) (q (ReplayFast.packedGroup 5 0x1b0c341839901e5001e226800700d6003c1bb8963008a01ec491800700d6003c146895f0ae2111463b893b0d961b241d183f51cd6167c34e866f07ba006c4ab82ff0616147c718815b01c6002c24f81c112a100060228cd9053e28245268011186a31c40fe82fb0002109c1e1840700c1000601380390056004c1bb8341002230d463881fd0a1a161c0df807f00f2131c2968071010605340008085004207a405981c5017e35141a140218aca159c03640138682004461a8c7103fa0bec25882f9004206fc025840b099202fc2b283a7041e029c075814d006500460a680550026008461a8c7103fa0dec008808906c6018c02481050266045403281bf18b60d0401582fb0b0e00cc0388083010a00d40e2855f0b6d00ce1b783731be600ca01ac21302aa2f6c5e48bbb17b22b3401a8321008606ac35e8bd4802701546388c3503fa018c263852d068200e40388001029a004a000c55f038a000201cc045007e00e2009cc5b00aa31c461a81fd00c6131c296802b06ee0d042c3837b009201c404181370266022404283b300da004c028808d00b901b656c811280c70cdc63840558056126470f404d8d9227aa01fc2bd05660adc4bb40278056009a01cc039000100ae0158cb9079a30d463882fb069601341fc831509222ce416f8b4305a600fa026c59f07460bec2c38ce7068e0f1a015c59f05f6161c02a802b01ee3702015cc3518e207f42c3859f0746044c674826f040e013417d8063078e331462d80791d42131c18684970055018e2cf8cb9186a31c40fe85870746044c674826f040e013428683f707f60c5402480630152083c6258359029a026202ac3a305f6161c11e81b519cd011602a844d008900fe05d803f0251003e0778eaf12c50016007846707020012007c389001e24a400fc4490129003e00f8465001d007e20d834b0032007c0b28de302bd007e1a5806d003e2e0a036c00102c23a045f2400f88363094168800f032614bc15685c90d961b3433a8619052639ec04b80fd0032316c5e382cf1a4205fc021806d182e0344691409788361724365867506a60bac1e14095870201aa023cd0107f2011a03bc0770031001e22489628007000c04a83670012001a04ac56f0b02161c01284491252255420d80f918ed000e1b38002800f0fd46798c5b000d007604a83f50746165c1ee830b003902562cb89e8803b0e0c00e409180d6110c0484093840a2432048c4e9128101ae49a806b086a0172035c935039e006403583f50036241415f808f85960002046c431127500ae015827a811735d463c40898b0e0bec1a78089078102067508c5b099101ee20d8922809f) (q (ReplayFast.packedGroup 4 0x357c043896680270fd4016884f0785003e007844900d5003e0038377000e00240078013088a0872009c00707ea01f42678006801f001c007828d0049003e00c806f001e00442b8801902a21b2433786cb0d0219d42d0800706ce14642788445067e0a4c0098465034602f41ab853106a6027c24f84a9014a0bac0e0858719ce0102009c58b002215c4007851909e2001c22a810317e214c4394812f095a12ac0cf8534801f003c003400d8016001e0778007005e2572003c01300ba00440778417121a00c400689eb003e0e844a0839f12ce15e40038021093e128c6388954800f0054003401381de2434009891c80431b2433786cb0d3a167c03585211aed004e077801300b9007e077803112ce163402e8011082e11ac486891d001a008c026401580ba10c4077805d0022105c00f8967053a250400a849f094225542bf82c6802b03bc486805d0022145c27884171aea005200fc05d002203bc48680150d961a7428b84f10af216341d785a5094a01cc1f483ed01160bfc4a08929009e0e8c2cf808112a9006e20f8b4e80270044494802911fd004602f8011008e019c2c585d500ae1b5432a807700d2065c01b401180be149c034400589fa399a000c0050001003e00f800080170e24000400786f200060ae8045083e01c4003800113da) (ReplayFast.packedGroup 3 0xa680071aa600040028007001600340048002801b0d8c00b400b800a030c0028007000600046a9800980b20602003c003000a07640028c5b07220002002c08f00ea1134000400382fa014c01e8007056615e4001826b0002051c10586b719161b3c002844d001622c2003c0070001000e0008003000f113402d4003807a014c01d820a8003001c008800300120002001c0190022003c006892901261b0c34180031282122448e400380220064007800d12521094003800300d6007473581bb00490036003800d06ee0242006c00d000e109c00c800f002232e44aa801b01261b2c65d801305d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18936 : (runProg 6 (evenMask 217) (s18936,get4 s18936 0) p18936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h45 h47 h64 h78 h90 h91 h95 h96 h104 h106 h109 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s18936 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4534,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1015 68),Z5695,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2278,(R (R Z7596 u64 64) u128 128),Z2278,Z2278⟩,Z3417⟩,⟨⟨(R u1 Z176 1),(R Z4766 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u95 (R u91 Z1373 91) 95),Z6038,(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,Z2585,Z3732⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4938 u79 79) u90 90) u93 93),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1782,Z6402,Z1782,Z1782⟩,(R u53 Z2763 53),(R Z4031 u78 78)⟩,⟨⟨Z706,(R (R Z5114 u93 93) u127 127),Z706,Z706⟩,⟨(R u104 Z2064 104),Z6879,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u121 (R u106 Z2975 106) 121),(R Z4238 u87 87)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4652,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1100,(R Z5749 u127 127),Z1100,Z1100⟩,⟨Z2362,(R (R Z7768 u64 64) u128 128),Z2362,Z2362⟩,Z3471⟩,⟨⟨Z250,(R (R Z4822 u78 78) u93 93),Z250,Z250⟩,⟨(R u96 Z1439 96),Z6118,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2667,Z3803⟩,⟨⟨(R u4 Z560 4),(R Z4995 u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1833 4),Z6494,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2818 53),(R (R Z4065 u79 79) u93 93)⟩,⟨⟨(R Z784 u32 32),(R (R (R Z5207 u87 87) u90 90) u127 127),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z7072,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,Z3052,(R Z4289 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4701,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1123,Z5843,Z1123,Z1123⟩,(R u47 Z2411 47),Z3563⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4872 u78 78),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1520,(R (R Z6230 u64 64) u128 128),Z1520,Z1520⟩,Z2714,Z3868⟩,⟨⟨Z602,(R (R Z5028 u79 79) u127 127),Z602,Z602⟩,⟨(R u117 Z1900 117),(R (R Z6650 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u104 Z2904 104),(R Z4116 u79 79)⟩,⟨⟨Z903,(R Z5398 u90 90),Z903,Z903⟩,⟨(R u106 Z2183 106),(R (R Z7201 u64 64) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3158,(R Z4393 u93 93)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4740 u78 78) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1224,Z5958,Z1224,Z1224⟩,Z2493,Z3633⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z4897 u78 78) u127 127),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u65 Z1689 65),Z6306,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2742 117),(R Z3977 u78 78)⟩,⟨⟨Z660,(R Z5052 u79 79),Z660,Z660⟩,⟨(R u104 Z1963 104),Z6769,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z2936 121),Z4166⟩,⟨⟨(R u4 Z978 4),(R Z5552 u93 93),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2238 u111 111),(R (R Z7361 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3352,Z4489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4596,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1032 53),(R Z5704 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2282 106),(R (R Z7672 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3424⟩,⟨⟨(R u65 Z206 65),(R (R Z4777 u78 78) u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u95 (R u91 Z1384 91) 95),Z6050,(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,Z2608,Z3741⟩,⟨⟨(R Z514 u27 27),(R (R Z4949 u79 79) u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1790,Z6430,Z1790,Z1790⟩,(R u117 Z2783 117),(R Z4037 u78 78)⟩,⟨⟨(R u47 Z712 47),Z5135,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u104 Z2070 104),(R (R Z6916 u64 64) u128 128),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z2999,(R (R Z4250 u87 87) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4673,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1107,Z5800,Z1107,Z1107⟩,(R u106 Z2386 106),Z3498⟩,⟨⟨Z270,(R Z4842 u78 78),Z270,Z270⟩,⟨(R Z1472 u61 61),Z6142,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2677,Z3826⟩,⟨⟨(R u4 Z566 4),(R (R Z5001 u79 79) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z6530 u64 64) u128 128),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,(R u117 Z2833 117),(R Z4087 u79 79)⟩,⟨⟨(R u1 Z814 1),(R (R Z5309 u87 87) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2123 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3075 u64 64),(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4721,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1127,(R Z5852 u127 127),Z1127,Z1127⟩,(R u47 (R u45 Z2415 45) 47),Z3581⟩,⟨⟨(R u4 Z335 4),(R Z4883 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z6246,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,Z2718,Z3876⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z5039 u79 79),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u117 Z1913 117),(R (R Z6686 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2917 57),(R Z4125 u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5405 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u106 Z2187 106),Z7297,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R (R Z3182 u61 61) u64 64),(R Z4405 u93 93)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4746 u78 78) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1235,Z5974,Z1235,Z1235⟩,(R u57 (R u53 Z2512 53) 57),Z3644⟩,⟨⟨(R u1 Z389 1),(R (R Z4902 u78 78) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1706,Z6330,Z1706,Z1706⟩,(R u117 Z2751 117),(R (R Z3984 u78 78) u87 87)⟩,⟨⟨Z664,(R (R Z5056 u79 79) u127 127),Z664,Z664⟩,⟨(R u47 Z1995 47),Z6782,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u121 Z2942 121),Z4178⟩,⟨⟨(R u4 Z986 4),(R (R Z5580 u93 93) u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2242,(R (R Z7433 u64 64) u128 128),Z2242,Z2242⟩,Z3359,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4606,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5720,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R (R u45 Z2320 45) u61 61),(R (R Z7696 u64 64) u128 128),(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,Z3430⟩,⟨⟨(R u65 Z213 65),(R (R Z4782 u78 78) u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1409,Z6082,Z1409,Z1409⟩,Z2613,Z3776⟩,⟨⟨(R u91 Z535 91),(R (R Z4970 u79 79) u93 93),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1813,Z6450,Z1813,Z1813⟩,(R u117 Z2787 117),(R Z4042 u78 78)⟩,⟨⟨(R u47 Z723 47),(R Z5164 u127 127),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u104 Z2076 104),Z6936,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u57 Z3011 57),(R Z4265 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4678,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,Z5808,Z1114,Z1114⟩,(R u47 (R u45 Z2402 45) 47),Z3527⟩,⟨⟨(R Z279 u78 78),(R (R Z4848 u78 78) u127 127),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1506,(R (R Z6168 u64 64) u128 128),Z1506,Z1506⟩,Z2694,Z3830⟩,⟨⟨(R u68 Z581 68),(R Z5009 u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1859 68),Z6562,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R Z2880 u40 40) u64 64),(R Z4096 u79 79)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z2166 106),(R (R Z7136 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3098,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4728 u127 127),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1182,(R Z5862 u127 127),Z1182,Z1182⟩,(R u47 Z2420 47),Z3586⟩,⟨⟨(R u4 Z346 4),(R Z4887 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z6274,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,(R u53 Z2729 53),Z3880⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z5043 u79 79),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z1942,(R (R Z6710 u64 64) u128 128),Z1942,Z1942⟩,(R u57 Z2926 57),(R Z4134 u93 93)⟩,⟨⟨Z940,(R (R Z5411 u90 90) u127 127),Z940,Z940⟩,⟨(R u47 Z2196 47),Z7316,(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R Z3207 u128 128),(R Z4413 u93 93)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4750 u78 78) u79 79) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1299,Z5992,Z1299,Z1299⟩,(R u121 (R u117 Z2550 117) 121),Z3671⟩,⟨⟨(R u1 Z402 1),(R Z4914 u79 79),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1736 u42 42),(R (R Z6348 u64 64) u128 128),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u53 Z2755 53),(R (R Z3993 u78 78) u93 93)⟩,⟨⟨Z668,(R Z5077 u90 90),Z668,Z668⟩,⟨(R u104 Z2010 104),(R (R Z6805 u64 64) u128 128),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u57 Z2947 57),(R (R Z4198 u87 87) u93 93)⟩,⟨⟨(R u68 Z999 68),(R (R Z5586 u93 93) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2266 u42 42),(R (R Z7485 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3376,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1090,(R Z5724 u127 127),Z1090,Z1090⟩,⟨(R u45 Z2352 45),(R (R Z7747 u64 64) u128 128),(R u45 Z2352 45),(R u45 Z2352 45)⟩,Z3456⟩,⟨⟨Z225,(R (R Z4793 u78 78) u90 90),Z225,Z225⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6102,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,Z2660,Z3786⟩,⟨⟨(R u4 Z551 4),(R (R Z4976 u79 79) u93 93),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1817,Z6486,Z1817,Z1817⟩,(R u53 Z2808 53),(R (R Z4054 u79 79) u87 87)⟩,⟨⟨Z773,(R Z5186 u127 127),Z773,Z773⟩,⟨(R u104 Z2080 104),Z7053,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4278 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4690 u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1119,(R Z5816 u127 127),Z1119,Z1119⟩,(R u47 Z2406 47),Z3534⟩,⟨⟨Z301,(R Z4854 u78 78),Z301,Z301⟩,⟨Z1510,Z6206,Z1510,Z1510⟩,Z2706,Z3859⟩,⟨⟨(R u68 Z589 68),(R Z5023 u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u68 Z1864 68),(R (R Z6628 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u104 Z2891 104),(R Z4108 u79 79)⟩,⟨⟨Z882,(R Z5358 u90 90),Z882,Z882⟩,⟨(R u106 Z2175 106),Z7173,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3102,(R Z4373 u93 93)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4734 u78 78) u79 79) u87 87),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1208 u32 32),(R Z5870 u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u47 Z2458 47),Z3595⟩,⟨⟨(R u68 Z366 68),(R Z4891 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1649 96),(R (R Z6292 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u117 Z2737 117),Z3884⟩,⟨⟨Z656,(R Z5048 u79 79),Z656,Z656⟩,⟨Z1949,Z6738,Z1949,Z1949⟩,(R u121 Z2930 121),Z4154⟩,⟨⟨(R Z966 u87 87),(R (R Z5416 u90 90) u127 127),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2224,Z7343,Z2224,Z2224⟩,Z3327,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4759 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1309,Z6022,Z1309,Z1309⟩,Z2581,Z3725⟩,⟨⟨(R u65 Z422 65),(R (R Z4928 u79 79) u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1750,Z6362,Z1750,Z1750⟩,(R u53 Z2759 53),(R Z4025 u78 78)⟩,⟨⟨Z672,(R Z5086 u90 90),Z672,Z672⟩,⟨(R u104 Z2059 104),(R (R Z6847 u64 64) u128 128),(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u57 Z2953 57),(R Z4218 u87 87)⟩,⟨⟨(R u68 Z1008 68),Z5691,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2271 106),(R (R Z7530 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3386,Z4518⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4542,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1016 68),(R Z5697 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2279 106),(R (R Z7642 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3418⟩,⟨⟨(R u1 Z180 1),(R (R Z4767 u78 78) u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u91 Z1375 91),Z6040,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2598,Z3733⟩,⟨⟨(R Z466 u42 42),(R (R Z4940 u79 79) u90 90),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1787,Z6406,Z1787,Z1787⟩,(R u117 Z2780 117),(R Z4033 u78 78)⟩,⟨⟨Z707,Z5127,Z707,Z707⟩,⟨(R u104 Z2065 104),(R (R Z6880 u64 64) u128 128),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u121 Z2977 121),(R Z4242 u87 87)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4653,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R Z5752 u127 127),Z1101,Z1101⟩,⟨Z2364,(R (R Z7829 u64 64) u128 128),Z2364,Z2364⟩,Z3472⟩,⟨⟨Z251,(R (R Z4823 u78 78) u93 93),Z251,Z251⟩,⟨(R (R Z1469 u31 31) u61 61),Z6122,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,Z2668,Z3806⟩,⟨⟨(R u4 Z561 4),(R Z4998 u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1834 4),Z6496,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2819 53),(R (R Z4066 u79 79) u93 93)⟩,⟨⟨(R u96 Z803 96),(R (R (R Z5234 u87 87) u93 93) u127 127),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7078,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3072,(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4706 u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1124,(R Z5846 u127 127),Z1124,Z1124⟩,(R u47 (R u45 Z2412 45) 47),Z3566⟩,⟨⟨(R Z329 u79 79),(R Z4873 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 Z1541 96),Z6234,(R u96 Z1541 96),(R u96 Z1541 96)⟩,Z2715,Z3873⟩,⟨⟨(R u45 Z603 45),(R Z5036 u79 79),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨(R u117 Z1903 117),(R (R Z6652 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z2907 u128 128),(R (R Z4118 u79 79) u127 127)⟩,⟨⟨(R Z911 u90 90),(R (R Z5402 u90 90) u127 127),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u106 Z2184 106),(R (R Z7237 u64 64) u128 128),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R (R Z3179 u61 61) u64 64),(R Z4397 u93 93)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4742 u78 78) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1226 96),Z5962,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R u104 Z2495 104),Z3637⟩,⟨⟨(R u68 Z377 68),(R Z4898 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u65 Z1692 65),Z6312,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2745 117),(R Z3978 u78 78)⟩,⟨⟨Z661,(R (R Z5053 u79 79) u127 127),Z661,Z661⟩,⟨(R u104 Z1965 104),Z6774,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u121 Z2937 121),Z4170⟩,⟨⟨(R u4 Z980 4),(R (R Z5558 u93 93) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2239,Z7373,Z2239,Z2239⟩,Z3353,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4600,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1038 53),(R Z5707 u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2284 106),(R (R Z7681 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3425⟩,⟨⟨(R u65 Z207 65),(R (R Z4778 u78 78) u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u95 (R u91 Z1386 91) 95),Z6054,(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,Z2609,Z3756⟩,⟨⟨Z515,(R (R Z4950 u79 79) u90 90),Z515,Z515⟩,⟨Z1796,Z6434,Z1796,Z1796⟩,(R u117 Z2784 117),(R Z4038 u78 78)⟩,⟨⟨(R u47 Z714 47),(R Z5137 u127 127),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u104 Z2071 104),Z6917,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u57 Z3000 57),(R (R Z4252 u87 87) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4674,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R Z5801 u127 127),Z1108,Z1108⟩,Z2388,Z3500⟩,⟨⟨(R Z275 u78 78),(R Z4843 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R Z1473 u31 31) u61 61),Z6154,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,Z2683,Z3827⟩,⟨⟨(R u68 Z574 68),(R Z5003 u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u68 Z1853 68),Z6540,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2835 117),(R Z4088 u79 79)⟩,⟨⟨(R u1 Z823 1),(R (R Z5312 u87 87) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2125 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3086,(R Z4301 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4722,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1128,(R Z5856 u127 127),Z1128,Z1128⟩,(R u47 (R u45 Z2416 45) 47),Z3582⟩,⟨⟨(R u4 Z339 4),(R Z4884 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z6250,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,(R u53 Z2721 53),Z3877⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z5040 u79 79),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1924,Z6694,Z1924,Z1924⟩,(R u57 Z2918 57),(R Z4126 u90 90)⟩,⟨⟨(R Z916 u90 90),(R (R Z5407 u90 90) u127 127),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u106 Z2188 106),Z7302,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R Z3183 u61 61),(R Z4406 u93 93)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4747 u78 78) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1242 57),Z5978,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 (R u53 Z2518 53) 57),Z3647⟩,⟨⟨(R u1 Z392 1),(R (R Z4903 u78 78) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1712,Z6334,Z1712,Z1712⟩,(R u117 Z2752 117),(R (R Z3985 u78 78) u90 90)⟩,⟨⟨Z665,(R Z5064 u87 87),Z665,Z665⟩,⟨(R u104 Z2004 104),Z6783,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u121 Z2943 121),Z4182⟩,⟨⟨(R u4 Z987 4),(R Z5582 u93 93),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2247,Z7448,Z2247,Z2247⟩,Z3372,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4609,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,Z5721,Z1076,Z1076⟩,⟨Z2348,(R (R Z7711 u64 64) u128 128),Z2348,Z2348⟩,Z3451⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4783 u78 78) u87 87) u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6086,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,Z2623,Z3778⟩,⟨⟨(R Z541 u79 79),(R (R Z4972 u79 79) u93 93),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1814,Z6466,Z1814,Z1814⟩,(R u117 Z2788 117),(R (R Z4046 u78 78) u127 127)⟩,⟨⟨Z758,Z5173,Z758,Z758⟩,⟨(R u104 Z2077 104),(R (R Z6958 u64 64) u128 128),(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R u57 Z3013 57),(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4681,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1115,Z5811,Z1115,Z1115⟩,(R u47 (R u45 Z2403 45) 47),Z3530⟩,⟨⟨(R Z280 u78 78),(R Z4850 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1507,Z6174,Z1507,Z1507⟩,Z2697,Z3837⟩,⟨⟨(R u68 Z583 68),(R Z5010 u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u68 Z1860 68),(R (R Z6566 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2881 u64 64),(R Z4101 u79 79)⟩,⟨⟨(R u65 Z845 65),(R Z5352 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z2169 106),Z7148,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R Z3099 u128 128),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4730 u127 127),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1186,(R Z5865 u127 127),Z1186,Z1186⟩,(R u47 Z2421 47),Z3589⟩,⟨⟨(R u4 Z351 4),(R (R Z4888 u78 78) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1643 96),Z6278,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u53 Z2732 53),Z3881⟩,⟨⟨Z653,(R Z5044 u79 79),Z653,Z653⟩,⟨(R Z1945 u40 40),Z6732,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u57 Z2927 57),Z4141⟩,⟨⟨(R Z941 u27 27),(R Z5412 u90 90),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2198,(R (R Z7319 u64 64) u128 128),Z2198,Z2198⟩,(R Z3208 u128 128),(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4752 u78 78) u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1300,Z6002,Z1300,Z1300⟩,(R u121 (R u117 Z2551 117) 121),Z3674⟩,⟨⟨(R u65 Z415 65),(R Z4915 u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u106 Z1743 106),Z6350,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u53 Z2756 53),(R (R Z3994 u78 78) u93 93)⟩,⟨⟨Z669,(R Z5079 u90 90),Z669,Z669⟩,⟨(R u104 Z2013 104),(R (R Z6828 u64 64) u128 128),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u57 Z2948 57),(R Z4206 u87 87)⟩,⟨⟨(R u68 Z1002 68),Z5675,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2268 u42 42),(R (R Z7500 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3382,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4618 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1092,Z5734,Z1092,Z1092⟩,⟨(R u45 Z2356 45),(R (R Z7753 u64 64) u128 128),(R u45 Z2356 45),(R u45 Z2356 45)⟩,Z3458⟩,⟨⟨Z228,(R (R Z4795 u78 78) u90 90),Z228,Z228⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6106,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,Z2661,Z3787⟩,⟨⟨(R u4 Z554 4),(R (R Z4977 u79 79) u93 93),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1822 4),(R (R Z6489 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2809 53),(R (R Z4056 u79 79) u87 87)⟩,⟨⟨(R Z779 u32 32),(R Z5189 u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u104 Z2081 104),Z7058,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u121 Z3039 121),(R Z4280 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4692 u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1120,Z5838,Z1120,Z1120⟩,(R u47 Z2407 47),Z3540⟩,⟨⟨Z302,(R (R Z4858 u78 78) u127 127),Z302,Z302⟩,⟨Z1517,Z6214,Z1517,Z1517⟩,Z2709,Z3860⟩,⟨⟨(R u68 Z590 68),(R Z5025 u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1871,Z6634,Z1871,Z1871⟩,(R u104 Z2895 104),(R Z4109 u79 79)⟩,⟨⟨Z885,(R (R Z5362 u90 90) u127 127),Z885,Z885⟩,⟨(R u106 Z2177 106),Z7178,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3103 u128 128),(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4735 u78 78) u79 79) u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1219 96),(R Z5871 u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u47 Z2461 47),Z3596⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z4893 u78 78) u127 127),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6294,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u117 Z2738 117),Z3886⟩,⟨⟨Z657,(R Z5049 u79 79),Z657,Z657⟩,⟨(R Z1950 u40 40),(R (R Z6747 u64 64) u128 128),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u121 Z2932 121),Z4156⟩,⟨⟨Z970,(R (R Z5417 u90 90) u127 127),Z970,Z970⟩,⟨Z2225,Z7354,Z2225,Z2225⟩,Z3331,Z4470⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4761 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1310,(R (R Z6026 u64 64) u128 128),Z1310,Z1310⟩,Z2582,Z3726⟩,⟨⟨(R u65 Z424 65),(R (R Z4930 u79 79) u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u106 Z1755 106),Z6386,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u53 Z2760 53),(R Z4026 u78 78)⟩,⟨⟨Z676,(R (R Z5087 u90 90) u127 127),Z676,Z676⟩,⟨(R u104 Z2060 104),Z6859,(R u104 Z2060 104),(R u104 Z2060 104)⟩,(R u57 Z2955 57),(R Z4226 u87 87)⟩,⟨⟨(R u68 Z1010 68),(R Z5692 u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2272 106),(R (R Z7545 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3412,Z4520⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4546,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,Z5698,Z1023,Z1023⟩,⟨(R u106 Z2280 106),(R (R Z7651 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3420⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4768 u78 78) u87 87) u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u91 Z1377 91),Z6042,(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2602,Z3737⟩,⟨⟨(R u106 Z470 106),(R (R Z4941 u79 79) u90 90),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1788,Z6412,Z1788,Z1788⟩,(R u117 Z2781 117),(R Z4034 u78 78)⟩,⟨⟨(R u47 Z709 47),Z5129,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u104 Z2066 104),Z6891,(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u121 (R u106 Z2978 106) 121),(R Z4246 u87 87)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,Z5796,Z1103,Z1103⟩,⟨Z2368,(R (R Z7845 u64 64) u128 128),Z2368,Z2368⟩,Z3489⟩,⟨⟨Z254,(R (R Z4824 u78 78) u93 93),Z254,Z254⟩,⟨(R (R Z1470 u31 31) u61 61),Z6126,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,Z2671,Z3809⟩,⟨⟨(R u4 Z563 4),(R Z4999 u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1838 4),Z6518,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2820 53),(R (R Z4068 u79 79) u93 93)⟩,⟨⟨(R u96 Z804 96),(R (R Z5257 u87 87) u127 127),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7081 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3073 u64 64),(R Z4293 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4714,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1125,(R Z5849 u127 127),Z1125,Z1125⟩,(R u47 (R u45 Z2413 45) 47),Z3568⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4874 u78 78),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u93 93),Z6236,(R (R (R Z1551 u78 78) u90 90) u93 93),(R (R (R Z1551 u78 78) u90 90) u93 93)⟩,Z2716,Z3874⟩,⟨⟨(R u45 Z609 45),(R Z5037 u79 79),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u117 Z1907 117),Z6674,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2914 57),(R (R Z4120 u79 79) u127 127)⟩,⟨⟨Z913,(R Z5403 u90 90),Z913,Z913⟩,⟨(R u106 Z2185 106),(R (R Z7256 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R (R Z3180 u61 61) u64 64),(R Z4398 u93 93)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4744 u78 78) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1228 96),Z5966,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u104 Z2498 104),Z3641⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z4899 u78 78),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u65 Z1694 65),Z6318,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2747 117),(R Z3980 u78 78)⟩,⟨⟨Z662,(R Z5054 u79 79),Z662,Z662⟩,⟨Z1975,(R (R Z6778 u64 64) u128 128),Z1975,Z1975⟩,(R u121 Z2940 121),Z4174⟩,⟨⟨(R u4 Z982 4),(R (R Z5571 u93 93) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2240 u111 111),(R (R Z7394 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3355,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4602,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),Z5718,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2293,(R (R Z7684 u64 64) u128 128),Z2293,Z2293⟩,Z3427⟩,⟨⟨(R u65 Z208 65),(R (R Z4779 u78 78) u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1391 91),Z6058,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2610,Z3763⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4951 u79 79) u90 90) u127 127),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1805,Z6442,Z1805,Z1805⟩,(R u117 Z2785 117),(R Z4039 u78 78)⟩,⟨⟨(R u47 Z718 47),Z5139,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u104 Z2072 104),Z6922,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u57 Z3001 57),(R (R Z4257 u90 90) u93 93)⟩⟩,⟨⟨⟨Z35,Z4676,Z35,Z35⟩,⟨Z1110,Z5804,Z1110,Z1110⟩,(R u106 Z2391 106),Z3501⟩,⟨⟨(R Z276 u78 78),(R Z4846 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1500,Z6162,Z1500,Z1500⟩,Z2684,Z3828⟩,⟨⟨(R u68 Z577 68),(R Z5005 u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u68 Z1854 68),Z6552,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2844 117),(R Z4094 u79 79)⟩,⟨⟨(R u1 Z825 1),(R (R Z5336 u90 90) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 Z2163 106),(R (R Z7127 u64 64) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3088,(R Z4302 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4724,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R Z5859 u127 127),Z1135,Z1135⟩,(R u47 (R u45 Z2417 45) 47),Z3583⟩,⟨⟨(R u4 Z340 4),(R Z4885 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z6256,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,(R u53 Z2724 53),Z3878⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R Z5041 u79 79) u127 127),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1929,(R (R Z6698 u64 64) u128 128),Z1929,Z1929⟩,(R u57 Z2920 57),(R Z4128 u90 90)⟩,⟨⟨Z917,(R Z5408 u90 90),Z917,Z917⟩,⟨Z2189,Z7303,Z2189,Z2189⟩,(R Z3205 u128 128),(R Z4409 u93 93)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4748 u78 78) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5982,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u121 (R u117 Z2538 117) 121),Z3649⟩,⟨⟨(R u1 Z398 1),(R (R Z4907 u79 79) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1724,Z6342,Z1724,Z1724⟩,Z2753,(R (R Z3986 u78 78) u90 90)⟩,⟨⟨Z666,(R (R Z5072 u87 87) u127 127),Z666,Z666⟩,⟨(R u104 Z2007 104),Z6788,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u121 Z2945 121),(R Z4186 u127 127)⟩,⟨⟨(R u4 Z989 4),(R (R Z5583 u93 93) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2248,Z7449,Z2248,Z2248⟩,Z3373,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4610,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1087,Z5722,Z1087,Z1087⟩,⟨(R u45 Z2350 45),Z7723,(R u45 Z2350 45),(R u45 Z2350 45)⟩,Z3454⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4785 u78 78) u90 90) u93 93),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6094,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,Z2634,Z3780⟩,⟨⟨Z546,(R (R Z4974 u79 79) u93 93),Z546,Z546⟩,⟨Z1815,Z6474,Z1815,Z1815⟩,(R u117 Z2789 117),(R (R Z4048 u78 78) u127 127)⟩,⟨⟨Z762,(R Z5177 u127 127),Z762,Z762⟩,⟨(R u104 Z2078 104),(R (R Z6981 u64 64) u128 128),(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u121 Z3027 121),(R Z4268 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4682,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1116,(R Z5813 u127 127),Z1116,Z1116⟩,(R u47 (R u45 Z2404 45) 47),Z3531⟩,⟨⟨Z281,(R Z4852 u78 78),Z281,Z281⟩,⟨Z1508,Z6184,Z1508,Z1508⟩,Z2699,Z3839⟩,⟨⟨(R u68 Z586 68),(R (R Z5011 u79 79) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z6568 u64 64) u128 128),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,(R (R Z2883 u40 40) u64 64),(R Z4102 u79 79)⟩,⟨⟨Z864,(R Z5354 u90 90),Z864,Z864⟩,⟨(R u106 Z2173 106),(R (R Z7151 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R Z3100 u128 128),(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4732 u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1203 u32 32),(R Z5867 u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2454,Z3591⟩,⟨⟨(R u68 Z361 68),(R Z4889 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1644 96),Z6286,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u53 Z2735 53),Z3882⟩,⟨⟨Z654,(R (R Z5046 u79 79) u127 127),Z654,Z654⟩,⟨(R Z1946 u40 40),Z6733,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u57 Z2928 57),Z4144⟩,⟨⟨(R u91 Z952 91),(R Z5413 u90 90),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u47 Z2207 47),Z7333,(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4754 u78 78) u93 93),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1302,Z6010,Z1302,Z1302⟩,Z2560,Z3675⟩,⟨⟨(R u65 Z418 65),(R (R Z4920 u79 79) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1744,Z6354,Z1744,Z1744⟩,(R u53 Z2757 53),(R Z4001 u78 78)⟩,⟨⟨Z670,(R Z5081 u90 90),Z670,Z670⟩,⟨(R Z2029 u111 111),(R (R Z6838 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z2950 57),(R Z4210 u87 87)⟩,⟨⟨(R u68 Z1004 68),(R Z5679 u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2269 106),(R (R Z7511 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3384,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4620 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1093,(R Z5737 u127 127),Z1093,Z1093⟩,⟨(R u45 Z2357 45),(R (R Z7762 u64 64) u128 128),(R u45 Z2357 45),(R u45 Z2357 45)⟩,Z3469⟩,⟨⟨Z243,(R (R Z4797 u78 78) u90 90),Z243,Z243⟩,⟨(R u96 (R u91 Z1427 91) 96),Z6110,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,Z2665,Z3789⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4978 u79 79) u93 93) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1827 4),(R (R Z6490 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2810 53),(R (R Z4058 u79 79) u90 90)⟩,⟨⟨Z780,(R Z5191 u127 127),Z780,Z780⟩,⟨(R u104 Z2082 104),Z7064,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4693,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1121,Z5839,Z1121,Z1121⟩,(R u47 Z2409 47),Z3546⟩,⟨⟨Z303,(R Z4869 u78 78),Z303,Z303⟩,⟨Z1518,Z6218,Z1518,Z1518⟩,Z2710,Z3861⟩,⟨⟨(R u68 Z592 68),(R Z5026 u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u53 Z1874 53),Z6638,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u104 Z2897 104),(R Z4112 u79 79)⟩,⟨⟨Z888,(R Z5364 u90 90),Z888,Z888⟩,⟨(R u106 Z2178 106),(R (R Z7187 u64 64) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3104 u128 128),(R Z4385 u93 93)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4737 u78 78) u79 79) u93 93),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1222 96),(R Z5872 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2467,Z3613⟩,⟨⟨(R u68 Z371 68),(R Z4894 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1659,Z6298,Z1659,Z1659⟩,(R u117 Z2740 117),(R Z3907 u87 87)⟩,⟨⟨Z658,(R (R Z5050 u79 79) u127 127),Z658,Z658⟩,⟨(R u104 Z1961 104),(R (R Z6763 u64 64) u128 128),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 Z2933 121),Z4164⟩,⟨⟨(R u4 Z973 4),(R Z5529 u93 93),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2236 u111 111),Z7357,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3341,Z4478⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4763 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1313,Z6030,Z1313,Z1313⟩,Z2583,Z3727⟩,⟨⟨Z440,(R (R Z4935 u79 79) u87 87),Z440,Z440⟩,⟨Z1761,Z6394,Z1761,Z1761⟩,(R u53 Z2761 53),(R Z4027 u78 78)⟩,⟨⟨Z677,(R Z5111 u93 93),Z677,Z677⟩,⟨(R u104 Z2061 104),(R (R Z6868 u64 64) u128 128),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u121 Z2973 121),(R Z4228 u87 87)⟩,⟨⟨(R u68 Z1012 68),Z5693,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2274,(R (R Z7563 u64 64) u128 128),Z2274,Z2274⟩,Z3413,Z4526⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4550 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1027 53),Z5699,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2281 106),(R (R Z7666 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3422⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4770 u78 78) u87 87) u93 93),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u95 (R u91 Z1379 91) 95),Z6046,(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,Z2607,Z3738⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4945 u79 79) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1789,Z6422,Z1789,Z1789⟩,(R u117 Z2782 117),(R Z4035 u78 78)⟩,⟨⟨Z710,Z5133,Z710,Z710⟩,⟨(R u104 Z2067 104),Z6902,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u121 (R u106 Z2980 106) 121),(R Z4248 u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4658,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z5798,Z1105,Z1105⟩,(R u106 Z2385 106),Z3493⟩,⟨⟨Z264,(R (R (R Z4825 u78 78) u93 93) u127 127),Z264,Z264⟩,⟨(R (R Z1471 u31 31) u61 61),Z6130,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,Z2675,Z3823⟩,⟨⟨(R u4 Z564 4),(R Z5000 u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1848 68),Z6526,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2821 53),(R Z4080 u79 79)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5297 u87 87) u127 127),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7093,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3074 u64 64),(R Z4297 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4718 u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1126,(R Z5851 u127 127),Z1126,Z1126⟩,(R u47 (R u45 Z2414 45) 47),Z3570⟩,⟨⟨Z334,(R (R Z4875 u78 78) u127 127),Z334,Z334⟩,⟨(R u96 (R u95 Z1633 95) 96),Z6238,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,Z2717,Z3875⟩,⟨⟨(R u45 Z615 45),(R Z5038 u79 79),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u117 Z1909 117),Z6682,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2916 57),(R Z4122 u87 87)⟩,⟨⟨(R Z914 u90 90),(R Z5404 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u106 Z2186 106),(R (R Z7289 u64 64) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R (R Z3181 u61 61) u64 64),(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4745 u78 78) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1231 u87 87),Z5970,(R Z1231 u87 87),(R Z1231 u87 87)⟩,(R (R Z2503 u111 111) u128 128),Z3642⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z4900 u78 78) u127 127),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u65 Z1700 65),Z6322,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2748 117),(R (R Z3982 u78 78) u87 87)⟩,⟨⟨Z663,(R (R Z5055 u79 79) u127 127),Z663,Z663⟩,⟨Z1977,Z6779,Z1977,Z1977⟩,(R u121 Z2941 121),Z4177⟩,⟨⟨(R u4 Z984 4),(R (R Z5576 u93 93) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2241 u111 111),(R (R Z7410 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3357,Z4493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4604,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1059 117),Z5719,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u47 (R u45 Z2299 45) 47),(R (R Z7687 u64 64) u128 128),(R u47 (R u45 Z2299 45) 47),(R u47 (R u45 Z2299 45) 47)⟩,Z3428⟩,⟨⟨(R u65 Z212 65),(R (R Z4780 u78 78) u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1394,Z6074,Z1394,Z1394⟩,Z2611,Z3775⟩,⟨⟨(R u91 Z529 91),(R (R Z4968 u79 79) u93 93),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1808,(R (R Z6446 u64 64) u128 128),Z1808,Z1808⟩,(R u117 Z2786 117),(R Z4041 u78 78)⟩,⟨⟨(R u47 Z720 47),Z5141,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u104 Z2073 104),(R (R Z6931 u64 64) u128 128),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u57 Z3010 57),(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4677,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1113,(R Z5806 u127 127),Z1113,Z1113⟩,(R (R Z2398 u78 78) u109 109),Z3505⟩,⟨⟨Z277,(R Z4847 u78 78),Z277,Z277⟩,⟨Z1505,(R (R Z6166 u64 64) u128 128),Z1505,Z1505⟩,Z2693,Z3829⟩,⟨⟨(R u68 Z580 68),(R Z5006 u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6554,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,Z2859,(R Z4095 u79 79)⟩,⟨⟨(R u65 Z840 65),(R (R Z5338 u90 90) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z2164 106),Z7133,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3094,(R Z4305 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4726 u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1151 u31 31),(R Z5861 u127 127),(R Z1151 u31 31),(R Z1151 u31 31)⟩,(R u47 Z2418 47),Z3585⟩,⟨⟨(R u4 Z345 4),(R Z4886 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z6266,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,(R u53 Z2725 53),Z3879⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R Z5042 u79 79),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1931,(R (R Z6700 u64 64) u128 128),Z1931,Z1931⟩,(R u57 Z2922 57),(R Z4133 u93 93)⟩,⟨⟨(R Z938 u27 27),(R Z5409 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u47 Z2194 47),(R (R Z7306 u64 64) u128 128),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R Z3206 u128 128),(R Z4410 u93 93)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4749 u78 78) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5986,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u121 (R u117 Z2544 117) 121),Z3651⟩,⟨⟨(R u1 Z401 1),(R Z4912 u79 79),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1734 u42 42),(R (R Z6346 u64 64) u128 128),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2754 53),(R (R Z3988 u78 78) u90 90)⟩,⟨⟨Z667,(R (R Z5074 u90 90) u93 93),Z667,Z667⟩,⟨(R u104 Z2009 104),(R (R Z6792 u64 64) u128 128),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z2946,(R (R Z4190 u87 87) u90 90)⟩,⟨⟨(R u4 Z990 4),(R (R Z5585 u93 93) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2264 u42 42),(R (R Z7452 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3375,Z4501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4612,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,Z5723,Z1088,Z1088⟩,⟨(R u45 Z2351 45),(R (R Z7729 u64 64) u128 128),(R u45 Z2351 45),(R u45 Z2351 45)⟩,Z3455⟩,⟨⟨(R u65 Z219 65),(R (R Z4787 u78 78) u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1420 u32 32),(R (R Z6098 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2645,Z3783⟩,⟨⟨(R u4 Z548 4),(R (R Z4975 u79 79) u93 93),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1816,Z6478,Z1816,Z1816⟩,(R u53 Z2807 53),(R Z4052 u79 79)⟩,⟨⟨Z771,(R Z5182 u127 127),Z771,Z771⟩,⟨(R u104 Z2079 104),(R (R Z7000 u64 64) u128 128),(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u121 Z3028 121),(R Z4270 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4686,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1118,Z5814,Z1118,Z1118⟩,(R u47 (R u45 Z2405 45) 47),Z3533⟩,⟨⟨Z291,(R Z4853 u78 78),Z291,Z291⟩,⟨Z1509,Z6186,Z1509,Z1509⟩,Z2703,Z3854⟩,⟨⟨(R u68 Z587 68),(R Z5022 u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R Z6626 u64 64) u128 128),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,(R (R Z2884 u40 40) u64 64),(R Z4104 u79 79)⟩,⟨⟨Z879,(R Z5356 u90 90),Z879,Z879⟩,⟨(R u106 Z2174 106),(R (R Z7169 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R Z3101 u128 128),(R (R Z4312 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4733 u78 78) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1207 u32 32),(R Z5868 u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u47 Z2455 47),Z3594⟩,⟨⟨(R u68 Z365 68),(R Z4890 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1646 96),(R (R Z6290 u64 64) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R u53 Z2736 53) u61 61),Z3883⟩,⟨⟨Z655,(R Z5047 u79 79),Z655,Z655⟩,⟨(R Z1948 u40 40),Z6736,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R u57 Z2929 57) u61 61),Z4146⟩,⟨⟨(R u91 Z958 91),(R (R Z5414 u90 90) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2219,(R (R Z7342 u64 64) u128 128),Z2219,Z2219⟩,Z3319,(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4757 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1305,Z6014,Z1305,Z1305⟩,Z2576,Z3677⟩,⟨⟨(R u65 Z421 65),(R (R Z4926 u79 79) u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u106 Z1749 106),Z6358,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u53 Z2758 53),(R Z4024 u78 78)⟩,⟨⟨Z671,(R Z5084 u90 90),Z671,Z671⟩,⟨(R u104 Z2058 104),Z6843,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u57 Z2951 57),(R Z4212 u87 87)⟩,⟨⟨(R u68 Z1006 68),Z5687,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2270 106),(R (R Z7521 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3385,(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4650,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1098,(R Z5742 u127 127),Z1098,Z1098⟩,⟨(R u45 Z2358 45),(R (R Z7765 u64 64) u128 128),(R u45 Z2358 45),(R u45 Z2358 45)⟩,Z3470⟩,⟨⟨Z248,(R (R (R Z4798 u78 78) u90 90) u127 127),Z248,Z248⟩,⟨(R u96 Z1438 96),Z6114,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2666,Z3801⟩,⟨⟨(R u4 Z557 4),(R Z4993 u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1828 4),(R (R Z6492 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2817 53),(R (R Z4060 u79 79) u90 90)⟩,⟨⟨(R Z783 u32 32),(R Z5192 u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2083,(R (R Z7067 u64 64) u128 128),Z2083,Z2083⟩,(R u121 (R u91 Z3041 91) 121),(R Z4288 u90 90)⟩⟩,⟨⟨⟨Z88,Z4698,Z88,Z88⟩,⟨Z1122,(R Z5842 u127 127),Z1122,Z1122⟩,(R u47 Z2410 47),Z3550⟩,⟨⟨Z304,(R Z4870 u78 78),Z304,Z304⟩,⟨Z1519,Z6226,Z1519,Z1519⟩,Z2713,Z3866⟩,⟨⟨Z599,(R Z5027 u79 79),Z599,Z599⟩,⟨(R u53 (R u45 Z1879 45) 53),Z6646,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R u104 Z2901 104),(R Z4114 u79 79)⟩,⟨⟨Z897,(R Z5366 u90 90),Z897,Z897⟩,⟨(R u106 Z2180 106),Z7192,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 (R u117 Z3136 117) 121),(R Z4388 u93 93)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4739 u78 78) u79 79),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u96 Z1223 96),Z5954,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u104 Z2491 104),Z3620⟩,⟨⟨(R u68 Z372 68),(R Z4895 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u1 Z1663 1),Z6302,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2741 117),(R (R Z3976 u78 78) u79 79)⟩,⟨⟨Z659,(R Z5051 u79 79),Z659,Z659⟩,⟨(R u104 Z1962 104),Z6764,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u121 Z2935 121),Z4165⟩,⟨⟨(R u4 Z976 4),(R (R Z5531 u93 93) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2237 u111 111),Z7358,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3351,Z4486⟩⟩,⟨⟨⟨Z175,(R Z4765 u78 78),Z175,Z175⟩,⟨(R u91 Z1370 91),Z6034,(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2584,Z3729⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4936 u79 79) u87 87) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1765,(R (R Z6398 u64 64) u128 128),Z1765,Z1765⟩,(R u53 Z2762 53),(R Z4029 u78 78)⟩,⟨⟨Z678,(R Z5113 u93 93),Z678,Z678⟩,⟨(R u104 Z2062 104),(R (R Z6877 u64 64) u128 128),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u121 Z2974 121),(R Z4230 u87 87)⟩,⟨⟨(R u68 Z1013 68),Z5694,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2275,(R (R Z7577 u64 64) u128 128),Z2275,Z2275⟩,Z3415,Z4530⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18936 ok18936)
