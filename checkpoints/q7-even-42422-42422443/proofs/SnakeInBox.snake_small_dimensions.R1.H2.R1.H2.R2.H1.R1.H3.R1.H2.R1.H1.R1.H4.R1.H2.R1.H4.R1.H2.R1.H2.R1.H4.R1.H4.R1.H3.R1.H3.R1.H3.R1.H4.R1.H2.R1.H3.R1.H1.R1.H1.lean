import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s32510 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117656804573212) (lf 8117414150532183326740) (lf 155653)) (node (lf 88253503491431971867082756) (lf 16912449564) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 122609439662223) (lf 1144039658134208566) (lf 122609439662223) (lf 122609439662223)) (node (lf 1859795) (lf 138001057824824) (lf 1859795) (lf 1859795))) (node (node (lf 13624270987) (lf 136347495284741) (lf 990874387568328726) (lf 13624270987)) (node (lf 93091568007182266614972436) (lf 117658348077086) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12691900407449987498056) (lf 9298167932724164952142) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1139548161054572732) (lf 5460875833932270125068) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 84023517546408279848181766) (lf 1144027563506122757) (lf 8117414157129253093408) (lf 84023517546408279848181766)) (node (lf 138551150198964) (lf 1035945568885194796) (lf 138551150198964) (lf 138551150198964)) (node (lf 123710025212113) (lf 76972458442764) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195173) (lf 846753699920838668) (lf 3195173) (lf 3195173))) (node (node (lf 18144022454287) (lf 112155286667292) (lf 1044936275599540280) (lf 18144022454287)) (node (lf 7047159881) (lf 1116991671687888948) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 1022405086678351898) (lf 1941707) (lf 1941707)) (node (lf 3227993) (lf 747675609374965774) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1204363) (lf 927828393717252126) (lf 8191345242015231868948) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 810734797835304990) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027448521) (lf 8265105217603160948794) (lf 14027448521) (lf 14027448521)) (node (lf 16980549813) (lf 1022425979681292348) (lf 16980549813) (lf 16980549813))) (node (node (lf 43433863553039) (lf 1026919680147488820) (lf 6936804518712649908250) (lf 43433863553039)) (node (lf 34638441930775) (lf 9298185920734395400222) (lf 34638441930775) (lf 34638441930775)) (node (lf 1826911) (lf 9372062999808240975958) (lf 1826911) (lf 1826911)) (node (lf 211114689265784) (lf 7674512144379207122956) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 3825410069) (lf 16643981317) (lf 8191291205416773091360) (lf 3825410069)) (node (lf 4765294659) (lf 98959670804526) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 1130504671069667342) (lf 1859779) (lf 1859779)) (node (lf 3424565) (lf 8117504218126684389388) (lf 3424565) (lf 3424565))) (node (node (lf 52228882882575) (lf 12080021532) (lf 8117459208518689669180) (lf 52228882882575)) (node (lf 1679437) (lf 9298086853637220974644) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 1130525562596212762) (lf 8389501005) (lf 8389501005)) (node (lf 3178857) (lf 1044913185855569934) (lf 3178857) (lf 3178857)))) (node (node (node (lf 188423) (lf 102263641554988) (lf 7305631311597431685142) (lf 188423)) (node (lf 12550758563) (lf 1144001175226794014) (lf 12550758563) (lf 12550758563)) (node (lf 16443482309) (lf 9298086866831360507980) (lf 16443482309) (lf 16443482309)) (node (lf 16712130791) (lf 124807857881150) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 126452897726518) (lf 999883785980330010) (lf 5435957261)) (node (lf 16711622809) (lf 139646432821292) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 139654889193596) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293449) (lf 693631312589963276) (lf 3293449) (lf 3293449))) (node (node (lf 102815008776331) (lf 1135030260460388448) (lf 846766895805202468) (lf 102815008776331)) (node (lf 125907840344261) (lf 1008908577555300398) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563297027211302) (lf 1022408384810631188) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3350935) (lf 5903633721598635327502) (lf 3350935) (lf 3350935))) (node (node (lf 999887088878043278) (lf 927843783054671900) (lf 120952453791806) (lf 999887088878043278)) (node (lf 121509793849541) (lf 9372062981116543303732) (lf 121509793849541) (lf 121509793849541)) (node (lf 2089199) (lf 1022439171941974048) (lf 2089199) (lf 2089199)) (node (lf 3375481) (lf 693635710636474388) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1253511) (lf 98964972404782) (lf 828744798969462806) (lf 1253511)) (node (lf 3691421747) (lf 102265185058846) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 9372062994310682837068) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708437688) (lf 1022438074980466758) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1220629) (lf 1135009369739460666) (lf 7231871362397781671968) (lf 1220629)) (node (lf 1126002723126591642) (lf 139646432886828) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338137) (lf 1022395190134030348) (lf 6510338137) (lf 6510338137)) (node (lf 3162391) (lf 6125057699778824273932) (lf 3162391) (lf 3162391))) (node (node (lf 51131384569883) (lf 1144050653854679160) (lf 891803990382592038) (lf 51131384569883)) (node (lf 127008023109831) (lf 16912449582) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835916005) (lf 1022408384944848918) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457357) (lf 8117261024846317568014) (lf 3457357) (lf 3457357))) (node (node (lf 123705863954585) (lf 963883575726948380) (lf 8191345275000580702288) (lf 123705863954585)) (node (lf 8707854109071898083468) (lf 1008919572671742006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 1022420480646676518) (lf 811091) (lf 811091)) (node (lf 3473791) (lf 738671706910261268) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548875) (lf 125353386082332) (lf 936830091722735636) (lf 548875)) (node (lf 125355399856260) (lf 1117015860944044060) (lf 125355399856260) (lf 125355399856260)) (node (lf 8781587041621250719886) (lf 1144050653250650166) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007157) (lf 1022431476971077688) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 139646903238702) (lf 6936696432321592819738) (lf 1155085)) (node (lf 103915996995733) (lf 123155906297886) (lf 103915996995733) (lf 103915996995733)) (node (lf 103972048137830297584074776) (lf 126458199326806) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523604031) (lf 639588117061419020) (lf 8523604031) (lf 8523604031))) (node (node (lf 118208171532435) (lf 1008923973335646294) (lf 936836688792502304) (lf 118208171532435)) (node (lf 34638576082975) (lf 16643981356) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709958095056) (lf 1022439170599796748) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211559) (lf 8191201122429109239820) (lf 3211559) (lf 3211559))) (node (node (lf 34636831121431) (lf 126450682658844) (lf 999900278654959672) (lf 34636831121431)) (node (lf 14027399365) (lf 7896044232040197341236) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 1022418280818081818) (lf 1958091) (lf 1958091)) (node (lf 3318163) (lf 8117396132835138928654) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 1026907583170199557) (lf 6789095455934860443670) (lf 1597587)) (node (lf 15436406918) (lf 10603560990) (lf 15436406918) (lf 15436406918)) (node (lf 15101206733) (lf 126456320278586) (lf 15101206733) (lf 15101206733)) (node (lf 2023543) (lf 1130517868296405052) (lf 2023543) (lf 2023543))) (node (node (lf 81605370651179753903570950) (lf 1144013270325116980) (lf 8117396139432208695322) (lf 81605370651179753903570950)) (node (lf 93696104730989123407855654) (lf 9371981904228622581790) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825498701903) (lf 136354475212896) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162371) (lf 8559955859918876213260) (lf 3162371) (lf 3162371))) (node (node (lf 5973155865) (lf 16912523388) (lf 8191345248612301635616) (lf 5973155865)) (node (lf 14161600707) (lf 12080021550) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 124804099719182) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473719) (lf 8191345237617185357836) (lf 3473719) (lf 3473719))) (node (node (lf 88521357615247) (lf 1116991671687872540) (lf 8191291220809935880252) (lf 88521357615247)) (node (lf 51132458688525) (lf 123157382692916) (lf 51132458688525) (lf 51132458688525)) (node (lf 2072813) (lf 1022418281220735008) (lf 2072813) (lf 2072813)) (node (lf 3391851) (lf 6124994653782087483412) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1237127) (lf 1105964) (lf 8191075027137100775446) (lf 1237127)) (node (lf 33538124849165) (lf 8412526032412612132894) (lf 33538124849165) (lf 33538124849165)) (node (lf 134155184259268) (lf 123158993305676) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577781975) (lf 138003473989694) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 139646903238710) (lf 8191291202118238208026) (lf 1812111379)) (node (lf 94905178124558541550665770) (lf 927840484519739436) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202699514015) (lf 9372063005305799114848) (lf 140202699514015) (lf 140202699514015)) (node (lf 3244301) (lf 8191048000041778364428) (lf 3244301) (lf 3244301))) (node (node (lf 102265185853578) (lf 1135032458745249797) (lf 8191246171619522560036) (lf 102265185853578)) (node (lf 1630279) (lf 1144016568389681198) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 1130506870495608852) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227973) (lf 675618013592076302) (lf 3227973) (lf 3227973))) (node (node (lf 18144022470681) (lf 1026922976333217820) (lf 7674737355146901635140) (lf 18144022470681)) (node (lf 130306155323589) (lf 1026922976333217846) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040927441) (lf 1022418281489170468) (lf 16040927441) (lf 16040927441)) (node (lf 3219847) (lf 8191048004439824875540) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1646745) (lf 102263641554990) (lf 8560117995003019984918) (lf 1646745)) (node (lf 12148170915) (lf 9371783745845017919518) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 8412679181188222074958) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024123) (lf 138002668650576) (lf 1024123) (lf 1024123))) (node (node (lf 10182836931263069331460) (lf 13691297868) (lf 6936804522011184791584) (lf 10182836931263069331460)) (node (lf 68723570860085) (lf 1116994970222805036) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 1022405085738827788) (lf 6510338081) (lf 6510338081)) (node (lf 3293463) (lf 738667310608580620) (lf 3293463) (lf 3293463))) (node (node (lf 33537319477261) (lf 810734797835190300) (lf 1044926379994890278) (lf 33537319477261)) (node (lf 8486466157489772093574) (lf 1035953265466703918) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638241481) (lf 846759199962005526) (lf 15638241481) (lf 15638241481)) (node (lf 3440975) (lf 6936696425724523053070) (lf 3440975) (lf 3440975))) (node (node (lf 2617548835) (lf 1135020364117164060) (lf 2617548835) (lf 2617548835)) (node (lf 52232238784527) (lf 1035945568885194806) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023669) (lf 1022424878693253158) (lf 2023669) (lf 2023669)) (node (lf 3342721) (lf 7231871355800711905300) (lf 3342721) (lf 3342721))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523932) (lf 1044916484390240276) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1135032458745249820) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 9150503897146556252218) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 1022439173552586808) (lf 8389566517) (lf 8389566517))) (node (node (lf 42334217805837) (lf 837768495663366196) (lf 8117288053041151606810) (lf 42334217805837)) (node (lf 103915996881045) (lf 139648580960286) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332555702301) (lf 8412724221582542372950) (lf 53332555702301) (lf 53332555702301)) (node (lf 140204511772894) (lf 8190993956846249820172) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 963857191877664902) (lf 1135024762902249558) (lf 1044923081460006944) (lf 963857191877664902)) (node (lf 69823216672815) (lf 1144037459110920236) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709957996704) (lf 1022401787338113038) (lf 123709957996704) (lf 123709957996704)) (node (lf 3440941) (lf 990868890009976844) (lf 3440941) (lf 3440941))) (node (node (lf 52231030448159) (lf 3624255516) (lf 891816085010497596) (lf 52231030448159)) (node (lf 1663051) (lf 9297996781644673400884) (lf 1663051) (lf 1663051)) (node (lf 2056395) (lf 137999044558874) (lf 2056395) (lf 2056395)) (node (lf 3391845) (lf 8117414147233648443406) (lf 3391845) (lf 3391845)))) (node (node (node (lf 172037) (lf 1144001175697211422) (lf 693636811892932630) (lf 172037)) (node (lf 7046766631) (lf 1144001175226777630) (lf 7046766631) (lf 7046766631)) (node (lf 1761491) (lf 8412724206189379584058) (lf 1761491) (lf 1761491)) (node (lf 8121147447) (lf 990895278759051324) (lf 8121147447) (lf 8121147447))) (node (node (lf 86871016292486) (lf 112159112134710) (lf 846761398247063578) (lf 86871016292486)) (node (lf 66524279136309) (lf 98959536537644) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232641437727) (lf 136354743648356) (lf 52232641437727) (lf 52232641437727)) (node (lf 3416479) (lf 675616915825278988) (lf 3416479) (lf 3416479))) (node (node (lf 10805780629) (lf 17046683655) (lf 747687702258040868) (lf 10805780629)) (node (lf 11953832472922519257092) (lf 102258474139694) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307766132933) (lf 124804099932174) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277113) (lf 5903624714399380570126) (lf 3277113) (lf 3277113))) (node (node (lf 122606352326799) (lf 113254932594716) (lf 8191345264005464424508) (lf 122606352326799)) (node (lf 51132458639373) (lf 138550545711156) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484301) (lf 124805307678752) (lf 16980484301) (lf 16980484301)) (node (lf 3285391) (lf 7674521155976508391444) (lf 3285391) (lf 3285391)))) (node (node (node (lf 204817) (lf 126452897726508) (lf 738672806421889046) (lf 204817)) (node (lf 11068532865973856059404) (lf 837756396002263070) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1098999269451923604) (lf 138552156323916) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121032761) (lf 1022425980218163268) (lf 8121032761) (lf 8121032761))) (node (node (lf 12013707411) (lf 963872583899070522) (lf 6125057710773940551712) (lf 12013707411)) (node (lf 103916399648939) (lf 1135006070465789996) (lf 103916399648939) (lf 103916399648939)) (node (lf 1144037465621381278) (lf 9372063007504822370404) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244303) (lf 6936696424625011425292) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 1144039658604183652) (lf 6936804525309719674918) (lf 18143888236557)) (node (lf 98531217821732469624815622) (lf 13825065006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1022431474555158548) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 8117243010447808053262) (lf 3162439) (lf 3162439))) (node (node (lf 53328528777233) (lf 963882476215304220) (lf 990899676335767620) (lf 53328528777233)) (node (lf 121509793800333) (lf 13690830902) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941737) (lf 1022424878559035428) (lf 1941737) (lf 1941737)) (node (lf 3441021) (lf 6936696429023057936404) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1812045835) (lf 376837) (lf 8117414151631694954518) (lf 1812045835)) (node (lf 837768498751226002) (lf 9150503881753393463326) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804116066455) (lf 123159127523406) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 1044959922079203408) (lf 2089211) (lf 2089211))) (node (node (lf 810731505810817156) (lf 1117004866700378188) (lf 8117396142730743578656) (lf 810731505810817156)) (node (lf 33538661785629) (lf 1008918473160097836) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510321745) (lf 846753702403866636) (lf 6510321745) (lf 6510321745)) (node (lf 3522845) (lf 8117315066942334484492) (lf 3522845) (lf 3522845))) (node (node (lf 51129237020685) (lf 10603446300) (lf 846777889176649784) (lf 51129237020685)) (node (lf 5436416071) (lf 1135043453861691438) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 137998776123414) (lf 893003) (lf 893003)) (node (lf 3211601) (lf 8117288046444081840142) (lf 3211601) (lf 3211601))) (node (node (lf 11476983971) (lf 1035945568885194780) (lf 11476983971) (lf 11476983971)) (node (lf 114912858300615) (lf 15435874358) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007219) (lf 1130517866820010022) (lf 2007219) (lf 2007219)) (node (lf 117656804573189) (lf 828743699457835028) (lf 117656804573189) (lf 117656804573189))))) (node (node (node (node (lf 1138823) (lf 86870344450078) (lf 8117504222524730900500) (lf 1138823)) (node (lf 56628540203047) (lf 1144040757645852700) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396644407632368042000) (lf 8265069188806141919290) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2040053) (lf 138001326260284) (lf 2040053) (lf 2040053))) (node (node (lf 112159649513604) (lf 12080685108) (lf 738675005445144602) (lf 112159649513604)) (node (lf 9002839869819446395028) (lf 9298167906335885885470) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980386013) (lf 9150611998930776129622) (lf 16980386013) (lf 16980386013)) (node (lf 8523849825) (lf 6124985642184786214924) (lf 8523849825) (lf 8523849825))) (node (node (lf 2214797335) (lf 15301910628) (lf 891800693055733792) (lf 2214797335)) (node (lf 12685090977) (lf 1144040757645852716) (lf 12685090977) (lf 12685090977)) (node (lf 811075) (lf 1022407284896333838) (lf 811075) (lf 811075)) (node (lf 3440943) (lf 8560172032700990390284) (lf 3440943) (lf 3440943))) (node (node (lf 34636696870927) (lf 138546786975772) (lf 999902477678002236) (lf 34636696870927)) (node (lf 13758980235) (lf 8412634130898297126964) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 124804905238554) (lf 1941613) (lf 1941613)) (node (lf 3359079) (lf 990869989521604622) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1220741) (lf 98965106622508) (lf 6125039690877872898070) (lf 1220741)) (node (lf 1400875) (lf 10603577374) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 9298276008120105762874) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 1022439173821022268) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140973581) (lf 1105974) (lf 891797393312825370) (lf 1140973581)) (node (lf 11511308765289616048152) (lf 376876) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140202833862871) (lf 138553901154406) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178761) (lf 5903651734897633214476) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 1035951068523839584) (lf 8560036937906308562980) (lf 1269787)) (node (lf 13490495683) (lf 136347495350318) (lf 13490495683) (lf 13490495683)) (node (lf 9003074083391570215076) (lf 1044959917650018318) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440955) (lf 7674512145478718750734) (lf 3440955) (lf 3440955))) (node (node (lf 122606218043535) (lf 125351036895260) (lf 999907975236206654) (lf 122606218043535)) (node (lf 100344827939109294114897932) (lf 9371954894725486215220) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735119) (lf 1022431475360464928) (lf 8523735119) (lf 8523735119)) (node (lf 3424627) (lf 5903651739295679725588) (lf 3424627) (lf 3424627)))) (node (node (node (lf 598041) (lf 138547525812268) (lf 7305658333195195957270) (lf 598041)) (node (lf 11142328850567594852390) (lf 1026907583170396190) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 52232775721031) (lf 9371972922318135263308) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905775456441) (lf 1022439174357893188) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161207443) (lf 1026922978682372154) (lf 8560027928508030550048) (lf 14161207443)) (node (lf 1126003273486450858) (lf 442412) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332690051161) (lf 9372081023002843512934) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227925) (lf 720652912099065868) (lf 3227925) (lf 3227925))) (node (node (lf 33537051025429) (lf 1144040758250029158) (lf 846767993571999782) (lf 33537051025429)) (node (lf 118211393167559) (lf 15033172014) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751456828358694338600) (lf 1130488178931875862) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293511) (lf 6936669404126758780942) (lf 3293511) (lf 3293511))) (node (node (lf 10625756950164884652048) (lf 1035940071326973980) (lf 8191345269503022563398) (lf 10625756950164884652048)) (node (lf 8117504253868195217548) (lf 1135019264605519926) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974965) (lf 1022438072698765348) (lf 974965) (lf 974965)) (node (lf 3359103) (lf 8117288049742616723476) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11476770955) (lf 123154362794030) (lf 990874387568115734) (lf 11476770955)) (node (lf 31339638464533) (lf 113260301500446) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 138552290541646) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389369917) (lf 127558583386200) (lf 8389369917) (lf 8389369917))) (node (node (lf 47832447049751) (lf 13825064965) (lf 7231970441589584003104) (lf 47832447049751)) (node (lf 12685107381) (lf 1135020364117164076) (lf 12685107381) (lf 12685107381)) (node (lf 53332287299617) (lf 124803965501452) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 828739303156154380) (lf 3277089) (lf 3277089))) (node (node (lf 85837127663781805736280076) (lf 1144001175226662940) (lf 8560136028093227171896) (lf 85837127663781805736280076)) (node (lf 5973286981) (lf 918833285130797108) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 124804636803094) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424599) (lf 8191093037137563779086) (lf 3424599) (lf 3424599))) (node (node (lf 1351717) (lf 15033171996) (lf 1351717) (lf 1351717)) (node (lf 114912858267791) (lf 1026943867054456886) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023603) (lf 846777891659677752) (lf 2023603) (lf 2023603)) (node (lf 98959536390151) (lf 8191183112428646236180) (lf 98959536390151) (lf 98959536390151)))))) (node (node (node (node (node (lf 90119) (lf 1089564) (lf 8191201126827155750932) (lf 90119)) (node (lf 88255274414891845003001860) (lf 17046683676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131406606491791) (lf 1117019159478976566) (lf 131406606491791) (lf 131406606491791)) (node (lf 1859763) (lf 1022424879901212728) (lf 1859763) (lf 1859763))) (node (node (lf 11476885643) (lf 138546786975749) (lf 999881586957287446) (lf 11476885643)) (node (lf 93091568025196665124454420) (lf 8265105202209998159902) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691792317210438467608) (lf 9298276019115222040654) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1139548160517701820) (lf 5903597691702104670220) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 87421443301523) (lf 1144027564110495822) (lf 8191201133424225517600) (lf 87421443301523)) (node (lf 34638576148527) (lf 15033172012) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212065) (lf 124803965714444) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260709) (lf 7674692288364302270476) (lf 3260709) (lf 3260709))) (node (node (lf 34636831121435) (lf 117653515894812) (lf 8560181064089500958776) (lf 34636831121435)) (node (lf 13490512069) (lf 1135006070465806388) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 1130491477735243802) (lf 1941675) (lf 1941675)) (node (lf 3277145) (lf 6936804512115580141582) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335435) (lf 963857190736281630) (lf 8560289130689348747284) (lf 1335435)) (node (lf 11208507526) (lf 837756396002181150) (lf 11208507526) (lf 11208507526)) (node (lf 15101206735) (lf 9298122885732774887482) (lf 15101206735) (lf 15101206735)) (node (lf 2007269) (lf 1130512370738184252) (lf 2007269) (lf 2007269))) (node (node (lf 43432789794827) (lf 1035926879268028468) (lf 828746997992718362) (lf 43432789794827)) (node (lf 31339772698647) (lf 9371972897029367824414) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690001999) (lf 9372081014206750490710) (lf 53332690001999) (lf 53332690001999)) (node (lf 211114689265760) (lf 666609716570521612) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 5972893717) (lf 16644087928) (lf 990879885126467616) (lf 5972893717)) (node (lf 13356277955) (lf 837768490630152238) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 846754801915494414) (lf 1859747) (lf 1859747)) (node (lf 3473717) (lf 990868890010189836) (lf 3473717) (lf 3473717))) (node (node (lf 52231030431767) (lf 1008905279020367900) (lf 8191246184813662093372) (lf 52231030431767)) (node (lf 44535388921925) (lf 117659824472116) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389500973) (lf 1044959918455324698) (lf 8389500973) (lf 8389500973)) (node (lf 3260777) (lf 8191345238716696985614) (lf 3260777) (lf 3260777)))) (node (node (node (lf 319495) (lf 112159112134700) (lf 7674566193072293806102) (lf 319495)) (node (lf 12550758539) (lf 810734797969588254) (lf 12550758539) (lf 12550758539)) (node (lf 14832672917) (lf 117661435084876) (lf 14832672917) (lf 14832672917)) (node (lf 16712130775) (lf 124808529051710) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436088337) (lf 136348368306230) (lf 1044919782925123610) (lf 5436088337)) (node (lf 136351858458776) (lf 98959670804524) (lf 136351858458776) (lf 136351858458776)) (node (lf 140202699579599) (lf 9371972933313251541088) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326217) (lf 7674539165976971395084) (lf 3326217) (lf 3326217))) (node (node (lf 837756402512576650) (lf 1144037459715145824) (lf 8191201135623248773156) (lf 837756402512576650)) (node (lf 15369576645) (lf 1026922976333217838) (lf 15369576645) (lf 15369576645)) (node (lf 131407277777095) (lf 1022418280415428628) (lf 131407277777095) (lf 131407277777095)) (node (lf 3547567) (lf 6124994650483552600078) (lf 3547567) (lf 3547567))) (node (node (lf 999887088878010510) (lf 963872580610506780) (lf 122052099637310) (lf 999887088878010510)) (node (lf 112713566560397) (lf 9372080995515052818484) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958095) (lf 1130525562998865952) (lf 1958095) (lf 1958095)) (node (lf 3424633) (lf 7674539170375017906196) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1646727) (lf 8925921326) (lf 7674674279463350894614) (lf 1646727)) (node (lf 3959857203) (lf 8264979101420431556638) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 9372081008709192351820) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1121531563521933496) (lf 1022439174492110918) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 83417800140907063963435012) (lf 1144016568860000314) (lf 747685504979615776) (lf 83417800140907063963435012)) (node (lf 1548349) (lf 918836583665713196) (lf 1548349) (lf 1548349)) (node (lf 53332690018337) (lf 1022398488668962828) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211543) (lf 6936714439023520940044) (lf 3211543) (lf 3211543))) (node (node (lf 18143888187405) (lf 1144052852273938437) (lf 936839987327385638) (lf 18143888187405)) (node (lf 7896134315035445444742) (lf 17046683694) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016103) (lf 1130494776001740822) (lf 16712016103) (lf 16712016103)) (node (lf 3490125) (lf 8191048001141289992206) (lf 3490125) (lf 3490125))) (node (node (lf 15100813471) (lf 13825064988) (lf 999920069864292440) (lf 15100813471)) (node (lf 1695823) (lf 1117005965339246646) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 1130506871703568422) (lf 811059) (lf 811059)) (node (lf 3539327) (lf 6789149498030877360148) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286739) (lf 126452763508764) (lf 81369766543380) (lf 286739)) (node (lf 1026919682161262724) (lf 1135030259721961500) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8781650092566125297806) (lf 1144052852273938486) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389599349) (lf 1130517868027969592) (lf 8389599349) (lf 8389599349))) (node (node (lf 15944059559947) (lf 139647037456430) (lf 720660606935629850) (lf 15944059559947)) (node (lf 99517816152213) (lf 126454441230366) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691900407449987383320) (lf 136353804124246) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 115457101795695841518534718) (lf 7674485122781442850828) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 711652314142883974) (lf 1026938371845161046) (lf 87966836310048) (lf 711652314142883974)) (node (lf 69823216705583) (lf 16912449580) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976714698912) (lf 1044959917515800588) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227943) (lf 8560136003903971360780) (lf 3227943) (lf 3227943))) (node (node (lf 52229017165847) (lf 136347495268380) (lf 8560280143281303289912) (lf 52229017165847)) (node (lf 15638012101) (lf 102266661453876) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 846761398985261082) (lf 1958059) (lf 1958059)) (node (lf 3375457) (lf 8191183109130111352846) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597603) (lf 1116979577059786757) (lf 6936669408524805292054) (lf 1597603)) (node (lf 126455045701766) (lf 1008893184392396830) (lf 126455045701766) (lf 126455045701766)) (node (lf 15101206729) (lf 136351925076026) (lf 15101206729) (lf 15101206729)) (node (lf 8523817079) (lf 103360737509436) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723237347941498886) (lf 102263507337270) (lf 8560117997202043240474) (lf 81605370723237347941498886)) (node (lf 93696104730989123407855638) (lf 9298275992726942973982) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332689936415) (lf 138553498501216) (lf 53332689936415) (lf 53332689936415)) (node (lf 3195139) (lf 6124994649384040972300) (lf 3195139) (lf 3195139))) (node (node (lf 10268893333) (lf 16912539772) (lf 8560280130087163756576) (lf 10268893333)) (node (lf 14161633475) (lf 1008905279020367918) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 1022424877082640398) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178809) (lf 8560280119092047478796) (lf 3178809) (lf 3178809))) (node (node (lf 122606352326811) (lf 1135006070465789980) (lf 990895278289256508) (lf 122606352326811)) (node (lf 51132727140421) (lf 125356405981236) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941709) (lf 846764697520144416) (lf 1941709) (lf 1941709)) (node (lf 3457387) (lf 6789077440436839301140) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1368199) (lf 123154362794028) (lf 8560009908611962896406) (lf 1368199)) (node (lf 11068316684945203691532) (lf 9150395795362336374814) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 120960373522580) (lf 125358016593996) (lf 120960373522580) (lf 120960373522580)) (node (lf 1144050661371723990) (lf 124809468690494) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1812127763) (lf 139647037456438) (lf 990876586591584282) (lf 1812127763)) (node (lf 94905178124558541550665754) (lf 963869282075574316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621446862) (lf 9372081019704308629600) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326221) (lf 8559982881516640485388) (lf 3326221) (lf 3326221))) (node (node (lf 102264984453258) (lf 1135032459349426276) (lf 8191291207615796346916) (lf 102264984453258)) (node (lf 56630687948871) (lf 13690830894) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 137998641905684) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260741) (lf 7305586271203111387150) (lf 3260741) (lf 3260741))) (node (node (lf 18144022470673) (lf 1116994970222805020) (lf 891820484265033796) (lf 18144022470673)) (node (lf 114912724033677) (lf 1116994970222805046) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958121) (lf 846766896543399972) (lf 1958121) (lf 1958121)) (node (lf 3375485) (lf 8559982885914686996500) (lf 3375485) (lf 3375485)))) (node (node (node (lf 109961364422788) (lf 112155286683653) (lf 846759197478977558) (lf 109961364422788)) (node (lf 12148170899) (lf 112160789856286) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 8486466157483194499150) (lf 135804653068487) (lf 135804653068487)) (node (lf 1040507) (lf 1022438075651555408) (lf 1040507) (lf 1040507))) (node (node (lf 10268876947) (lf 13691314252) (lf 828750296527601696) (lf 10268876947)) (node (lf 33539064438813) (lf 1135009369000722476) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555800657) (lf 1022407284762116108) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326231) (lf 6936723446222775697420) (lf 3326231) (lf 3326231))) (node (node (lf 51129505521677) (lf 86865042718748) (lf 936839987864404006) (lf 51129505521677)) (node (lf 8486466157489704943750) (lf 1144039658134208558) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016073) (lf 1022420479572934678) (lf 16712016073) (lf 16712016073)) (node (lf 3457359) (lf 720654009865863182) (lf 3457359) (lf 3457359))) (node (node (lf 11208532131) (lf 1144027563506122780) (lf 11208532131) (lf 11208532131)) (node (lf 52232104501263) (lf 1117010363385823286) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056437) (lf 1022425978204897318) (lf 2056437) (lf 2056437)) (node (lf 9060073477) (lf 8117315071340380995604) (lf 9060073477) (lf 9060073477))))) (node (node (node (node (lf 1138821) (lf 138547525812252) (lf 7305793440084505690132) (lf 1138821)) (node (lf 30239724216359) (lf 1144039658134208540) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750412365) (lf 9298077849736501100602) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852564533) (lf 1044959920468590648) (lf 7852564533) (lf 7852564533))) (node (node (lf 80999653353768227677749252) (lf 837768495797583924) (lf 8191075029336124031002) (lf 80999653353768227677749252)) (node (lf 6936804533563976614036) (lf 8412724190796216795166) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725987057693) (lf 8486511197877514797142) (lf 68725987057693) (lf 68725987057693)) (node (lf 140204511707358) (lf 5682263784414951669772) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 963857191810515078) (lf 1144031962157006934) (lf 7674728328156437577760) (lf 963857191810515078)) (node (lf 69823216672799) (lf 1144039658134208556) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709823778976) (lf 1130488178395004942) (lf 123709823778976) (lf 123709823778976)) (node (lf 3457325) (lf 999876089398935564) (lf 3457325) (lf 3457325))) (node (node (lf 17044242358287) (lf 113254932529180) (lf 936852081955291196) (lf 17044242358287)) (node (lf 5302231115) (lf 9371783757939645825076) (lf 5302231115) (lf 5302231115)) (node (lf 2056363) (lf 1022424877887946778) (lf 2056363) (lf 2056363)) (node (lf 3424613) (lf 8191201123528620867598) (lf 3424613) (lf 3424613)))) (node (node (node (lf 303109) (lf 8925855788) (lf 8117261029244364079126) (lf 303109)) (node (lf 3825541157) (lf 810734797835321374) (lf 3825541157) (lf 3825541157)) (node (lf 1728707) (lf 9298167921729048674362) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 1022438074309378108) (lf 8523800679) (lf 8523800679))) (node (node (lf 927828394254614662) (lf 113258757996598) (lf 8117414153830718210074) (lf 927828394254614662)) (node (lf 11511025036863824265240) (lf 3624255532) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825364418591) (lf 138553766936676) (lf 69825364418591) (lf 69825364418591)) (node (lf 3482023) (lf 8117243009348296425484) (lf 3482023) (lf 3482023))) (node (node (lf 12416393365) (lf 17046757502) (lf 7674593222366639472676) (lf 12416393365)) (node (lf 11953940559313576148996) (lf 117653515976750) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108474179749) (lf 1022438071222370318) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309881) (lf 6789068429939049660430) (lf 3309881) (lf 3309881))) (node (node (lf 87421577519247) (lf 117653515976732) (lf 8560280145480326545468) (lf 87421577519247)) (node (lf 100344237589254090412032012) (lf 139650057355316) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735143) (lf 137999447212064) (lf 8523735143) (lf 8523735143)) (node (lf 3482023) (lf 675621313871790100) (lf 3482023) (lf 3482023)))) (node (node (node (lf 335889) (lf 136347495268357) (lf 6936723451720333836310) (lf 335889)) (node (lf 90673421238057828838834188) (lf 963857187447685150) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 134155184144532) (lf 139651667968076) (lf 134155184144532) (lf 134155184144532)) (node (lf 8120901689) (lf 1022431477776384068) (lf 8120901689) (lf 8120901689))) (node (node (lf 14161191059) (lf 12483338298) (lf 6936714450018637217824) (lf 14161191059)) (node (lf 103916399648923) (lf 1144013269854748716) (lf 103916399648923) (lf 103916399648923)) (node (lf 9371954918370892693662) (lf 9372081021903331885156) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326223) (lf 720652910354235404) (lf 3326223) (lf 3326223))) (node (node (lf 33537319477275) (lf 1144039658738401380) (lf 828753595062485030) (lf 33537319477275)) (node (lf 98531217821735768226848774) (lf 1008919572671741998) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 124804502585364) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211591) (lf 8191029986742780477454) (lf 3211591) (lf 3211591))) (node (node (lf 10625473221738958618640) (lf 13690830876) (lf 1044942872669519940) (lf 10625473221738958618640)) (node (lf 130305886822541) (lf 1008918473160097846) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941713) (lf 1022425978070679588) (lf 1941713) (lf 1941713)) (node (lf 3473789) (lf 720657308400746516) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1812062219) (lf 1089582) (lf 8191201127926667378710) (lf 1812062219)) (node (lf 1482805) (lf 9298077834343338311710) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951430) (lf 125358150811726) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056379) (lf 124809334456408) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 1135019265344110668) (lf 8191183119025716002848) (lf 1237015)) (node (lf 68723570810925) (lf 1144026463994478636) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555735073) (lf 1022420478901846028) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178785) (lf 6936804511016068513804) (lf 3178785) (lf 3178785))) (node (node (lf 51131384569877) (lf 1008893184392282140) (lf 846777890921480248) (lf 51131384569877)) (node (lf 5973286983) (lf 1144050653250650158) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 1022424877619511318) (lf 892971) (lf 892971)) (node (lf 3244369) (lf 8191075022739054264334) (lf 3244369) (lf 3244369))) (node (node (lf 12013854883) (lf 1117010363385823260) (lf 12013854883) (lf 12013854883)) (node (lf 122609573945547) (lf 16643981366) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056439) (lf 124805710544934) (lf 2056439) (lf 2056439)) (node (lf 139647037456389) (lf 7674674278363839266836) (lf 139647037456389) (lf 139647037456389))))) (node (node (node (node (lf 1204359) (lf 86870478733342) (lf 990873288056700948) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1135043453861691420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 123709085573325) (lf 9150512904345811009594) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712114357) (lf 882808887701962812) (lf 16712114357) (lf 16712114357))) (node (node (lf 13691363460) (lf 12080701492) (lf 6789149501329412243482) (lf 13691363460)) (node (lf 9002857884217955877012) (lf 9371954882630858309662) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103322218701) (lf 9150621006130030886998) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523817057) (lf 6789068428839538032652) (lf 8523817057) (lf 8523817057))) (node (node (lf 3825410071) (lf 15301927012) (lf 8117459193125526880288) (lf 3825410071)) (node (lf 1548449) (lf 1135043453861691436) (lf 1548449) (lf 1548449)) (node (lf 811043) (lf 1022408384407977998) (lf 811043) (lf 811043)) (node (lf 3457327) (lf 7674737324360576057356) (lf 3457327) (lf 3457327))) (node (node (lf 52228882915343) (lf 139646432821276) (lf 1044938474622795836) (lf 52228882915343)) (node (lf 13893198019) (lf 8486421107193269551156) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 1022438072027676698) (lf 8389501029) (lf 8389501029)) (node (lf 3408231) (lf 999877188910563342) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1351813) (lf 8925921324) (lf 6789122477532624715798) (lf 1351813)) (node (lf 3154485291) (lf 1008893184392413214) (lf 3154485291) (lf 3154485291)) (node (lf 14832787653) (lf 9372062984415078187066) (lf 14832787653) (lf 14832787653)) (node (lf 7986798647) (lf 1044938474623098940) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731791) (lf 123154228576310) (lf 936833390257618970) (lf 2214731791)) (node (lf 12416622745) (lf 123151745138732) (lf 12416622745) (lf 12416622745)) (node (lf 123710025162911) (lf 139653412798566) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211529) (lf 6125012663782550487052) (lf 3211529) (lf 3211529))) (node (node (lf 17044376608787) (lf 1035951068658057312) (lf 828752495550857252) (lf 17044376608787)) (node (lf 13758931139) (lf 138546787041326) (lf 13758931139) (lf 13758931139)) (node (lf 57731273252903) (lf 1022401787740766228) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 8117234003248553295886) (lf 3473723) (lf 3473723))) (node (node (lf 720663361889681550) (lf 136347495350300) (lf 114355115524158) (lf 720663361889681550)) (node (lf 114912724082885) (lf 9298194940028278063156) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 124805307891744) (lf 8523735087) (lf 8523735087)) (node (lf 3473779) (lf 6125012668180596998164) (lf 3473779) (lf 3473779)))) (node (node (node (lf 598057) (lf 139646432804869) (lf 7674593214670058078230) (lf 598057)) (node (lf 11142328850567594852366) (lf 1116979577059983390) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 52232775720983) (lf 9150621000632472748108) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905641238713) (lf 1044959921273897028) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013756563) (lf 1035930177802911802) (lf 6789149504627947126816) (lf 12013756563)) (node (lf 1126003273486450842) (lf 123151745204268) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690051153) (lf 9372081032898448162936) (lf 53332690051153) (lf 53332690051153)) (node (lf 3277077) (lf 8117288045344570212364) (lf 3277077) (lf 3277077))) (node (node (lf 51129237069845) (lf 1135043453861691397) (lf 8117414160427787976742) (lf 51129237069845)) (node (lf 127008023060679) (lf 15301640238) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757367775272) (lf 1022405086409916438) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3342663) (lf 693632412101591054) (lf 3342663) (lf 3342663))) (node (node (lf 10625756950164884619280) (lf 1117004865827602460) (lf 990906273405534288) (lf 10625756950164884619280)) (node (lf 8707800064226900869260) (lf 1144026463994478646) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 1044959919126413348) (lf 958563) (lf 958563)) (node (lf 3383707) (lf 8191075026037589147668) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13624254603) (lf 125353251864622) (lf 999881586957074454) (lf 13624254603)) (node (lf 33538661720085) (lf 8265069173412979130398) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553853078) (lf 139651802185806) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852565098911132447113276) (lf 1022439175968505948) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 84022336846697872777953286) (lf 13825531982) (lf 7305757417884556427296) (lf 84022336846697872777953286)) (node (lf 16980091067) (lf 1144027563506122796) (lf 16980091067) (lf 16980091067)) (node (lf 6510288929) (lf 1022424876948422668) (lf 6510288929) (lf 6510288929)) (node (lf 3293473) (lf 8117396131735627300876) (lf 3293473) (lf 3293473))) (node (node (lf 85837127663780156267462668) (lf 98959536521244) (lf 936849882932035640) (lf 85837127663780156267462668)) (node (lf 7047028805) (lf 963869282075590708) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 1022438071759241238) (lf 1958125) (lf 1958125)) (node (lf 3473751) (lf 6936723447322287325198) (lf 3473751) (lf 3473751))) (node (node (lf 29140078370853) (lf 15301640220) (lf 29140078370853) (lf 29140078370853)) (node (lf 122609573945487) (lf 1135030259721961526) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056419) (lf 1022420481854636088) (lf 2056419) (lf 2056419)) (node (lf 9060139036) (lf 8560117993903508357140) (lf 9060139036) (lf 9060139036)))))) (node (node (node (node (node (lf 548871) (lf 1105948) (lf 8560136008302017871892) (lf 548871)) (node (lf 125906229436579) (lf 1026943867054456860) (lf 125906229436579) (lf 125906229436579)) (node (lf 8781650092566125297862) (lf 1135033558256894006) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1728691) (lf 1022425979412856888) (lf 1728691) (lf 1728691))) (node (node (lf 13624369291) (lf 138547525812270) (lf 6125039693076896153626) (lf 13624369291)) (node (lf 101716973740181) (lf 9298122870339612098590) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900407449987498008) (lf 123159664394326) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 9335178535360133824700) (lf 6124958620587021942796) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118207768879251) (lf 14362001413) (lf 8560136014899087638560) (lf 118207768879251)) (node (lf 34638576148511) (lf 15301640236) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025113761) (lf 1022438071088152588) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309861) (lf 846753701665669132) (lf 3309861) (lf 3309861))) (node (node (lf 52229017165851) (lf 360476) (lf 936849883469054008) (lf 52229017165851)) (node (lf 14027399367) (lf 1144013269854765108) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 1022407285701640218) (lf 1958115) (lf 1958115)) (node (lf 3293529) (lf 828740400922951694) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1597579) (lf 10604306462) (lf 5903651740395191353366) (lf 1597579)) (node (lf 126455045701766) (lf 918821190502809630) (lf 126455045701766) (lf 126455045701766)) (node (lf 123709085556937) (lf 123157785346106) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443547829) (lf 936852083230507068) (lf 16443547829) (lf 16443547829))) (node (node (lf 43433863667727) (lf 1035926879402246196) (lf 7674674281662374150170) (lf 43433863667727)) (node (lf 30239992635415) (lf 9150620975343705309214) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701911) (lf 125359358771296) (lf 69825498701911) (lf 69825498701911)) (node (lf 211114689232992) (lf 8117234002149041668108) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 3825475609) (lf 16644104312) (lf 999887084515426336) (lf 3825475609)) (node (lf 13624713411) (lf 918833285130780718) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1022420479036063758) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 999876089399148556) (lf 3522869) (lf 3522869))) (node (node (lf 52231030431759) (lf 1026919677798285340) (lf 936852082492309564) (lf 52231030431759)) (node (lf 51132458688581) (lf 8265105214304626065460) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315497005) (lf 1022407286104293408) (lf 7315497005) (lf 7315497005)) (node (lf 3309929) (lf 5903633724897170210836) (lf 3309929) (lf 3309929)))) (node (node (node (lf 581639) (lf 117656670355500) (lf 720658409657204758) (lf 581639)) (node (lf 102266058326154) (lf 6862999530218191224862) (lf 102266058326154) (lf 102266058326154)) (node (lf 16443482261) (lf 8265105227498765598796) (lf 16443482261) (lf 16443482261)) (node (lf 17114783975) (lf 15234433086) (lf 17114783975) (lf 17114783975))) (node (node (lf 1204243) (lf 138546787041285) (lf 936833390794637338) (lf 1204243)) (node (lf 1531963) (lf 837768490630152236) (lf 1531963) (lf 1531963)) (node (lf 122609976598687) (lf 9298194964217533874272) (lf 122609976598687) (lf 122609976598687)) (node (lf 3178765) (lf 693631314334793740) (lf 3178765) (lf 3178765))) (node (node (lf 86871821664394) (lf 1035953267547095140) (lf 990882084149510180) (lf 86871821664394)) (node (lf 15369609413) (lf 1116994970222805038) (lf 15369609413) (lf 15369609413)) (node (lf 135805324288199) (lf 846758100450377748) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178821) (lf 6789077437138304417806) (lf 3178821) (lf 3178821))) (node (node (lf 999886538786652302) (lf 12482723868) (lf 127550328864830) (lf 999886538786652302)) (node (lf 121509793849485) (lf 12482723894) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718439) (lf 1044959918857977888) (lf 17114718439) (lf 17114718439)) (node (lf 3449251) (lf 693635712381304852) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1253509) (lf 9060139054) (lf 8117396137233185439766) (lf 1253509)) (node (lf 3959873587) (lf 9150422816960100646942) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 117661569302606) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905708339384) (lf 1044959921408114758) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10182728842672787832836) (lf 1144016568994218042) (lf 8117315077937450762272) (lf 10182728842672787832836)) (node (lf 33539064504365) (lf 12482723884) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 1022399588180606988) (lf 6510338129) (lf 6510338129)) (node (lf 3227927) (lf 738667308863750156) (lf 3227927) (lf 3227927))) (node (node (lf 33537319477269) (lf 1144052852877934716) (lf 91265371193382) (lf 33537319477269)) (node (lf 8486430125394151096454) (lf 1135030259721961518) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 1022418280549646358) (lf 15638257865) (lf 15638257865)) (node (lf 3359055) (lf 6125039686479826386958) (lf 3359055) (lf 3359055))) (node (node (lf 15100813465) (lf 1035941170838618140) (lf 1044956066809086040) (lf 15100813465)) (node (lf 52232238784583) (lf 14362001462) (lf 52232238784583) (lf 52232238784583)) (node (lf 679987) (lf 124805710331942) (lf 679987) (lf 679987)) (node (lf 3178881) (lf 6936723450620822208532) (lf 3178881) (lf 3178881))))) (node (node (node (node (lf 548883) (lf 126452897726492) (lf 990873288056487956) (lf 548883)) (node (lf 1026919682161262724) (lf 1144037459110920220) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8781650092566125265038) (lf 112162668904506) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121131061) (lf 124806918504504) (lf 8121131061) (lf 8121131061))) (node (node (lf 42333143932939) (lf 98964972421172) (lf 7674566195271317061658) (lf 42333143932939)) (node (lf 103916265447573) (lf 136350046027806) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810525) (lf 138552827412566) (lf 1810525) (lf 1810525)) (node (lf 1148555360443678942) (lf 639588118806249484) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 7895918115861830975622) (lf 1035945571099918422) (lf 990879885126254624) (lf 7895918115861830975622)) (node (lf 69823216705567) (lf 17046683692) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709958095008) (lf 1022399588314824718) (lf 123709958095008) (lf 123709958095008)) (node (lf 3309863) (lf 936825693676224524) (lf 3309863) (lf 3309863))) (node (node (lf 34636831121423) (lf 138546786959388) (lf 8560289150480558047288) (lf 34636831121423)) (node (lf 15638077641) (lf 8264979113515059462196) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 1022420479841370138) (lf 1859787) (lf 1859787)) (node (lf 3514795) (lf 8560117990604973473806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 1134993975837704197) (lf 693636810148102166) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 1116979577059901470) (lf 2751782949) (lf 2751782949)) (node (lf 1008921229322191048) (lf 138550948364346) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147495) (lf 124807186939964) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044522893318) (lf 102263641554998) (lf 846761396502233114) (lf 81605370723245044522893318)) (node (lf 93696104730988573316399126) (lf 9372062969021915398174) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825498701855) (lf 139653010145376) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260675) (lf 6936651388628737638412) (lf 3260675) (lf 3260675))) (node (node (lf 10805780631) (lf 17046683653) (lf 6789149506826970382372) (lf 10805780631)) (node (lf 8338874188302428700867) (lf 1135006070465789998) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598382910851810972958756) (lf 1022425976594284558) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211577) (lf 8560289126291302236172) (lf 3211577) (lf 3211577))) (node (node (lf 88521357582479) (lf 1144013269854748700) (lf 999902477678215228) (lf 88521357582479)) (node (lf 44535388872717) (lf 126455917625396) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 1022420480244023328) (lf 16980484325) (lf 16980484325)) (node (lf 3506539) (lf 6936651393026784149524) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1630343) (lf 125353251864620) (lf 6125057705276382412822) (lf 1630343)) (node (lf 11068532865973856059428) (lf 9297969747952281223198) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 134155184259220) (lf 126457528238156) (lf 134155184259220) (lf 134155184259220)) (node (lf 2039929) (lf 138003608223806) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 918836587491065914) (lf 1044919782925336602) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 12080021548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008928926440472734) (lf 9150621013826612281444) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162383) (lf 6125039685380314759180) (lf 3162383) (lf 3162383))) (node (node (lf 837756402512576650) (lf 1135032459483644004) (lf 990882084149723172) (lf 837756402512576650)) (node (lf 98530627489893313900199942) (lf 1008918473160097838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 1022424877485293588) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293509) (lf 7674521152677973508110) (lf 3293509) (lf 3293509))) (node (node (lf 53328528793629) (lf 1135009369000722460) (lf 936856480538820676) (lf 53328528793629)) (node (lf 121510062301325) (lf 1135009369000722486) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958097) (lf 1022420480512458788) (lf 1958097) (lf 1958097)) (node (lf 3391869) (lf 6125039689778361270292) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1138699) (lf 112159112134702) (lf 7305757412386998288406) (lf 1138699)) (node (lf 12550824099) (lf 8265060166213724373022) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 9150548944137946316878) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007675) (lf 1022439175163199568) (lf 1007675) (lf 1007675))) (node (node (lf 12147925139) (lf 1026932874152804428) (lf 7674674284960909033504) (lf 12147925139)) (node (lf 68723570860077) (lf 1144016568389681196) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321753) (lf 1022408384273760268) (lf 6510321753) (lf 6510321753)) (node (lf 3473693) (lf 747674508118507532) (lf 3473693) (lf 3473693))) (node (node (lf 51131384602653) (lf 837756396002066460) (lf 990883183661350950) (lf 51131384602653)) (node (lf 1646665) (lf 1135033558256893998) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 1130506870629826582) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490127) (lf 7674566188674247294990) (lf 3490127) (lf 3490127))) (node (node (lf 11476967587) (lf 14362001436) (lf 11476967587) (lf 11476967587)) (node (lf 100949364644900102929465414) (lf 15033172022) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007267) (lf 1130512369261789222) (lf 2007267) (lf 2007267)) (node (lf 9060139013) (lf 8191102047635353419796) (lf 9060139013) (lf 9060139013))))) (node (node (node (node (lf 1204357) (lf 139646903238684) (lf 8560172037099036901396) (lf 1204357)) (node (lf 56628003282983) (lf 1117019159478976540) (lf 56628003282983) (lf 56628003282983)) (node (lf 101553310987325458780586000) (lf 7896134307331279798330) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980582645) (lf 103360737296444) (lf 16980582645) (lf 16980582645))) (node (node (lf 81000833945388945089052676) (lf 918833285130780677) (lf 8560009910810986151962) (lf 81000833945388945089052676)) (node (lf 9002857885867424759972) (lf 8486511167091189219358) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718491165) (lf 9298167937122211463254) (lf 68725718491165) (lf 68725718491165)) (node (lf 1148555360443678942) (lf 5903624713299868942348) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1253401) (lf 15033491552) (lf 882793493800976416) (lf 1253401)) (node (lf 69823216607263) (lf 1117019159478976556) (lf 69823216607263) (lf 69823216607263)) (node (lf 827491) (lf 1022405085873045518) (lf 827491) (lf 827491)) (node (lf 3522861) (lf 1044912086343729164) (lf 3522861) (lf 3522861))) (node (node (lf 34636696870935) (lf 376860) (lf 103359999098940) (lf 34636696870935)) (node (lf 13893214411) (lf 7896125296833490157620) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 1022425977399590938) (lf 1663147) (lf 1663147)) (node (lf 3457381) (lf 936826793187852302) (lf 3457381) (lf 3457381)))) (node (node (node (lf 565253) (lf 9060073516) (lf 8191048005539336503318) (lf 565253)) (node (lf 7046766629) (lf 86865042849822) (lf 7046766629) (lf 7046766629)) (node (lf 1728659) (lf 9371954898024021098554) (lf 1728659) (lf 1728659)) (node (lf 8523800663) (lf 1130524465366270012) (lf 8523800663) (lf 8523800663))) (node (node (lf 113259295359110) (lf 117656804573238) (lf 8191201130125690634266) (lf 113259295359110)) (node (lf 94300641405253634983526424) (lf 102258474074156) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825364353055) (lf 139653278580836) (lf 69825364353055) (lf 69825364353055)) (node (lf 3547567) (lf 8191029985643268849676) (lf 3547567) (lf 3547567))) (node (node (lf 12416458905) (lf 1026943869269082208) (lf 747687704002871332) (lf 12416458905)) (node (lf 11953940561512800755716) (lf 442414) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003074085041039229124) (lf 1022439170734014478) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359035) (lf 6936642382528994508814) (lf 3359035) (lf 3359035))) (node (node (lf 122606218076311) (lf 442396) (lf 8560289152679581302844) (lf 122606218076311)) (node (lf 100344827939109294114947084) (lf 8412724202890844700724) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927759) (lf 1022424878290599968) (lf 7449927759) (lf 7449927759)) (node (lf 3359091) (lf 8117243013746342936596) (lf 3359091) (lf 3359091)))) (node (node (node (lf 598033) (lf 136348368306220) (lf 747680005676646422) (lf 598033)) (node (lf 11068532865973856010252) (lf 10603642910) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1761367) (lf 8412724216084984234060) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 124807723810884) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403111059) (lf 12483354682) (lf 738678303980027936) (lf 10403111059)) (node (lf 103916399583387) (lf 102258474139692) (lf 103916399583387) (lf 103916399583387)) (node (lf 1144036915261587614) (lf 9298276032309361573990) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3178773) (lf 7305631306099873546252) (lf 3178773) (lf 3178773))) (node (node (lf 51129505521691) (lf 1135033558995271782) (lf 7674674288259443916838) (lf 51129505521691)) (node (lf 98531217821735768159698950) (lf 1135020364117164078) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498665) (lf 1044959918052671508) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227975) (lf 5903651735997144842254) (lf 3227975) (lf 3227975))) (node (node (lf 87046200935750735069642768) (lf 1008918473160097820) (lf 936857580050448454) (lf 87046200935750735069642768)) (node (lf 130306960629901) (lf 1035940071326974006) (lf 130306960629901) (lf 130306960629901)) (node (lf 1908945) (lf 1022431475628900388) (lf 1908945) (lf 1908945)) (node (lf 3506557) (lf 7674566191972782178324) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9597722763) (lf 1105966) (lf 936831191234363414) (lf 9597722763)) (node (lf 33538930286629) (lf 9371864810638310735902) (lf 33538930286629) (lf 33538930286629)) (node (lf 999917328870719638) (lf 126457662455886) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 124809468690520) (lf 2072701) (lf 2072701))) (node (node (lf 47830836371475) (lf 1144026463994478597) (lf 8560118000500578123808) (lf 47830836371475)) (node (lf 68723570810909) (lf 963883575726948396) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321697) (lf 1130506869958737932) (lf 6510321697) (lf 6510321697)) (node (lf 3211553) (lf 828739301411323916) (lf 3211553) (lf 3211553))) (node (node (lf 51131384569869) (lf 1116979577059786780) (lf 8117414170323392626744) (lf 51131384569869)) (node (lf 7047028807) (lf 1144052852273938478) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 1022425977131155478) (lf 811051) (lf 811051)) (node (lf 3260753) (lf 8560009904213916385294) (lf 3260753) (lf 3260753))) (node (node (lf 12013887651) (lf 1135024762163740700) (lf 12013887651) (lf 12013887651)) (node (lf 122609573945543) (lf 16912449590) (lf 122609573945543) (lf 122609573945543)) (node (lf 2023651) (lf 1022438072832983078) (lf 2023651) (lf 2023651)) (node (lf 8925839388) (lf 828743701202665492) (lf 8925839388) (lf 8925839388))))) (node (node (node (node (lf 1335431) (lf 837756401169678366) (lf 999880487445659668) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1144050653250650140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448525) (lf 9298086856935755857978) (lf 14027448525) (lf 14027448525)) (node (lf 16980549861) (lf 1022424880169648188) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171471) (lf 1008905281637974068) (lf 747682204699901978) (lf 1171471)) (node (lf 9002857885867424645268) (lf 8486529181489698734110) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16980353229) (lf 9298194958719975735382) (lf 16980353229) (lf 16980353229)) (node (lf 8389599329) (lf 6936642381429482881036) (lf 8389599329) (lf 8389599329))) (node (node (lf 5972893719) (lf 15435874309) (lf 936836689329520672) (lf 5972893719)) (node (lf 1515681) (lf 1144050653250650156) (lf 1515681) (lf 1515681)) (node (lf 1876195) (lf 1130494775464869902) (lf 1876195) (lf 1876195)) (node (lf 3522863) (lf 891789697939456012) (lf 3522863) (lf 3522863))) (node (node (lf 52231030431771) (lf 98959670804508) (lf 882808886963765308) (lf 52231030431771)) (node (lf 13893197963) (lf 7896134304032744914996) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 1130524463084568602) (lf 7315693645) (lf 7315693645)) (node (lf 3424615) (lf 8191246159524894654478) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1613957) (lf 9060139052) (lf 6936696430122569564182) (lf 1613957)) (node (lf 3959791659) (lf 1116979577059917854) (lf 3959791659) (lf 3959791659)) (node (lf 14832787605) (lf 9372080998813587701818) (lf 14832787605) (lf 14832787605)) (node (lf 7986667575) (lf 1044959920737026108) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957263) (lf 123154362794038) (lf 84668301426714) (lf 5435957263)) (node (lf 16711622837) (lf 136347495284780) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862863) (lf 138555109113976) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227913) (lf 6789095450437302304780) (lf 3227913) (lf 3227913))) (node (node (lf 32437673631771) (lf 1117015861950873696) (lf 8117396144929766834212) (lf 32437673631771)) (node (lf 15369543875) (lf 139646432886830) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798918) (lf 1022405086275698708) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506491) (lf 8191020979543525720078) (lf 3506491) (lf 3506491))) (node (node (lf 8191075032088930599054) (lf 138546787041308) (lf 990906273405468734) (lf 8191075032088930599054)) (node (lf 121510062301387) (lf 9371981916323250487348) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449731119) (lf 1022438072430329888) (lf 7449731119) (lf 7449731119)) (node (lf 3539315) (lf 6789095454835348815892) (lf 3539315) (lf 3539315)))) (node (node (node (lf 79791760605869320014184452) (lf 139646903238700) (lf 8117315072439892623382) (lf 79791760605869320014184452)) (node (lf 91277957943849737030778894) (lf 1134993975837900830) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106488855) (lf 9371981929517390020684) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905708437736) (lf 1022431477910601798) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14161240211) (lf 1035930177937129530) (lf 6936723457217891975200) (lf 14161240211)) (node (lf 1126003273486385306) (lf 136347495350316) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6510338141) (lf 138001326563388) (lf 6510338141) (lf 6510338141)) (node (lf 3293461) (lf 8191075021639542636556) (lf 3293461) (lf 3293461))) (node (node (lf 33537051025421) (lf 1135043454465704056) (lf 8560136018197622521894) (lf 33537051025421)) (node (lf 118211393151171) (lf 15435874350) (lf 118211393151171) (lf 118211393151171)) (node (lf 13282196222757233557544) (lf 1130491477466808342) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3375437) (lf 7674539167076483022862) (lf 3375437) (lf 3375437))) (node (node (lf 10625756950164750401552) (lf 1135019264605519900) (lf 999913472794493008) (lf 10625756950164750401552)) (node (lf 8707854109071898132620) (lf 963883575726948406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958515) (lf 1022418281623388198) (lf 958515) (lf 958515)) (node (lf 3408255) (lf 8560009907512451268628) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10403045515) (lf 125353386082350) (lf 1044917583901868054) (lf 10403045515)) (node (lf 93091568025198314593337380) (lf 9298086841542593069086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 8412724217184495861838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054703836) (lf 1044959922884509788) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84023517438318590189256710) (lf 1008919575289135182) (lf 7674692299359418548256) (lf 84023517438318590189256710)) (node (lf 139100906021045) (lf 14362001452) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510223393) (lf 1022425976460066828) (lf 6510223393) (lf 6510223393)) (node (lf 3326241) (lf 8191183108030599725068) (lf 3326241) (lf 3326241))) (node (node (lf 1302559) (lf 3624239132) (lf 101160975843384) (lf 1302559)) (node (lf 5973352521) (lf 12080037940) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 1022439171270885398) (lf 1941731) (lf 1941731)) (node (lf 3178841) (lf 747675607630135310) (lf 3178841) (lf 3178841))) (node (node (lf 55528357437477) (lf 15435874332) (lf 55528357437477) (lf 55528357437477)) (node (lf 122609439695047) (lf 1144037459110920246) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056403) (lf 1130506872911527992) (lf 2056403) (lf 2056403)) (node (lf 112155286536197) (lf 846758097967349780) (lf 112155286536197) (lf 112155286536197)))))) (node (node (node (node (node (lf 155659) (lf 123154362794012) (lf 891794094777942036) (lf 155659)) (node (lf 98967120789636) (lf 1035951066443415580) (lf 98967120789636) (lf 98967120789636)) (node (lf 8191291231262545068174) (lf 1135043453861691446) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056518695862450) (lf 1130512370469748792) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7453250302387237781643) (lf 139646432821253) (lf 6789122479731647971354) (lf 7453250302387237781643)) (node (lf 103915996995749) (lf 9371909846634584522782) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691900403601495359512) (lf 125358687682646) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089087) (lf 6936615359831718608908) (lf 2089087) (lf 2089087))) (node (node (lf 118208171548823) (lf 14362402902) (lf 891800691847708704) (lf 118208171548823)) (node (lf 69823216705591) (lf 15435874348) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890896033) (lf 1130524462145044492) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162407) (lf 8117414146134136815628) (lf 3162407) (lf 3162407))) (node (node (lf 18144022421519) (lf 123151745122332) (lf 990893079266000952) (lf 18144022421519)) (node (lf 15638012103) (lf 7527109350565335220276) (lf 15638012103) (lf 15638012103)) (node (lf 2056431) (lf 1022408385213284378) (lf 2056431) (lf 2056431)) (node (lf 3342681) (lf 828740402667782158) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1335443) (lf 1008893187010068510) (lf 6125012669280108625942) (lf 1335443)) (node (lf 126455045701766) (lf 963857187447603230) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027432137) (lf 125356808634426) (lf 14027432137) (lf 14027432137)) (node (lf 2007221) (lf 1022431477239513148) (lf 2007221) (lf 2007221))) (node (node (lf 81604190059559036492267526) (lf 1135006070465789957) (lf 828746999737548826) (lf 81604190059559036492267526)) (node (lf 34638307581975) (lf 9298194927933650157598) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690001951) (lf 126458870415456) (lf 53332690001951) (lf 53332690001951)) (node (lf 211114555015264) (lf 8191020978444014092300) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 5972959257) (lf 16912449541) (lf 1044923081460219936) (lf 5972959257)) (node (lf 13624729795) (lf 963869282075574318) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1130506870092955662) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 1044912086343942156) (lf 3424567) (lf 3424567))) (node (node (lf 88521357615255) (lf 1035926877187244060) (lf 8117504244514963456060) (lf 88521357615255)) (node (lf 42336231399437) (lf 8486466143189543338036) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941733) (lf 1022408385615937568) (lf 1941733) (lf 1941733)) (node (lf 3359083) (lf 6051207677487115059220) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1171591) (lf 1089580) (lf 8117288050842128351254) (lf 1171591)) (node (lf 24741897609229) (lf 8264952079822667284510) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443285653) (lf 8486466156383682871372) (lf 16443285653) (lf 16443285653)) (node (lf 17114783959) (lf 124809334456382) (lf 17114783959) (lf 17114783959))) (node (node (lf 1543675923) (lf 138547525812278) (lf 8117504225823265783834) (lf 1543675923)) (node (lf 34638710399003) (lf 918833285130780716) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699579551) (lf 9371981940512506298464) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195149) (lf 8117261023746805940236) (lf 3195149) (lf 3195149))) (node (node (lf 102265185853586) (lf 1035953267681312868) (lf 999889283538468900) (lf 102265185853586)) (node (lf 8412634141899923931268) (lf 1135009369000722478) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608413863) (lf 1022420479438716948) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195205) (lf 6936651389728249266190) (lf 3195205) (lf 3195205))) (node (node (lf 1318945) (lf 1008908577555300380) (lf 1044956066809086014) (lf 1318945)) (node (lf 121510062301381) (lf 1008908577555300406) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718415) (lf 1022408385884373028) (lf 17114718415) (lf 17114718415)) (node (lf 3187075) (lf 8117261028144852451348) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646725) (lf 102263507337262) (lf 8191183113528157863958) (lf 1646725)) (node (lf 12550840499) (lf 9297996769550045495326) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631447) (lf 8265105228598277226574) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905574121656) (lf 124808529117264) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10182836929063844724740) (lf 963882476215304197) (lf 8560036935707285307424) (lf 10182836929063844724740)) (node (lf 33539064504349) (lf 1008908577555300396) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332689952801) (lf 1022401787203895308) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277079) (lf 7231862344203410636812) (lf 3277079) (lf 3277079))) (node (node (lf 51129505521685) (lf 86864505847836) (lf 990883183661137958) (lf 51129505521685)) (node (lf 8486466154191170060422) (lf 1144037459110920238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016101) (lf 1130504671606538262) (lf 16712016101) (lf 16712016101)) (node (lf 3408207) (lf 6789122473134578204686) (lf 3408207) (lf 3408207))) (node (node (lf 123156108132504) (lf 1117005965339246620) (lf 1044957166320730200) (lf 123156108132504)) (node (lf 44535523106831) (lf 1008923970718318646) (lf 44535523106831) (lf 44535523106831)) (node (lf 111830139851395718072385586) (lf 137999849865254) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3244417) (lf 747678906165018644) (lf 3244417) (lf 3244417))))) (node (node (node (node (lf 548899) (lf 136347495137285) (lf 999880487445446676) (lf 548899)) (node (lf 125356406513796) (lf 1117018059967332380) (lf 125356406513796) (lf 125356406513796)) (node (lf 8781650092016033906830) (lf 8265060181606887161914) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566565) (lf 1022438074040942648) (lf 8389566565) (lf 8389566565))) (node (node (lf 24740957921293) (lf 98965106638900) (lf 720660608680460314) (lf 24740957921293)) (node (lf 101716973625493) (lf 138549069316126) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057741) (lf 139652339056726) (lf 68725987057741) (lf 68725987057741)) (node (lf 140204511772910) (lf 8117206980551277395980) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 963853893275631750) (lf 1117010364392734806) (lf 999887084515213344) (lf 963853893275631750)) (node (lf 34638307647519) (lf 1135030259721961516) (lf 34638307647519) (lf 34638307647519)) (node (lf 1013431976714698912) (lf 1130485979371716622) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375405) (lf 76971720032268) (lf 3375405) (lf 3375405))) (node (node (lf 52229017165839) (lf 139646432804892) (lf 882808885621538876) (lf 52229017165839)) (node (lf 1044949476249747652) (lf 9150422829054728552500) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1859755) (lf 1130506870898262042) (lf 1859755) (lf 1859755)) (node (lf 3375461) (lf 846754799432466446) (lf 3375461) (lf 3375461)))) (node (node (node (lf 106501) (lf 1134993976576671774) (lf 7674539171474529533974) (lf 106501)) (node (lf 3825541159) (lf 1134993975837818910) (lf 3825541159) (lf 3825541159)) (node (lf 1728595) (lf 139650460008506) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 138001326473276) (lf 8121147479) (lf 8121147479))) (node (node (lf 113810124955787) (lf 112155286749189) (lf 7674692296060883664922) (lf 113810124955787)) (node (lf 1515577) (lf 9372080983420424912926) (lf 1515577) (lf 1515577)) (node (lf 69825364418639) (lf 126459138850916) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326211) (lf 675616914080448524) (lf 3326211) (lf 3326211))) (node (node (lf 12416393367) (lf 17046741118) (lf 6936723459416915230756) (lf 12416393367)) (node (lf 1613893) (lf 1144013269854748718) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 1022431474152505358) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227961) (lf 5534689832924518449166) (lf 3227961) (lf 3227961))) (node (node (lf 122606352326807) (lf 102258474139676) (lf 1044938474623008828) (lf 122606352326807)) (node (lf 51132727140365) (lf 136351522422836) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676941) (lf 1130506871300915232) (lf 15906676941) (lf 15906676941)) (node (lf 3539307) (lf 675621312126959636) (lf 3539307) (lf 3539307)))) (node (node (node (lf 139271) (lf 126452763508780) (lf 6936714444521079078934) (lf 139271)) (node (lf 11068532857727317475340) (lf 9371756724247253647390) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 134154513055892) (lf 136353133035596) (lf 134154513055892) (lf 134154513055892)) (node (lf 8121032793) (lf 127558583386174) (lf 8121032793) (lf 8121032793))) (node (node (lf 10403094675) (lf 927843786880041018) (lf 8191345245313766752282) (lf 10403094675)) (node (lf 94905178115550791936065562) (lf 1008905279020367916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1144037465621446814) (lf 9371981942711529554020) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3211535) (lf 6789122472035066576908) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 1144039658134208517) (lf 8560280132286187012132) (lf 18143888236565)) (node (lf 98531217785703672605851654) (lf 1117004865827602478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 1022425976996937748) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342661) (lf 675618015336906766) (lf 3342661) (lf 3342661))) (node (node (lf 53328528777241) (lf 1144016568389681180) (lf 8560226106682844512324) (lf 53328528777241)) (node (lf 130306155323533) (lf 1144016568389681206) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906709713) (lf 124805576114212) (lf 15906709713) (lf 15906709713)) (node (lf 3416479) (lf 6789122476433113088020) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1006739467) (lf 117656804573230) (lf 846759199223808022) (lf 1006739467)) (node (lf 12550824083) (lf 8412634118803669221406) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 9298122896727891165262) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072827) (lf 1130525566220091472) (lf 2072827) (lf 2072827))) (node (node (lf 12147957909) (lf 1035940073407561804) (lf 828750298272432160) (lf 12147957909)) (node (lf 68723570860061) (lf 13690830892) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555800609) (lf 1022418279878557708) (lf 53332555800609) (lf 53332555800609)) (node (lf 3490077) (lf 747674509863337996) (lf 3490077) (lf 3490077))) (node (node (lf 33537050976269) (lf 963857187447488540) (lf 1044926379995103270) (lf 33537050976269)) (node (lf 4899528773) (lf 1144040757645852718) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 124804636590102) (lf 893027) (lf 893027)) (node (lf 3178833) (lf 720654011610693646) (lf 3178833) (lf 3178833))) (node (node (lf 12013838499) (lf 1008923970718318620) (lf 12013838499) (lf 12013838499)) (node (lf 100949364644899552838074382) (lf 15301640246) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007251) (lf 1022431475763118118) (lf 2007251) (lf 2007251)) (node (lf 113258757996549) (lf 6936804515414115024916) (lf 113258757996549) (lf 113258757996549))))) (node (node (node (node (lf 1335429) (lf 139647037456412) (lf 936830092259754004) (lf 1335429)) (node (lf 56628540153895) (lf 1135033558256893980) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396644407632502259728) (lf 113262180548666) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712114405) (lf 124807186726972) (lf 16712114405) (lf 16712114405))) (node (node (lf 9463480452) (lf 918833288956182580) (lf 6125057707475405668378) (lf 9463480452)) (node (lf 9002857885867424759956) (lf 9150593953745941037086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101305037) (lf 9371954913417183887446) (lf 15101305037) (lf 15101305037)) (node (lf 8523849849) (lf 6051198665889813790732) (lf 8523849849) (lf 8523849849))) (node (node (lf 1677910037) (lf 15301640197) (lf 7674737335355692335136) (lf 1677910037)) (node (lf 1548473) (lf 1135033558256893996) (lf 1548473) (lf 1548473)) (node (lf 843875) (lf 1130491476929937422) (lf 843875) (lf 843875)) (node (lf 3408175) (lf 882782498684698636) (lf 3408175) (lf 3408175))) (node (node (lf 52228882915351) (lf 123151745138716) (lf 990895278289043516) (lf 52228882915351)) (node (lf 13758980291) (lf 112162266251316) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 1022431474957811738) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539301) (lf 78071231660046) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1155205) (lf 98964972404780) (lf 8559982887014198624278) (lf 1155205)) (node (lf 7046897705) (lf 837756396002197534) (lf 7046897705) (lf 7046897705)) (node (lf 14430134467) (lf 9371972912422530613306) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 999902478013808700) (lf 8523800631) (lf 8523800631))) (node (node (lf 113260302033030) (lf 442373) (lf 882790193923866650) (lf 113260302033030)) (node (lf 11511308765289750265880) (lf 117653515911212) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123710025162959) (lf 136354877866086) (lf 123710025162959) (lf 123710025162959)) (node (lf 3383707) (lf 8559964867118130970636) (lf 3383707) (lf 3383707))) (node (node (lf 828750302635278484) (lf 1026943869403299936) (lf 8191102056431446442020) (lf 828750302635278484)) (node (lf 112713432342723) (lf 123151745204270) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074085041039229092) (lf 1130525561790906382) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391803) (lf 666610814337318926) (lf 3391803) (lf 3391803))) (node (node (lf 122606218076303) (lf 123151745204252) (lf 990900775847247934) (lf 122606218076303)) (node (lf 100344827939107644646129676) (lf 9298167918430513791028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927727) (lf 1022425977802244128) (lf 7449927727) (lf 7449927727)) (node (lf 3391859) (lf 8559964871516177481748) (lf 3391859) (lf 3391859)))) (node (node (node (lf 335897) (lf 136348502523948) (lf 7231871356900223533078) (lf 335897)) (node (lf 34637770711055) (lf 1008893184392478750) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106587159) (lf 9371954907919625748556) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643491687329514818043960) (lf 1022438074846249028) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013723795) (lf 1026922978548154426) (lf 738678305724858400) (lf 12013723795)) (node (lf 102816351084699) (lf 117653515976748) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 9372063008604333998182) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 7674566187574735667212) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 1144040758115811430) (lf 8117396146029278461990) (lf 15944730714125)) (node (lf 118210990497987) (lf 14362001454) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500754985) (lf 1022401787874983958) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260743) (lf 6789095451536813932558) (lf 3260743) (lf 3260743))) (node (node (lf 10625756950164884652056) (lf 1026932871938015260) (lf 1044943972181147718) (lf 10625756950164884652056)) (node (lf 8707854109071898132676) (lf 1117004865827602486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130857723298000) (lf 124805576327204) (lf 130857723298000) (lf 130857723298000)) (node (lf 3539325) (lf 720657310145576980) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10403029131) (lf 123154228576302) (lf 82469278171158) (lf 10403029131)) (node (lf 33538930286613) (lf 7896134291938117009438) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553951382) (lf 136353267253326) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566525) (lf 138003608223832) (lf 8389566525) (lf 8389566525))) (node (node (lf 47832446984211) (lf 963883579015348302) (lf 846764695037116448) (lf 47832446984211)) (node (lf 68723570745373) (lf 13825065004) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510288977) (lf 76972458229772) (lf 6510288977) (lf 6510288977)) (node (lf 3244321) (lf 7231952416195958210572) (lf 3244321) (lf 3244321))) (node (node (lf 85837127663781805736280084) (lf 1134993975837704220) (lf 8191201146618365050936) (lf 85837127663781805736280084)) (node (lf 5436416069) (lf 837768490630168628) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 1022431474689376278) (lf 614443) (lf 614443)) (node (lf 3342673) (lf 738668408375377934) (lf 3342673) (lf 3342673))) (node (node (lf 8338730055520019054755) (lf 1144031961552699420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 131405666967751) (lf 17046683702) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023635) (lf 1044959919260631078) (lf 2023635) (lf 2023635)) (node (lf 8925855772) (lf 8117396136133673811988) (lf 8925855772) (lf 8925855772))))) (node (node (node (node (lf 1597575) (lf 918821190502694917) (lf 1044916484390453268) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 1144052852273938460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 123709085573321) (lf 117660227125306) (lf 123709085573321) (lf 123709085573321)) (node (lf 2072821) (lf 891816086956720188) (lf 2072821) (lf 2072821))) (node (node (lf 25840603766799) (lf 1026919680013271092) (lf 747682206444732442) (lf 25840603766799)) (node (lf 34638441930791) (lf 9150611968144450551838) (lf 34638441930791) (lf 34638441930791)) (node (lf 138553499295948) (lf 9298276023513268551766) (lf 138553499295948) (lf 138553499295948)) (node (lf 1729451534465302624) (lf 666609714825691148) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 2214797333) (lf 15436144742) (lf 8117504229121800667168) (lf 2214797333)) (node (lf 12617973920) (lf 1144052852273938476) (lf 12617973920) (lf 12617973920)) (node (lf 1892579) (lf 1022418280012775438) (lf 1892579) (lf 1892579)) (node (lf 3375413) (lf 936825694213242892) (lf 3375413) (lf 3375413))) (node (node (lf 34636696838159) (lf 837768490630152220) (lf 891816086218522684) (lf 34636696838159)) (node (lf 927853687049044106) (lf 113261777895476) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693613) (lf 1022439171539320858) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 999877188910776334) (lf 3457383) (lf 3457383)))) (node (node (node (lf 122887) (lf 102263507337260) (lf 720658407912374294) (lf 122887)) (node (lf 3959808043) (lf 1134993975837835294) (lf 3959808043) (lf 3959808043)) (node (lf 14161584277) (lf 113263388508236) (lf 14161584277) (lf 14161584277)) (node (lf 17114800375) (lf 124807723647038) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731789) (lf 125353251864630) (lf 990876586591371290) (lf 2214731789)) (node (lf 136901614280857) (lf 138546786975788) (lf 136901614280857) (lf 136901614280857)) (node (lf 123710025097375) (lf 139654620758136) (lf 123710025097375) (lf 123710025097375)) (node (lf 3260681) (lf 6936669403027247153164) (lf 3260681) (lf 3260681))) (node (node (lf 102815008776339) (lf 1135030260326170720) (lf 846766894060372004) (lf 102815008776339)) (node (lf 13758963909) (lf 12482723886) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118798886) (lf 1022407285298987028) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522875) (lf 5682272792713718054926) (lf 3522875) (lf 3522875))) (node (node (lf 999887088878043286) (lf 139646432886812) (lf 999913472794427454) (lf 999887088878043286)) (node (lf 114912724082829) (lf 9298276004821570879540) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958119) (lf 1130524463487221792) (lf 1958119) (lf 1958119)) (node (lf 3252619) (lf 6936669407425293664276) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1106053) (lf 139647037456428) (lf 6936804516513626652694) (lf 1106053)) (node (lf 1466419) (lf 1144001175226859550) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 9298276018015710412876) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121531563521933496) (lf 124807858028614) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7748434236364146507923) (lf 1116994971229945914) (lf 747685503234785312) (lf 7748434236364146507923)) (node (lf 9224218816401005428890) (lf 138546787041324) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018385) (lf 124807858315334) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326229) (lf 8560009903114404757516) (lf 3326229) (lf 3326229))) (node (node (lf 51129237069837) (lf 1135043454599921784) (lf 882796790993633318) (lf 51129237069837)) (node (lf 127008023044291) (lf 16643981358) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638257893) (lf 1022407285433204758) (lf 15638257893) (lf 15638257893)) (node (lf 3391821) (lf 693632413846421518) (lf 3391821) (lf 3391821))) (node (node (lf 10805829785) (lf 1144026463994478620) (lf 1044949469739286608) (lf 10805829785)) (node (lf 8707854107422429315212) (lf 13825065014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 846767996055027750) (lf 974947) (lf 974947)) (node (lf 3441023) (lf 6125057704176870785044) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11476787339) (lf 126452897726510) (lf 936831191771381782) (lf 11476787339)) (node (lf 93091568025198314593337364) (lf 9371873817837565493278) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769431) (lf 8486511193479468286030) (lf 66526963769431) (lf 66526963769431)) (node (lf 1139548161054703804) (lf 1044959923018727518) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 84023517546404981246148614) (lf 1135020364855738446) (lf 846764696781946912) (lf 84023517546404981246148614)) (node (lf 16980091061) (lf 1008923970718318636) (lf 16980091061) (lf 16980091061)) (node (lf 106389051217826615441096736) (lf 1022431474018287628) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3178789) (lf 8560117989505461846028) (lf 3178789) (lf 3178789))) (node (node (lf 18144022454295) (lf 102258474057756) (lf 990893079265787960) (lf 18144022454295)) (node (lf 7047094345) (lf 1008905279020384308) (lf 7047094345) (lf 7047094345)) (node (lf 2056429) (lf 1044959918186889238) (lf 2056429) (lf 2056429)) (node (lf 3211609) (lf 7305658328797149446158) (lf 3211609) (lf 3211609))) (node (node (lf 55528894341157) (lf 16643981340) (lf 55528894341157) (lf 55528894341157)) (node (lf 113813078204559) (lf 1117018059967332406) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056371) (lf 124806918291512) (lf 2056371) (lf 2056371)) (node (lf 113258757996572) (lf 846758099712180244) (lf 113258757996572) (lf 113258757996572)))))))
set_option maxRecDepth 524288 in
private def p32510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34760ed87750f621be235ec7bf0d7a017268bc77703aa1d0437e4d13882e4a7c02e487d8f261f143e847b7825e01aa0a4c14925664ab496987b710fa17cc2f592190cc1343e68b8d371a2611b40bf8d0e9a2f061c0c08d5908da368246cc86f0cc123466e18d831a2e11b40c98d5c919f1df4370c7c70dc121be09a806a8f6f21bc18b88ce854b16d431d928f0f360a943e787b70bcd233e02580491172233c6b38d63053e35c2467c591008e161c02684090ce219cc4688903119e0c1c46c82a31c0123660258de691a32344025804711b20a8c6f883e71a39236670583e71a412346026804b1c0e0a8c6f6486f8b22011c2c3804d0812012c024852510de23447148dfd1a4e378c7118d6d054622ce1f388b291a300742ff86730bd6082414a88d890df158c43748a587ce228622e88f690df17f4024804d0be611e400e86710ce60af445088a510de4b544688e2f1c4611746b652d58ce219cc4728841115a224c434831105e63862969c5d525652366468884105e6224a468c2e905da20e2437c04b0ce219cc48988d1116a236443752b783aa4adc37246d78f921b5a968c2e915cd4b3e56982e915d94b361bc848aa5971bdc0ee52c992b21a6449d52c7917a1a64465487991161a6443c52c5818e03f2961cc71095e3212960cc8f094631ea91cc4a509523192363d2390d8d4afe3e287268f031efc3c052bd8de64aee3e386cca5731e0495bc7bf0ded4ad664684af18f14ab6959887d0be617ac33082c125594ac631985b30816102425083490d16496429e52ad8ac617cc2f58661255a19cc035822911c2255444288c711b30c2c46c52afa5321cea956c67112ca4862955c303181525363e486c692970a8c91e48dd85da0ba441b48a591ba256445288c110a207fc1748307227d236610c8de6829321f42fd85f30bd64abc0a485670a6a197c29b803d00d60074450c2bd040d05260a4887d8be617ac2b5865c82934ac495792ad129619c433988a1255621f40a4830b1c31228615e88a12432235c174889e9143236417488a09297252c4a6806aa56717cc2f5865ca56317cc2f58660a55f17cc2f582c10cc14ab62f985eb08a5246e48d891900d524d649a893700d521f643e887b00d54aae46c88d700d54aa624586bf80ba1afc3c1529fa53e1af2953c37d024e13e4952c48b25471064950c781253f1efc3b9414992a2254c0354147829200840a34453862e1982225c44b0bde114a94ec26f04da4972948c6710c8a1714347463d8c7a4a42922c66f24893e767ce868e8ef31f143bc476d8f1a1db239fc7430e7d4a6e39492998f661e7a94bc4c123e1491e3368307248d4a563368265060a0b22949d2130f951d963ed8764a497145c925529181f20ab2947c34b0a794a3624885a501224842945c15502ce3f02944c41d08114a1e1ca83d6a50b0e2c03552838aa2175a940c6f924ff1afc02e472f8f7e1cba93ec7850e671e24399527b8a8e15b235bc6b70e1d49e62d585d6a4bf19cc3494f9d8bf20b62341c49905f61a0a3d5c7ab0af11a362e0868c8d0719cc34186810b06497a3e6c34b1f391ac635887cca4ef10c423b52758be21814226527380d2079a938c0d5022549be1a2844e8d271704349526d8b5219fa23dc433086a00b2170c67305c111d6211840c873b11ec2fb847487370e741cd802ca4d7145c2a052698c8e1a32929c5a924a5089628f852304491e9e35b87a70af1499e0f1926589761442931c67b24c315e43e587db0f4d0b7633982dca4bf17c416c525d87320e5c016525b80520512195c085065603740165259a49e1f7a92bc5210a4600b23b0c7b30ec1495611b82352275494e339861f05f619fa921c51d0c3a16b429b471da4861f6235ac6b50e39494638c924f8f8a1e72926c23f04b1492e1a585408d671a2c3f086b30e360962924c58b0b0e0b62923c2650591491624c861f0cf9490e3ed87caa4831ecc38d523f8e361ecc3f0523d856e017439886bf8f621afa14ec32306c9082e01d81eb04150a4e14985f1053948ee36b92398f921bd2069c0d301a2181a91bc26705b144662fc860508e5445e88b911906e2447288bc37306fa445a91ac039026601aa919c1eb041148c63138296a45f0134193839506c548b628e8521068d47ae8f5922d06d20d9c1fa832307ad48b61c1838507ad47ae1fe91eaa45708c411a90d0a453012c0355227819e03c2912c0cf026603c2232c46b08ca181a911c04d070e01aa910c0dd0289487e28f86710c8a181a90ec0cf051e03c204bc037012d1c063e48700844f012c0f582268453012c11447518f8e1d42212c42500d5486e33785ad0c3a19fa90cc2c100d5485e335863706261a2a3dcc38d00d515be2b7867b0f961adc39a87b5059215d42f3456f8ade15cc2f382c90f721f1439c52038cd60c3490191fd0d1548568fd8577076d484e3ed8734a423104c907c393076948361ae802ca3f716948fd51f78a2a184c2cf91f6a41719cc17d867f0b060b62904c2670535481e28e8534a40b07e412652038cd60c3409e82eb047a0b32900c2bd052d47fe28e83450a7147f63ee87378f9e1cda8fdc09104a547e613182c8a3ef07fc29751f58d9a1f1c3b751f38af21f743e787a8a3e319c434951ef8fb61f628f6c09102f147ae193836a87db128c1c9834b07d947a611f823d1579) (ReplayFast.packedGroup 6 0x1341b446918ce21a42347c6710d1d1a563388694841300ec10446818cde1a020fbc52303ed0cb6290832c81e300e407840b5808e02d22a7c51f0a9d0436024810c821f012408741138092044a088c049022124e602380b68163011c05840b3808e02ca04cc0370131026e01b809a8217012408545378a3a14da2a6c51f0a99152628f8548840f00ec103420f8076083a106c03b04190d1e01e834685b319cc16c42db8ce60b6a16fc67305bd14e628e85388d0b19bc342467f8cde19fa33ec66f0cf9218e33488628a6b169c29a422580960892471c03d24592376246851291b70c54259885c91af19c431f868e8d531aa400848cd81f24182464c0b100fe22fe040859686530d9c29083290c0d10e630380df115510de21b8439005922ee45d90fd09ee43fa45dc4fd09f64692455c58f0b1a021c92b48a3a34214ec8ad489f87e61404216453f8b6614fa448c3f1064e0d92446c5ed0bea197243dc5bb096a029490b923f04b921de30b85670cb9219e2cf81ff0499218e3358cc090c301341ce485d8b6e18cc345484f8c6618d464e483f8c8620de30c8660906716ec2d98b6c906310c422746678c32113a332c6650bd2199a40ccf11201a058c8864815829e058c763480b825e19823fbc5c3072a102a3ecc7d902ce05ac75347d9a042058c79447bd9da63f4c0b8910c8f3f3cdc80483e7200d1cd68838f6b07ce442238dcf551d06055c79847119ec63cf40ab8e908a83006400d81448723186432e425f8b8615ac21085d680bf24a401e85350072017c00b803b02921504388861b057a3564149825f0bf2181411182e30cbe40442a8871b1ace1cd41c8879f10c60c1c444479f86160c0c4644735907620cc181883e8e3719a401c803d0e36168c1c8823d05921cd439d87db0f661f2c3cf87d90f7a21ea3ecc7d9117e25143d4c5170f511f663348039007a1ef6307867b091a11423d4c5b70c76202a1c8c5a30cd200dc01e88d710ce22ac46d85150c1e08ec10c85b70c7614fc3cc879b0fb61f3c3c787cb0f520e44294471b909e20ec419883f0a2e16dc31d8219047e37b2388c149125215043ec8d670e22218444888a9047e1c6c3e587db0e6a491c446471b807a14d444f860f0b3619a43de47118292359c49485410fb219a401e85350c221c6c2d1871110f6235c4a8830b0fee4052388c929029215043ec871b1ace017c00b81ff0e22088c40a886711120c1c40c4815902a08ec80881ff0b461844334803b226208644ab88db0fee491a388c149125215043ec871b10e624a40a48d670fb220c4388830b11911c4611d81ff0a2a168c3088669006e00f447185bb049a1c4438a87c50e861e4c3eb87af0a5e0e4633d8579091a0e441d283df119920c60ff89290fb2206601d8301227d2056181831111c51c6e4198d670a821c6c41f830b10b91c6e2a0871a9017086429f47f78e6a1f6c3e587bd8f7a19ea3ecc8dd11220bcc41f47bd891a1c9e01c803d08951ade35b87348e371844334803d0a6a00e4419883f109a40542cd87350fb61f2c6b645418a82186c1338d588a83017c00b8223202200ec01b803d0a6a359c39385410e360bcc43088a911460c4410c913104923bb238dc039007620cc42e8837109e0c4410c913104f63f9a2a0c05f002e088c01d803d0a821f6431b871b10c2227c45185bb04760c4428a821922be44c4293853f24a2096238dc05f002e088c01c803b0e3621ec4a28311043244c48ac8fe704f20c5c8a9471b8c6e168c02f80170446019400a81ff0e36042c3de8313062220623dec2610c2200ec898905105461ef413e471b84c2184431b805f002e088c032801500761c6c18887bd04fa0a7c150904d0d121a640879137097621da3dec5150cd200e401e87250e861f5c3de867b0bce1234217861908a11c6e01d91310d32202c10c88770e361fda405c9390e36202a3ecc039006e00ec44488a912a2255c0ff8219226244bc7ef8ee1061e20c440a815702c6425c86881a706324134150912c8a8319a401c8037007620cc42e8837109a213c2dd83110c6e18442cd821922623bb47f385410cf605c43fa4727917e223446488631076166c0ff85bb04760bcc12682f303fe183c2cd85150cd21c4438a87c50e861e4c3eb87af0a5e19ec2bc8699091a0e9445d929f11611c6e0f18dfc855b16ec31b87d30fa21f2c3d987c50fb61c6c39387d904ba4ab41564d6d8cf61234225454184c214543e987d10f661f143cf87270a8214fc15483490aa2149c13c8d6ca55b068434550118a3e4042389c7b30e254a7e01b803d08520f828fcc1571b0111d62e18474a10b08648a95015847e47e2809d0851d9a055c7e650118ac619042a54dfd807200dc01d8dfc8ed71ecc3b54fe9a0223c540b191109c47382c76881572111382e0a781631d7d356601c803b1ab1381e13886069c0319b411f8303059137f67f090d502c63b923cac27d0e471e543d987229be30b8c18f4ded8a7e4abc1644de7a4821cea6f1c22d1bed35c62e184230bad35b601c803d1fd2404c29d90148a9716fc2a5468d898e1a326b3c63f1ac717043474d5d8c86197229ac51d0a691e763ce87c50ed114d630b85670a69356615e82989a6f1ecc3ca4149829200e401e85fd0bd6113a366c03f0f8e1b340544d27807e02a418a80aa8a7b16cc29e4d21882e)) (q (ReplayFast.packedGroup 6 0xbc06086ae879314c41e483468b9f160c2ca83dc8b93173c2e48596a6db058c07253658192053c0725363871616ac9b2440d8eb61baa203c40708191bfe9b186fe8d970cc43a086caa6d717a42fb844c8d9b1d0436f468580e61b321e7c6210d090efe1df83cf0b2d4da611980330082046c93f53678246031c22e80fea6cb14c41a353638e0e087206dc0db0c0d4d8606380e4a6bf039499e87ac8127038c003809286c70fd42368362a6b309e49ac5355a2160df4884838126a94d7603b8098a6b7020c0a2535980b2016c10180e90e0a1b729abc2a303d2087a367c06f015202544a686cea6ab1754888535380de02aa9a8c0750165483621b934308e60424906534f8da21b9407e5285807a4a128d2d1ad234a139c87f534d8c4e11ec227534b90fa14a29a4c07301514d1e1be8e70a68b397c6f9853b1cf1157635d87890ab93326664855319854d0e21b847690bb0e0c42e420183d208029a0c03d006e0f6a3e7c2190f9d4cfe0968110a67b1b5c371533b80ee051299cc07d02894cde18a93358b761a2a999c1931ed54cc635892faa65f08d493f532d85b60b742fc858b0d1d4cae06a810ca653162c170532783f20cbc29c53258c4e181a359c5bb0d654c8e0ff86130a554c86310867ea5db187c33f52eb85f64bac976867ea63f188417f867ea63b07fc13e531b8c7e197298cc2d30c0d4c5e1cd85968d6b02941c9825d0d6a15e298ac13d21811ed618887b4a4931a448f885f9249118963129206a5f718442d192faa62701d401653118c82186a987c2f9063d4c3617c930b857a0c7a984c6430c3549a63089268a60f10c423c53058b72485a981c63f0c37186c15e8660a6030d2c23152ff8256042a97ed2590f514a6e31d82190f524a6c15452fb85e619ea97cc26705b54bde136822290f716f443d52f584860b7294ac23d05da4a5212dc0a50b7a096a979c17f030641da978c1131bfa035c16d46c38d861f2a940d28103a5480630d9200a5df154429b52ed8af6160c3e252eb8bd217c4924868ea5d308648ac52e7826a079a972c62307060d1a971c44d0896188c1a352e18862113296fc33b0891420e09e82ca852f099c14b4f9fa106061c7cf52dd825a042a96dc23d05994b661338606a5af01fc05952d584824b4e121847aa58b01e404b52b38faa1bbc0bc52b185f237b2957c6450b8a1a52956c7430ee54a9e011827083df07bc103529f86460d8a2d8c49b0b614a3e218844883e707cc111527181a60a14078526d8c7e1a42934c2f50cf5498e198874100b949462d6861d0cf948fe3f484088f831e343e043418b5e0d04903523780fa02c2916c6470d21236e1c988daa44f125c284522581aa04bc085521d826603c246bc5c711ad47b606980f0a31b194c327918c9c17382c8c451eb892e144a866d0a70ca243328f3c6ab0d9d457e31192068b6316c433e513780fa02ca29ec6390fc24a6429e912f8aa21992896c1cd23d9441e2d78623068a481a1f6c41307d9425e17d921aa09b171c8f850158c3e1a027cec5b10cfd3a462e38e909c1719448f34d0f8b62127433e48db8cd208fc177926291a3185432f48c981aa042a44fc59b0cf521ee11d87aa880f1624203485d86460d9a152c5170549205633592b0855b0c3c15646b38cd61aca2b7c6690add1fa602388c88fb7343c46847cf861e21ea3e4c0c3254d1f1e31c928e8f8b19c47ce47c3809a47aa1f6c5b507d91efe33588da8f770ef444f453f8a2e14fa3dac66b10b91ece0b388148f63059470547af8cda40523d6c041258914f628b853c8d1b19c434640b7809202da3d1c13324391e6603b9220859b19b416645298a2a14a2071c03101c5080e0198202840300cc1004331806a0cc2199c0350665024e0178092812b00bc04a40ff808203fa07ec04101f90406020810081f7010407d40e78062039a053c03f014d02ae01f80aa815300fc05440ad807e02b210ec0430439087e021821e8437010c10d40e9806203a219ac03506690886021822081cb00c4072434f808a0d3a1a8c04506a10d36022834c86ab01141aa4353808a0d4a3afc7cf0ebd1e463e787908d871f6c361478d8fb61e62356c7b10d591d2e3d8874a8e071ec438147758f621e8a3abc7b10ee91d563d887568e931efc3a4470b8f7e1c2a372c7bf0dc91b663df86d88e871efc3aa47258e861c9238ac7430e291bc63a186f08ec71e343b146ef8f1a1bba3d5c7b30f551e4e3e287c28e431f14390474f8f8a1e4a3a0c7410e9d1e1e3a087868eef1d043bb47a58e821fa23adc7410eb51e263c487a48e1b1e2438647058f121c12355c7c90d551d1e3e487468d531f1c35447078f8e1c1a2f3c7bb0bcd1b0e3da85e68af31ebc2bc46c18f5a15e202ec6c300b91aee360805c8d731aec02e46af8d720172008c6af00211ab635680108d571aac00842c98cda0b22165c66d05950b3e33682ce8cf719a433d468b8cd61a2a295c5150a5514b628a852c8a5f14542974891809a22426b3c6711acd358e3388d629ab3186c6ac454b8a3e152a3fbc41d0fed401e2d5929e829319bc0a446938ce21a4a79ec66f24d93a463389268853b013414e4dfd809249c26f6c673246d35b601c922496db00e4913495180ee025a111c04b044508ae025822a86cf01341b3436b809a0daa1b2c04d06c90d8e026836286d3) (ReplayFast.packedGroup 6 0x111c30354cd88b2137ca6593bda77a120aa65c45907ca0d32a64c655056d531e020811d0d79189610386250411531630b8536917f02d4a1788bea98713141ce54c1892e1342a5fc3fb297b06dc89b54bb846e04a435e4331825219542454005806a1d2435e8005066152e613c80e8a96f0f349ae54b58d2e32aa37dc7050df5150e04280830b2d0fde2a183f706c952ce134802ca96300ac10454af8b860e542d58596a5cb4dac226844b25ca11e23a5c12d00d50eae1bb83ab0e960cc296cc67325b152b62d587e90fed16c630a85b08d8749a413086c2a95717bc2fb8660a953148428f86010bea11cca53c38506c952965488c8f096231eaa51c0bb2771528622584490c4e2db2a4fd2bb0dc202a400380faa93b158c332549b85da271aa4cd2570c320c8c303826d0059525e2d585d5250a0f5aa4ac5bf0a91524e2fb85ef0cb94d8608b9360a92349fc3c18488a91f169c29b40dd8bd2113a06dc0dd01b55236037948ca3ff16bc8ff548d81720252a45c03506ee49fa363c6c70129512e039944aa913193c2455487835e079a9a8c40103624d42a42c655090d51b6038946ca9070fa405446cb875a1b2ca36548184f20ae29a6c41d068d0056010801b002a009c9a640ff81fe51fe2068350a8fb09ac918547b8a6615b2a3cc021012d1d2e3a58482a8ef0d44a218332a8eb151c1155473870e0d9aa38c3d1013151be1e5842ca8db03041d68094952f2a6c54c8697152d4ade08c817f256e03f2a35c11b046e03ec15b86e98e661ba2995c1a7265551a60379467817202a2a32c0750131518e1e58098a8c3005400d806a8027004c00c806a81272534049545f87620252a2ec325068d516e003809481a703c430c80d2a8b301141909262a8af0a3490e5365823e4d92a2ac0dd0295514e1468d6c80f301e403d8596a4fb122c93e82b8a8a314cc1a3544f87d2063c054544d84ae029aa25c3e7015151260c99348a88f0c8429d834ea88b126480a54438e8e1d4a748c4c31d2151062d38d70a87f06d4995425588ba03f2125c24b0ae6095295cc1d52572120aa1ec50303cd50ee386821ea87300cc08e804107024cbaa1bc025016950d601180b0a867100489b54318862199a9afc117018e065c0ad935ea85f01fc05a542d82ce48ee0ea923b01c950ae1c18401253d50a6115802301691ec63d88e9302a63a72a0dd41b02d2054c6734e7f88ba35fa727ce7909c639fa6fdc07d24ad252e7278cf91bfe37946b78237005e02fc092894a9a87392c2718e449a7f34fc6e48dfb04f6350aa13c0bb1a5d509630085ed065e113aa11c2770242038aa09c117018e03ea6f1d4131bc6376aa10c27b0401507e36d80e4a83b01d4058541b9b1a05446795419a4fe195439882b8a82f12741a34d3fa82e351c13a8d3ea82f09dc13c8dcca82b0f3404c5413846a08c46e35411806a00cc6e8540fa81e05940a98d3aa81f351c0a78d8c941302fc0618cfe940f281c50440938dae024aa06c9d90aa6275aa05c28f27c5502603a80b4a80f501c6dd8dc109be36e2a03d4071cce138c736540789f2139c73a54059b6a053c6c954038f561cec16754018232047c6bc93f91aa54ffe22c8c64919f03f44678482a7fb1e0c24553fb96da01849e153f982564fe2363c6c703a94fe606680f0940f147428f8a070aa628129fbce0f0caa39ca38fd2130e3d4fd67048e03075a33ba9f9c02101314fc62938db4a7df046407e53ed808a01046ba53eb89f637129f4c5f50c02147c290847908ee0fd41b253e5a7ca4f9e32786511c194f9670986531cf14f7e9ef84f909e639ca9efce6b09de399a9eed3dd27bd4f8e28e852304194f869f08db491c7343c47153e189fa394a9efcdb909ee36ea9eec4fb09fa399a9edc3c727b30e241a353c380724f0a9ebc05d0e820cd29eac3cb08910b2e3ee87370595355673e8dc502aa059c9e28da31aaa01845b653d39b92149c70153c59cfa05549e253d18ad6175a9e7c5f50bda0e3432e53cd895e29ea9e5c4b518cd4f26309852704f94f1e7318e7508ba35f29e2cda31cfa059c0b58d551a164f0e067807724ad4f062f6867ca77f307c2528c24a4f70e1c93d46bf8d7e120a9dec7550f051d2e3a58782a77711a42388606a7731bdc0ed53b783d6081a687c61f1a1d4ed677582a71d594ece13693b184820b629d7cd8b19e2055c0a88d451b564eb609880f0a757088c2a743378b56109c19b83daa753174c2e68596a74f012402381c4a74b175433253a38a220794035856b27430c74332539f8b7e158c2eb539d8a3e1924992539b889e0f4422653218c8e358a17ec5a905fa4c82992c43126494e662b5806aa637186498d53978b5610a42eb47c78a2e1f1a9cac6151e794e4e0978110a5971af496553918c0e034c133921ca71f165417051ff8c4647fa9c6c5a924890936389824ca717157c2df85d68d030bfc340538987160d1a9bfc56726fd4e1e11e82c8a70b0d1429a538383d6088a969c60526de4b4c16f528788364a1a9c0c5f905294dfe15e8664a6fb0d1422841f383e6153a9bdc05f00d54d0e0af81930d9d04160138021020a4d0a9bcc10f26ef036406b8606a6eb01d404b53738eb61b4a9b8c0c701cd0f862bd858907b50f661f0858107b10f161ea83c50b2d345e0618d1708294dbe136824105bd1abe29d821c8a63))) (q (q (ReplayFast.packedGroup 6 0x35c49a08497250e4f3419f804d2446559c0f2831e8fc70aac34b920f2b0e1cfc3f180f3060e18c4ac88b550d16128424b959285571a5c9078b0b047a483c34b95870e761c4ca828c5084ff079403540f38d2e483c5d88b0b0c1a0ac49078697060e18c41328f8b0e721c8495f827f0556038407995890e7e1f8cac695910d161284ac7520f82f20c6630f8f3c82f31a6c0bc42cb853a11e20bcd563296a1a5cab183190d2e558c58595830e7e1f8c16586972ac60c1c318817909421a2c620c5bb16c1143e85e8653214505e634b956314021cf4377842305c6143c246849718a2024428881c703c605e4a858a8e8a1f108c18d850e85971a5cab183070c620994165831985c6561a165c6970e7e1f8cac882cb09423102165c69716162804ac9848d092e1a5c171920f082214440f1831901360b2c0488f0f0ca63bd2907cc790e761d8462880910b4a483aac9c4310c4e1434226844903c60794076810b073a11dc324829cab231cfc3f18697256a3102ac7c431073a11dc2f48649053a113aac6c69716a9560eab195828dff07a437f8202aac70b8c34d938d1a1e2c0c34d89f92ac63122ac5c36108f9557e2e1955eab131ce4390873b2532108c5d88b0b056209f40ff8cb328824e2c2a88cb90f522d82ac3cf8b161556162dc84af0d15560e162830098832d5434542cb94e60b2c6204b558b762d52874cef321d20544850435b8c920d6c2394b558b722d52ac0c5bf0a9955fea649264aafb159432485bf06b61522abdc4290a1d55e68d581691e4555de095810eaaeb029425a8f9aaae754043f05563aac608f4ab8c73b0e265412ab7c23f2ad155b62e194acaad355a4164556b85da4a54ab4d2930cf5250e4a1869712814ce60db9338aab30c3c28b9558a5e306d49785567857601aaab2c049008e06eaab1c2eb1f150aa610c8739257e0aa20ecc0270285075e0eb805103b155860fc8252aabf107493c555da6ee044a3bdd26b0ef55556aaa8c32aab718c410c87a90ca20aa23e7c23b0f9d556610c86b4aaaf1a5c5fe55558d2e30d2aa9c66d047a54061c995008b8f171c26491f0aaa3167c360554f8a86052aaa6c1ff26461c8c14142cb8b7204f418684b505961a2a38fc263047a07fc167871f0505552e17382eb159d55262a18142aa8f484c3c755458b7a0e4c3d355438b4e481aa87c5172a1d550643d87d2a9cb5394a95806aaa7f191c303553d8b5219f2086c12b0219549e2598c849993332466353cd883a549ca9a53cba79612cc9e653cba7962a0aa9dca89195a12d46385539838606fc03e80b4aa6f0b542cb54e1883a5382a9ac5ab083a541aa99cf9920f2061c8865531883a54be1ca83da98ab168462a52ef83f21874977552d82de3ae2957c4c9255d54ae01e803b0a714816787910b02c6402a29bd2050a6d31762a98c5caa5317f430094aeaa4f4dd4204552581223c42a91c41b0a1515d62ba85e30591548609e8a02aa3f055c76d551d86f25242a8dc6410a9154661c987aa91b716842de88daaa2f012c026854e8df71bec101551581524af40ea46c780e202fc0a886c69c0f00a40158e06aa27167c29455118a2e16d43d5550f8b6a1e9aa86c0770295542e09e8a00aa13106ca83c39507b90536014814caa0b02442d28250aa0740047838163220154062d287aaa9ff41140d08f6ea9fb3da481e81a1220543ce0b781712201419e192839e9f273dc482381a1225112162429073031e3d1a242c18b030e3e4a1e9c3d321e640ec0d08f6687a71214833818f1e890f0e1e183d30b2d53ee85490f102a23beaa7cc16502d23aa2a7bc079013153d60128096a9e715ec2c483d6a9e33e44880818720e1496e012925a903301e404b47bd90321ef40b3816b1d3d53be7fb90a902ae3beaa76c58b0b1e165491f54eb810a01dc1ee54e98092011c0e154e784da534417054e5a9c60e2c1038536a9c7081c29c526ba53249aaa70c3950b561fdc9ba83dca9bf08fc132821929bb0aa412c94dba4821ca29c0c5e92701536689b80b300fe0b7a086c0cd021914ae2cd860f0a55535ea68936ea9ab16a46b185e90cfd500e3369402a9a7167428a81ff04760bc43d3870f23f55346011802702893b8e04882f11dc55326215806aa70f098c17293868d6b16f435a527d825249f29bdc56b26f54836262920c902b145c40a52e588624b92a51c18d294548ee08f923aa8b30dbca2c542d823e50b2896c49122590ca60268328855b19ac15654bb825253229a1c38129754ade06592b6a31b02e49a1410580ca0412705d18d1c153e2e1328f8a888f04bc22354cb86e6532a198c381066152e609094b88e9701243a5544b817a512aa27c0bd289d511e1bd944684ab047412a54b3835650f2a10c22d284150060939400a6db047c9b646cf81721b3a357c2310d5d0f261c683c887ef0e1c1fb401581da0052a28c38b28a108061168200866f0e5c19b5433836e50ca3e3c5b50f8d4e2e2d3938a86c70e141b1535381724d4a982c4b5260914fe319853e8f5b045c3d6468d8c8e1a323d1c0390f454a7e1c1929e91230e1444841498afe052214ec383053948ce01d92329f1708f418382c8890b061c0c58f8a84d709aca5943418ad20d021d5c4eb0755120624080590909533e3ba878286d30e141fa8368a8f70e2ca3d44478586190c087443f887e) (ReplayFast.packedGroup 6 0x15f42c282d90bae0c742f68f3d0bea197415786010a3a147cb1f844f27aa585c215842729ba4fac589961518ba0244b1c8cf2a7d74fac73c5617844a48d40269616ac7f085c2be85850bae0894300851d0a3e14842f6838927b60d1c226955f246a0d94b0b563d89764bfa6f0cde11b6d548e30085ed246a11329a3d34707020dfc7335347a68e39e29f8c37506e639e29edc51d0a424f6a6f0cda70a76371266fce510a4e374a4acc8cb12b208644454b11a7e237124a9c13f0282495a34fd21d092e4fca22bc57d24890a96a918b92842f2c4426b8de10c9a147c291822b0aa215f42f685d5042e0b0418b963c842f17d42c2858d0c02147428f8049008e01343f988cb12a6256420484791206244c1a58cdf1cba37ac6968e5f1aea0df410b80bd08ae531c15287e70c1e1a7ab0bc51f0092232c4ac888b27d208644898df31ac211746f54b119bc2147c291822b057a4f8c58885d52c2d58f633f937a9623147428f8cc719862d9c5fe8bb90432371c0ff8b10ac5b17d42f688d8ac2f0c749ee4de18a3e1474b0b856d00d20c5c16192ef070e0db4b1685230456163c3018209063a4f7416c8de12c722c7c4c7963b85de2bb2b1cd639187a0bdc4e74de1a82236b47168e271b9a378471081270186010c116805d1a261ddc1f384191a4a4dd4b17563985da0bac50f54dd99522c446638c3516ce2ff43168265047a16dc10c830329b9589e38a8252aa8f4c8caa39386a3f3004c04b4d3ba3f2058c0a88d3a9627147428f96271625332628e851f1991317628e851f18ba3162b1bc57d0b0a175ab1acdd519d60eb46e85621a59e58845e152cfa59e0bcc1768b92ac67008490e562d8a3a147cb165631a7360d1ab17ccf31c3a0eb4713562d871615b28fcd1f91a794f5630085ed01360f349ea562b8bea17b4330562987960d1a630cdc70a4e37a262ecc5d18c1589e58e85531631589624b8346a7e34fc46d25623819a01d492b562199a607fc58f40af815e102aad5c48d2b55575628f85212ba9587e28e8523041158769cd9464ac3718042f6844cac330f8c49c4dfb81aa37eab0bc38d2bed476eb0b84fd09f6476ab0bd12309ee447ab0aca1d1426154c50c5613870a01aa8ecc0b503751e761f6879d0f8d3e8e8f08fa307ce4762944c5c3009a011c1ca9288ac2317143229516ac1f170c2c083f30bad546e2b1951aac1b0124026847ca3cf479c054560b89be4422a8ac16300de5452b04c4c5037d4bfe06692feab6756cc1898311147956ce59c831514b5536e13395b284bb18f4a6d825ca5b70bac96d5607825e50fab02c5b704b1580e2d182f70cf5580611d91faabff058c78055fd816248dc97a55fb83023e6aafcc699195156f678784e11e2555461818b728ec71d8caa8524b870a0d9a2f1c63924951786319868a855318ec1544571a70e47f4a98456f8bc2176c2ef85e30add0ee611f95bc87670ee42b883b2abef147c28e856cabeb1f4caf9cd372645554628a866d047a55426f3c5a729c509661818e010432379c12c55f184da090417055ef9dea054487555ed8be23cf2959d2b325f557ae7c790f7030e41aaaf4c1ff1b9d492e2da924aabcf188c29b55e58b821f12af1c4950b4249a2842c30f210957862fc8d62abbf01dc01655dd837e01f40e155db8c4e00ec01c829889cf139c8dd55d99ede067c822556b872a55aa93cc5c124f1575e2a987c6a75716fc9d555d5870e0d92ae0c5152b81574e0f68244aba30be40a355cf885a175aae6c1a9226d12ae2558c7a980b301461455cb861628faae4cbdf01e6305aae3cc2d01e62fd2ae2c1d102ed347668e8418980b03cc6024d21824e030c69055c3a42e4cdc59d55c18b3e21eaadfc5bf272d47ce8f99336ab7b0c2416655bba66e2d7a5a2cb39060e2d12123c577048d56e631b8bf28ef7072468944638ef6118a46dc49511b556de2e88596ab6b0d7423e55b385f20b6aad8c4c10d2156be3e591ef266d56b68f79530848f091c1db55ab865e1122ad4c4b70219569e30f867cab4b170494b55a388461442ad0c359080d567e011802702951dae0f8822287df1dac1f7559d8222042c3219376ab3716a430a867cab3304c45b655979d9e05c47e75595872a10741eb559381324d7412182dea99b0dcca6645378b4e157c29b55858bf2152a37fc22d0dfd43ce0b190f2a9cf0904a7354bb846e52ea082c061020954c631a9584a93316aca9853238b3e4c8a977c5a9263d1b0e30886c28f2b0134a4c47938b3e4c8c0ff879484fb1c843c9827d25de195a3ecc7d922523f6c0b88edc855309941548e00ab230c14520558d8e6e3802ac3c3052b0d562e65a9589a71632eaac3c3031481560e2d594970bad55ae20e8404aacf168cab5468185ca2c7a310c6210d0154ae2d6952aaac71adc8fd43cf85fe0f3a841c265060a420aa91c303165d38061328e00aa3312dca91522d897248b2164c23f0591542e324958aa6830c8c1a353278db24d8298bc5c30811275e2d0859b13ad4a1e2e19316919f0474467520f8c4611320bcc6270892113419f81789f171684a8c4b55a64e47ea3f1c7e302ea05b476947e3a21a05a478842ab8092041ca6440f3a41e1a5c34d80f3195505e6077806a81e7483c34b8a0101e60bac9078697161503ce9078697140203cc0bc82ab085216ac3f185c3072a)) (q (ReplayFast.packedGroup 6 0x24c12486ae9b8f02fc3864c37863a30da6a0c5d51cb5344e02182251bd130de6c980c9001e1b5c6da9405023e038c460c27327c6374413d86ae8443088438647a38a06230a110c2211a561e8c67d806f001e08946f4809f008630dc729894d0062047cb0f81631ba2523411686bd0dee1b44460818d1c7d2306054841303a91e8e18b85230a3a08246e8800f0dae387413d809700ee364c064815901c6047c3864221a6ea08946f4800f0e02587c6e88cfb04421abe18b8e1c84430924a10409f9a82394a007c225006237a402182211ae6045c46087a30d72003c3578e52801f003c6f482211ae6045c460803100861e8c35c80c71a261b8c3a98385071a39547288e5b04aa117429d817d013e0d4cb0c8d2a801f37a41108d73022e230401880430f461ae4357800f1ca51abe061870c801f08843d18d731bd21c243a98d13070a0e3472a8e511cb61174357853b001e0d42689cde9044235cc37185f50c0617ec28f85ed1caa4fa41948e5126ce0a9c71f47a3986e0db42fa86030bf6147c2f68e5506e64fa43d14c379152394a110c2211c7d2e062b68e5a91530df472a42218b1e180c11088a91a56269c10b8311062a0c2c18b82d90d1229440dc8e58934f17d4298c5850d1d08862fa858504421a3c10b42219bd21c2437a858f0c06147c29086891cb20c7418b8db51c3a0b6408f8165118214c42ea83630442396a298ce53018614c2110ce510a7608841838c2891b306cc91b48c39cb238fc2fa85851545230628e8523045a3722459c45b1ca91cae02182310d711c3618e8db48d7706bc0884531838e4f840ee421b9a9a08946f486030a3e17b4157821b2c3e08646e8829904f2269a10fcc3716d60abc2fa85ed2c3e087c298865f1182396c2c2857d0a3e230c601853b1ca2584c2eb45319ba20abc2fa86030bda04c43318d4d053209e45c0421f8bea17b410f806900ca018446c95f6843f16142c6821f1b8e1754023804d1ca634ac20488b31ca1087e1578ddb2c3e37440f49411045e16142c68067071a0e1c7298e511caa13dc2988cfb043e02f46958075016202d40d88404843f010c35d94911a261c3410f4531808614c439587072922344c10fc34b043d371e2be85ed1b8e57da6edc5f50bda0db433095f69b8f4dec18d867e8e57030405c8e531a56011c3dc421b986e371c5b5822f0a3a148c15b872b0e0e086c0f48dc9841237426e3c1291ca9350606080bd19f64dd46954cc996d60ae261bc29f1c7d2dbe18d8e1c96d7194c72a48c18a3e018c02688c12bee394429d8e5a911301bc28f8521289e519c72983e307d6529c72847a386523942100c24904011c2e6958e3f115201bc05c817d11121b44385800b0a3e148c1158de916d635cc06580c7054e364c6a6821b045e08b470187a31ba12dae062808900922dac6c988ab019200e46a64b6b9c7e17d42c281b51cb22a8e34a89578d12085a454c51f0a46095c16248898a3e148ca2682c5845637a2152ce131bb609d471e4259ac4205fc0c08d0c842f148c5b7851d041a2fdc12c851f0456085c6e388a9058a0c0caf482a4842f148c5b7851d041a2fdc12c8217053e3724551851f12b222245fb82590b1e180ca6f821905c2255c4a948a98a3e148c1158b6f0a3a08344448bf704b2085c2c786031bba371c1508d6100922dac17093f912a6350413c88a896d70a945b581ff15d92dae61b830316d52a8eaf48b2e911309645fb8aa3061e2dbc597825917ee2a8c187852316de147410682172bd22222551c52316de147412c820d17ee085c5278aa32c7e28c25b7d61f0b1e0964958851f0a4608ac10b860317ee17b414c8cc91bba537c1538d65019a04ac0878b6f107e2dca5b7c51f0a4608ac10b8cc91bba256430195db0bda0a6412c8bf7054e3594066812b021e0a542c792b127d6561c5b7864d0baa0c6cabf93dd29b9332610b825917ee17b430182990b1e4ac428f852304560a8414f8d61019a04ac087883f1992194c6f94cc9aaa230ea5b7c58f2562332410b825917ee147c291822b1bca17d428e85ed1bba537c5b78b6b0aa6198c5b94cc98bda085c30182950532147c291822b17ee0964150829f1ac2012497f80cd0256043c10b825917ee147c291822b1bca180caed85f50bda0c6cabf865f1b4e332427d8df2ac7f07fc4445617854e35926f2ce13053e37da444cdc9053e08946e3425984b2085c44496171811222610b962a84b3085c12c88892c2e2dca444c22504b2085c2fa85ed111622246ff8de50cbe0a8c2b5806b101635bab10cd5b03263452b0ac0390a46148403e80cf00595486a908a90abd32dac0ff8ac0a59f1bcc0e94c5d98ba0bd41738c3c98bb287c17489ce8d034b3c61e868117852ef66b08d7f0a7635d212cc2592c2a08645de425984b2147c291822b27d637925dec51f0a3a333c2c7852325622ef458c820d2bd1096662e826504b20b8c164873b25321ea428f8cba84b317b42be867f042e317411f82c50a3e148c11586030a3a587c14a963f0b6e086412c96211b8d58fe28e851f199e2c64aa38bbcac2f37fc3298e44ac2b147c291822b1bc9317628f8523045637942fa85ed042e154432f851f27ce3172a6fc30327d730a410c8b4899af58e44c7463b8c7616dc18194de98bb335c604821916e52c4e27d8e54842f180c10b83170b1e) (q (ReplayFast.packedGroup 6 0x147c14e8473019e00f428e857d0a4614847398e6108b231ac47b925729d60d1c1c58e7d0a7608ac6fa421380021474290821307120d1c21484a10bea147c162829d295208541f58e5f09b24b0c6b18216858b0e24250809d007a17d42c2858d0c02147c207804d10ba11dc095806a844f069c0f342158942033ca54822709b208549d68dba844f12842fa85852586086e34a8216842b12342be83ce842712842c68001013a161428f840b053a02bc1098c7109b2136c73342138942123428440af87d20fac72e40a78d2e2a32049c45d256d0006357809300021e8c6da400f845e49f2000c0930a3e148472a800106da0df41b98e531ca2108c1b24001801e35344618d931caa0ad469582270126135c0008e530a0252dc72c8cfb043602bc44486d10f02120a000c8c31b26089c208800f1a9a0ad469580bb1caa071c04985850afa144410a8d7316de000462285d68003003c6a682b51a56084c3be80a70dc2000407e42139caa024c26b8482814f00fc28f85230efa1e0c95d86e124fe040407e80070456029c1098de8842b003c6a682b51a5600fc04984d70a3e148c024812b287e4f0c22a846d19f62e04728802f0efa0f9c35f875125760d4c9a982150589230e113809309ae003c6a688c30a02394c72a837d018635046e38e03026637246b980cd090611540874dc99a82024c26b848b0906193c6228e5a9b8f3954729837d0126135c329848a9a83024c26b800f1a9a00e43c086f703ba05440ed8cfb16de06046b98d2b0092588a689c78127712e0604984d70a3a147c24084830c9a193c1b68b80999317d43008c938092013423c4c91808e4c4a622c51f0a42115422e94731ca130dea1c93fc974b04c40f34b6f801e35340bf81871b260ad46954b6b8cf2282a589c0bd289647d420c48b3819a495a3fcc69b0d2e282a386c51d0a3e5032279c4f302d6275210fc1b908f1024e72a821f1b6a13ec0498cab001e35344d38217122a00e42fa85ed0d2e32a432e866102664e6210fc00f1a9a087c72b8093093e17d42c2857d0bda04c4347870d042e2454655869719524dec32e470d9caa003c6a680390bea161434784f7042e394c34c892b084e01aa049c57d0bda024c33f82ff0ff1024e10f8e5711662c4c6da800f1a9a1c3467d8131012652cc6c9815d16dd29ee1e6809a9167087c72b8b03116633ec048849d189122ce10f8e570e1b127404d421f8e1a22cc48a89f9091a003c6a6858d0afa32ac24a8c49043e0f7a459c48d0b1a15f438688b301120f7c46089d39402123c4e948c18922124c62848b3801e35343868cfb1166124c495821fa786364c0aa8161043d22ce67d800f1a9a163c30188052786364c27a8db51c7e0b844e282c716dd22a62be93c08ff3261428e89fb0a46268410681ff1ba11c362be848d27811c2e64289ed092632321e7c493079e31e2049c0930d5f18042f684488127024c72c84e11ca90ad60239614815f115422c82211ca1024e0498e590bea18040578477056a003c6a692ef27f10ad630085f51cb2024c057847329520fe43fb849e815f395424682211ca211644f780af192a2bfc28e8c910b36183c28f8c93001e35342fa85ed05ee580c70e87d31a6e14bc29481ff0aa2154c5d28ca9051a198a057c9ef093a026c0578cfa8443147c290924a815f2bfc0488c448127024c7298e5909be3952049c00f1a9a024c6da8131015e05f40f340af801e35340498db51ca617d430082211b26033c72a837d015e0ad46b98477119e2424541809f2c2a1c2c67d42b59ca639640078d4d007216142c680491bf6069c695840b07d229ea110c00f1a9a394c72c80390272395415a82210efa4aec370870d1ae6012406686af24ae01d40368d2b017a520a386c0cb116603f2357c1310072012406688ab035a079a15ac129063a380a049c093044f049c72a40939cb2394c0498d93030a030c0ed86f70f023954110ce531cb2003c6a6837d090622cc05780cd1ae502be72c800f1a9a00e42c2858d0a3e148422a88b308b235cc7288049021a0dac05792568127030c0078d4d0a3a3954093837d0436076c37b872f0f02088413980931c06344ca058dd128221af42458483045a08d432684591bd2396c93d8e508443003c6a693f91ae622cc241421b801e353401c818b031e35cc69580491bf5024e093851f0a46332411782c4801f086c049800f19f6058c0b7821f96de36d2007c00f1c06048428f85230442087c16242218436024c4a894048437003c70182330e19024e0078e030242038404987312c3e374413c821b16d60ad204fc5230a4200dcaef40938126027c01880931ca622a40078e03024249fc0218de9001e380c28e82210416374413c87f884430384301851f0bda089c14c4093801e024c6c980c91c06048411080e30dba1ccc61b8cc88443003c1108e028127003c7018093044309e43864093801e038430185ed044233ecb0f8dd10532024c70e824912f5024e049831b1b6906a60d492368443038430085ed1181024e11080bf012508860078e0302421abc0e982211c7d30de11b8d40918352dc22846af801e380c357870dac3e3742357c6f50dae52e2110c191031a3964a5f8d2a801f003c3868c370442058c0b38cfb296e395a007cc37001e024e4a88cfa801f371c460800f2c3e374418e8db5023e) (ReplayFast.packedGroup 6 0xe84367817d069200f43a5838927d21474290834704264f6c2be88b52a121414342422796de17d430084730a0a089a056c2130712027401e86d919ce01cc69380ad00a202a436886e519f6339402488ab10de0334677812119c502b610980ad044a33b412b8cf88db3084c1a485f50b0a163430088a1034e06ac672847d081e342423089e0815b084c04e803d19ce349c03980ad0da21b643728cfb19ca012445580c5019a03946714d27833233e2450c51d0a420e241a3821327b615f469395090a0a2282693d3db116933ee06582551a0531be21488b58836079a362c51d0a4236e41c48213068e33a41d0806f0172025436292bb015608946d382571b610dd61ba803f0c0217b49a1844d1b52502c6d28235298e4bfc6ad48a18bea18042398b6f0d0b2e044f043e9825a31ba12cce7308ba35ea10ac2ed0cf50416057858d0692161404e84110812278a057c09d000216142c680af020a360410a82131b7202f41f48dbd02c2056c6d68d3d1b7613ac1be809b074210e42048db707ce10543b792bb289604f412c8c1708af0be49fc4439817a02742c2858d0a3e0a7442e83e308161054236876f04b21a121f4c21308860fa210acd8119d234ec0af84431b7904160578001042a04142218001013a041422b8439063622840ac815719e52286671815d1a8d115e9ed803d0b0a163430086030a3e013414e885d1156102c221846d01bd10e6000810527b6365c6cc809d007a17d42c2858d0c02180c2fd851d0a4217b42048d9507ce110c45a834708ae11e421c88a11aad115e24b8d950b1a00049ed8585081200f42fa8601009222ac22b847302121a3ca60445780024f6c6cb8d9908ae367c0d784cc88af116426f8456916b36542c6800127b616142048d971b3200f42fa86010c0617ec2f6806300d210e445a8c6f08e6367c22c845698df140ca4348b589ae137ca438d9e820b04141c583892c6d041630085ed089a15f42c6851d0a420d1c1ee841b0a3e041414e803d0e9631bc03593e91a4e22d47308e7319f635ea45ac04b02c2057c6798ce519fa340c676828d08ba33bc15188b49a4f36646ca8d5719f71174483441b807a180428e852100d201846938346820b1474290858d0b0a02740828409071254d41a341058b1e1634043803d0bea14742be851f0a461484026838310ba22ac1a383dd08360fd4082920d03cd085604e80010b0a163428e851f0a42084c10a829d070621742058347096e13141e88d2b03cd08560578215000131f667d8c70842b085463e4d418d1e132a695c03d0c020184693c17918dd33ee2498c7898fb16341098585013a10243d1888d18ee0c749f247a387161e8a637c6010bda0cfc226813128c203c2633cc3f092a31e21f4c5850afa13642eb4215842608546cb831b1c4e05640b08d51088639aa10ac51f07c60a7405e83e71b2a026c1e88e6102c2056c7108d4f1cbe13ac19f82150c9a57dc3278e64842b397c1be813107420854702812925490856a3094568427147429083892c5102be1098215015e0fa2622c30b042d02be30085ed015e113260ac2170bea180428f829d08fa222691c92c2815f027400085850b1a147c9ed840b053a22240578e6d07ce398a444c0010a3e0a7430085f508e62dbc5c093db007a115c47b85f50b0a15f434a82170d3631b49e8962c88af00049ed848d18ce115c4444b8197024f1a444c58f0c0631bc44482ef05c60b6460a4b819702116422d8d749703397c2308d7896df04b499548898b0a14742be8c6918de166c307867b0fa634dc941852887d30854109809d000217d42c2858d0c02147c6e08d3d1112102c6dc829d07d236dc6dd940708e611642888c66918701dca3848a58092035404f48898a3a14841c493db068e36f41e58888842b084c00086010bda08549ed844c911305c46744215842a06ac0a3831b0b1e180c16c47a38bea57dc18e8836842b36e405e82131a7a027400085850b1a180428e851f0a4217b46dd8123042a0f8c204838310ba0d1c22a846d09864e6c6ad821719d2031c0378db11a4e067c9a742159b7236ec10987a3000217d4300851f053a36dc1f38215013e035423c8d5b08ba31ac26c82251bc11366300851d0a4217b41c59630842b36e428f8001053a36dc1f382131a7a14742908ce902de05c46de84db282e0d1c24b93dd2c6e31f464085510b36183c9a5867a84270004109821509b11e8e6dc8dbb013a16142c68049009a33246ad8409114a36da26cc4430b1a14742be852109b613641a344db871658da26cc95107b90856221851d0a3e14841c483470796085414e84d91cf634246e08175063638e226cc03f0bea180421482c509b636ec6748dbd1b6e115423c802f017205d41b993f91b5a0a44a298da51b5208cc094805d0f0e136226dc51d0a460b146dd8ce91b7a36dc05c817506e636b4a298da90252136c09580ef041a356c6d2962b08ba4da4afb8783290a371226dc2c528a636a4094837316da50fc1488d5b1b4a11749b4878309b3121c32a83cf8baa3712162c1310356079a10ac51d0a420e249a642138002110c04e85f50b0a1634300851d0a3e148425082131b7a08540988389068e0b1420d840f044e11dc42e42c5894239cc28f829d295239841f593fe842b12842c68443013a161428f840b053a02bc30084a10bea))))) (q (q (q (ReplayFast.packedGroup 6 0x83467782730caa49f226cd3ed019a043a109c12701864f7c93f87832911024e000851d0a4215f403a858d07ba0d1c1c1838b06da01a4031961b015a4f7c01e8e6b1cce33fc7388e5d024e00bc0b580bf008a024c26c86bf08aa117422c82131aee39b4a1f88aa89b308dc11a8e0928163752109c45508ba11646bb8e6d03720432049c0cf019a024c6cb4075815a000410984d911c6011c01e807528f2495a26cc6010bda11344a88c3709b2353a3b7c51f1b3236146ab8033046a010435f845508ba21746ca44d98ede02b414684d91a9a05540a98e3289b31dbca0586010002084c26c9347015a4f7c01e88b3111a34ac0248179013522360008213281602b44ab82251bc622340239465067e48d2446cd19111a346a459cda31b3236140938235111a08946c3488d8066010c96547c9809222ca3b7c0010426136405693df0ede02b4637800104264d1c28e85230412025c03a809b0742223468f8d388edf13640008213015a00f404b801901364f141d0876f111a055473587c91ce5353ea3c80f09a9b366c0b68d8c986f000410984d9268e02b49ef803d0c02147429185210bda01a40308115068e05e422680eb07424fe490e93fb041a00b403a8c371a3e368c69cc9571a71347e9a380ad111a255c6978d311a3e19543e4488d9b32365c44687c8986f02b40e38001007a35543b78d4d02aa36646c28c371aad35367398dd9186e35ea3b7c88d02aa4fda26cc0010bea0e2c26c876f0266350641b95f6914b184caa6476f8a3a1484000838b068e0e8426c80ad04264f7c0e3851f0ede049c452804d053a21749e183e32a3211546a08e6b1b2e05544fc4d4186fa10549508482914b02b43b7851d0a4200041c583470742084c4528d471cb922963b7851d0a4200041c5834707421364056821327be071c2fa86011a82351c6cb88a5278611e46bb845d0a2624226a0c76f015a1474290800107160d1c1d0821327be35040aa8e6b1a8f57dc32687c89a8304e4056851d0a4200041c583470742084cafb864d1a820124942476f8a3a1484000838b068e1364056821327be071c6a393c31b3235343b78e5e9a9b02b47398155038e000428f829d10ba54644fc476f8002136405681c704264f7c1c5851d0a420d1c6a393c31b32399c1d0837108321dbc95d8d4d26ea34c26a6c1812895351e7338047009a4a246988e5f07ce144c47e4d418f92365c72e8093812635da69ecb6f1a16340c6828ceb024e13bc11a86be9a7705fc3624d359a0613bc6824d2da7e2397c1c08e649a57049c08c8d789a532dbc9f68d391a6234cc68c8ce11a1a34b41c0812709de08d405f845d0d7d344602280431bd533ee73883af1a15096612c8e6098df049c60ac1251c192dbe019802f19d5255e01f80ad0002147c0c081d50de61be495d934907c60a744ab927f00663754a258dd292af08946f148e38186509a45ace791cfe3992450cddd2c2e37fa446cd991b4619546c447a3936603cc4e146c58196233a113c6010c06254406f41058372037a056c0ad0002041468a82270baa371428e852107120d1c9ed8dbd1b7622343624227ac6e1474290838b068e0e84afb864d11c636e402385f50afa17b46dd93dd0cc20df4a91937b07a20454674848b01824a8a082c0010bea17b4113810488371474290838b2c49089e000851d0a420e249ed83470836089c21481e6844f00041c48601044e17b49ed844d0a3a14841a38213114210a43d148a18bea16146998ce102be344416286951a6a255c69447a38c0200049ed83890bda113428e8521068e084c2fa8585056a06c40d68695083a305473d8d0902be367a372d5f70bad1b661fc829c844f089c000455789ee32a221cc12d03cd089e01e86010a3a14842f6843907124f6c1a3844d0262155c113888d1a6234e469986c58c9e13b4342c4291951155e21c83890c024f6c2f6844d0262238c28e8521068e17d42be84290aae34c469984ed100e358c9bd8ca90ff2085a2abc389007a18049ed85ed089a04c411344db8d3627ba113c04700d5041626d96372bee02be18e8660815b000405780ad020a000411384398afa16143d185d6844f000411393db2c350f3e1f184a92a750dd61f184a92585089e00082130a3e0f8c14e809d007a04c41ba8049019a089c45543758002147c1f1829d06ea2e0430085f508f227b21bac51f053a18042fa84790b0a14146a042c58a0a0b12082c51f07c60a7401e85f50c0214742908db707ce0fac6dc8dc107124f6c109834719d20e8401780b9291a1b243c0961b1b760dcc0828d5b08f21174a63811d13e2121c2ab864d2bee3712082cce9017200bc04e8049019a22ac0da8375079d02b60578001015a04146db86850a3a14841c183470742147c42e829d009a02742c2858d0c0217b46dc840b08da36ec6ad837d0d8a0f449cd8dbd278613ac21c8d808d8b0e842c6857d19d20f74a4684430d924c9c69e46858a3a14846db8383068e0e8428f829d04260fd46748dc10d9e06946d8410580021474290810507124f6c109834707421a1467e86cf02fa31ba342c51d0a420e241a3851f083a0a72082c001007a147428f963707161a1402681048d0b16342c2809d081214740009637071600f428f87ff020b58b42b640ad815e00042c2857d020a1b143d185d7015a14742908389068e) (ReplayFast.packedGroup 6 0x17d42f6866308fa0b1226cc225114111f6000832f0a3a0a8c6f58df718c2117432a8c9886eb17d4300837508f10b1670682a31be5024e16280930182106c6dc8d77044a37bc18e8e090546382473385f50afa17b418d89a70cc219fc10b86532bf2301a1a4c001065e149c63093d30546357a162c0930182106c000832f0bea18042f682c508f211dc25b81d1069236e2162c0930836000419786010bda0b1423e84290d9e1a1426c8d5a8d9f000428f8dbb0a0a141c2ea8225170239cc9a283b1188d1a1626b841b00a2015400084f31b6e1754112832108ba37849de835089e7000419786010bda1366283844888fb0b1404980c11aee3974733822508ba37bc72182a717c90b1626b80930172030402a8001065e180428f85210bda08841b58d771a5e399c2008e6d09b213cc6cb4093812633f41d58cff017a3384162847d09ae0154000832f1a12339430085ed1a06136467384f3856a113a26cc45b0196065c467447d883633a41f2c001065e18042f683498a061122162c09319fa106c67482c5069206c467080bd19fe0eae1108375870a4fa21a4cd090bea16145518cf8858b024c67e851f0a420b14684837504420d241b54375812633f41628d09083633a428f852124e60d949f48349880233fc05e8ce0858b024c67e841b19d217d430084a108ee17d430185fb0a3e17b493983288127024c10dd4250001024e67286d100020c84672821b19fe02f467082b519ce032c1628d0907ca065c04942c5817a338420d8ce900a200040d882c51a0a0eac68142c5826250f210dc41b19d200041908ce500a2015410d8ce10baa342c1a48d09058a339c0658d2701fa1b9c3aa83510a76089467643498baa342c6708349000217d42c2858d0c02147428f84a107d611f42078c6918d6149c2a984d918da0abcb15421b883633a40008321069233942fa85850c020ad467380cb09e6024c3428d0908fa1144283837504351a1609881b10a0a079a279c2b519ce065467c441b80aa000405f80bb09e6282467085d5044a342c676841b19fa0c8429d868519ca1b3c67380cb02fe1b641a8840d27dd1b6620d8cfd0da3117468146cf8002106c67e8321056a52fc6718d0903161184357d47f0f591a1605f84f31412175468580bb19c20894676841b19fa14ec35780471bf61a12357c0010a3a147c01d89450a4e33aa342c4f3017e02ec670822519da28242ea8d0b083633f429d80012c3e33ac2938ce70bea16142c786030a3a147c67c82e1030630a454e81b90d2a31145b444f3a7aa4dd447144878caa3332049c05100aa024a228c001065e1aba20dc3f903a10d363008450842700041978cdf0a7631820e8c51f0a42529a049c09301f902b6190834c81271b9c3aa834c80eb0dc493f4001815a000428e852100ea4f6c049838b068e110c1d083d103a2084c6a38d5302c6340a0e8c00100ea4f6c049838b03a202b40e393dd2bee106c01e8807243109661589084842733fc0b18d5083a317d46a04093800201d49ed963680eb02b430085ed00ea113410980931a6a05ac0a881691b3638cca2984f3042602b404981cf03a2073430085ed0002113428f802f02d605447398e7d1c1e366c1c08655046e0ad4699803f00de4d0c02e927f0da21e1c3989467090e0ae41f18273053a4fe412c4093842618042f6844d015a024c01780bf02d605440b48e731b3638cc09382b528a634cc707803f09e639f41c08655046e4aa2049c2130c0217b400080930712113428e8521068e01d40568d0502aa05b46738cf328a617546778d030bea17b468586630caa1a12109c0930baa084c03a851d0a3e08943678049009a3324406880910022ef445a845d0aaa1c3467e46cf844a084c30085ed0002024c1c4844d0a3a14841a38075015a00f42fa86d90e1a1b3c91a86628e1b08940568213024e1474290800101260e241a383a10c0217b422680750a3e00bc05f870d27d221746968d110d72253404a948d2c3e01c469482b51b36368c277876e8e1b02b405f802f024e000401e80cd02561f24085806d02fa02544a686f503aa13bc73e8df507021caa36cc6010a3a148c6f1817904191b3e6858d0509de10a450344f38baa024a109c0930baa18042f6800101260e24226851d0a420d1c1d080751a0602b405f86cf129a084c0178e79044a34b49a28df309e61caa367c095291a01c469882b51b3113ce681851f280231bc146940b1c5a375c124898884271474290800107120d1c1d080ad0a3e0a7436c83f507c634c473a818f0d9d024e03a80ad038e16342be83dd0126084c7398d03075e144c2794213815a024c06180010a3a14842be80750b1a0f741a3838307160db4034961b27be049c10984830f061e0437b870d111a22cc0b5815502da33f46738cf3008a2db41488d3c91673414730802f02a205a40228d9b1c6649fca2982371c1d223606181dc8e1b02b406180010a3a14842be858d07ba0d1c1c58063007a4f140ee4213815a049c04980010a3a14842be80750b1a0f741a3838307160db403480632c364f7c01e851f08aa084c9e28e7d1cca22d467d810d13b205f41a58d16842715f42c683dd0bea17b41098237046a136444686631c1e05ac1d7870d13b5223628f8523281608ac6f144d999d6502c677421388aa13649ef851d0a46084c0178b6f2816)) (q (ReplayFast.packedGroup 6 0x4aca452c37d1a4101d6022807480cb08f403243a58cd20e921d8c263076115ce09281dc848f15cc123459f8b3e2292476c5c311d923a62c988e8842b168c10a43cf8d0e0f3a47bc12d290d0aa618182a885230b941484005822e001244cc0c9113102b61b780ac91e318fcad842978c4e0a5a477c62725b10a5631382948537189c14d47cd88621f32476c395279923a62c194ec8f2719a47c5471f8c261e4a279c3152ae90a46309871e81c700d4a2c400985224eda002c0c701c5000e1d680050d920254001800909e501d6061807491c70bdc17989ac91670bbc84140a1808e013405084071166133a469c13d077122ce48a80a11266011c02688b308621f3434c869b2b4e257a459c57b0b02102244ec3e7208121e60c6819f2085212e2f485ef08f1208610386b68f9b0134024864308f1188600c8096814301840f384d112660284310882711662082310c93300c2007403188d311fa1f344a0862124a2238c4258209113a24d40ff914a8f9b0134025804700921a5c49e9011073a4b2443c8909014a1f32471c061009a007402380630c4249444258209113a24d40ff914907ce3de2469c0470092234c8f084fd1f2522ce45988d389ea13c489048b3809a011c7d148b187160d142b648a1aabe10741ca85c30a42147c0009473065e1024a0e94989017005caaf841d0b860e5420294ad070e488c2f686010bea57dc405847691330564a1142998c4e0a6244bc12702aa13bc0ea488d825e042c088846f26ed21ce4398f1f06e63c6a439c37106fa3c72436c00119f20eb472144039272100c3f445798b56017c808851f02924e7c2bc876b245e4ea242ac017243121361e78a908f73005c3dc484782fe03f2422ccbd1087313c24a89fe90770c841b783329047063c0ea480387f202ca3fac4310c8611ca3dbc67304ce4e7213fc01704fd1eae25784b515011e9e30c844c8edf00c40178e94856f08bc15182b70dd20402247c48f1996124450f448f891e1254506475b8c860e42126c1ff0b3e09343e94727804a00a40a5470980fa052a368ca9b14ae0c1c53146cf80664cba361c11d01f901ae00b806a8d6f169c2b394c48d0b005c02487b68cd70a84a0945798b5616fc21385650bad13ce01a83ad06ee498a217c23b05d6541435b8e0087631844174956e875316541ed43a7874e13dc27d8fd4874f405c27e8fd683d308fcb0240678c264c7200bc4f31ac6005c49740378432178a00bc017125200dc423406585d607fcab19386806f07a403280371231019668788e8806f200c439803725de226201bcd0f047607fc17891fb0e1e00dc909830b0f5d00f613c8ef48073189c9044017802e1a5c3678922802f005c342887311321a5c2d0866b007200f4032884d10aa1454a1887270cce211424687f5085e18d4361883a80cb16ec335806500ce08ec48d83a585e6168428a81ff075247dc1d292fb0fa61c4c1d387aa874b0e941d896270af10ea617985a10f1e1e5c3a787a70e2a1f4412983a925f50e9e1d3825280bf16fca8d4017802e19d434b875b00be1b4200bc0170d2e1b44367cd59057a00ee2fc8836802f1b3c00b82230cea00ec01e8709202214d402f85ab10da225c47688ef0e1b0c440ff821922611c2634b86d191e21c2436846cf8cea1dbc34b870d0d9d1dbe33a805f0b5622c23adc5ab10851d6697d887d23ed00de01b803b11d2234c17d8ee28eab19042b1865c8e57194c32891e48e1b23c4384c497200d1b669e491f68da3343c367c6cf0d2e1a6c49f46cf99521a644ae4685807600f431185a70a71198e0ff8ee289e700e401e84d98bd211f2243cfd71db2055c847447d8bee113a1d5c19b032641221a6cf73032e3d021a4c605089d0b168459333207d089e7ec951f2121087674e8fd102a23efa109c1251fe907a630e952a83a3074441184af1041074625984b511ed028641284b511f5027e1c1934081270e141fc943706c9004607989bc801700440058093013e004405e85d51aed024e008800b012635dc05e809fa6ea3432049c00b14f600446bf80930bea17b46bd88a90142359432f809f0ca232a424989fe8143106c00882c4813f35fc2fa85ed1aca197c3288cbc8127106c0088d5b0016000419785f50b0a16342be84f31aee02f4686946507ae140c6be8695042e1a246b74051854651aa027c2d9028d004610d80110016013ca3c81310c06147429185ed01e2082418d8294809f0c74008c00b0836024c20d809f1b02032c005947908363604005851d0a46014468a8073041217546d282250756000420d8db7064237140278053006a369c6f081e900221aac3ad8709288e028410e409f8016106c000832f0a3a147c29181d11b72084c04f804b009a08242ea8b111bc2251a109c0010836002c0e88db9296e033c19785ed06990746005841b017a345402882b5044d03fe1fa81d0812736e405e93751a29014601b85230a423242005c41b0426002c112831d1ab6369c1538db08017089410980930baa0dd4110841b00a20154029800106920c746dd8da71bc236dc190845d06a203fc3ac800b28750d26109841b058b0c746ad421381260b1411285f50baa17b433183750442587c9f2851d0a3e2ffc6018beb042622d2162c2250baa0dd411084d92c3e17d42f686630a3a147c1628d791afe2ef41a48486858b) (ReplayFast.packedGroup 6 0x3f4a451c8f902ca228a2b8c9ed134226144f1857113892d5627e84fb23b92d16188899494873c24801816322051b46368830d14852d0e5018b41938a0c1c4da472380ce1c8c8fb4b3184f625ea590c2490a4e2c1252fc64324ed290e5218bfc894f297c25684a7191d297e54884a51501290e1828c349243248459083151485248618883131465247648e8920946f00d4019802f1dcd258e4b18c3517fa0c0c5b3496392c62d041888bc692c70c2c1838b36924f17845e7831514a11c7e5a48a3706262cc236cc3072b21178618583030612297a29fc53f0e3e1b649c68927272a4bbc2f08d6716862eb49778ba905c60c6c4b14b43a5de2eca4b1c9630b662c8e27484e12215258e97787dd0e6e258a38fc6d925de2b3236cd395062e359c9ca82e3124e14fc38f86d9271a20fc5918b030cca15449ca82e3124e14fc38f86d90bc22bf42528b0715b216cc3f092990f522ae2591d39505c6249c29f871f161a1b661319547270e154439d87390cca34dc39082af0db129de9e584ad0952129453b403d82c600f47724ab5a1d6435413c8fd295672a8c27d84fd23752a8e88584f722110f3e1e784ad14f1004e0099461029527ee81a81871ec5272643a88b90552247a4b1c23d270e491c5be494f8b721a2ca9885b30c6e2fa2444c889258232b238fc71f2b36253c24e8c4a929f249c29f8b05272a27ec11e82e325de2eacab893868abb149c1bd855c8a7f14fc38fc567129e4e5229fd39505f6359c617853f272a0bec2f08c29124e0b8c977938d1a1e1d6c9df85b30fc21c4c5c589c5167e2b946138c0d03fe580229fc53f272a0bec977871f04c22e2a38fd39505f62f1229fc551272a0bec2f08c29124e0b8c97786150a7e1984157896313924a6c5bb871f17912726591871f1685258e56a929b156914fe2f08551272a0bec614892725de18fc321938d185e4efc2d987e11a6e4a6429f896313924c8c56a87a915692726591821916ed258e5e487a91685253e18b8664924f249c4a7895b86160c1c59a494f924e4e5417d8bc512930c4459f49279ace4e5417d8c2f1ace2fdc1818b6292432b841818ac09237246c56a491d86160c1c559491b86222ad248bc42923d5202e40588a12ad924160ef8a06920344fc8b882791ff923e6aff8ffc84d309a410448f589761432478c1e5140e4e82473c42b11a321549d248c58c0e11241978000916f05f410c80f9044637f482a48af84de04fc16d48a7a00609e48a148a39fa605a474f48959f9a05a474c48879ffa3fbc14f8fe491070ce4227488186f20cca43ec69d194121de18183b090e3157caa1486b852a09a4111485b818e508a429c26f13b1207e4e482ed14211ff615081008fe7032c22d88468fe30c2c99a47ef9e2609248a345e1a72a19042b1831711a116ce2d985e08fdb1fdca0e95348fd719bc2df85a90b2d1efe30f844e8f6b02443b0871316aa0eca3cbc09b1d451e3e0ef806a8f1b16943898761012248521cbc39706591d3e23d832c8e4b00bc01a8f191dee195478b4715914646ca296c63f0cc1093e2cd887d113d07860f0806a81a724749c680d31242093c4a486170a5a258c31f88f1110620b4981865d0cc2229c2a882af118a0c3c38a441f83c612fc20f8510849f2484069852d049d1c56130929a849f247428b824f2636159c48b424f8cd200bc019894f0fe61c3c1a0885b1202221c47a85a304765514127441f883e2152296c92101a614b448b870f11f10d0630b856706822d14035470f8ace5102296c0d3122e248448e852d116e184c438424f8e1e093a309c311123514b648282818c8621da069c92101a6247429682808b3b199418e85128a5b14b445b452f8966485a296c8710b3a2a8c48e878f0f1a0e8429282190f5215443328229057a00bc019820f01363b82140c59d271a00cc01a88c50502184c45382bd0cca1544296878f0f1a1c52140c59d006a00cc29787970e4a0a043c7878d0cca154438ac7a911050a060198031055e0af414088a681a74e3438a89270e9e166c551878f0f1a247401a8001092e034c214851303ca01ac3e687f10fd64a243f680370fdd034e30c8069067e112422585fd0bee186c069428184c20a023a7c59b15461d3c3e8878f0f1a247443587b5091a1ff493488af112a1ea415e912e8f6b21ac2cd8aa30f1e47bc48e87bf103e078c47888f50a1a22bc25087b48f7f21ac2cd8aa30f1e1e348f7891d115e1ea42a8931b0eb623d43df88e6901f0bbc4694715a71a256c2cd8aa30f2e1c54429938d12b600bc019888104a60bdc40748818476220243ec87d15452d161608664954700cc01a860f0a5d0016a10827b0e061b6c00247c9918232aa00bc0170f91254e00b89529413005cb164a07802e4e620bcc01702f1276600b92868557005c1554425802e10924d6c01729911d2e00b874a84d7005c1354795802e1e524c4c0172745257600b92d492af005c9694437802e10da455c01711550cae00b832a90df005c4374947802e4a721cdc0170735251600b925c88f7005c23d4941802e495a49fc017245124f600b9222805b005c01649358ce6051a48dc2191235038e11780e2925f2d14188830b179524a6042839e913f183c44f49238ce254fa48dc5e324b254c2279c17d127213ca48cc1070385245630085f70bfa17bcaae48fd85ea))) (q (q (ReplayFast.packedGroup 6 0x395c7a649778332064c83a496985ca2c5a4b3ca6b092a2a3a460ce131c1e44023d8c7c91181089e3d8822690ef259c4b6896b12ee21dc4b44e57832a3e5272ac89d114605940c4818d1e8d394e0b3816d02aa3efa143c28703dd3946823819f1ee137fe6ff90c302fe41f2721d109208606548464e339e1a058c80443a98b060ea270ec2672b25384e7098e1d1e0e05448594e2382c205d475c4e1382a605b47094d4d9c6635326edce231f96058c7654d59829e058c7614d159bb63cea134c2692461266e4a2899b0e9d2fa69d988af1a29274e121802c84d309a414948c193a627e23e4c8c10f921254624463182b24242066c0cd2aed18b631786310c5a2fa2648c0411ab11ec63d98fc702a23a9210ec7b1043a3244a968fb89c7f3af40b18fbc9c6753e478581632009388e0a781511d5138760b581551d7d384e0b48ec69c1f3b6c0ae90909c1b3acc0b18fb49c0f286c4e582e91351381676b8171223d380e823910d032a42426ffc183031240da6fdcea102d640626fbcdf71bf63c2c0b68f2a9bf705a40b591b29bef3b7c8828175225537d66fd8df51bee3a540ba8fd89bf737ec0b4816502da3a926fdd50302ce05ac74e4df782e643cc76d4df59da243cc7e84d4da20a3f740b78ede9a37353468d4de9a22231fc8254de59fba3b7c0ab90949bbb055c76b4ddb82c6059c7474ccf8a2a145c6674dd983da08321cdc39b0811374e82f9171054e4542684d18323163e3483490ab1a123bfa6e8ca2305d228ba6e4cb1b05d22ba26e3c11f25011d3e3a7802c808b0114021803f1efd37069f181ef0c0d076601181d89ab301146ac4d1b9a363e9408d8fce806700c4019802f1d2d0536012814c9b0f361c1198237229d36f66de917b20ea0a8c8b14dbd9b7a418c14f905a9b7b0a8415391549b6f0a84153915698ff0a8415390da858b31fc1624db583b209126aac0731aa9368e2908e069b3f06548444d89808236226c9c18f1e7d30660208d92858b0b1460c8f55033e40926cdc17f0312062c8604d4d823e3532028c0cb00a13656019852706f64f5a6c9c045008641626c4c043007e3d0a6c3d13d046a462a6c2c27704f2413a6bfcf8503123d125aac4e916a910362068478846308d411891349a9f08dc6a7421399f2084a6bed031031242f22bdc6910d1e15ec2014d1b8242047c08b903a9a33346c68c4c7f983231fc0c681891e7d2cf636c8b3c9af735ec6bf8d7c9aa335447b64d7f818202f47414d7d9dae02e47b64d7b817e030c05d8e8a9aa321e48844d4d824a04647d5489d9aa2353479740ab81561cd40cf889d10f135e6319868a8ac30e2c191809f0ac20d926bbcfd51f62061c79c4d57823e355a6bac3cb28a135ce1b891d69adf01346b2c38300d5074e08f81d29ab300fc7a54d578246045c8224d5581524aec9674d538232049c7d94d51830e06347d74d4f870250626a6c1891e6d351e23681129a8316acaca4d3d894a280a598cb31176534e63d6933d26c134a669484e51a5213dc73b4d35ab9231da699c5fd0be60e1c2394d31867e01aa697c4d703cd34a673784e11cd1349e33884ce9a4315f42c683da815b0f9ca2593730159347e76c815d211d0a2e313828b0c0d346e118823721b53466873822f21e9345e13b827b22752456067954e8dd3119c48a466b84665202206c1b508e50d4e22e8255081a0d4a159c117054219ac37482b29a2b4bd40164d0d92ea024451647b1843a05a43d84d0b8c9211e264ccf692112064c81e4c9182b2057474a421d9c46087263fd02d2116061c7ad4c19983206640c181951e813066162818102fe3d221d5c34d075605fc0c28f5297c3324464c434d97c20eac1a64be19eaa40940d09092856f046c15b4b5398fe30645a982a917c134261d783e72319000e1bb8002932727943d489929a0b099c68292ef1399341613385f92bc2273c34b861b1395266e19d802c84bb0864258834b04b91ca607c9054860f0c1c13389af0bf2358c5a289ce860f17e46b183068c7b1a7450e43078c7a0c1c181899a8c7b26fc18589908aef15dc1848305132115de4b3830312d50fbe25e904c84bb02942de863d04ba1ca42bb83ee99ff046c063827701cd33f60f682068d8b0df43624cfb8be218142244cf98246049c0948fce99df161c2c8840899db16342c2840899d714cca58945099cb0f2c04d4ce3871251ba670c1272571337e2999232875706041d541f58c0e07d42cb4ccda28a45fc13c900c99433f0484581631d812476886900d029e42fa138c02304e1246e48e891a9933424c27e90c899231394274908c98df13ec5e44c6d82aa053c8104c618d0e1db66308b028d83145c2de823d0cda16941c995530d821cec3b693871c020fb45bd4c6980d203c42264c61961a129457e4c47a956113a319c6370c6618d45f44c45a18a13f48474c379e3e13f476c4c27a16e42ec1d68ec09237246c5764bff82ae05447e94bcf83be04da5e5c37d0915235e26788d709992f2654488f9984a04f44fc44a7894e23e46564bbd977a43bc27b90ec977b13f427d9184971711e426295d483eb07d41228271804209c21e7c4d7079d2dbe06d8607254e052a5b4c16f02d23f6a3f7d00f23323c4c0b787ee96632ea42528ba291f3549c54447efa01e46648a387ef166115c62b88a029147228c76990f702de) (ReplayFast.packedGroup 6 0x3f765db82f505ee2b3a772cfdd186730cc17b82ef15cd30ce58782eb186539467728e512a653dfe8d59101024e44048388f9129e202ec7bf81da9aab46ac880812722023e4405d8d548d8b05f41fd8401237a42fc8e09079236e11743624d55a1663e446aa91009fb72d9c34b8b6498ab166c62a4d4191a23f6c6a05005a6ea384c62b4d418f62132c26785ab1a8223b419d87c317d21ec42d5841d273e3b467688ca89fd70c2c4cb4ed1995a30940798bec98af3b440af9088981f0e3c42a4bd3981e315c0798bd29fb725447ed4fdd9416526c4c34c35a1ee465445291928da31b4461a8a6306262f1a7edc4cb2a6a1ec27ecc9a305e6261a5dbcb0f14160bc45db4fd59ada0c7a7e8cfd51fa20bcc9684fd5976e2e341768ace9fa32c3c1728c329f9b05d476c48d1a02a23427e4c11d1f910efe1df809a9f9304a481d48d189ba13c4468831f099610843424307860e48c2468c4dd11a2133c0dd8fc909950efe96283be9f97424c0ca90489f930fec2784fc7a1020a9c8b64c9f8d321a6c64f48d189ba13c446884cb063e3f0e210923491a3137426588d1083a13c2468c4f126ba37d446884ca9f7f4ecc457802c9d1f02fc05d8e8e9dab3b3476a8ede9d1b02fc05d8e8c9f6b17dc2244fa3939a26ac172898c9f2b22fc0dd496b932a3e5418a831112d53e564df830f12f13e4e50f88e3131d317662e8b9305de2f0a7c5c0cf026d3dfea4f86f29ddf3be475882a31ddd2cf60c4818d1e9d1c7e59e871e9dab14ec76a4d4f8252353a468c8d11dcd3de642a831e98bf186c2fc9200865b0e241c2832c91a310844684ac585ee2b12609c2ed12f9267e17682f3133d286e6098c5f01e62f62008c9cd0022286a5a3cf7914ce0c545a34f79861a572a7b8d2df0676189c6b6844a9e573cac5554be78c6a18dc5f34f6d82d643da7a1d0472236117489144f189e2476a26ec4dd1e853d7634b8ca89e9b281c32e4f4b884e01aa7a2c06908593d0e7a184e109d2448a2aec2350ab913c627884f509da447279fc0cf2a91137626e8f3e9e87478c27d91289e831284a7088889e7f13b427a91249e7713b427a90fe9e731c4cab086b69e5f4efc61a4ccb999630ca4bac69b12e93cae53380f314b9254e2c7860312a60b8278dc4931dc13c665ba92ab18793c36860900f02ae3c4a636c5c3083a48fa3ecc7d912a231b2572cae501223032706ce0d208d3c2e31586b29a2b34547b84edb8d363b6a778cef11fd6058c8724cc3a01a42fc0ab8f109863330c61880f317f100460088a1e9d8f555434b8ccb9d8e332a76dc69d1db53b267648fdb1dba055c8494eff936e03cc4e34ec99d923f240a88ea69d93058c0a78ec89def2fec1588bb687bf16ac2ca8243012e0f7a773cee70d3a1a6c50f4ee794361a6450e49d381be57c44e982e08dcb16142be86e49dc706640cf90329c073b8c7014ee59dca06240c38f989dcb41e40c68f509dc73b8c0c4817f217d3b8e819818320f1103e2e1840e9dc332f4ae38cc09db730f45e18b7518163364765c2b105513b1e0798bfa85a309bc16889d887c30f842eb4ebf861e333275cc39329a53aa619785349d4b227c5824a9ba3fa1fc21cfc309153509c6138839e9c9b0e6405a4dc383363daa4a5c94b1b61364e36c83110e3d27ee2bf859107b526c64f589e7138203cc4d843ab86420dbc1a8434d87560d344fd818b1b2503f637986f50dc22534a2d80fc908f032c4234da19b42370c6c1819d1b6525b651f8aaf0616299a426c97512f225b4079896a879f2134a9d83cf14fd208e05d88228007030400144f387c613ca08fc11f1c99229627c88a4890b1214a7e4e5d89823972109c11f04250eae09c83aa8cd7048433546d986061b62441c085029510ce21988828fe7049c3f948478232211a750c22d26ad3a7608b93709aa7047c6a947eb8a3e1faa2d6c5c32ad509f62d6827c9c9b02fca8a47958ce61e526d0cda1030a06446c84da19c9a060c6d04e97862a0c3438f4e959cfe051a255d53b079e12aa749c1c329d20354016497d931625fc079897c9cff19cc98c4e7d8ce60b4c4a98606895327e44f184a9140539ee150829f20b939de311937c925f24bc73b8c3b0606302273bc92f16e539ce65f8c77095e322a72dc11f01c934f64fc8d3d13d9394e7298e5b212605b48674e5b82a605848944e53a20642d40aa91b08c6339cc3188e531fb2054c7e34e539ca605847dc46319ce6396c0b286309ce739cc7e88e53200139ce72d9101029e42ca636ce7318da424c0ad8fda98db31b40b38fc89ce7433c810814f225139c696282e09cdf02ec05f8e869c0b38140a9816d1b39381671a81551b1d1ece4a88df4844f089c3d98e051d7205c47dc4e0582be056c74a4dfb9bf638147ea4dfb9bf6058c0b38f209cdb22bca6d80f09cd709a41074e69a58a0b72732c13d1859398e067814a9cc3033c99d4e5f87be16540fb89449c7f38fc3484e5dab6238fe8f885f92651264e4c989b09bbb38fc0a8814f1d3535666ee8fc31ab242326eecddd1ab205447504ddd9bba3f5258bc09f28ba1022148c29115252afe56f8abf04322c5a12ec30f04b938ce71991089cb705cc729815b211139665268a2105da29123d9c7b3044e05540b58e92856709e41594e57857a0a52707c22f22b925de4bb902f1eba067c85d497792ee)) (q (ReplayFast.packedGroup 6 0x2d66307856f85de12542b74b03a346467c22d906c95770bbc3e592131c022d8a3d7c2e7153516d6180831e87af27e4074c0e90b6a4bac1eb462d9a1e0d1c3df4327864e24a21ebc0e90b8e309407485b52522359c654862d25de552c1eb45b59956401c07485c7190a03a455d863f195217dc2f487af0c16329c5f68c711606168c2da879b0d6219ec24687b108920d146528553078916d62f1821916b10f5e6428ca717da31c41eb8b59069616d410c926b0e752aee6b180e890cf188caa147afa52203a22d7c5af0f5d1c36958895d11dd0f5e5ac8e0117d903a64fc8cad07ae494c1eb80e929b657c455d88671042083c2bc822916b22c0c6538ba917da1c346524abb87ae03a4af894db1e421ec424f8abb10ce2f9c4108b59195616ec62a87cb23de1a2c1888bec9577026c5fc40e987ae03a417c92b110ce186c9bf82bd03da4e02074c0e910cf52d465440e987ae2aec5818c3317ce0f0c0748b58878716ac33985c325120e54aaf825f12a6165c48282d51ef103a6642857901d215e41e18c7d194e184c5f643c38e124e142dd83c32c061f4c3e5871323de219c3454c33828204fc444928912a60cee339841d295e025c120833a95771ec424f935d17f22f9c5ac85bb15762fb41888f11012231225fcc689189254946304af185f657b416d486784760c445bf886717f12b3e0ff824a95772c3c5678af11576578c3e591ef15b60c44345433b805a0cec1d447af868a188ca7143d7984a32b41eb92ef07ae187ca9e849d2a9631245d48b59160608f418595710f5d0f5e6198c2507ae32aa6eec64f0ca245f21ebc3d719521a5c6564bb581de01aa5b4c207291d23166538b590f522fb23c8c5f511890f5e30c87551ebd0f1630787910d6214a4ad5867a878718443078bb4877f37745b4407b8136025c1df83c5078616ac03d83d69ebf2d645f681e9194d3d4634b8f508adf15bc46d4f21a9b61c2276ec5ab10313a9e88f90c702a23c82721d40f1b59328604d821c95370c2c54d87ae9903343c04d48a7914e45da5ffcca117fe3b4c0a78e9e96d33f3c7678157210d290e5b48a4281d32fec0748c8098ab315444f926917692da65b48edd02ca3a9a2c4c6051c8516062c085890bad3d4e8568ffd02ae3c027a8c30b16c93d06b07931680a342b48b8906b233601448ac4ef39de63fbc0ab90a09afb026c1ea88188e7f35f439f910e9e5f271c84581a320493c266a98d571fad398e7318fd29a4300041978d209c8725741704db58486021a462c5ed0c0618044624083810636d23b6c76d1c853b8e7718f9920f2064c85f4ee39dc63d840ca8f509cc73cc40cc8fb88d8b1b14847910b032a4112729ce631ca641dc0c98f969ca706540cc8f4e94cf299c7844b559ca635540ca8f5291a313ec4684a6796aa299a784cb55224a139488e4b1d9e122c7c34e8b1c9e131a6c34c8b1a9cdf15a403541ed83da0822452c8a51ecd05b60b6910b02da423c0cc8f6e9cc73d7c85e819f206139662e985cd0fd1394e0cc8d549ba3010401f8f4e81b7036c72c4d7d8e7e3f2a6aacf9b2182064c83d4d4188960e249714bb7a6de0b74121899a924f0c3c4934b6b83e2091259ecb3d2bb12cc659881832bf52cc6860818d1ec51cfe39f8d9b206a064481646598cb619643034a6789ee138489049c7832e067481f497389ee410a468c4f721192296843819921d51db63b6818302fe41d23b6d0bb031240ba39fc18302fe41ea362d2f31af905b60b690bd03023e5a242c4fd218905b60c1818d1ebd036e6e882e505e6299a04ac451202a1b1406d88d102da34f4655809512a21db417b8f0701223d04624416d894e06fc69e80cd0c61025604a80db2766129c3d8814108f63efc7b8831e81b71b1446880db0d8a23440b69011236105b604a86c511a21ec439f8627276622940678973028201dc03e8dfd151212145b5817502da3b724b9c47b25be00b2452c44b00720d14104473f91a225447ea8df513f11c265db8fdd1fb1075e7cd907b030e443a074c6131989025636288d1012a03a42538f2f195634f417781c116b2075c656830b232d075e7978d3d19560bbc80240e9812a1b1446880db9ca627e2054d3750381025636288d1028e05f404a88891e5e32ac69e83e305de03a4598862703ae46ac8808e35024e02a40a580cf26d6036a0ebc88929c21ec2054c06d00ee01f47c88e8f01524af40ed40e991a202547978d3d19560bbc44481390d8a098c3b6823d059e1cfc3eb95e329c2312204ac14702fa1b14468897304e63b948d891ad220622943d8812703ae0e8437a894d0dae03a480180cf02961c2403680771cde025478449738d8a23447e889f9114b440c8d88167114a400c03b8e62914b46c4881816b1e111b1680a88d11a8222944b984cf09960f8ca6d89c726ea06e436288c1141a265c18889b6938f05f40dd80cd0c62282c7ec8d5492e725cc9ba88c1141a271c26784cb03723fac36249739dca44048d5812721663e440c080bb03b61bcc95d8973269122964528a83836e48da452cd4111a222940da8a832766132c1f1901120e2465c7bf82a70446456a808c9f91956401e17b8b0295073b944b1919692e70f8c26548a5914a581c18f48a589a60f8c6a088d1200e2a644b98a8314560bdc8d5910120e211748d083f5114a469a803cd411ca1) (q (ReplayFast.packedGroup 6 0x117e0828ad91a1e041456c872110fa494c65f85a90b8619bc04d8575185e187c9768aeb0c1a11fc317831b1a020bc4629823d04c619b42d68217186e3b6420883f307ea165c78e8af30f6a1cec2f382cf08be053c75893f90f2d2bce65a8dd903fe3ba2575c72115b232fc23f85a9013615d49768f2509d20c6c76c487d8e422c3434d8b088787327c43e8ca282070f0c34c869b177d037eaaf92890ce6254ca578243258a5264a9a928506762574221813f04de040c06f4ad98e422b46568869915a71a6c65e4ad1997e1a746604acf961232c43318c4e958b124c65e4ab985de2b122d6c49118a50f0e5e1869d178107e60b791ac820b1c840fc8ab92512107434c955f020a14fc4828301050622ea082d55f083a16ac9cf85c304be0524944839512a6241442a83c32be2165c2d6831f04864b1416894992a6a217498b899b12ba110c0824acda20e32ca55cc53f0e422ae40fc4abb972e02445664ab989ae1a6404d87b1093e2d844ad8f1106222fd24adcc5101222c2a141c24b12b62e42125c2f105ce0bd457541f9842e14fc0a481f9072a4a2420e85ab2abe52bc12f939f00d6241442a85ad258a5264a9a885d262e110c0dc813683f3238c3908bb31982226c14187d30e262c342ba824b03f207fc35b8cb48aeb15d458648e39742238c17a8ad288c31164230906e920f36bc6c78e2f02a213e467a83cd1c5123765b18cbb04322fda44dc49319811f46a7d87d102d6055475e47d18fa2421a3efc7df1fee43c40b18efa8fbf565c0b3816b1d351f460af8ece8653192c194472187ae0f74341c6830615177655d8bfe8aeb024462943dd8aea019a1d8c63507610ede28b954080cf0f5cad28066868308b49544283a5f6578c579406786160f5c03383411982323463c886316c224ac0f192b1261e08e41218b0b17ea0aec04b83110506314421284970b9d0a0e0488282868332342ee8c7918a20e4c5b08bb1198216e44318bf50622184ca988cb90fc21c4c58582f129a608ec2d295e719650a0e2dc953119ee55ca033c30b07ae019c1418340874b10a42d583dc8683078c95882f9261e090c4578b0d17ee0aec3b5809705ee043c1a0809118a6125c1264341a76a3c02141c06706160f5c34b82830d2e078c95882f9261e160c2c5930b0576322c5af892517e626b403586130bae159465b428398ee078c986424d8852173a033c3d700ce0932129c21922c109362ee8c53176619a424a85a12bc61f4c3b08c7b07262c3404883b508222d8c5868c7b072616f411d8ad12a225622033c3d703c62bdc126869717d62ca412985ab08522d5c55c887516be4e7c1a08b5d166a2d6c46e82610fa61f443e592990e4247bc2f18067053e54c2129cb5f03c62fe455c8b4b0b464bec1c980910fa61d8438983b7065e14d45678b5a849b0e9434b824d15fa241c645823b11ce489c2d584a1273e2f943198c8906220864359424d83c62fac34b824d16fa2ebc309857917590936214824d17e62c243098311196e54c4adf938b0fc21544af98cb0849b18442bc889b0b4608ec12682610c260c4448f953106821f843ef87dd195e1c4c39086b103fe094c97d81710505093621488b906822fbc12688dd91ba4bea126c23b0499226e56c8613160d17760f18916874b16e433486970bba2e8c57e89071886322c2d1823b11ce0e4caf183a50fa6321ca88938b1911177634b81e317aa226c5d7884517e6177497d489b8cd22fe45f3889b172e2df447383930c260c445d6953127161f84ae08baa97f3123424a88eb11ce144a5f3c23b0b4616e497d87d30f961d848f7953106222f441c98091074a0edc7548bee97ab2b645668aef2bc6177618885dc95ef2d441eb8c650c6a2bdc47d823b17aa1a5c63b88e70b564e7c5ef8c750622086491384a10d652f5657b823b0b76168c5f38b9f17aa319c61f9269074a1a5c3e98c731e7231da1d8c63707612e865e182f1163d2be65d082f115f12fae17b82f515992f9e63c82f715ed2f5661f809115ed2d663058bc10c22336a185c3d7271a0c2a568cc7b17662c3475c8cb495771a24764495b85ce0bac568447d819a11f49bc45ad8b5a1fdca57885d26ea0ea2185c30b0aeb0f5c21184bf03c614421d8c62b17d50c2e1eb95a5061630b41858cc1256a32345b083b105d62c2a1d8c6350fe21f7439b823f248e2fd2185c3d707620c2c617853d8d2e30aa185c30b03c614f424a891718a514f665f860b0a7a0854586453d95762fda185c53d061615be34b8c8a86170c2c34b8b5e861712bc31a85b905de08fc18587f10fc21f7439b85750f26078c34b8917189d14f634b8c7687630f5c1d88c2f0762307c1d88c17178a2cfc3098c29078b158c320839087630ec46478c7b05de2fdc5b18e010c321cec3aa9299006e32ea1d8c1e3122e0ec463283c526fe2d5c1858c4316b2321a1e2cb570616310c5d186110add0ec630c875505de0ec429e8bd50c360af49bf85f70cca15444ad8b4b16b654c42d083c50fb92f564ad8b29169654c438e95e28763319c61f85a107624dfc5a882ef047e0c2c5ef8c7304ca183cab443b196a20c2c1d88b9e975312bc31a87f10fba1cdc3f0830b0aea554c7008ade91b71a5c57445ddab5a1f2a29ec2ef0c6a0c2c257953115361f7439b8e01059215d42ee88db17aa2de41a582bd0a79) (ReplayFast.packedGroup 6 0x407a604cc0b18121a745fe4c579cf6555c77b4c55925e41e48bf82b722cd226e562869b11352e6e2df8b9a9893250c6544c33989230cc5b84c498d361a745ba4c338d322dca5f6c53f19521ebc1588bec984b13a4270848696332b0457082191631307e6548ec719592fe611b8e0e97df19546544be797ce05740b78fbc97cf3a6c0ac8ebc97c7374c150829f20a52f6630c939a97ab3c040b88ffc978336dc73d9064977f2c949704bb79dd2365478b4b27a7f2297a0e2c2db0bf20b7412193a7038a2c9c05a4bad9e363b425d3d1752152057477d4ba3a08e3acc0a89032973b2e8c5ce8ece9747054c0b48ebc97433eac7f182a71fe12e760ae9086928f251c14e8bb697371924abe95170f1d0b2e16d82dd0bf20b2c1d44b958436113c2f58078971304a40908ffe8c1b04cc161445fa34a183422f4b879dd63f940b190dc96fb19cca9b437b9aa60dea5bdc7af12c62ad25bcc2d506012b96572901296530d641ce4b27a76622bc01684372b692c962f485ef08ed129678384a521652c1e8ba8ff702b242a257ed4ef15fa057c0ad8e9a95fb3af40b88fbc843f087c23948c19182384c7118c5695ef42fc88681511e212aee845815b1fa50dee6ab8f09023a3e92109c2131576477c1bd91cc80eb522c03a837d23951c9639280d281bb10c406e927695e73adc0b18fb695d72bac75181511f892bae0b1814f1d892b965728e9902a23eea572c163029e3aea565c7810d7a120c021803f1f01084e1be8aca824b084c67c812495730a7456642b39fae435c1599044850733d46d781631a91092e141824b15712b660938fc88f1743fc3c590b08f2b1e5481e4051925e01424a3c3a907b60b644a385f90c0a5832566d52f1c9a0f6a092d0ef024204947eb4acb86ee0dfc8e94abf86e60de48e44abb86f20e048e747218e4243fa4adc041007e3d1a43ed0f7215a053c7fe47c186fa0ddc8ce47b5808600fc7bd47af99522ee45bf80f317191e767778151217a427c15390308f37506c6d6479780c20b0a3cacfad02c63ab23c5c1511e091da678190af02a243f23b3cdb500591d9668b8fe104ea3fc23b1c15d1dad1d7e0a981691d851d768359171056e4562390cfff02c63c12360c4310c8610340a087948d7f456c8cb82571f211a0e7b490f704ae437232bd0ef1fea058c77c462f86fa1afa30ecf35029e3d62306c4e309be43f22f1d3b32b3d171ea18829d0fe916b68ba90a102b63fba272d1ad08ba41ca252c1572001104e22683c1089d0fb60748e5d061509f627284f7231104165eb841317c5019e249849117b100de01b8067271a03a2033c03704fa019c082853f252253541718c8b25d6343c1f68b9d172a2e245658b2716f612945d343ed983e2d5c5f28ecb191109f603380370a7e16b2033c0370a7e09f45d780370b5209f403385c724a6343c97682e30bc64a441f68413170e2c945cd81e916f10fb601b8d0f00ce171c13e85a925da178c6b185f50cde1704a7b8693252211fc1f6836915762eb41a58f1c8bc71a6c5d9427d806e14fc03385c70bc64bac948827d29aa0b8c6878c2b196e313c5848bf316be129618186c087db17042d4866f1032187213ec0670bc600dc2e394d51a1e09f4208841306360c5c5de82b117a109f601b85e300ce171c94885c11ac617d42d4866f29ee17a4a9e848d29aa0b8c349847f25d618741b4827d18520d2c5728f1c84fb1834317847f0946098c32b84a506960fb43ce85531e3a1da4328809104fa2c12252cb0716ba02442d28d010949195e5e88b4b1d96313230ec5c10b524bac3378f1f063644740b18151074e245462245e3806e494c01b80670b8e041429f84d71a1e18742f18657197e16e46278c2b07262c2465887632519195e687861d0a3e16a433785bf29ee135c26584a308fe1a6c2ba8f248c3b14fc251861d197e18d45af87af1855187630e869b161a4a343ae876507da32ea30ecd0f0d36314a2f1c5bf0b52157c9c5861d2b9e0e2490345c7820a2e7c01b85c70a7e041463b803725224bac0828c75182e0b9c5ef82b105522d422e3c03700ce04142e3869b18f5171e29f8c76878b406c89181631e45019e1eb8683006f00dc5d88037078a041403384ff9ace1a745d7445fa35213e48814037806e3234082803700ce117c34e8c8a88bf359c1e24037878a041422f803700ce359c9488cbd1972183423f8bf50562171c62884ff0aa2154c56644ff8c5e1f1c3e08656806f0f14082806708be4a4434e84931ace00dc58493310f3500de65b8bf3006e2d7a22fc10518f20f1408280670d3a359c63b43c5878a2ec408280670d322ecc1e2c3c5020a117c27f8ad300cd13fe22f8cc0894b0e4c209866d0b7a08fcaa294030eba1e2c908815109fd117e08280670d32041403383c50d3a32fa1e2c105078a1294646810508be0f12252c45f094a178c65c8bf50c262d822f1c45f18f1171e1f687690ece493c3af85e3251a2afa252c45f00ce129426b84cb0af2026c24f87b112b63ca222fc69900cd0f1664783c5020a330403392c109ae124c17a8c7b0996171c9c28bf708be4bec752445f8fa64a6422f45c78136127c2ba8f2888bf32ec01b8b62820b171c082845f0e42179e5d9869b175d117e082872108be16b6647869b1915117e0828ad90e42117c34d92531856129431a87af16bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50416982d5037a24f46b783571d2607dc433820e837b10c420685e926d620c419f849e81c701d401b80e3037a0c6c5928f3c837b038c01b808100ea54e418f82fb037a087a159cadd15d22af40f48b14843f2f3c594801281c701d4040803701c62f3c1ce804d164a10c46b2844e81c70e740269599019e0c7c0e195dd086254e415a84770602170ca8583ff06ba17e416a8b7d045200b42d3820f03ed01d604081ab006e0c7c03a82fb2b3e081c4a884bb0d1a087c071803d863e0bec29f87af12c62fb45bd803d1fe1038e04081b5035600dc18f807505f6087c5e780132afa567c115806301c61c9c29f85a90d1a0aae01b84310c3e1efca7293d9250a0aaa10fc0e3010206ac01b831f00ea0becacf853f0b5219bc26284bb0d1a2db406780691e8a052c37285430446172c1558963043d0aae5de8ab3125e194434d865322de0a7c5fb40e39a1e01d604081ab063e25440db81b5006e131425d817d060201d411293830452088cabe85bf005624fc08a80e3093e1f24216892916fa1744a4e84f1055632a2071c08100ea00dc114957d127e06d45e78075006e084425d84a10d1a20fc0718ca9195a1a5c5fd8b65161e0c4411d8f0a855705dc74781db0df21cac89e9065231650e48c34177a246193c89540e3810206ac18f8301006e01d41148649009610c473e8445270647fc41f81b51a1649ec112867305a610fc070957d127e045417181b702721a3458e810311360e846c382ab2b8a05dc27d8dd1229a47446ca91e480eb00dc04081ab12a206dc0da84bb08aa05f403a80e3093e1f243de87df1a2a38347788e7b04ae0adc59d869d166d038e03a808112a206d408080e3006e02040da8951020212ec3468bcf056632a4218840d0bd2113c19f894300d504062d5804d179e35bc49e8f4b07c1038e03a808103560c7c18082d5006e19cc4a881b50566038c08081ab074e13ec0b18c368567190ca55847881c701d404081b503560c7c18082d50ce6254401b80e302030dd49d483bd0776112a071c1ab0ede06d468d81b71b1211540be8d7b177a2a8c88b84311a1610342f4844f068a22c41078d19056649fc4b986e70ff901d604081ab063e0c041698141027e19cc4a8803716da01844a080e30b5601d42358465087e188c222820f1cbd038e0408b6d022a00dc41f81ab12a206dc0da84c509761a340be849f0f923d146bd84f11952038c0ed86f3257604043298c57238104067c491571df645fc037944c81c7443462b90f080eb00dc0408431036a342c5b6811500c203840d5831f06020b541698141027e0b8c4a881b7097604e422a817d0742266c0fb820f0a4a441c1a285510baa0f646bd848d01c60b2c0bb817b03b600bc37986f50dee1be437087470f0201d402d8d1d066a120c8e640759b122b2c03a8dbd157e040483f42cb8dda4a6446240e3810206ac18f830105a60b545b68061027e05044cd81f7041e0d144a88037107e441c2ea83d9091a06dc6bd83a1022a038417181390d1a2ef458e8103055605dc27d84fd23aa4734071916a85571bc43eb92fb15a633020e2c49b2af506f62d4866f16da033c2188069073a11dc393814b0bea19242a185c306c9037ead1958e810300dc0de804726ea020418d81df036206b43c781c52afa037c18c876681bf03c4010839d06b202d2040c037010212ec93282ab037d02060de803701be19bc2d48081044a31f4b0494290b7e22fa040c0df15e214fc0de803726ea1a340408ae5077e2ffc14f8c7081bf0c7c18080df2be2088a040c0370d1a06f49ba80df0a7e2bc468785a927f2582430f942f016a19f401180210102110c07887eb29c601a47a2856d043e258c4978bbd0ca21a6c3298bf70f3a449a10fc53f15662fb4654917d0c9e460206fc037037a0c7c9ba80470d1a0c04339895301be127c3e482270fa22bdc9fc9609285e02d417080810be217e49d4866109e2315c65440df808e254c33993750b56037c45f942f0b7e17341708ab90bf2181410f41bd806e06f40ef8c73037a0c6c18c82cb013600dc0de8b9b03be078c18d868d0b8e39b445782db093e1f242f8860515fa330c3ae8c690f1d1d760248e7b17f1171e01b81e30d1a11540be824b0ece4fe441f849f0f92315476d8c1e8597343c01b81bd1736077c0f1831b0d1a1d742e3876701be22bc2d58037059601240d78f4b128d0b2e01b883f05963d2c5c48f5317c62fe696388c697131ed438442cb85b6181416547b5963a0bc4081476783c600dc346824b1ea6258c76d883f125d171e3ae8037037a2e6c0ef81e306361a34734809723f2092c01182070ece06bc3fb84270b560e8421885c7067e2e542e587b512c63b6c49747b58f6a45c47c7913f2326463c8cd8b8917f202f46ca4767837a1d7404b831b1cd2092c0ef91f9006e16ac5cd81e30d1a05f4218883f067e307c5ca85cb1db601423aec037037a2e6c0ef81e306361a3422a817d27f239b441f824b183e3b6c497875c837b00dc3b384bb037a321e15592648ecf00dc3b381bb18fb041c639c2292afa24fa3b3c0370d1a1d9c04d81bb27f2089c1df8ae517fe20fc24f829f15e231c65f6892f0d362fda3b3cd0f2aca00dc0dd810700d6070423393f902120c7c18095f1128a319c19b876698cf39c42f8939a80cb313c6588c2b161201945d74c618ca2) (ReplayFast.packedGroup 6 0x1b9ca57849f0f921ebc6fd83170fbe155c1e247af8ce60b541f993a88e432d345b28a3b092a39421b8c371069e4ab420b46f18de21c846cf903c8f4f234462247978ec6194c8bc478b9ada566418f476f8b9617442a147638ca2193c8b9408180ea22ec04088d109ee1d8a3aec93905891cbe03482c28c3b18747b447218312060c81546f1a1ee41ac0bf90ac873f121465495551ea20e7a350cbd5232d19f63278653230118b69b58d628b5f3e3c83581932159155e32985568a4b286c631437f86fe0df46b943d595561a64556424f9052093c41641cd839a3262032c037028e019418e831707aa183410e43d580ca0c5c18e83d50ce21834a6a809b258a00dc0a3824b1c861296a5786e687ab019418b831d012e008490e809b006e051c31883d107aa4b1404b84d10dda54a45ca442f86b211e2148c79d21dd01d63c58d1f02d2054c7624065806e01941488075063623dc25285ab0dce54d420e955f2932348421784cf1a4e4a441a2442f916210ec2924075806e051c0328291043a0efc180867501c6051c5ff8653195213dc6ac85d500ea24bc34392910d4208a43f38ae50e5e0a7ca5d4291806e1bb404b809b0b560a4418d88f7085e19bc2d78f3c885f00dc0f38115063649cc125842f0ce20eec70c442fa6ea0c6c4ad80970046081c04d85ab0de10a4604d85ab012e00dc376831f060219bc03c85f51152358c53d93dd0edd01963ae83010b5219bc01b86ed0e422e949fc80e1028e01949488d63264208a42f485f5099a54f420182c5068a110c21785d52a860fd43168bc914c628ac1488a468c5b051c3168a8d219a19f487781511df119f632890cd1e4e0544893462d89f618b4327865321e918b63608ed5154910be01b8147058a19f43168a63145629b42178a568c5b2ef40408ab30c5a438c12b8f6e8c5b13dc32986c11dad0d16a4c839510ba31b2032c75d060216a43378037174a4fe40a384d1099e1dbc1a28403058a18b42ea841d07e64ea467e924315221a6c49780648c5b00dc0a393f9060216a433784cf068a100c162862c8edf00dc0a38bed0da22f24851462d8c5a2aca3b3c425093d1d7601b8ba5063d1c8601b8ba527f2051c04b809b26ea320401180210b560c04125820701e2256c03481150de236bc6c78c6f1c5d1bc603c8001001657dc6e687910dca4f6c71e941127ca1572376c5c10b861342373c4cd26421342360cd0d14e119f601b8a38894b0c6401b81470949195e17882e715d118b649786158d362a422e3cdbb1b32054468145bf8b7e194c2768ca88b7f16fc762816b211d16fe0aa815f1db116be2f680788a63191c2988922874f0e9c3298c608b5b2f9c77944a5893e1f2412584a48a4b0d846854425a932110ca9a43e1a9321342141c021243a2e5201eca8909262a3a01bc037050604d401e83d994be1d6c3fa83870d0904fe5f48141005904d609f803d026a0b0a1afcaf32095087e6628697198d04fe01b8283027e144410f803d0582297c024841f084a0d7c6b6833b006e1d6c10f433ba86215843fa421f87b20d7c09f8283007a35b40d980370a220e741fc958e83ef22540b78ecc827f0d7c01b828307c206cc52f835f07c206cc01e8d6d006e0a0c5df803d006e0a0c0fb835f1ada0f8418b807d0366011c34688a314861a2410b821f077604fca9c833b093d087e0d98b2524363e7410f43e1807a0c5c1f0443fa01e058c88743e186be00dc01e828303ee35b41ec868d1146290c1f086890a7e317439084e112c50f6601e80370b5a0a0c0e1435f887e011c01b8283007a0d7c59382c10eb64a14a18435f850600f401b85ad037d07de2929465006e0d7c1ec852528ca00dc1af8283007a07dc2d6c107058514964a8843f850607021afc283007a4fe46b681be850700dc141843f007a35b41f08283087e00f401b81b51ada149418b835e8a4b10c484b861f1a1e1efc905809f0bf211e21afc037050600f421f81ab058601a43cb8141027e4ecc01685251ada37d40db84bb098e127c2d7899b04460d7c2b68d4d0b5a1c24654864f0e4116b63da8c330e4213ec341452592a210fa141c0370a4a190c21f81ab007a35b429f8301049625443d9828328621104218821b16dd149601e8317006e00f426384bb087e06ac4a88d6d11460eec90d8037087e1c9c01e8d6d058601a4218862c887f00f418e843e890b30cc7ed8ca8887f121401e843f062e087224dc64f00e9121601e921d004200dc9fc84c523b110fe01e831d087d0eee1dd8962887f121429f8037090a10fc9ba84bb0376119c3d383d9093d12166408484890f4dd40dd4485887e4dd401b8485013606ec2338c66890b10fc01b84bb098e0c04125863114f622ec60f443f807a0ffea3c921c87c304fc360943087b310c45ec43bb925e1a6c34e8f18874f3fd43278ffa86cb428c7f8815922e10d5e32186150cc10d161ba93dc82e72c1c2d6816102e63ef219acbe31ba641ac151915885a7194432786568597309476442b788620e141c484730bd220c2155c443019e220c1ed421f88620e7404f87be83ef10c4592939a81c72bac243408189fa13ec78f8151090901d66ed8de4807b020407181a7063e00dc346807512a20124083806b190e07dc17d853f0b5231f49fc959f0e4e081c01e8d0f055507de01b8c7d034e06cc9fc81070602)) (q (ReplayFast.packedGroup 6 0x16ac2218acc894b01940828085036e129434684c90b5617040668f94894b02140db9565007a019408282f905fe16ac2529375103206ec2e694f3025634c2252cbad116106de12284a5020b021401e82ff020a127c3e48dbf1b3a054404d8d06820b00f417f849f007a0bfc17c8065051a021404d81b70fa2164c3469291099203a43e485c1019a08a40dd8067117e174c2e88ea709fa0414328912a8b271f2445841b7893e06da1cfc5cb2b6d06de97f87d10f92380c57b8ba3054221e2042c03d00ca091417c82ff036e02144a886710c5a19c42df408580ca033c01e82f90b2606dc0a58085098e091417f849f01d219c43df41b780ca00f417c824505fe06dc067803d12a21c9c2bf814b175a00641cf80ef1e960aaa393c9510b7e18b63ce85ab055516fe06785ab0296553c2e694ea836f00f417f806505f2091424f81b70f920e7e1dd8e48836f127c067814b010a1efc60f406580ca06dc0dec6710c5906de0328245036e026c01e862707a220c401e8627099654a49cd41b780ca00f417c82ff12a20eec5d6891c80cb00f417f85bf00ca091424f8671007a189c6b185c10b5617dc209859682030cfc2274065862e00f417c82ff00ca0eec5ff40658b7e0e7c01e82f905fe189c24f81b7036a019408084cb0b860e54aaf8409026e24f2080c1b5179e04040de80128b7f0e7c122803d0ffa132417c82270ffa358c2fc85f7062e1704acf87270ce20a6410485a70b2e39dc494439f807a0be40a382ff0b7e19c41cf45bf807a0be42df8147048a0bfc18b83bf0f3a35642ab80e28b7f089c2c9d5d100790a4631385f926f109162c985830b1620641488593007a0be417f86270b7e0c5c12288c5051210f44918606928311bc0664923807a164c3138767285e06ec095846f088611f2468c237045e08cc89c48c597fe00f446282990bf2358c1dd48c58b1600f431381ed07761a3c24f85f724dd22a62c5858300d639bc2eb83892a8509162c585930b06150cacf82449057302434c869b180d16fe148858b0b26160c01e82f90b7e131c2648317285e1a3c2fc882b019a24540dd482b8b16164c2c182270532150cae945bf807a0be417f882b051a22a43e885bf11630eec57b48a9807a20ac2c585930b060be448a482b807a1ff617c82ff07761ef2148c58b0b26160c40c858b0b26160c01e82f905fe20ac454828d25fe22c43f4876b25220b1443c80670f5e0a443fe84fb14c62a5431d8a3a9163162c2c985831e7d22a6415858b0b26160c01e82f905fe051c5ff83170fd20efc34785f90c8e0a643b595d315ca008414f8113058a21e2415c58b0b26160c3f4803d10560bfc17c92ff028e226e16283d4905700f417c814705fe0e7e5ff83d5090a0e7c1848315187a1a7461d479da7520ef424f46e78ece1b9a2cfc5972a9e0f0400a4065883a0f1c41884ca807b167c01e858f0c0601944a882e08e370bc452643e187c253022cfc0650b3e00f4339862d8136170476e459f80ca00f43398037013613441f0c5ab0b86206201ec3e10079073688590bd02a23c3a033c06705420a7c755902702a240e2033c82905463bb486f8151213900f60e6806700ca4cb418d803700ca19cc0e680671ac617e4170858308061914af8822b265a0b8c32385e925d618b49fc8d89058a0c5c9fc80e100ce0194af8822b006e21e401e871b0f5e1ff414884fb088632a45158a471bce193c130859f15251c6e03380652be2081c9fc80370e361e7456c85570ca613ec6de8a3d145a20ac55284430baa0da476a82191bd2023c868855d21c11e763ce90450542442a38dcca90562291a01ed3f9006e1f4401e8e7b15ed18b601b80650ce607340338d630bf20b842c184030c8a57c4115932d0c8e17a49758ae517fe226c44683bf01c60a7c329862d1952095c27d871a91372ffc01b82c5062e0efc14f887994b6295c34e8a5c8c5b2ce4599847f166d073643c806500ce18b49b78037039a0b6c16e85f90c0a09bc12188f703ce11e4030802d06ba134243cc037099d07363168067043a18343168067043a01d49fc80650ce600dc41686531952020472c9253171207341ea482d973a43a2414d03f1d5e054481647fd98fe40ea3d7d5ef214518b618d83170c591a8696b82c48c5b019417d80670ce600dc1ea862d27f20b143628e5908061db42e8855709ee32a43278dff21e918b603282fb090a00dc1ea80670fbe2ffa247c3fb12711196042814480cf019c1f0c6030b1e019416c82fb0ce61e4424f85f5006e00041978d6307c10f1657c82f505ee2b22033c03700ce0f1403294d124b6150433986ed091e16ac2a1802d04de0b642ca923708ca0d162d5929126420d14373446589a2133c20e949908ca4c5a247d253093d019e01b87af2b320f1491b831d11ee18b403293b3006e088c80a9599090a2e2435f86a1066a123c033449185ea0bdc510448faa6a1342033c49100ce123c59b47eba356155c8d347af878a3f546fa4465888211921e2c31b078912463d78491092629ca1eaca9707aa1a6c34e8aae891f0c54187848f17b51f7e18a830f18111f5e7198d7710f235440b18e8a878b019416a82fb0ce600dc1e293f9019e1bb499c8145010a150c2d5849f0f92394454487bfa75213c23dad1c7238219548bf47af94da125454c43c5806e019416a82fb0ce6) (ReplayFast.packedGroup 6 0xe5e6958396824f049c60a8dba86ef00041bb83791ccd0f460c381da850717d43008b8a815f02bc2fa85ed0cc2086c14182bd1ad90e666d28dad19d22c846e242838bea17b41418660815b1174056428385060c5c135428380020cbc2c286010afa0af41418096815f02bc2fa85ed0cc2186c01b92e6815f02bc122c3390bea17b433093cf0266518430d80f0815f09142f685f5015d049e09481271b5109161228510872f36ec08e8d5a86d3010c0208d60848b17d42f68661067204cc122861b16d90d166f7822d1ba90ce6000832f0c02199a122c58f048a180c17042458bea17b412284510cc2086c30d869e848b0f94122826b0bea17b4229426ba8361e6c674815d1b0109160a381bd89ae12ec185416180ca00f4050816104ce0b6c04292f082c301940b080a1021206f410e92ff098e03320b0c0a100ca00f412281b525f2028412281b500ca09ac19c866f02c2127c1e68c1f120e1e9c0a983bb1b650ce613580a1048a06d4032803d06720d142379325050a0c7a1a2c0a1007a019412281b5019a0ce63138631063e026c04b812f07a20084418810e84d7028412281b50092019410e88c10256110c135866f09fa127a135c0a1048a06d403288c1043a10f4221812b009200f431383390b561094265846d08de0e5c303826b07323d2c1ed433980ca028412281b5118200f43138344848b0284032803d0c4e091433992ff111a0a5a122c0650142091404d8065007a189c05092ff0dd24e6c122c14725fe0872050c0a1037a0ce4122848701410d1679e849e8673028401e8339068a19bc69384d1093e0f342fe862726ea33bc1ac939b01de47e21a2c33901420f8404d4339848a02840328161258a1bb403d41619c0a36fc6c181611b5d09164a880a083ef09140fb825705573cc40b78e82848b05940b4889504ae3a02118cb8711461a0c12b8f3502c63a1a0e7c14726b637b2050c065007a189c79e842f014219c42e081cf118208c404085d306721b9a118c0652642230407486e6839f00f4217806501420c7c1478133252208a499086710c4e3cf41398a831b12091424f8443074247fc1a282ab01d237b41d485d506d23d2c1ef81cf09f608c43278924846344448738f7521b23b7c12b82491069073e2528231039e435c76c8b212229073e74681cf02d22eda252cf2702d2449a1efc3df09f643e486990fb21ba441434185270a761bfa1efd1af04623c1487f9141233a02fc0e78d94848b10bc05083df09e2019418f8a83007a0a3c09992910452358c2fb93210c4e3cf42ea83691bee11241c4806b094a1f8c264824509ea3f32264c4c909f6193c7a1890e89933f1c8a68f23049220f2252cf3b0b7e1c5443f43df885e0194050831f150600f414781332522358c2fb93210b82189c79e80e9028e37b49d9858307be175c2e7872108924a144848827117a24ec18788b687bf17546fb948f089213241c49234814300f4032842f0c4e3cf405088c129b618b40998767183e0f7c2cf808087bf1d741ea433983761d9c45f40a1885e019401e86271e7a0f7c050849f08860ea40778ded0555028654183df085e033c01e80650c4e3cf43168485094a0f542788c49014248d4947833f0672178c3e4802d0b2205044b1462d80ca0c7a050c3dd014202521efc42f00ca00f43138f3d063e04cc1ef849f1e96119e62484670d3a1a644b0446792ca1a6c4af43df885e019418f803d026652fc2e685d30c4e3cf424284a507aa119c48a8ded0ed60f7c1c4806b18922c7441585bf0fc60bdc18889648b7f3cec35f43dfa51e0f7404a83df10560f0c02687c91e86164427d8fc688cf19cc23344a59ca21f7c252459faaca164e7a5849e855716ac067814b055600647a545918fc6465a264cca9126e154c49d44a58fc63db47804467975a36fc71a81691a0d10be032803d0c4e3cf46fa849f043a178c4518df5063e10bc6f680390412441c29985d5075110be15d85ab0c4e3cf400983bb067e109c33885c10752167a032c31b00c90fee03195f6821306d40a34065807a0be417f80650bea17ec6b1846707f610bc02481b503720424455879114f61642217c46707f6131403285f50b0a18042be83750bae575423c43fb80ca17d46b184d108ce00f417f80650bf60fec236821b0f221d9c9ba8a7b19d90fee01e82f908ce051c03285f51ac60bfc30083fb085e1b921fdc3fb1135119e03285f51ac6132c23380e900ca0c5c2fa8d63007a0be417f8bad27ba175420e93e5093e24bc723446780ca0c5c01e8467021a180cb0f829888cf01942fa8d63042e00f417c82ff062e228404d846727ba3b1c6544467844a175411083fb1a5a32449f295b31295019618d8064848b091438541cda2ca41dc151917c836f073432987ae820b170c3f4408588de119c477406580ca021408281b7007a0bfc252844301de0be4264804909fa29ec338859187762acc60f44c9894a132401e844301de55940dd937509fb3d2c4fd44c9807a0bfc33894c125fe349c33885fd0be6128423c84010fb60f52252c5910b0e00f417f84a5099201240958f4b2b05132633882f905fe2eb46df8d9d02a2121c68344a58ce215fc2508d2709a20f5420e950711da4dd43ed424588fe2b120dbc105010a00f40328289048a0bfc25281b7007a189c21e8607295e1e744a081bb2812))) (q (q (ReplayFast.packedGroup 6 0x42fa85850d1e119a003c001015e001c001800d0afa17b433f80650015001e0008003000e003605783fb009a012c02485f50c02147428f960d1702243c484890b121a154c7278de0800f000c00b80010032001ca0a800c802f0004057881310221a74403400d800600040308063015e163c301806504d60b64009400b999202bc1fd804d0092147428f88011022202440685531169000e24c80af0002013402485f50b0a1804001960d17021a5448780171221001e0008063015e1b92001c0af0002018c28086e48003086c003857d0bda01440068001026219fc24f8f4b2c6d000600680510436000c00380af0afa17b433f96370016021c9f28ca92c3e0002043c57d0bda19fcb1b940b246a00041c28086801b0c6c18b80510006001c05785f50b0a1a549f282171952003449789532b65014610d8003000e02bc2fa85850b1a18042be85ed0baa57dc34a838708e61014028867f010e501c5d2895311120eec72540878bea180423985850d2a085c0578ca907ae04345c08697192901462c685d50006161405795f7070e10142fa860108e61a5410b800706360c5ca038ca907ae29dc043400d9a8636c2005c007079a127a000c0010a3a0e6419c84fb1cf2340c5908dd6800715f42f6800d0cfe03ec9f18007015e00f400583e9063a089400680030bea16142c78603011234fc1528ba52b324f9c0be82d90d1e381c02840fb80160c7400686030949022605780fa801700342be85ed0cfe042400580ff08a6001c00181272c3e0222093c1090006002c07f80af0436001c00685f50b0a147ca058a7b07321a3c10b87f9044a32a450a84fb268904260578007001a180c01e84a5001a15f42f6867f043604cc00580070b2503ee4d189ab0d3a26a2006c31b2c3e001c05780650006000401a832f0a3a0c5c00580ff024e114c0064089824e02bc0008035065e1474006d3e51952283c588841b09f639e42ae8dd6801758dc001c007015e1754afb800324e6269c1414003815e15f42f680030cfe57dc1c385d506ee001c2c7860327ba086c00582df1dca389c7108d8d001a09ac217400d81364dd41d08d2511f22c4a001c0af0baa14740038001065e019418d961f27ba28140018c81093a261c4ea963503fe0bfc4d14003800e02bc18d80650baa14749ee821b062e049c6548a0505c6154424680010016282c2cd889f0fa634dc389852b130e07f407d82510112000c00686531c1103ee11d89968017001c9e18d21093d001e26b80070a0e14042ea821b085648d4035961f024e4f9409585d5015e000401a851f00160dd4110822508a62e046f18c9b2a3a4d12043ce750ca6384200bc697042d001e24c8007045a03ec10d8017034e4bfa00bc0170b1a163c04381ad25fd03ee003821b063603ec067959903c6073a07dc0070a060c6c30085f508ee161434a8217015e163c301851f0a420b7cb0f831d052a03ec1258e070f464f94a398b8081f716142fa8695042e38e43448e16800f001c28883df0435001e116800709ae16142be81090436175c0db961f072e002c1bb80af0bea16142c786032bee0e1c9f682250d1e0b6407d8b4310d906de06780af2c6e57dc0348b6d015e17d430095f7070e11e41ee81ce82130e5c005822d000e0ddc26b8001065e1474291826b043604241128369041203ec1f293f5046658d2084c26b0b1e180c16f84d707c216142be940b0bae17d42c2868f042e002c26b80af00020cbc28e95f7070e08949f680fb12fa0f94b1a81fd103d03ee07d834103ba1be43ab8419068903ee000803500ba4b2c3bb84191b71003600085c71cce000c681400789ae1444116821b000e033c15a800d08ae0422006c5f50b0a1a3c10b8d2105c602bc300857d0a4617b42eb86e5070e11e41cd84d507ba39f44d885b9001a1a5c3d189dd13322ea44e6400d9a4202bc4ed892f10d9001e057822d04360c5c093961f0a220ddc26b80010bea1614300857d098e002c11283690bae1b941c38479036e05f41ee83e5068210940ee86f30dc203ec003800d0196365c3658ce6836f18042fa85850afa175c05786e5070e11e411283690016049cb0f851106ee135c2c78603134e085c26a83e305c213240db83e512d61e8c21282551c8906de2c7860305c21a5c5a381b689930ddc05784c92b663912264c001006a4b3495487830eae105c1a244c78b1a163c00b8087037256a449c422d892e026a057c4c719920134024822d015e17ec4008b810992140c3c844c9898e02bc2fa8585100e14fc34788130d32085a141c51f0a4206bc0d8828328e633b426544c7845a17d42f6865d0ad62822252d61f0529121e442895503d2231a116c22d2c55114e1128d10848b0af47e8422d848a08b21ccc0010a3a0e62217c001065e16342be83db13aa3b94b17422d843608b49ee85f50bda04cc05788071e990ce627d8e2c822311b4088425588ba3902116c2450bea17b419c866081f703ec12a822d054e373a12acdeb04aa37ca212cd5f045a35821f2c001006a1ae4965894d1b723604a368ce887c336b46c68d6b02fe00041978dad2c5e33cc3638d8c87bf58f406643419b4a08b46d3433986720ddc26b82bd2816193400080350a3e148c9fc800b072e08ac1b483df1b7636941a08da687bf02bc3268001006a077496586f70f024b346eb822d1be5) (ReplayFast.packedGroup 6 0x2a3a1d8c51110c612dc20b83b088371a5c17b8b08882f105c65e862b18a2128463c8393161616945b0823b266e1f84ae0951119664e2c65c441789421a5c62785a118ee16e41c98b5f161208ec20b96030bb2176c8f944178fa61f2c43d91ef0bbe4cda1d8c5110762081625b88e319820b8c17b820515f638743db8267158208a458c94d9014a3d940b48e848763218c25b8cbf19820e6e3058c7b18a616841c9867b0fa62c345b1823b2b825444ac5432985de288a168c09b034b038c32983be82f71a5c0d240e198ca12cc53c40758746123407081470a22135403a8511094205ec1688329151d0d4e61c82eb16350ca665e8c2d161618ac620920285a30ca416880a686530bdc17788da85a30b4409e853c85a31a5c5848cb11856227c186929325b5089609e8c2a82f73304102817b0f96484c5868a91185e4a545fb417b913e05ec58285a518b1081617b963a80eb0f8c26b85a72882188c04d856900d6045400a824b0602538c3b4821d00ea009ca1a87c1243a35ec20b882d0ee6194c3c08bca802b005407782bb022604da0bdc67b113e182c66840e181c22a3c1d1820502f60dd4070851109aa026c1078a3705a20c5c66094e70ce6135c000822308660894082417b81c20e8c9ae8375151e08140bd94d124b6144426a8cc1062e37f419482258ba2089465e83458cfa37748e24329862e19cc6b8855108ae20cc1a2417ba9a208340bd831f1ada089445142d198a232cc5d88663161507fe3b18797235d05ee20d8c6281c30e8c102832901c205ec1ba851109aa128404d94e70b12083c548848d044607fc1a9844505a2160c2e8958505c10b4600086731ae20b441cd82e086a710fc5ff417b86ea535c104809b043a01d41a98653105a1cbc91a40e186520e8c102848d29a24d741ba820d15220ec417182050ce60c5c28884a102722a44a68820d24b613546fe822303fe115c6b8854b0b3217a42fb82a5089e1f5407086ef02f61a5c36043b18d2e0d4e5168a71153e198c52541ff83fe29aa102c6730a22135410294d124b610ba194c3a3091a0ec41028375065208141ba86730a22135c18b94e70002083c04d8a3709aa12841118433020a100405885d1004256040898352886735ec162816d021a04946ac83bf15ca0df43298043045e4aa2194d4d704120ca404d8434873723a42a286068653026c2194205800219cc28884d50b86169c9c594410c4614e40828569040a07bc67e938f0b2d08163118673002a099c102832907350ec61d1848d26ba0dd428884d50ce6534492d842f08a2118c28884d5094237f41d88453062e115c34b8d71175e166493487cb23de56ea231c6730a2213542178b59094237f422982e302720c5c11184571ae2152c2cc85e90bee19ec22787d501c21bbc2ba817a88af00042b2876f00d63e2c0164453841a08ac1a94451a9a20834219831f1ada228c21fc6972b6510d634b8acf175d10ce5868c53196a198c5d9435383fe0d4c34b8c4e885f00042e185a72716510431194e3020a51cc00a839a874705241d18643072220dc30c8431075b0da4a1843a3875a051c1d1851109aa0f8c28883d907ca092c18086f112da30d20dbc1b7155d1066130825c875b0e8c1d6851109aa0cac1f2842f062e2a3c0a484190cc910be32684d712ae199c04d80750d4e1f9c3c0842515b22f2c96687690ebe444a212d21d01a20b6a195c5c30c321d54a68925b084a35b433385f7086a0cac1c8933928e64c5a212c665001651cc06793390735106e6698b1f0cc62f0a20cc001058a172c2e887e887f70bdc17a8ac687d30e4c2d086690f26543c28a8a9c87470e8c1ec82aa87cb043437486668557051c30c875504960c0418f82af27261bc415543e181de04da1ecc2bd0cca002c1e8c56b17690e8e28886190eaa128429a848d075a0ab61078beb045207fc6298a6b189a2f446258b9715de2d2c130889f043208ec15641ff97d607fc31983d10f9647bc1d183d9266e0c4c59a43d994aa0c4451c43d1abc6227c5d543a38b6635e42dd8b5c83ff16843348ccf197632d45d98b0d16c623740ff8759113e16dc11d9133074649821e6c6110c1e2e621d6c53507330be430d82bd29ae08249c04397980a33621bbd26507b90dd600a82f9039e536a1b4c001026649c432c4353991e2fdc62988dd01f2416c82b83ad1d550d165fa8c8d19722d8497e852e86831304288433989ae0f7217fca03056b12cc4f642ab94c228e452a863b15150a96934889f14910a0e14194ff031e062c7a742839f3e4492135c49b01c509565b98309187508b63438e96844b0c4c18a8b3a844304d476440af8e7e02bc7978d9b2059064639f8f2f1b360644414421ba06a3ad40a89048842f0aac7b441a594ba0c4451f419983223cba0c2c185033206740c881a51ea906660c28b31212606647b94185842e06146e1908a830b06140c78f5a842f2cc48874135a8ca04d41a641fd887e3c4a0dbca7d150a28fc52e8613154d04d69f98112824f000432d888c823304641e8410987b220fa07fcf41080d03ee09c8b54815f06144e340ab82fa249a04ec6190865022604e80aa810f071c72a40518c72118a00bc7b30c6100361b983528017186462340079dfe32a2001c6971ce500062288003001a001c0008061015e15f400581e7263e04d2006c003015e)) (q (ReplayFast.packedGroup 6 0x8ac1718e95008a11bc1bd82f127120d1c106824f0e5e05ec9028e331fd2495431742f185aa2da4155c001073d097e451817b82f656ca07fd25b076613540fd80fe80730be408c8039057608241a1806a84ab534449a83fb06521d5441084d510ba03fa10ac4d709760f7203ac0750a2102161808ca080eb005403a817d028e110c21d8441010a0854221809b02fa08b45ff4247862e0a6210ac48d02fa33042218147079a1f2c04d8bff0156095448d8b490c160852042c17d02920fec042420584be041458b408582fa0ca41554075802a021403a8205096e3304123826daafa4e2c3248347013e00ac9d5424798f22c2c5b08bf50f9e32e2102c4410876110c0be84d5065e07ec04f80ff04a22c2c65e8bb119662fd413082b105e21c8a0fdc0010ce6169c9c5810510ba192c98b86070b2a09b44294075810a0054220843b088619cc250817d065e1d541fd84d50e1e330442780751066570c3f08d3716162ec48fb8cb281ff496c9c4923701fd021600a81fb02fa10ec220867307f6110c24682050942123420d8085048e094617c8e1d04390216250848d010a091e34b95b9048d021600082f9010a0fa2102c4b710c605f4102839b197d07ee0be84d50b860054220843b0886128424682ad03f60944a6d8697191618d412342518876110c0be94d124b6094408c845705763592128c56f091a18d434b824796122ebc5af95af25f507ee19781fb29b6238c5ac8c530b4219ec2ba8b0d0fa61e343b08713048e09420fdc17d09aa170c09c94d124b64d740fd83b387060d9c9c5809e83f705f426a83e3065e135c22b88e316b2314c2d0867b126224b42ba8b0d17661f4c439878d0ec207ec1d988fd03961dea22bc00105f223bc01c82230c9651442a642ad8eaa1c3c03a82ac88a322342378e7f063d0fee00084b70c8620fc3ad888d0ac211e21f4c17d26ba48dc3ca88a3010e067c10b4329857a0ca433243cda42630bc1bac8b317ed0ca630d82bd0bf233ac14c411985f20a5a03ac2f918bd005600a80750a2213044b8801500ea4a4408c4213938a2614ab389b48233144425e84a1245a26544fe89ed13c626d42db834b04ba03e410c8050802b005403a85110982046454740518bca014208cc075002a144425e922d02324a446468c7919722fd45b08c2d04ca097208cc0010a2212f426085c1245a19c434384d70d1e4a44a7383750bd217dc12c822b040e113c51b810d12720b146c486a31af6496c6b68b6d019e1f9c3d2802d022a1bf43b782130d7a34644688d7f023206348304015802a118c03a848d06524a441f483cd16950fa617b82ef15c50f365e88c4d03d23032194c511097a13042e0922d0ce21a3c94894e706ea17a42fb8de7079a0fec227893914d6000408682c524b6033c01685430b3219ec3e99299188630fc6258c4d2bae313a12cc0010b8219c46be401588c601d428884c1091a09640a3801508a24a44259832908ae28e42de849b07d112ce916851109824e4c25e81470eb911462d3915f0ad2026c18b92350439005603a851108c609642608451002a0ca617b8328802b01d42318511097a13049169291091a29e451c85bd09360fa42d3801522bd0fa62d08a8d0c1619ec3e983e90f95126e11f823b144500562b4806b002a16d2228cdf100ea4a4403a8511098248b42318259028e12f426b84511272026c1148725086511462a881470b42123426386090c4e111433d83010936114405284b2898f051c2e0868f0bee24e4227810d058912ce10e94650c39126e2d08b5118ee182c33d87cb2426203c60b42598a2212f426085c1245a1a1c26b848d0d1e4a44a738375013617a42fc85f71bce08ac103844f146e043449c8d7b1b12126c10985d70b061f1417082e3062e2db408a845304b212ca229c5a10982115c1528a390fa61f2c2de83e9047628a212cc259014a114a259c4a50966193c3288f8689671a943f386bd1962155465b44a59f1a3e8446886532551114e2298b5d16b6154c5af425996a231dc63a8bdf04b22e7a24dc4bd098224e4916810d0b821a3c2fc92910b42183418f82e30ada01a45b682e1058a08e422b82a514721f4c3e585bd07d1118e6b3807488af12f42608a7888a7114444f8b5a88a31f4c94c8b570f8e2d7203ac0750a210ad615a8970886b0f44500442f92f24e2c50c89bf132a25ac28b832b843208ec35a407580ea0cac50044178b4616844c0432b891a01d419583d087cb1a5c4c582f313510f4650183b18d2e27fa1ccc96b132a16ec6bc432b8c32052419584310c8650c441f83690eb50cae500832b09420ec425f839905c60f441ecc99f12fe0ba44bd43d1857a317c1e88664873314d44eb86190eaa280c1ec83770f9647bc5a18398876314d44eb832b09aa051c000814907b20f941808877058a0c7c08284010ba2303a195c0010292186419584310c8650c49c8883e8657280429a832b07460b8c04ed30d115e0c7c09f921d013a21521d1c9d7140612fc30c875509424c341bb87cb23de0e644ca831113690e664a785b313c90cae00084d50b8614d44eb86190eaa05242508399065625ac4ca8a030b7635e43ee86b106ee0b8c4ab8667084a199401d85510ba20b7c2018595102a27f21bbc89f0cf618444d2407589ae0ddc03a413fa76604fa03ac075074612341d88a91014e) (q (ReplayFast.packedGroup 6 0xe0018015010a021c28081090761021e5018085802a021407f8002810b005400180850a0204241e8408580060054280848d0212021c06f86970212108c63b8a8d096a0214615830d262902162118c770852313c0428bf3067a2eba06fc429197e314c548860b0b42037c61782ef0cf61f2c909837481bf108c63d842918a60e4c2d08411010a2eccaf187d30ec215d41da40878852108c0a38087010a48946b680de813b0a0c32983d28007027400a84d700060f741e840a78f560382043c35f028d000e1e88087272610a421185010442022400180a7026a0d341a096330165000e11094b71ada000c21f81fc810f175421484230a02088404381471a6a1eac7058c8b151a2fcc07c821a810f1404211842904420d7c04380a686bf496c49485cd0ba60cac18f434180063b22110d4a504410cf6af1871d26090cee18b82d88443323c5488bf701f2086ca5b8dfd0aea3ad210dc1350442043410d4105a61220fc3ad8b27083e0cea000c001020907d600081f481430004050429180020a420b0c00102c10cae0008b7c85ff000423e42f5800247b2178c0011af901ee000807a85bf000438642d380021962168c0011cb10a2e000828a856b0004aa442a580023a5214ec0010af509b6000888c84d70004201425f8002206212cc0012b39095600089d884a300042a14247800222fa118c001295d01e60008078842f00049d4421380024eea0fdc001264907de00085c883e700043f441918002165a0a0c0010c0d0496042803681ff00dc4d680b7820e03bc15d8bce813b239c00a408588560214044c2bb135902165da8118802b125c00a4075968a26ea022c16d016e1b1201cc5ab273d00ce1908350802b011404480450066005403a85111402123426089ff0c16084c4b84015802a110421d8443008a00cc5008511097a4a7c11884c10cd2278c01c89d10b4227c428b89b312de260c4ca830f065500e628884c112e2130425e89e329ce265401c89b5134210644fe40759ace011602280330869011600a80450a2212dc25d8149010901160198a010a220054019844308820114501848d0eaa1284194863300ea12fc2b88b45133a26bc4c882e9153501d626a81470e1e275c18083d910ee0c7c9c986f0808b00cc21a851100ea0114019848d29b657c450084bb013a208417183a280eb14440198a010066005402284410876128433983fb08860ca45018085065e12343aa80750e1e105c2c18399132a1f843ee8d3725321ac44fe837705c619dc16f85f9072215443d4852913710116022851081c70bfc15a8978808b00540198045097e10d40a090670ce6027416a831700020e7c3324045808a53442508015088210ec221803309ae123407180ff096e52f40fb899512d609b414e84790c5207cc92d826d053a25ac4ca89511af624a4431855127120644092823926b616ec34580c50fc2490494c89930f3e1cd412d923a83ef0004339845083e7081ca478a030b761a2c3ee86b11402105c1f2837683230004339839e824b287c4ef89eb131e105c21740ff888210ec07f40e3802a110421d844304a90116a6880450029034e2c1858b0bad01162218038806701141a080450066022625c8510806700cc2884087826a06140c88113004202ca019c03301a6011400a8147097a4a7c220843b088607cc2e08d6701360874180868f0bf2091c1358cbc8067034c00a8045097a4a7c220843b08861a1c26b81f329ce170404d803900664cb46ac80e30d461f9c18b8781024a0b445e54033a9ce08ac94f8dfd226e2a3c6bd8c1906f6539c3eb86a30fca4aec043825f06fe081c01940879af6228c04383e9042e0f140fb80a30111034e022801503f6359c0a384bd253e110421d844309ae07cc12c821d0602358c2fc824704d624e4114831701a610cc5464247a8f6091a0f9c6450b8a07cc90f42318b82191490f92f70a9d07ee000804529ce4a4412884bd002a110422186710d0e0cbc24685c11ac609642fc803904560bc40fd8a3904620bd419e8a8d111a0b42118c4bd252228e40fd85c10bae24e42cc85a704622a3415283170c160b4c3e984531a6e29bca898a24867b28e40fd94e7045610ec221838b05ea274c19e856c85eb52f412f823085e30004a73822b253e110422184d705e222346fe80b705a2034c21942f18002539c1bd8c19055a496c49494bd1af61f5c1788b7d04be169c1bf820d00670c5c01982f505a60d7c7f4819f09490bd635287e70f021af45e588d1167a45f2178c8a307d20bd417b81f715610ab635082e084bf000492d892926c62df2128cd67008b0114288424f85de0bdc574420583f61c6c51741fb806e12420bdc33d0411021621d844107f6135203ac0010292170c3878204808b011403a801502f6021410a8a91014e3caa0bdc24f008a085403a8015091a110c21d844104a207ec25b826d10c6097c0bd809b17fd097e53a8aaf146229fc5ac8a4115520e4c2d083b72c0507ee128809b043a038c1718a9109aa0cbc0fd80a7145e29745268aab154209843298722849f19cc0228215094201d400a848d088610ec22083fb0eaa135404d82ad045229745538a3f04322b92042c44306520212022c00126ba085492d94d1028e24d400a84410876110c03a84d7091a095401c80ff08aa12dc1368929226e0a746bd8a9104be) (ReplayFast.packedGroup 6 0x18c01c8127100a12544754063810e24cc09386971249012e04381270cea119c40280610026079c093867500961f341ee404b900a018400981e7006e006c00c806300960be40a593a68097049c043867508ce2014030801303ce00dc04381270096012415e809705ee0cd49634097810e049c34c885e80c72014030801303ce00dc3138087009206aca6d8063042a4a2426580970c860af4186865e812f021c093867508cd018e18d80138142201400c801b012e051401b806100c6004c17c821b29d1028604b88050032006c0a281270cea135c0de835f07b9025e02380492aca0b1441240879ace021c3499611024e20140308049014201940f3825311722354402804905de09c415789c8810f1a4c26088250032006c34984c1028a011c02482c50d26140c0438019003613040a29611024e011c0248d671dc6394c49286790ca6272446a40878032006c34984c1028a12f42e081270cea0124412868f0bf20ab41708097010e140c28285ce81d303a45444127824e494c4954253a4be2014024803729b613040d580a0824f201402681270a7e017c4708283090d049e0938859003600640a581270552221447088052aca4e9c0f18065042a4a2446383d911fe0c0c129896485532214402801911c20bac11f801b008e050c417813d0612234c39d8713055223cc94488ff014a3d6a154d5051009049e9778805024e20d41e98841107a215c41c961105ce0ac41548850824f4bbc03082c3100a006c00c8037028603c400e80470092081c1f282eb077e219440d888f0612049c48043bf900a4bbc00c809700c20b0c00d8037028603c42d483bf248a079a1dfc8050096012403383be87cb018416188050036006401b8143008e012440e8869115a237c449830f05620f321e9c85f10b220f429f83d287b3231c47080f312bd0f4e42080f310ad0f3e8dc907b08ba470a043c8252c2224ac48f884911f623ac04388b910ea19a411d955884a72214026804b2c224c844aa8911118e0d2c12943b5809a012c02388e51116232c4ac890306063df48b083e722c50d5e16982c286834dac970844b08e6027e311809e84e308a419a41f595860bb45c1419d8a06000a0a0c19d032e41aa085c0690215001e11680aa8003000413884d080031bb492984310c3e000423583fd25de16a433781f48003130c92984310c3e19bc0038141069a11bc2d4861f0cde3cf40328001109a049e18d82c4800f187c79e831b0cde16a4000861f098617e409392ef007a001c929835708620b142fc826d25fe00f40b68dc1132a0d0455984fb0baa2ad433e89a886af2a2426185f9024e00f44ba8978824f10c433783b508f2049c1ab43cda14641840c98f84800f14fc19e8a0d24a6001a15ac32b0569095633785a904a90f1601e8692876f0be41338e56876b1d6c26743b381aa4b720fbc38d0f7607da1d8d21d075b009c10343a382aa4ada124c5e91f6900161248004854b52ac30c82a4873f10c46a0439b87964d721bdc3f5253d0da6067933886c70c8c1b1433989560f3a140c5d50a25078614081e10cca190c6ae85ef19260b0400189ad0b390a069d081e18502190c01c81490c3220dc2188339013e07843fa43398862186432183ac83c312ec1fd403980720ce41bd856b0b6210a431081e1002900e66b383390852052401c864307320da426a851086d30da447843998b56170c12f43698c420ce201cc03908620da201cc4970b5610a401c85090f8623b421485091ace13521b4c33906f6052430c883706d24e6a19ccd670852125c28485ab2a0e00e42d883990f9a135419c87fb101a1ffc40b89950c2620021ccc8f1122d0dfe4de8a1f13ea27a43098a16802b0054289437b922e23c42148581092e18841d2401f803a007c03183470ace1adc4108665051e0ca2085c10b24ed0426125810886ef1a74595437585d20bb455843678006142a1afc04910c10a96152863f0c86133a1a9c30f0e51038608980d701c10d363218619086205021a0c309062a273a19ec33d252227f219ed2ef0b524bac97682e3132a271419e853f13fd0cf64da82a905622682138d2eb0c8e3a4421885c10ce2187c68792ef0b5205046d1827103e9085610a831d042a026c19e803703564be40d781bd25de0d34772824f06a60d041af847f06ce3af4163869d07761a34611436782ba05d424f90a886bf3be40ae90a686a7093c0de8ee50ca61a741af8ec51e1e0d4c758435f82ba05d424f90ca86a70b1c1508bcc849f093c1a9434d842a06bc0d8895b006e4bbc04d833d035606f4139849f0f923e448d58ba71e0e02e43f5802f1a9e17548d943419dea0574851433d806e08540d592f9035e06f415e8665061b00dc15e81df1ace4e542b589050ac624fc46a8283066a4b1c243428385de0bac42c4221a70621aa10ac221037b00dc0de82fd0429088601b821ba61605820ccc5eb0bfa1132092d2af024904d624b83950b864a249cb949703ca245a092ce9106cd04261ec8fa2820b548461740ff8b86102a055c71f0bc202ac53440af8e7e066405740a7814e5292070d2ff272648c206fce6f2881021e2d185a115dd000e24c8002810b2c0c23084e48007005428086930006280400a8429010a135c1ee8003002a140408281251dc102160428003002a1404547842318f213cc5b040859982))))) (q (q (q (ReplayFast.packedGroup 6 0x4546b480cd27f21154313828506a2084c70f405780ae1c0404793f91ad2045608e8e2a811f146c28a8273051e023a070cd2326ea33c2047c2031b95002644e8fd2800300045d28009011e2544769408f80024bfc5d28009151203040c3808f022a190c983943301c1045654488d7011d03864a88e8881832544757408f811e03040c5818f1d5e4dd47a440c183ae4dd4789408fa21e40fc76981a126ea3daa004cba525fe00045448009011e03040c5923703ad030688781a1246e3daa047c001019e4d6c0a3808f039e0b646b6803a811f514c152400993f240fc0b4906b28a60a94544907b031e48dc7a4400180122e940608001011e2a249ba81650276235a047c08f1f8200244fc8ec102de0c6c85640c180020024544828704b100260478001151227e400492ff17fe4dd40cd8184801327e4544908b0392072c3268287015e0b1481693751d822ffc017816902d642b485f80c10f5e0024070848f0eda0df43624009846608bc84c800921390386020923d01f2524436240c1a05a0104326844502660a3421e844305be1b1416990b70762430c1bc92cd21321b3c3c1408f80021934544828713f203841368bff25fe05b416281530de2054481f8ed3008200bc0af910d022a4d54060808f21d61114099828d087a0bd4362921d05a60ec4320811d2552009c888822b2455023e544828704da27e40708bff02da4bfc16281511da603049aa80010c9a054c3788115005e40fc020813d0236023c86a82330d7a1dcc54482c505a21db449c83e3080223a420a82e101222b9a060c0c105a24422047d03f02363b4c01789f917fe1b14144834b011e00240338ada86974d5402092a8851308bc00490de822b3b4c54482c513f22ffc14385f10bf2181416f8289022a04cc24787af0eda1b141be8bcb0f0603046e0834a82a305fc0a88eae869740fc9b490d482a705740a98ed285bf17e414482f484db03841364259825a186412c426d93f22e9416f8e9f02b209b216fc15d04db0c6c7a940e1951227e409e937501c209b493991f9025a059409d82df1cd216bc6108bc702b203e47d742df863609b6544937501c20614162819b827651e408940e1a5fe2e941624001951227e40cd803d00ca000497c80e104da04f46108bc701f241ac0ac81531f5e2e9481f426d93f2066c03290ad05be4dd4760816902de09b484542df93f2066c032803d000203846548a89058a394c9738653079909b65d28fc0833732a454489f902da066c136843903090a1e33983b684db2a240b689f926ea10e45ff419b815e0594973850f03364dd4786419b832e3ebc0ab93751d5d05b697f8ba5015d05966aa81650336065c7a441659eb60684816400193f200045d28160800327e4032803d25f2189c0008431027658747728f5282770f4c4fc834b02c2193454482c502da11540b2887d05be398c9aa908b1b66048c244813b0efe1b5c30c834d01ce09b41438ab485bf2a244fc82df029e060479b42df93f22a240e481cb0696059443e81610c9a0b140b6846d08aa3f047ad90b9006200fc1b994911b2218641a6826d050e428c119909882cb0b7c0a981651f810f4e5449321077d06364528183031a3d5a1dfc3bf06260c3c5b343bf966e0c545fe434b86960c7441f434b93f232a401e806500020d2a1dbc8f91b210d2e99094db19961b444fc834b1ea60bbcaaa434b8c4e10c49cd809a84bb127c225405184ba03e4258834b00a10ed60b8936086bf3eac13a8fa6828b27fc34e89f8802b00540a289ef06be27ca00ac0151ace27da0a2c01513ee270c0a28d67076a27ca0a2c14513ea270c1768982876b26544d985c1252e25c418282651c021cec39c9299257e556c94889f0828b005419e89f6802b0ed44fa869713e61a644f78143028a00521dac53f13e64e3426d4367915e04fa1afc69b0d3a27dc19e89f486af141c001430d8d5a507a17bd5f525f50bae17586530c9e45dc1ab91b485d70bac329864f1ff20d5c81142eb82de194c3278efd06ae3cb20fccf2503f24072156c2ad094d0b9e48e928b15750b7e84581591fa50b0e0018512855b00dc69e419d83e602d40dc84048027004c0ce42a980260d9a00ac013002909fe009827e84ab004c12a40df8026037a044c0130111000e0098002827f004c09f4283802622a2138c0130f1d094e00982de8437004c73741d180263f0a04ac013012905e60098f4a8297004c3a741458026239a0a1c01311e1049e0098a0681f7004c0bc40a1802626b204cc0131311025e00987b8810f004c4ae406b8026255a031c013250901860098436809b004c437404b80262512024c01308f5011e0099234805b004c016401f802601aa00ec01310a9006e00d91c309f246fa00dc4e309cd006612881448027049c402804b09ae19d403181e107ba150400980610096018c00c80390132050c00e8097003e14d410483b7003603c402680470a0611d40508049100a012c26b8087024e19d403181e107ba074448184b11225012640280470092355407d8711033e40d20a1c04d0096011c00980970a0611d440284d7010e049c33a806303c20f74283805f00360064024814301420ed400381d11aa9025e0258063100a135c093867503c20f7404b80190036011c02481451dc60286402804b09ae049c33a806303c20f7441240978096) (ReplayFast.packedGroup 6 0x9cc08f816719e200dc7128e3126ea13e40018d23030e2a2201ac517006635a43a287510116387c01a8741007e36ac0298d8b0e9a1e240208057009204cc6fc81151c7601dc02e8233045e372c6ef81eb28e9022e22e83aa80ef02fc4a88cf0809300d43a2803f1b56014c6c587470efe1bd4197808b19e201dc0249415011a030c712404980ee33eca50804927625152046c077019e36ac02b94150006389427c808d02fa4cea045c0350e8a00fc6d580531b161d2436487470efe1bd40198d6900ae02fc0458e310006023c71b818b09c60232047c03f000600cc6b48057006a36ac05f874500a6362c3a3877f0dea0da4691818709f6023624181d508aa03a2045c0bf065e1234277816b28be52840ea806d02fa4882029c6e1006635a4020851b0a32211c06587f308ba1aa471b8e1f00da01cc6918401016900fe01f804386f238aa01fc7410dbe1d1c3b887450ea200d40198d690082146c28c8517007e351406393611d3a1aa4139806d006e010c6c5805319e201bc046808b1a4657341f1834f1c3e50cc4018e371c4a105426f8e2a80a700fc3a086df006635a46a293610a3200d43a280410a36031c3548043009b25446c540439a8a055c03980e0807f38ac01a87470efe1d140198d6900ae010c71b803f174a135c24192cd08ba193c3298e1f1c7637e41c3804c80871d1c3bf80331ad2015c22d84e1090500fe0198d690082146c28c81ab0362362c69180cb00a500ce02b85190a2a010c70d80bb006638dc01f8d45019a11540478e1f1c560de419987470efe120c26f8e25070a1d2a047c03f1a8a033422a80431c36145c28a83ab0ea61d1c41d403f817601646c580431c3600d428d8519019203140d68d23007e01cc3548745011d031605d812d0086386c02b933f08aa03143bf8e2b06f234bc24140c58086386c3a3808f823638aa019c0bb025a010c70d8517035e044499f8e1f08aa38ac1b980332886023a05dc0431c3600d428d85191b5603140be81291a8a049471b81b9036a348c6c5803f017601cc064814f0d521bcc0e941298086386c28c85170a2a033422a81251c6e11b47158e1f06f251da092c12509d236aa092c12f1b1604ec6a280cd025211540928e1e827703140978d8b036a38dc0d98d230086386c71583791b56015c04787470dea1dfc4118483023e115415483d6825f010c70d8e2b06f236ac0978d45011e1b349b2412f8086386c71583790a32145c28a80cd08aa04a4a3b8e1e825336ac09480c31c4a0e140974129819a11a423884550086386c7158379018a05f46d5805719ba146c28a813b04e6189c14582131b960a146fc82330df6076a092c0431c360dbc28b80330e8603146d580570366348ca518e14818b36ac71580c525fe35140218e1b00ae0de404787470e821dfc36f848326ca11546fe8d8a818b4bfc6a280431c36145c0928e25023e38ac1bc84e3011e38dc3a287410ea21b7c9b28e5b1b1603146fe8d4708aa00cc70f412589f238aa089c32307ee0f24a3a854703e222440c8405380e61aa2021c0430712014c3a58daa80a738ac02181291bf2014c0668d45023e071c27d811313f2015c286865306f6387c1b9848b0f0a1e2408a85d51c75044e6fc80030baa38ec3328bee80a7010c0948df91c5613ec0218389025e1154029811d0702044c71d411d80ae120a089c2af1a8a049428d851502264d646e541138a6639aa029c043071204bc092845500ae1e143be87810e0a1e243a886f7022a38ec029805503b9014e6a28125038e010c28c851702260d4402980bf1c3e047467883231aea372a097c12b003d04960218389023e35140958047012e37e471d8e2b022a533c198411f82c6053c0b38cf11b1652dc71840439c4a047c6fc812f1b56030c715837d09f2010c22a812502a235140b1814f02ce33c46c588c31c61054602b92ff02fa04f66898482824b36ac7128e2b09f20df406181139c5636ac02b84830f021bdc2b94043825e36ac7128e2b09f2030c02b851b0a3203346a280310086348c01f8113018a03546c5814f00e606040a841138086348c01f80cd1a8a00c40978dab1c4a38ac27c837d0186047c6fc8057022605f409286f703aa00dc14b830a824b015c9a186bd1c7608cc1178dcb19be377a021c0cd1a8a04bc6d58e251c5613e41be80c3023e37e470a8043021e044c034813d0372387c1548323253e049409f8962808700c401380d50446362c6ef814f0306010c1178dc682a31aa437981d4825f38ac096811f1bf2389400f837d025a146428b838b070638ec70f81150f421d441a894cb08aa1aec71b411f825e018c6b78e3b1c3e047c18e8daa823f38ac342836d1c4a146c28c85170a2a030c27c811f1a8a4bfc066845502760d44139828f0ea6372c38082350405047e7158e2509f2030c342836d0a32145c08f8cf102a2348c1f3837082a3507409ece2b1c4a13e4061817d037206cc71b8d8b08b2053c670411f9c56389427c81c7025e058c08f8d23027a06e415489f8827b04bc4648d8b1c2a060c4b8411f87ce047c0be81811192362a09dc17d006e3382094c3890d09047628d851504f2080a08dc5190a2a220208ac5170a2a195411b83810ab1023e28c8515066501660d383b280af015c6fc81291c55015e02b8d45024638aa02bc05919ba146428b80570ea6)) (q (ReplayFast.packedGroup 6 0x3c851406b844a2a32020c1e3063a0c6c02e8071044203b4313928f19f6112412481cf052a01aca55827f03c64bfc18d944503ca10ac6b1850909aa037c09a8209004602c403b807912ce2a44020806e80f3001c2d74077849e016c34b8ee080e3189c1a4923080db0cd40ff8c0718062f5c24a871480bb09fc0f28063063a01743328443063651140f18343067e0e0c1c4806d27020a5443582531ac64bfc0388d0500e600446098cd680e70cd40ff89ba80e3078c97f809b0cca01c403981ff00b605d433c8b471bba3c52039c24f125e0cd48c98f01075e2f5a038c071049e24bc8cb407183c607fc3da805b045a0102036c09b063a199418d944503c648cc0f682092562008c0ec92ff016201b44b88967174e1cac037ca3d049e1afa036c6651dc6394c4bb88450ca6193c684405d86360c741498e6b068609fa02dd63915da0bbc58f40578cae2eba02ad19523263ff48c8918f02460c84a66405380a641cc85a81952331014e0a090ad034640aa026c5f1069101267328a8e8087459c5e09079054645fa020c64d0d2e4e34795403f832602b201ac85d28e653d4a4c4033843e32a2018c02b02f500be3298844804b10c41a0400d806a386c01f80551a8a38ac0268053001a010c6d580251c6200bc678839b0062362a017ce2b00aa35140128e31007e01dc02680331ad2031c017804100ae146c28c851702e20ed418686d500da01bc3a88d23100601240594025807e014c0198d6900aa3514063802f006a386c1c4804100ae337428d8519078e10b42e1805b004a008403683470d52169c36a80e51d3a094403c8273275d016e01f80351c360e2402983c7085a0f8c03b8e2b009a00cc6b480551a8a031c01780410a36146428b947119e2016c70f83550ea61aac03880b11a45016e01f83f500b638da029ce2b009a00cc6b480551a8a031c017803f006a386c020851b0a32014c36186e30d560174036807280a7135c03b8e2b009a00fc0198d6900ae010c6d585051c6e06840cb8d231b16014c03e88031c3d01760198d6900aa351401f86d700b901de715804d006635a402a8d45018e00bc01f80351c36010428d851902fa1b0c37186d70d5601b4006946319e201761da83571c61003628c851b006635a402a8d45018e00bc0208e2b009a1b0c37186ab00da00d470d803f0a2e01741f1800d1c3e0fd471b805b00e7518c678405d806635a402a8d450dae00d470d803f0712338c67883b51c620f1c216405b806635a402a8d45018e00bc01f804107c60fe469180b900de068404540559c56013401f80351c3600cc6b4805719ba146c28b8515088638c402a8cf100ba36ac02184ef017e05ac0298ce103aa387c02d83810de61bd437b80fd064638ec08987070e021e041d094511bbe12046e58ea10c9a080c6fc82730c19017601a8e1b007e0e24098801e80ab00d470d84431c62013401f8389006635a41e5935d1b1601546d5813123f1013622a804c80ab13bc1d180551a75014e1b993bd00b9013601f80351c3600cc0268d68805f00fc01a8e1b005e3394678404d88b6117471b837b1c3d00fe01f8e2a806300cc6b4804100ae146c0ad80cb0062146418680731a46039436a875100da145c69c935f02fa38dc059935100930f8c1aa8e1e807f389401a8e1b006635a401f8dab0092014c06380f5009a3512029c03f1b56012403b8e2506fa00cc6b480410a361464029808d1b16023c69180bd09ee04743be87830d521d5c051806f082a33c41d0935c811f00fc6d58049011a06a46c5408d806635a40ca8e14809b01342218e30809b13ac098837d00ae0134241407782fa00d470d80331ad200c40178d4519e2110c9ba8d230326362cacc935d0f3203ea029c049006635a403b8d23033e3852024ce25006a386c0248d45088600fc6d58e2500923514098837d006a386c0198d6900ae145471884eb00a6032c6c5804d0906115422d845d01ee38dc70f81ab10ba4e2c52c404d86fa00d470d80331ad21df43a8805d009901de0198d6908b601dc71b40539c4a38c427580491a8a0df40198d69119e00fc6d58131006a386c0198d6908ba01366b78e1e809300d470d80331ad2010401880c7009238dc029845508ba01dc70f8d23253e02f41f1808b00de01cc0268cf08117146c28c91e680e300d470d806d00de51c46784053809238dc0198d69018e00c41be80351c36010428d85190a2e1eb435786e30dd6387c355878700da04742758e3128e233c403780711a4650cc6c54049806635a4063837d08b6137c467403f9c4a0df406184f9007e3514024805308aa00cc6b480c7038e50b491d8e31000603a2029c0331ad21eb437580570f0e120a01fc0331ad200fc0294077806a386c0198d6908aa1174a158e1e80a738940e380530552014c27c80c306fa00d470d80331ad2110c718807708aa117470f942b253e348c1f184bf011a1b4c95d87770de6105444b83af011502360198d69289251a4045cd8b1cc233c203bc0570279017628c851708ba0d42029c4f9151200d470d84431c62145c4fc83d702aa00dc0b58d8b01da33c4a8687b7194d00d628c8515006a22047154043806635a40bf81870316362c69194bf1c6d00d602180351c5501260198d69007f062470a4035807e36ac3a086df006635a402b80351a8a031c0738e5b26da) (ReplayFast.packedGroup 6 0x414410080c0812f159c735408f804e010c003831b063a08840178073011641541178219011e41f483b85570baa41d2047c2770242194415c87310eea41dc1c0855a811709dc09082a300fa022c8b4823705721cb436b8cfe811745942ab85d51b7901f6329916480ab010c045808d011e01f413b8055167d023e013800706360c74036808f012e01049c18335075a4b7204bcb2d16562ebc34c8d67165d023e15883771659023630f800e8117051c045407d800e0c6c18e807c8117009c18e831b06ca265203ed2310bf201cc6b1848480e70c6c62f405586ea2cb2013c31d0636001c02a802700e6046403e8313061e494c04592491ace00f44ca408b965e2dd41798ac080fb0c7402a831b00e6494c08c8027040a25c2039c31d06360154013807300f201ee18d831d1ac653542fc923101b501e61878305167d009e03c8027066901e6111822927664a44039cd930155009e02c933f25ba009c01080d7044602c416d91511f06095c59f93210db101b618d831d005e013419a40558542010c18d831d00aa09dc0368d8527060cd2036c00708710156003831d00aa0464490925300da0c3c5448a4f09fe2932036cb2d165e13fc595405586360c7403683030db20c1402a8a3280db0c6c18e8b3f061e0c445228a6900ab5784918404380f2010c02c831b00e64b7406b82db004201b418e8055110e0a7c7de82c7016201f459f40798086016418d807325ba035c16d80d9004e0c74017933f00da01544438fbb1fc60b1c59f830f0622291453482b104ea14c45328fdf0c2e0832039c04306360c74039831d00aa01b402181af00f60c6c003807880fb0a7c12b8f3280f73fb414f8ff880f30c1c096801f13f206b40d7812d00f2043c457801509460ab482689e280f31a3415b95a1095101ce0d7812d006e48c42ff806f8522189c4188d6f223101b618d831d008604b40038d4b03ce23dc807806d006e189c91882930522007c7358343106101b600389f909c2402a02ac04300b2001c18d831d0ed60b74037806d1ffa3fc40268055270601045d7853f021101be09681e7044200da036c04300b2014e18d876b05ba08a45a089952522012618189ce808701247d98049063a010c029806d05423fd2024c31d008601349c1805300da0c6c024876b000e01ec039806f0cca0e9c5d78ca909c20d7c15080791ff201f40d5897080fb0b747de82c7139501be037809680f7014c00384f713f101e61508195033e3ef40d48f3280e73fcc1508fb080df077c4b8830f132901b63b5800706360c747f88d4b009a4e0c0208055175e402c33289f909ee13b42709009201a07dc80740558ca6402a029c31d06360124021805304420c747f8876b000e0c6c805865300aa01b401d82d9049501b601e8ca909c2403a02ad21b0a7e082c0374053863a0c6c024804300aa3eac0268053243614fc7d9820b0ca63e9c13a8bae80ab0c7418d80490086001c150804d006e3fd4029853f007a3fe427081a31511014e18d824b2766088a026c31b063a0882024cfef1ffa0a847d640439742010c7f382a31f5d010e150829f1f5100fe5e0804280534b1403d400f86363cf2003c00f03ca078c18d831d009256649fc80f1004e088c0038063127a00a4916803f066a01340098053010a294a026c2491ac500fe00780492b320c6c0f280f101a20b6ca22810880530c6ca22800f009256640f280f101a20b6c18e81e327f2009c11180210162001c0318097127a042419a807914a228d42f08f8f20d642b48ca918f232600fc8c84007801e0124acc831b03ca03c406882db03c60084058802704464fe4a22831d0cca00a4003810903fe16bc19a8a5a80534a440f2800f009203c4014922d07de0dacacc831b01a20b6c18e8665004e088c9fc944501421a4c93c8109002601b4039404980921a4c6b1801326d5012613f807d06860c7402a8665009a0c6ca22800f03c60424024407d863a0154332804d0636511400781e30896136400986910212219c024c20f0091015613f81e500c6112c24b8013063a002c49e8097009a0c6ca22800f03c6026c08485690d26083c00380550fdd013618d9445001e07940f1831d0ce64eccafe808b00c6025c49e844b0016004c9248407009a0b6c16c820700ee016404380dd014e1fbc4b581f905d601f45d7408b863a19940f1831b2bfa4ecc13f9445001e079410380770142160406995e505b217e413792750026042c07f80a71c161fbc5d7896b00fb56cc47188a680ef25447344071862a0102037c041175d017616d826f25b90126003804122e2466c3288bae80831d94480402fa5fe51f496e400f8c4e078c18d831d288a017403880ed25fe003c4b88041002614149478cfb089209240e782db0bfa52ac13f804900de0a743478ee3079a394ca79802e80df25c400884d500de09ac20085d1071d01be03c86791dc501060f1800f063a0c6c02e807125fe03b40e7827f03c6536c024897102ca24e41f78041073a038c1e780148083079449e8665008101264ca89710aee0c3c4d7404183c624e44ff83ef06b2038c705400f83c60c7418d805d00e203b402081cf29b6125c28380130442511413981e509ae026400f869301360db4003804900de1a5c035800e80df016c08290ac809314940248c26800f24bc05580070d2e3caa007d09d217a))) (q (q (ReplayFast.packedGroup 6 0xca412e40538c4601b2026c0e913f101260038043800a0c7a020c1bb058a25c201fc005000e19942ea84f10ba2172c01780330292097c4fc83d701d20efc00087bc805f000c1408664800f001401782c3003a15ac01780d3062e001c16c85f90721001e01782bd062e00cc29f8005007e03346b683ff000e042401b80810de22a2201fc01d0ad6524c0198317000a186429f844f067e127c04a402f803a15ac16082bd062e00cc0a4853f000a028421085d30b9a0e241c2824700be00fc30c839105fe13646b681bb058a134c0db802f01b6021434c8a86807f0e4426c85f91ada0b6a019c83f003a15ac3ad402f92c609145448f8f21ee06048564007821222ec4fc40058066359c29f802f000a001c18d831d007e00dc5d286650aa2025c2b3804100862cec5c18a5d00e2302a020cb7f15120efc02040438d32124c6008b8505ee2b8201fc9bf136e1a644de4033805e0014003808d007e1a4c01e8032804f3b9c4fc400f801e009a01fc007000a00a2017c005000e0c6c18e92ef005e00a46b193210bf248c45d283d717ea1a745f94033828a26f2017c31d00e604c401d402990562fec7ae8bfc801f19d400782f305d22b52013cadf179a0b945c1400f83ea2dda002c0330636009c00380050262079c01b831d044200bc01f800f0ce21a341f686930b82033410a8029066a05e46de84f71dde05748539031054242f2019c00502620c7401d400f804e001c002813103ce00dc313800f06360c74110802f077600cc654824f066a06bc8cc84e1232900ce0138007000a04c40f380370c4e003c01783bb004e001c002813103ce00dc313800f06360c74017803322e2194c8ca402f804e001c002813103ce00dc17e802e807f001c0028131004e079c0d3831b063a06ac2f1803f00860cd4218868d006e00cc90d8209270211da019c00700663b92021c22b0c9249da01fc31b004e001c002813103ce00dc18e8221000e001409881e703561a4c00380050262079c0d3831b063a0cd41eb83190067009c0028131063a016c34d803b049d009e18d8319000e009c4fc800502620c74019802f800a04c400f800703ce0c6c18e8e6d276622bc09f8077034e088c19b849f0f6200fa013c007063a01744fc4005800e001401381ab005e27e4021926d00a9010e002802f004e06ac0d3831b063a010c02680492766494c5a282231f260cd2026c043005e0c6c18e80532766081c02089a0808700bc18d831d052e014a017c005004e06ac0d38043000e0c6c18e803724620a5c039804d0bf2254401783350d220eec0b78eed1d5e0a8c77a4027800a077c18d831d004e00dc313829304e239ac036c21b0686550a017d21b04d1009e0138005000e0c744fc802f00a6017602a86190a59015602a80598d3a27fa02ac33d1401014e18d8319000e00144fc81df063a00ce019803b824e1992019c0110d3218f2017c31b063a04649d9802f05ba0b6c10385830be200ec020867f0205009e002800706360c7401989f900a6009c01782db168a00ec929863d143d009e18e831b000a0c1c0248027035e0cf4084833480a700cc02940498d26009a019c00503be010c003831b063a00dc918804d0bfe01240198334809300dc14b829302b201242d6909b02e639ac1538a7b243640a48528ee5035e09f2024d2310bfe0a8414f9027006706bc037402fa49206ac9964027932a2d140244005863600bc9d98223005e0c6c18e80070086009c08c8055000a016416e803303de0102019c31b00660c7419a805d20c2454c063811706364ecc18e80e70db61c0c10389512276080477a405d84ee2ebc329807d054641da02cc5f90be200cc9d986730b06162c16b876b03e619fc347820707aa01041e68059175d001602a831b005e00cc9d9831d0232009c02182db05b225443b58207066a01045d780591dea418489d915302de001202cc3350ca201f4151809920f9015618e803b004e00bc18e811900aa0c6c16c935b05b5015629f831b0066001c18e826f05b21dac19a86650e1217546de84f7039900ce02c805c805f023402a8027000e0c6c18e802f22e200cc948822922a608649908d671ac601ec99f85f920c248c407c8fd119361a7464e4033804e0c74017831b22e20154036822922a608646148007006601cc7e886810d3225a45dd4033985200cc58e82ed072e3352036c027063a00bc18d9171000e52741ea808b267e01b48308ca901f23b1c64b408b86360c7432481090c4e088414982690a9614cc438406da67e23341e1402f80aa009c003831b063a00bc036808b04ca0b2439d92410146023c10893830452493402085bb1772527408140a3a52208a4047c4390669022e045929104524ba4614408b811e01049c1808a811f2e345c886991725022e19a9159025a4cfc10c801f2afa30a2017c055004e010c003831b063a023c0518221005e48c414980730bf2022c82a82191852152c2af8e6a814709dc5c68b910d3a1a645c78d671725023e003843900aa023c11f8027000e028c10882292522036c7e886810c6e12b435940a380aa023c02182770242009c18d831d01460a8c03e8baf014e1b7439982b90cd608dc8989169012f0c6c18e8096814f092c42d40a384ee415404c907d0ca219945d74099845e09dc09090770ca62ebc15c872d0dae1c0444c902d012e) (ReplayFast.packedGroup 6 0x944ee4063804a3232030c0251971017e0128cd480bb0094603405b804a2dc202bc025060101560128a1080a7009450f8a130eb2263a025c2f90045012601283a5108900ee591910f09f6470a01cc01700b2359c33a800115a1001e4f389eb0d2e001c4f44037914a063485181811f0900b6019849e804b005c003c025000e005c501833d0a7e4bbc9c683c4804b343c29f89ff24a614fc9c68ca9004a4bbc5d7803700ae01ac615853f04c647a4167873d0dde00b48968a8c805b14fc58440258a7e313a011c043005a009413380470676160c2c580d325f200e41c380cf004500b6133862724620a6c19d82bb050607b2012c0490c4e3cf40168025002e009a016c02d1ac6579492f80430bee165415d8089003e10841968367099900b66f6803b04ce189c2ca824304820184141801f04120cb414d802d019e4be2024c089008500c6018862480770aec0778118804b009415f829702624c32012c2bd0075008e2ca82430482052a010cd6d084900663978042802f0014000802302c2008428980a1037a174c214809b0b9a005c0778018802f001400b8227062e24d409b80d508ca0ad200cc0050002008c0b080210a2610ac023831f000a000401181610042144c05080eb271a10ac02393f9037a123c2e685d50852026c2e983010ce6539c11180190fa20b1403389670e56296a011c0010042001428684dd19521a4c0118317004a189c97782f9009603bc024830b251e2eb44b180630f69012654492ff0091012e3ec92e107ba129a012c4dd0a1a00dc544804927f21f6425383390fda0092024c0af246e0272011c00100420014286869309ba02542188017202a32a402181330046189c07d928f01361f240318df70c9e55e40bb4023806e4fe46b680af15110086029802109ae127c2d5804900aa012c002800100be1a4c53385cd077a1074011888914860cac1dd81fc8047012c029802109ae127c002800100be299c1e384d9084e0ef40248431106211dc2f586270d0a008a010c053009600840378a8901d2127c01b8431016e189c080801e8093001400180050002012c02a821d00920c5c0d28ca88093087426b804880ab01549ba8951000a000402f81c080ab0014000805f00a61a4c010800307a9014e002800100be1a4c01092ef006e0c6417d80551512014c53d895117c201ac34d810480a70084977803706320bec02580050002017c349814700a5015618c92ef006e012c002800100be1a4c01081c500da026c029c5dd1521012e002800100be0084025803700062a2434986151519012e002800100be1a4c01092ef009601bc1ea404b800a000c977805300960014000805f00aa29ec2e985cd03821d9c123405580960014000805f00aa0704221849f0b562b3202ac0050151014e9778021000a000402f857f0b0e127c077801f02f234a40748d330bad012e00289510006012c3378935093e00dc22180ef02f227ea025c00500062544000805f0096236491b9539006e4bbc3b3404b800a000c06780210002017c0258a8901d200dc3498431016e1114977801f06b6014c1578317050a070c02a82131dca220c4b1840f23223e3c8cc83eb16a5014e01080050006012c544803701d20004654805f016e007c02992ef08861a4c06789510272123402182e305f2220c4b18345071a174415583db0472016a02ac005000625440e1812b003e0d9c19b849e80970014001800100be299c0258d6d008e4bbc213849e80970014000805f14ce174c2e682510baa033c4a88693063e0b8c00c803703864c3c095805516d6007c0bc83850a9a017497780050002000c1dd4023800a299c0218b79042d00860be8021246e254403780050002017c0a3925324be127c3fb8339004607f43ef8484804716aca688935019e110c9ad804b042e0f6a010c0050002017c0c2806f02fa0014000805f016224e4011802100fe095424f8da1046101be002800280db0bec0a3405f8026058202ec3452b7a0acc0488c5b17ae2d3c0f48c1080b732a4618896319962f4c44f87d30f961c4c9099505059a2b9a02aca671106085a024c065059500e615d80630bad006e00d910b2c16443a00ec143058610ac00e4035806a343c5004035806a280c34c869713f200e44ff4035806a27e4214803f800a0b0a01acd6700a900ce24e849713f2280402c80331ace280a019c687092e27e424e80011dcd00be1b094c280174dac226844b013e1522003c69b271a27e2000cd670002016c29f83010091000600393a500b6000401b8005000e00bc4fc805d0b5600cc2bc803f029214fc53384cb0cca0e5411885c307321d9c093803504862f3c0ce84088003017c0198005000e00bc267800b14ce2a241df800080170014003802f006600fc02e84cf0292202c49c805f008601b40a4800b0cca0f04155406da58a0ea416a8185111225c42218ec880bf001c9d2405d807e0014003802f0a7e127a02dc00700be01740028007005e14fc02d405d8c4e00fc00381490b5601b402e85cd0baa0f1c1de865f0a6a06442fc81ed05310176003806d0232052402e8033000a00bc267880b007e19942e582f11112051c5338ec913f101b6003805f81de00ea02ec005000e00bc01983d70cca4c4430d94ab0baa049c533805d0c4e03bc26c83e10826132c42e81b9262d017629f80ef00b7)) (q (ReplayFast.packedGroup 6 0x1734050899506ae143421185d500260c5c000813708964dac1b185490016005417c89a101460274004804b0d2e280a005c35724ea06649b5801311ea0e7c0fd802b006225ac4d08009868a023c6664003800a000c004803308560b0a004c0090d0a010a004c00b0012005c00280350586108c0088970801700240019321000a002c00f810700aa0032005c02300020062004c00300460014012800b0012131448c804d003d0026001802500520024007800509ae4c84000801b1565003e00284d7264200041fa80208013001400180250046002c00e802909ae4c8400093070bf2003c9d982d9040e23a418f81d10036026400295eb0012012413d85e6801f005c001802909ae00940028023003a212c01393070be600b49908001010607640a68231040e0d1ca4785d5001d00b60018025000a0074210835911d24c1c2fc804e803b007403488c8805300940018029096e00b2014c023000600940058017000a013400e839d005227e200ec685063d002e9908001000a48dc46c8a83298600bc049835d06ce002c00e4025804a00d4014c003000a0b0c214835700860e1447a8685008e496c972402580064c842188023000a009418f8029006a028425d8501085204cc92d8d40806b000c019d321001900a61ce847301aa111a012c0050586008c3c58029000610c4012840d09a1009600b802526d500a6001843100460e7423980d5088e010a013c025251d008601d801b80520264187809a801f025c559400b88be006c01c808d006a252400740038046005c00080051342265400a80370042009c019800324ea025422582d905861434197858b010e010c2ea8423297e002c90782af0452027401e88430cf226d44c2869704c21c8c509403d8d7e01140294003806e005c0008005000500ce00b8033004e25440108015006e001493a8095049a0b62013c017002a0b6c0108001006e001493a80038006009a010c0170046005401080428047005c0008043004600f400a9321004d00f60028089058500e601e8038808b1a5c179898a807b01145d7403981222eba003c001002e009c02d80070c9a019401c4007802e00049908037000e00f202dc693001b005c00640598492525202ac4bb037d01461f983251251013621095a0807f0fc41934035811a03cc0074015800e005200ec01713f2001c211926700290046002875c800f00e45018039000e00364fc8001013d001e000803f0c6a00e400e80350852001c2dc84af00221a5c20b898b13b60bb400687e100a100361c9801d131608f433687132a02544428a800d142a283c02b86270a6d004601c8010806b00e401f8635003a19b401a80070b7212bc026807100ce08f42d2839300a21f84a8095110a2a01ac9c5805480a3014400e404d895e16e431a866d0d2e105c4c589db047a01343f080518fe22652026c3932a02544428a8a152716283a01fc423007d00e60398039002627e200ec05100b2014402d89c1003a26bc02e80150c8230a43098994803b01344fc8051003a20dc028405d809a27e40f0805080b701344fc805100b6050c161405b809a108c4fc4051939601344fc806d0d2e004c4e7404d80a2272c02680599ace273a028c69d00d9013634c806c809701d450e4049a1aa41440c38f76808b0bcc172807a807b005c4f94013ab4a00146b186290d26004c6b38037252248b41f7804d008a2cd401b804d00f20fbc91692911ace1a4c0098d630c52011449c803d1bfa04341738994808b08a42508939008a012411f830900960144052825b1f321c5c33c958c80a30c240288c6b015a07a433c916680a30c2407c8c7718ea0864037404b97be0c2411f80a504b63e647b587190e2e19e43bc873707720b245f28bf102fe1794980404998522f14187821921be3df40c380a500de306a022c0451852022c040805100ed011604280630612016407c806f0432018201ec147058900de6b18005007a012c71f80130bf20b842ca83ef1cba02a431f864729b6013416283df272600dc022801719fa39c432989951342012475f89ba80b3017402f807d00b6014403f404b807a5694025804d802e25c2025c04b002e2652025c6471bfa012c00b89b4809717e401e83ef0152013407c830f1e92029432294e704560d4c10c8c74807b1a4c31f804b007a029c02c863f009600f403940a78c7e029a037d055272645943299152809b191c037804d01562bfa056cc6b04322f72055c04d0c8a191c2fc83ef2b4a2bd45138ad716022adc052830f043202a41148f7c81534b5c89b82e0809b01bc31f804d014f497c025803d13f10136323804d1886497c2148013000a144a026c06f0c8e029c02680a70c8e569454040a780de191c64286450c8e0fbc5f2806316ae19a42d2823b002e27c4aac89e080df18fc02584d724be00f403786470d3a27ca037c4d70c7e191c025925f007a01ba028c2190b6e0142051c2072be2015a016c01713f10096012802c804f0094013409f804a3b9a007c025001d0276012837e80230094008409b804a121204cc02507a900a60128028812f00941dd4091804a3722047c025108902360128680811700945e64085804a2fd2040c025183901fe0128c8280fb0094555407b804a30e203bc025184501ce0128a0080e300944c6406f804a27d2036c025139901ae0128a1680cf) (q (ReplayFast.packedGroup 2 0xc5c0038013058617542e985cd0142002416183570a1a10a44ca800b026e112c0cc80d5036a014415a400b85860d5c2868423085203bc0678057065600fc028846500b223d41e8809c8013000c00380050586028421185cd0ba6005c00480ef0256015c33982470081002600b80050006001c16184290ba6) (ReplayFast.packedGroup 0 0x5c00080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32510 : (runProg 6 (evenMask 217) (s32510,get4 s32510 0) p32510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h45 h64 h78 h88 h91 h95 h96 h106 h108 h109 h120
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1226 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32510 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4016 u78 78),Z7133,(R u1 Z5 1)⟩,⟨Z885,(R (R (R Z4881 u45 45) u78 78) u109 109),Z885,Z885⟩,⟨Z2021,(R Z5498 u91 91),Z2021,Z2021⟩,⟨(R u121 Z2942 121),(R Z6500 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4241 u87 87),(R Z7283 u108 108),(R u65 Z214 65)⟩,⟨Z1312,(R (R Z5021 u45 45) u109 109),Z1312,Z1312⟩,⟨(R Z2263 u42 42),Z5736,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3207 u128 128),Z6713,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z518,Z4549,Z7449,Z518⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5160 u86 86),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2482,(R Z6009 u108 108),Z2482,Z2482⟩,⟨Z3489,(R Z6839 u95 95),Z3489,Z3489⟩⟩,⟨⟨Z707,(R (R Z4756 u78 78) u86 86),(R Z7703 u95 95),Z707⟩,⟨(R u4 Z1838 4),(R Z5324 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),Z6234,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3727,(R Z6966 u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4080,Z7167,(R u65 Z28 65)⟩,⟨Z942,(R Z4905 u86 86),Z942,Z942⟩,⟨(R u120 Z2062 120),Z5552,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2979 121),Z6542,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z291,Z4292,Z7343,Z291⟩,⟨Z1347,Z5045,Z1347,Z1347⟩,⟨Z2401,Z5815,Z2401,Z2401⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z6742,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4637 u45 45) u109 109),Z7476,(R u4 Z560 4)⟩,⟨(R u1 Z1663 1),(R (R Z5193 u87 87) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6060,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3566,Z6870,Z3566,Z3566⟩⟩,⟨⟨Z723,(R (R (R Z4791 u45 45) u78 78) u109 109),Z7750,Z723⟩,⟨Z1924,Z5371,Z1924,Z1924⟩,⟨(R u53 Z2761 53),Z6284,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3793,(R Z7029 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4136 u86 86),Z7195,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4936 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2179 106),Z5661,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z3027 121),(R Z6574 u95 95),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4352 u91 91),(R Z7367 u95 95),(R u4 Z347 4)⟩,⟨(R u96 Z1439 96),(R (R Z5072 u86 86) u87 87),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2437,(R (R Z5837 u45 45) u109 109),Z2437,Z2437⟩,⟨Z3357,(R Z6770 u95 95),Z3357,Z3357⟩⟩,⟨⟨Z639,Z4668,(R Z7526 u108 108),Z639⟩,⟨Z1750,(R Z5228 u87 87),Z1750,Z1750⟩,⟨Z2639,Z6118,Z2639,Z2639⟩,⟨Z3613,Z6902,Z3613,Z3613⟩⟩,⟨⟨(R Z755 u95 95),(R Z4815 u78 78),(R (R Z7787 u95 95) u108 108),(R Z755 u95 95)⟩,⟨Z1955,Z5416,Z1955,Z1955⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6338,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3858,(R Z7059 u95 95),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4190 u87 87),(R Z7239 u95 95),(R u68 Z161 68)⟩,⟨(R u57 Z1239 57),(R (R Z4971 u45 45) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z5706,Z2207,Z2207⟩,⟨(R (R Z3101 u108 108) u128 128),Z6638,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z440,Z4416,Z7415,Z440⟩,⟨(R Z1499 u95 95),(R (R Z5101 u86 86) u91 91),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u64 Z2460 64),Z5954,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3422,Z6793,Z3422,Z3422⟩⟩,⟨⟨Z662,Z4728,(R Z7598 u95 95),Z662⟩,⟨Z1808,(R (R (R Z5290 u45 45) u87 87) u109 109),Z1808,Z1808⟩,⟨Z2694,Z6182,Z2694,Z2694⟩,⟨Z3675,Z6928,Z3675,Z3675⟩⟩,⟨⟨Z791,(R Z4850 u78 78),Z7837,Z791⟩,⟨Z1976,(R Z5457 u91 91),Z1976,Z1976⟩,⟨(R u57 Z2926 57),Z6410,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3884,(R Z7086 u95 95),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4028 u78 78),(R Z7139 u95 95),(R u1 Z14 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4886 u78 78),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2026,(R Z5507 u91 91),Z2026,Z2026⟩,⟨Z2946,Z6510,Z2946,Z2946⟩⟩,⟨⟨Z228,(R Z4250 u87 87),Z7297,Z228⟩,⟨Z1320,(R (R Z5029 u45 45) u109 109),Z1320,Z1320⟩,⟨Z2267,(R (R Z5791 u45 45) u109 109),Z2267,Z2267⟩,⟨(R u64 Z3221 64),(R Z6722 u95 95),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z532,Z4596,(R Z7455 u95 95),Z532⟩,⟨Z1567,(R (R (R Z5169 u45 45) u86 86) u109 109),Z1567,Z1567⟩,⟨(R (R Z2501 u108 108) u128 128),Z6018,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3500,Z6845,Z3500,Z3500⟩⟩,⟨⟨Z711,(R (R Z4763 u78 78) u86 86),(R Z7724 u108 108),Z711⟩,⟨(R u68 Z1857 68),Z5331,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),Z6250,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3756,Z6988,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4097,Z7177,(R u65 Z32 65)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z4913 u45 45) u86 86) u109 109),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R u120 Z2070 120),(R (R Z5561 u45 45) u109 109),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2999,Z6548,Z2999,Z2999⟩⟩,⟨⟨Z303,Z4310,Z7349,Z303⟩,⟨Z1363,Z5050,Z1363,Z1363⟩,⟨Z2409,(R (R Z5820 u45 45) u109 109),Z2409,Z2409⟩,⟨Z3317,Z6746,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4642 u45 45) u109 109),Z7483,(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),(R (R (R Z5200 u45 45) u87 87) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,(R Z6066 u95 95),Z2581,Z2581⟩,⟨Z3577,Z6878,Z3577,Z3577⟩⟩,⟨⟨Z733,(R Z4796 u78 78),Z7756,Z733⟩,⟨Z1933,(R (R Z5390 u45 45) u109 109),Z1933,Z1933⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6306,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3803,Z7040,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4160 u45 45) u86 86) u109 109),Z7199,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,Z4946,Z1093,Z1093⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z5680 u45 45) u109 109),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u121 Z3039 121),(R Z6588 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4366 u91 91),Z7385,(R u1 Z392 1)⟩,⟨Z1469,(R Z5077 u86 86),Z1469,Z1469⟩,⟨Z2447,Z5851,Z2447,Z2447⟩,⟨Z3375,Z6776,Z3375,Z3375⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4685,Z7549,(R (R Z649 u78 78) u109 109)⟩,⟨Z1765,(R Z5234 u87 87),Z1765,Z1765⟩,⟨Z2660,Z6132,Z2660,Z2660⟩,⟨Z3635,(R Z6908 u95 95),Z3635,Z3635⟩⟩,⟨⟨Z759,(R Z4820 u78 78),Z7797,Z759⟩,⟨Z1962,(R Z5425 u91 91),Z1962,Z1962⟩,⟨(R u120 Z2891 120),Z6358,(R u120 Z2891 120),(R u120 Z2891 120)⟩,⟨Z3868,Z7065,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4200 u87 87),Z7246,(R u68 Z172 68)⟩,⟨(R u121 Z1270 121),Z4978,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z5719,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6656 u108 108),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4482 u45 45) u109 109),Z7434,(R Z466 u42 42)⟩,⟨Z1507,(R Z5112 u86 86),Z1507,Z1507⟩,⟨(R u64 Z2464 64),Z5970,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3428,(R Z6801 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z666,(R Z4735 u78 78),(R Z7603 u95 95),Z666⟩,⟨Z1816,(R Z5298 u87 87),Z1816,Z1816⟩,⟨(R u120 Z2704 120),Z6193,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3683,Z6936,Z3683,Z3683⟩⟩,⟨⟨(R u1 Z814 1),(R Z4857 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1986,(R Z5476 u91 91),Z1986,Z1986⟩,⟨(R u121 Z2930 121),Z6418,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3892,Z7099,Z3892,Z3892⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4040 u78 78),(R Z7143 u95 95),(R u1 Z18 1)⟩,⟨Z917,(R Z4892 u78 78),Z917,Z917⟩,⟨Z2030,Z5529,Z2030,Z2030⟩,⟨(R u57 Z2953 57),Z6522,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z248,Z4258,Z7303,Z248⟩,⟨Z1331,(R (R Z5035 u45 45) u109 109),Z1331,Z1331⟩,⟨Z2363,Z5796,Z2363,Z2363⟩,⟨(R (R Z3260 u95 95) u128 128),Z6728,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R Z544 u91 91),Z4616,(R Z7459 u95 95),(R Z544 u91 91)⟩,⟨Z1571,(R Z5177 u86 86),Z1571,Z1571⟩,⟨(R (R Z2505 u108 108) u128 128),Z6038,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3530,(R Z6852 u95 95),Z3530,Z3530⟩⟩,⟨⟨Z715,(R (R (R Z4769 u78 78) u87 87) u91 91),(R Z7734 u95 95),Z715⟩,⟨Z1871,Z5338,Z1871,Z1871⟩,⟨(R u117 Z2749 117),(R Z6260 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3776,Z6997,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4118,(R Z7183 u108 108),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R Z4920 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5566,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3003 57),Z6553,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z328 u72 72) u87 87),(R Z4322 u91 91),(R Z7357 u108 108),(R (R Z328 u72 72) u87 87)⟩,⟨Z1398,(R (R Z5057 u86 86) u87 87),Z1398,Z1398⟩,⟨Z2419,(R (R Z5825 u45 45) u109 109),Z2419,Z2419⟩,⟨Z3331,(R Z6759 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4647 u45 45) u109 109),(R Z7492 u95 95),(R u68 Z583 68)⟩,⟨(R Z1734 u42 42),(R (R Z5208 u87 87) u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2598,(R Z6082 u108 108),Z2598,Z2598⟩,⟨Z3585,Z6886,Z3585,Z3585⟩⟩,⟨⟨Z740,(R (R Z4802 u78 78) u91 91),Z7763,Z740⟩,⟨Z1942,(R (R Z5395 u45 45) u109 109),Z1942,Z1942⟩,⟨(R u117 Z2787 117),(R Z6314 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3823,Z7047,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4172 u86 86),(R Z7206 u95 95),(R u4 Z152 4)⟩,⟨(R Z1100 u24 24),(R Z4952 u91 91),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u106 Z2187 106),(R (R Z5685 u45 45) u109 109),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u64 Z3070 64),Z6602,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4388,Z7398,(R u65 Z421 65)⟩,⟨Z1478,(R Z5086 u86 86),Z1478,Z1478⟩,⟨(R Z2451 u109 109),Z5861,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3385,Z6783,Z3385,Z3385⟩⟩,⟨⟨Z654,Z4690,Z7578,Z654⟩,⟨Z1789,(R (R (R Z5260 u45 45) u87 87) u109 109),Z1789,Z1789⟩,⟨Z2666,Z6146,Z2666,Z2666⟩,⟨Z3642,Z6913,Z3642,Z3642⟩⟩,⟨⟨Z773,(R Z4840 u78 78),(R Z7808 u108 108),Z773⟩,⟨Z1968,(R (R (R Z5446 u45 45) u91 91) u109 109),Z1968,Z1968⟩,⟨(R u120 (R u88 Z2898 88) 120),Z6370,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩,⟨Z3876,Z7072,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4221 u45 45) u87 87) u109 109),Z7253,(R u1 Z180 1)⟩,⟨(R Z1282 u91 91),Z4999,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2235,(R (R Z5725 u45 45) u109 109),Z2235,Z2235⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6666,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4502,Z7440,(R Z487 u78 78)⟩,⟨Z1517,(R Z5131 u86 86),Z1517,Z1517⟩,⟨(R u64 Z2468 64),Z5989,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3458,Z6814,Z3458,Z3458⟩⟩,⟨⟨Z670,(R (R (R Z4743 u45 45) u78 78) u109 109),(R Z7688 u95 95),Z670⟩,⟨(R u4 Z1825 4),(R Z5310 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),(R Z6200 u95 95),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3690,Z6942,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z849 65),(R Z4871 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2004,(R (R (R Z5483 u45 45) u91 91) u109 109),Z2004,Z2004⟩,⟨(R u121 Z2934 121),Z6428,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3938,(R Z7119 u95 95),Z3938,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4054 u87 87),Z7159,(R u65 Z24 65)⟩,⟨Z935,(R Z4897 u78 78),Z935,Z935⟩,⟨(R Z2056 u56 56),Z5535,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6536 u95 95),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z277 u72 72) u86 86),(R (R Z4282 u45 45) u109 109),(R Z7311 u95 95),(R (R Z277 u72 72) u86 86)⟩,⟨Z1338,Z5040,Z1338,Z1338⟩,⟨(R u106 Z2386 106),Z5804,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u64 Z3267 64),Z6735,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4626 u45 45) u109 109),(R Z7469 u108 108),(R u4 Z551 4)⟩,⟨(R u96 Z1644 96),(R Z5186 u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6046,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3539,Z6861,Z3539,Z3539⟩⟩,⟨⟨Z719,(R (R Z4782 u78 78) u87 87),(R Z7738 u95 95),Z719⟩,⟨(R u117 Z1907 117),Z5357,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,(R Z6274 u108 108),Z2753,Z2753⟩,⟨Z3784,(R Z7005 u95 95),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4128 u86 86),Z7189,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R (R (R Z4929 u45 45) u87 87) u109 109),Z1023,Z1023⟩,⟨(R u121 Z2125 121),Z5584,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),Z6558,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4340 u45 45) u91 91) u109 109),(R Z7363 u95 95),(R u4 Z335 4)⟩,⟨(R Z1420 u32 32),(R (R (R (R Z5065 u45 45) u86 86) u87 87) u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2433,(R (R Z5830 u45 45) u109 109),Z2433,Z2433⟩,⟨Z3351,Z6764,Z3351,Z3351⟩⟩,⟨⟨Z599,Z4654,Z7499,Z599⟩,⟨(R u106 Z1740 106),(R (R Z5219 u87 87) u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2611,Z6094,Z2611,Z2611⟩,⟨Z3593,Z6895,Z3593,Z3593⟩⟩,⟨⟨Z749,(R (R Z4807 u78 78) u91 91),(R Z7779 u95 95),Z749⟩,⟨Z1950,Z5402,Z1950,Z1950⟩,⟨(R u53 Z2820 53),Z6326,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3837,Z7053,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4184 u86 86),Z7220,(R u4 Z156 4)⟩,⟨(R Z1151 u24 24),(R Z4960 u91 91),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2194,Z5697,Z2194,Z2194⟩,⟨Z3087,Z6618,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z428 65),Z4400,Z7409,(R u65 Z428 65)⟩,⟨(R Z1495 u95 95),(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2455,Z5868,Z2455,Z2455⟩,⟨Z3415,(R Z6788 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z658,Z4708,(R Z7588 u95 95),Z658⟩,⟨Z1796,(R (R (R Z5285 u45 45) u87 87) u109 109),Z1796,Z1796⟩,⟨Z2690,Z6172,Z2690,Z2690⟩,⟨Z3649,Z6922,Z3649,Z3649⟩⟩,⟨⟨(R Z782 u32 32),(R Z4844 u78 78),Z7827,(R Z782 u32 32)⟩,⟨Z1972,(R Z5452 u91 91),Z1972,Z1972⟩,⟨(R u57 Z2914 57),Z6386,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3880,Z7078,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4228 u87 87),(R Z7261 u95 95),(R u65 Z207 65)⟩,⟨Z1302,(R (R Z5004 u45 45) u109 109),Z1302,Z1302⟩,⟨(R Z2239 u108 108),(R (R Z5730 u45 45) u109 109),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 Z3174 64),(R Z6682 u108 108),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z512,(R (R Z4521 u45 45) u109 109),Z7445,Z512⟩,⟨(R u96 Z1527 96),(R Z5146 u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2472,(R Z5994 u95 95),Z2472,Z2472⟩,⟨Z3472,(R Z6834 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z676,(R Z4750 u78 78),Z7695,Z676⟩,⟨(R u4 Z1833 4),(R Z5315 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),(R Z6214 u108 108),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3719,Z6956,Z3719,Z3719⟩⟩,⟨⟨Z864,(R (R (R Z4876 u45 45) u78 78) u109 109),Z864,Z864⟩,⟨Z2010,(R Z5488 u91 91),Z2010,Z2010⟩,⟨(R u121 Z2938 121),Z6493,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z3987 u78 78),Z7125,(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4018 u45 45) u78 78) u109 109),Z7134,(R u1 Z8 1)⟩,⟨Z888,(R (R (R Z4882 u45 45) u78 78) u109 109),Z888,Z888⟩,⟨Z2023,(R Z5500 u91 91),Z2023,Z2023⟩,⟨(R u121 Z2943 121),Z6502,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4245 u87 87),(R Z7284 u108 108),(R u65 Z218 65)⟩,⟨Z1313,Z5022,Z1313,Z1313⟩,⟨(R Z2264 u42 42),Z5750,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3208 u128 128),Z6716,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z520,Z4552,Z7450,Z520⟩,⟨Z1564,(R (R (R Z5165 u45 45) u86 86) u109 109),Z1564,Z1564⟩,⟨Z2484,(R Z6010 u108 108),Z2484,Z2484⟩,⟨Z3493,Z6842,Z3493,Z3493⟩⟩,⟨⟨Z708,(R (R Z4759 u78 78) u86 86),Z7716,Z708⟩,⟨(R u68 Z1848 68),(R Z5325 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z6236,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3729,Z6982,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4088,Z7170,(R u65 Z29 65)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R Z4907 u86 86),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u120 Z2064 120),Z5557,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6544,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z296,Z4294,(R Z7344 u95 95),Z296⟩,⟨Z1349,Z5046,Z1349,Z1349⟩,⟨Z2406,Z5816,Z2406,Z2406⟩,⟨(R u64 (R (R Z3288 u32 32) u56 56) 64),(R Z6743 u108 108),(R u64 (R (R Z3288 u32 32) u56 56) 64),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4638 u45 45) u109 109),(R Z7479 u108 108),(R u4 Z561 4)⟩,⟨(R u65 Z1689 65),(R Z5194 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6061,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3568,(R Z6874 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z724,(R Z4792 u78 78),Z7751,Z724⟩,⟨Z1925,(R (R Z5382 u45 45) u109 109),Z1925,Z1925⟩,⟨(R u53 Z2762 53),Z6286,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3797,Z7031,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4142 u86 86),Z7196,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4937 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2180 106),(R (R Z5672 u45 45) u109 109),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z3028 121),(R Z6578 u95 95),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4358 u91 91),(R Z7368 u95 95),(R u4 Z352 4)⟩,⟨(R (R Z1444 u84 84) u91 91),(R (R Z5073 u86 86) u91 91),(R (R Z1444 u84 84) u91 91),(R (R Z1444 u84 84) u91 91)⟩,⟨Z2444,Z5842,Z2444,Z2444⟩,⟨Z3359,Z6773,Z3359,Z3359⟩⟩,⟨⟨(R Z646 u78 78),Z4672,Z7528,(R Z646 u78 78)⟩,⟨(R u106 Z1752 106),(R Z5229 u87 87),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2645,Z6126,Z2645,Z2645⟩,⟨Z3620,Z6904,Z3620,Z3620⟩⟩,⟨⟨(R Z756 u95 95),(R Z4817 u78 78),(R (R Z7788 u95 95) u108 108),(R Z756 u95 95)⟩,⟨Z1957,Z5417,Z1957,Z1957⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6340,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨Z3860,Z7062,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4194 u87 87) u91 91),Z7242,(R u68 Z163 68)⟩,⟨(R u57 Z1242 57),Z4972,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,Z5707,Z2215,Z2215⟩,⟨(R Z3102 u108 108),Z6642,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z461,Z4418,(R Z7418 u108 108),Z461⟩,⟨Z1500,(R Z5103 u86 86),Z1500,Z1500⟩,⟨Z2461,Z5958,Z2461,Z2461⟩,⟨Z3424,Z6796,Z3424,Z3424⟩⟩,⟨⟨Z663,Z4729,(R Z7599 u95 95),Z663⟩,⟨Z1813,(R (R (R Z5291 u45 45) u87 87) u109 109),Z1813,Z1813⟩,⟨(R u120 Z2697 120),Z6184,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3677,Z6929,Z3677,Z3677⟩⟩,⟨⟨(R u96 Z794 96),(R (R (R Z4851 u45 45) u78 78) u109 109),(R Z7843 u108 108),(R u96 Z794 96)⟩,⟨Z1977,(R Z5461 u91 91),Z1977,Z1977⟩,⟨(R u57 Z2927 57),Z6412,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3886,Z7096,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4030 u78 78),(R (R Z7140 u95 95) u108 108),(R u1 Z15 1)⟩,⟨(R Z914 u84 84),(R Z4887 u78 78),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2027,(R Z5508 u91 91),Z2027,Z2027⟩,⟨(R u57 Z2947 57),Z6512,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z230,(R Z4252 u87 87),(R Z7298 u95 95),Z230⟩,⟨Z1322,(R (R Z5031 u45 45) u109 109),Z1322,Z1322⟩,⟨(R Z2268 u42 42),(R (R Z5793 u45 45) u109 109),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3237,Z6725,Z3237,Z3237⟩⟩,⟨⟨(R Z540 u91 91),Z4600,(R (R Z7456 u95 95) u108 108),(R Z540 u91 91)⟩,⟨Z1568,(R (R (R Z5170 u45 45) u86 86) u109 109),Z1568,Z1568⟩,⟨(R Z2502 u108 108),Z6022,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3501,Z6846,Z3501,Z3501⟩⟩,⟨⟨Z712,(R (R Z4765 u78 78) u86 86),Z7728,Z712⟩,⟨(R u68 Z1860 68),(R (R Z5332 u45 45) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),Z6253,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3758,Z6989,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4109,Z7178,(R u65 Z33 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4914 u86 86),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u120 Z2073 120),(R (R Z5563 u45 45) u109 109),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3000 57),(R Z6549 u108 108),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z304,(R Z4314 u91 91),Z7351,Z304⟩,⟨Z1364,Z5054,Z1364,Z1364⟩,⟨Z2410,(R (R Z5821 u45 45) u109 109),Z2410,Z2410⟩,⟨Z3319,Z6751,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4644 u45 45) u109 109),Z7484,(R u68 Z574 68)⟩,⟨(R u65 Z1703 65),(R Z5201 u87 87),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,Z6070,Z2582,Z2582⟩,⟨Z3581,Z6879,Z3581,Z3581⟩⟩,⟨⟨Z735,(R Z4797 u78 78),(R Z7759 u108 108),Z735⟩,⟨Z1935,(R (R Z5391 u45 45) u109 109),Z1935,Z1935⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6309,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3806,Z7042,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4164 u86 86),Z7200,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1097 u24 24),Z4949,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z5681 u45 45) u109 109),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R Z3050 u91 91),(R Z6590 u95 95),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4368 u91 91),(R Z7388 u108 108),(R u1 Z398 1)⟩,⟨Z1470,(R Z5079 u86 86),Z1470,Z1470⟩,⟨(R Z2448 u109 109),Z5852,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3380,Z6777,Z3380,Z3380⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4686,Z7554,(R (R Z650 u78 78) u109 109)⟩,⟨Z1782,(R (R (R Z5250 u45 45) u87 87) u109 109),Z1782,Z1782⟩,⟨Z2661,(R Z6136 u95 95),Z2661,Z2661⟩,⟨Z3637,Z6910,Z3637,Z3637⟩⟩,⟨⟨Z760,(R Z4823 u78 78),(R Z7798 u108 108),Z760⟩,⟨Z1963,(R Z5428 u91 91),Z1963,Z1963⟩,⟨(R u120 (R u88 Z2892 88) 120),Z6361,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩,⟨Z3873,Z7066,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u84 84),(R Z4205 u87 87),(R Z7248 u95 95),(R (R (R u68 Z174 68) u72 72) u84 84)⟩,⟨(R u121 Z1271 121),(R (R Z4994 u45 45) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2232,Z5720,Z2232,Z2232⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6658,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4484 u45 45) u109 109),(R Z7435 u95 95),(R u106 Z470 106)⟩,⟨Z1508,(R Z5113 u86 86),Z1508,Z1508⟩,⟨Z2465,Z5974,Z2465,Z2465⟩,⟨Z3430,Z6808,Z3430,Z3430⟩⟩,⟨⟨Z667,(R (R Z4736 u78 78) u91 91),(R Z7618 u108 108),Z667⟩,⟨Z1817,(R Z5302 u87 87),Z1817,Z1817⟩,⟨(R u120 Z2709 120),Z6194,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3684,(R Z6937 u95 95),Z3684,Z3684⟩⟩,⟨⟨(R u65 Z840 65),(R Z4858 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1995,(R Z5478 u91 91),Z1995,Z1995⟩,⟨(R u121 Z2931 121),Z6422,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z3906 u87 87),Z7103,(R Z3906 u87 87),(R Z3906 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4044 u78 78),Z7145,(R u65 Z20 65)⟩,⟨Z922,(R Z4893 u78 78),Z922,Z922⟩,⟨Z2032,Z5530,Z2032,Z2032⟩,⟨(R u57 Z2955 57),Z6526,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z249,Z4260,Z7304,Z249⟩,⟨Z1335,Z5036,Z1335,Z1335⟩,⟨Z2364,Z5797,Z2364,Z2364⟩,⟨(R (R Z3261 u95 95) u128 128),Z6732,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R Z545 u91 91),Z4620,Z7462,(R Z545 u91 91)⟩,⟨Z1572,(R Z5182 u86 86),Z1572,Z1572⟩,⟨(R (R Z2506 u108 108) u128 128),Z6040,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3531,(R Z6853 u95 95),Z3531,Z3531⟩⟩,⟨⟨Z716,(R (R Z4773 u78 78) u87 87),(R Z7735 u95 95),Z716⟩,⟨(R u53 Z1874 53),Z5339,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2750 117),Z6262,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3778,Z6998,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4122 u86 86) u87 87),Z7184,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R Z4921 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5570,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3010 57),Z6554,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z329 u72 72),(R Z4328 u91 91),Z7358,(R Z329 u72 72)⟩,⟨(R Z1415 u32 32),(R (R (R Z5058 u86 86) u87 87) u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2420,(R (R Z5826 u45 45) u109 109),Z2420,Z2420⟩,⟨Z3335,Z6760,Z3335,Z3335⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4648 u45 45) u109 109),Z7495,(R u68 Z586 68)⟩,⟨(R Z1736 u42 42),(R (R Z5213 u87 87) u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2602,Z6086,Z2602,Z2602⟩,⟨Z3586,Z6890,Z3586,Z3586⟩⟩,⟨⟨Z742,(R (R Z4804 u78 78) u91 91),Z7764,Z742⟩,⟨Z1946,(R (R Z5396 u45 45) u109 109),Z1946,Z1946⟩,⟨(R u53 Z2817 53),(R Z6316 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3830,(R Z7048 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4177 u86 86),Z7217,(R u4 Z153 4)⟩,⟨Z1101,(R Z4957 u91 91),Z1101,Z1101⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z5686 u45 45) u109 109),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u64 Z3071 64),Z6606,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4390 u45 45) u109 109),Z7401,(R u65 Z422 65)⟩,⟨Z1479,(R Z5087 u86 86),Z1479,Z1479⟩,⟨Z2452,Z5862,Z2452,Z2452⟩,⟨Z3390,(R Z6784 u95 95),Z3390,Z3390⟩⟩,⟨⟨Z655,Z4692,(R Z7579 u95 95),Z655⟩,⟨Z1790,(R Z5261 u87 87),Z1790,Z1790⟩,⟨Z2668,(R Z6150 u108 108),Z2668,Z2668⟩,⟨Z3644,Z6914,Z3644,Z3644⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4841 u45 45) u78 78) u109 109),(R Z7810 u108 108),(R Z779 u32 32)⟩,⟨Z1969,(R Z5447 u91 91),Z1969,Z1969⟩,⟨(R u120 (R u88 Z2901 88) 120),Z6374,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩,⟨Z3877,(R Z7073 u95 95),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4222 u45 45) u87 87) u109 109),Z7254,(R u1 Z186 1)⟩,⟨Z1288,Z5000,Z1288,Z1288⟩,⟨(R Z2236 u108 108),(R (R Z5726 u45 45) u109 109),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6674 u108 108),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z493,Z4508,Z7441,Z493⟩,⟨Z1518,(R Z5137 u86 86),Z1518,Z1518⟩,⟨Z2469,Z5990,Z2469,Z2469⟩,⟨Z3469,Z6829,Z3469,Z3469⟩⟩,⟨⟨Z671,(R Z4744 u78 78),(R Z7692 u108 108),Z671⟩,⟨(R u4 Z1827 4),(R Z5311 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),Z6202,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3691,Z6943,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z851 65),(R Z4873 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2005,(R (R (R Z5485 u45 45) u91 91) u109 109),Z2005,Z2005⟩,⟨(R u121 Z2935 121),(R Z6430 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3970,Z7122,Z3970,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4064 u91 91),(R Z7163 u108 108),(R u65 Z25 65)⟩,⟨Z938,(R Z4901 u78 78),Z938,Z938⟩,⟨Z2058,Z5539,Z2058,Z2058⟩,⟨(R u121 Z2976 121),Z6537,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R (R Z280 u72 72) u78 78) u86 86),(R (R Z4284 u45 45) u109 109),Z7321,(R (R (R Z280 u72 72) u78 78) u86 86)⟩,⟨Z1339,Z5041,Z1339,Z1339⟩,⟨Z2388,Z5808,Z2388,Z2388⟩,⟨(R u64 Z3270 64),Z6737,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4628 u45 45) u109 109),Z7470,(R u4 Z554 4)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5190 u86 86),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6050,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3540,Z6863,Z3540,Z3540⟩⟩,⟨⟨Z720,(R (R Z4783 u78 78) u87 87),(R Z7739 u95 95),Z720⟩,⟨(R u117 Z1909 117),Z5358,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),Z6278,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3786,(R Z7006 u95 95),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4130 u86 86) u91 91),Z7191,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4930 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2167 106),Z5585,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3014 57),Z6561,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4342 u91 91),(R Z7364 u95 95),(R u4 Z339 4)⟩,⟨(R u96 Z1432 96),(R (R Z5066 u86 86) u87 87),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2434,(R (R Z5831 u45 45) u109 109),Z2434,Z2434⟩,⟨Z3352,Z6766,Z3352,Z3352⟩⟩,⟨⟨Z600,Z4656,(R Z7513 u95 95),Z600⟩,⟨(R u106 Z1743 106),(R (R Z5220 u87 87) u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2623,Z6106,Z2623,Z2623⟩,⟨Z3594,Z6897,Z3594,Z3594⟩⟩,⟨⟨(R Z752 u95 95),(R (R Z4810 u78 78) u91 91),(R (R Z7782 u95 95) u108 108),(R Z752 u95 95)⟩,⟨Z1951,Z5410,Z1951,Z1951⟩,⟨(R u53 Z2821 53),(R Z6330 u108 108),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3839,Z7055,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4185 u86 86),Z7221,(R u4 Z157 4)⟩,⟨(R Z1153 u24 24),(R Z4963 u91 91),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2196,Z5699,Z2196,Z2196⟩,⟨Z3093,Z6622,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z430 65),Z4402,Z7412,(R u65 Z430 65)⟩,⟨(R Z1496 u95 95),(R (R Z5095 u86 86) u91 91),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2456,Z5872,Z2456,Z2456⟩,⟨Z3417,Z6789,Z3417,Z3417⟩⟩,⟨⟨Z659,Z4721,Z7593,Z659⟩,⟨Z1799,(R (R (R Z5286 u45 45) u87 87) u109 109),Z1799,Z1799⟩,⟨(R Z2691 u56 56),Z6174,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3651,(R Z6923 u95 95),Z3651,Z3651⟩⟩,⟨⟨(R Z783 u32 32),(R Z4846 u78 78),(R Z7833 u108 108),(R Z783 u32 32)⟩,⟨Z1973,(R Z5453 u91 91),Z1973,Z1973⟩,⟨(R u57 Z2916 57),Z6394,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3881,Z7079,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4230 u87 87),(R Z7262 u95 95),(R u65 Z208 65)⟩,⟨Z1305,Z5005,Z1305,Z1305⟩,⟨(R Z2240 u108 108),(R (R Z5731 u45 45) u109 109),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3183,Z6690,Z3183,Z3183⟩⟩,⟨⟨Z514,(R (R Z4524 u45 45) u109 109),Z7446,Z514⟩,⟨(R u96 Z1530 96),(R Z5147 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u64 Z2473 64),Z5998,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3473,Z6835,Z3473,Z3473⟩⟩,⟨⟨Z677,(R (R Z4752 u78 78) u86 86),(R Z7699 u95 95),Z677⟩,⟨(R u4 Z1834 4),(R Z5318 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),Z6218,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3721,Z6961,Z3721,Z3721⟩⟩,⟨⟨Z875,(R (R (R Z4877 u45 45) u78 78) u109 109),Z875,Z875⟩,⟨Z2012,(R Z5492 u91 91),Z2012,Z2012⟩,⟨(R u121 Z2939 121),Z6494,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R (R Z3992 u78 78) u91 91),Z7126,(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4020 u45 45) u78 78) u109 109),Z7135,(R u1 Z11 1)⟩,⟨Z899,(R Z4883 u78 78),Z899,Z899⟩,⟨Z2024,(R Z5501 u91 91),Z2024,Z2024⟩,⟨(R u121 Z2944 121),Z6506,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4248 u87 87),Z7294,(R u65 Z219 65)⟩,⟨Z1317,Z5027,Z1317,Z1317⟩,⟨(R Z2265 u42 42),(R (R Z5789 u45 45) u109 109),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3209,Z6718,Z3209,Z3209⟩⟩,⟨⟨Z523,(R (R Z4589 u45 45) u109 109),Z7451,Z523⟩,⟨Z1565,(R (R (R Z5166 u45 45) u86 86) u109 109),Z1565,Z1565⟩,⟨Z2489,Z6014,Z2489,Z2489⟩,⟨Z3495,(R Z6843 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z709,(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),(R Z7718 u108 108),Z709⟩,⟨(R u68 Z1851 68),(R Z5326 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),Z6238,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3730,(R Z6983 u95 95),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4092 u45 45) u109 109),Z7173,(R u65 Z30 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z4909 u86 86),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2067,(R (R Z5559 u45 45) u109 109),Z2067,Z2067⟩,⟨(R u121 Z2981 121),Z6545,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z301,Z4296,Z7347,Z301⟩,⟨Z1355,Z5048,Z1355,Z1355⟩,⟨Z2407,(R (R Z5817 u45 45) u109 109),Z2407,Z2407⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z6744,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4640 u45 45) u109 109),(R Z7480 u108 108),(R u4 Z563 4)⟩,⟨(R u65 Z1692 65),(R Z5196 u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6062,Z2560,Z2560⟩,⟨Z3570,(R Z6875 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z725,(R Z4793 u78 78),(R Z7754 u108 108),Z725⟩,⟨Z1929,Z5383,Z1929,Z1929⟩,⟨(R u53 Z2763 53),Z6294,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3799,Z7038,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4154 u86 86),(R Z7197 u108 108),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4938,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u106 Z2181 106),Z5673,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z3036 121),(R (R Z6582 u95 95) u108 108),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z387,(R Z4361 u91 91),(R Z7383 u108 108),Z387⟩,⟨Z1447,(R Z5074 u86 86),Z1447,Z1447⟩,⟨Z2445,Z5845,Z2445,Z2445⟩,⟨Z3372,(R Z6774 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4674,(R Z7535 u95 95),(R (R Z647 u78 78) u109 109)⟩,⟨(R u106 Z1755 106),(R Z5232 u87 87),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2647,Z6129,Z2647,Z2647⟩,⟨Z3632,Z6906,Z3632,Z3632⟩⟩,⟨⟨(R Z757 u95 95),(R (R (R Z4818 u45 45) u78 78) u109 109),(R (R Z7789 u95 95) u108 108),(R Z757 u95 95)⟩,⟨Z1959,(R (R (R Z5423 u45 45) u91 91) u109 109),Z1959,Z1959⟩,⟨(R u117 Z2843 117),Z6342,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3861,(R Z7063 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4196 u87 87) u91 91),Z7244,(R u68 Z165 68)⟩,⟨(R u57 Z1248 57),Z4976,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,(R (R Z5717 u45 45) u109 109),Z2226,Z2226⟩,⟨(R (R Z3103 u108 108) u128 128),Z6646,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R Z462 u42 42),Z4420,Z7419,(R Z462 u42 42)⟩,⟨Z1505,(R (R (R Z5107 u45 45) u86 86) u109 109),Z1505,Z1505⟩,⟨(R u64 Z2462 64),Z5962,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3425,(R Z6797 u95 95),Z3425,Z3425⟩⟩,⟨⟨Z664,Z4732,(R (R Z7600 u95 95) u108 108),Z664⟩,⟨Z1814,(R Z5296 u87 87),Z1814,Z1814⟩,⟨(R u120 Z2698 120),Z6190,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3680,Z6933,Z3680,Z3680⟩⟩,⟨⟨(R u96 Z803 96),(R Z4854 u78 78),(R Z7844 u108 108),(R u96 Z803 96)⟩,⟨Z1982,(R (R (R Z5473 u45 45) u91 91) u109 109),Z1982,Z1982⟩,⟨(R u57 Z2928 57),(R Z6414 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3887,Z7097,Z3887,Z3887⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4032 u78 78),(R Z7141 u95 95),(R u1 Z16 1)⟩,⟨(R Z915 u86 86),(R Z4888 u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2028,(R (R Z5524 u45 45) u109 109),Z2028,Z2028⟩,⟨(R u57 Z2950 57),(R Z6514 u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z237,(R Z4254 u91 91),Z7301,Z237⟩,⟨Z1326,(R (R Z5033 u45 45) u109 109),Z1326,Z1326⟩,⟨Z2348,(R (R Z5794 u45 45) u109 109),Z2348,Z2348⟩,⟨(R Z3258 u128 128),(R Z6726 u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z541,Z4604,(R Z7457 u95 95),Z541⟩,⟨Z1569,(R (R (R Z5171 u45 45) u86 86) u109 109),Z1569,Z1569⟩,⟨(R (R Z2503 u108 108) u128 128),Z6034,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3505,(R Z6850 u95 95),Z3505,Z3505⟩⟩,⟨⟨Z713,(R (R Z4766 u78 78) u86 86),Z7730,Z713⟩,⟨(R u68 Z1863 68),Z5333,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),Z6254,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3763,Z6990,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4113,(R Z7179 u95 95),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R Z4918 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2078 u72 72),(R (R Z5564 u45 45) u109 109),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u57 Z3001 57),(R Z6550 u108 108),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z307,(R Z4316 u91 91),(R Z7353 u95 95),Z307⟩,⟨Z1367,Z5055,Z1367,Z1367⟩,⟨Z2411,(R (R Z5822 u45 45) u109 109),Z2411,Z2411⟩,⟨Z3323,Z6754,Z3323,Z3323⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4645 u45 45) u109 109),Z7490,(R u68 Z577 68)⟩,⟨Z1706,(R Z5206 u87 87),Z1706,Z1706⟩,⟨Z2583,Z6074,Z2583,Z2583⟩,⟨Z3582,Z6881,Z3582,Z3582⟩⟩,⟨⟨Z736,(R Z4798 u78 78),(R Z7760 u108 108),Z736⟩,⟨Z1937,(R (R Z5392 u45 45) u109 109),Z1937,Z1937⟩,⟨(R u117 Z2784 117),Z6310,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3808,Z7043,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4166 u86 86),Z7202,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1098 u24 24),Z4950,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z5682 u45 45) u109 109),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3052,(R Z6592 u95 95),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z415 65),Z4374,(R Z7390 u108 108),(R u65 Z415 65)⟩,⟨Z1471,(R (R (R Z5080 u45 45) u86 86) u109 109),Z1471,Z1471⟩,⟨(R Z2449 u109 109),Z5854,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3382,Z6780,Z3382,Z3382⟩⟩,⟨⟨(R Z651 u109 109),Z4688,(R Z7557 u108 108),(R Z651 u109 109)⟩,⟨Z1787,(R Z5251 u87 87),Z1787,Z1787⟩,⟨Z2662,Z6138,Z2662,Z2662⟩,⟨Z3639,Z6911,Z3639,Z3639⟩⟩,⟨⟨Z762,(R Z4824 u78 78),(R Z7803 u108 108),Z762⟩,⟨Z1965,(R Z5429 u91 91),Z1965,Z1965⟩,⟨(R u120 (R u88 Z2895 88) 120),Z6362,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩,⟨Z3874,Z7069,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z175,(R Z4206 u87 87),Z7250,Z175⟩,⟨(R u121 Z1279 121),Z4995,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,Z5722,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6662,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4490,Z7438,(R u106 Z476 106)⟩,⟨Z1509,(R Z5114 u86 86),Z1509,Z1509⟩,⟨(R u64 Z2466 64),Z5978,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3455,(R Z6809 u95 95),Z3455,Z3455⟩⟩,⟨⟨Z668,(R Z4737 u78 78),(R Z7623 u108 108),Z668⟩,⟨Z1818,(R Z5305 u87 87),Z1818,Z1818⟩,⟨(R Z2716 u84 84),Z6196,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3686,Z6940,Z3686,Z3686⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4868 u45 45) u78 78) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1998,(R (R (R Z5481 u45 45) u91 91) u109 109),Z1998,Z1998⟩,⟨(R u121 Z2932 121),Z6424,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z3914 u91 91),Z7104,(R Z3914 u91 91),(R Z3914 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4046 u78 78),Z7150,(R u65 Z21 65)⟩,⟨Z924,(R Z4895 u78 78),Z924,Z924⟩,⟨Z2052,Z5533,Z2052,Z2052⟩,⟨(R u121 Z2973 121),(R Z6533 u95 95),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z250,Z4265,Z7305,Z250⟩,⟨Z1336,Z5037,Z1336,Z1336⟩,⟨Z2368,Z5800,Z2368,Z2368⟩,⟨(R Z3263 u95 95),Z6733,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z546,(R (R Z4624 u45 45) u109 109),(R Z7463 u108 108),Z546⟩,⟨Z1573,(R Z5184 u86 86),Z1573,Z1573⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6042,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3534,(R Z6854 u95 95),Z3534,Z3534⟩⟩,⟨⟨Z717,(R (R (R (R Z4776 u45 45) u78 78) u87 87) u109 109),(R (R Z7736 u95 95) u108 108),Z717⟩,⟨(R u117 Z1900 117),Z5354,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),Z6266,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3780,(R Z7003 u95 95),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4124 u86 86) u87 87),Z7185,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4922 u87 87) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5571,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3011 57),Z6556,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z330 u72 72) u87 87),(R Z4336 u91 91),Z7359,(R (R Z330 u72 72) u87 87)⟩,⟨Z1418,(R (R Z5059 u86 86) u87 87),Z1418,Z1418⟩,⟨Z2421,(R (R Z5827 u45 45) u109 109),Z2421,Z2421⟩,⟨Z3339,Z6761,Z3339,Z3339⟩⟩,⟨⟨(R u68 Z589 68),Z4650,(R Z7496 u108 108),(R u68 Z589 68)⟩,⟨(R Z1738 u42 42),(R (R (R (R Z5214 u45 45) u87 87) u91 91) u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2607,Z6090,Z2607,Z2607⟩,⟨Z3589,Z6891,Z3589,Z3589⟩⟩,⟨⟨Z744,(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),Z7766,Z744⟩,⟨Z1948,Z5397,Z1948,Z1948⟩,⟨(R u53 Z2818 53),Z6318,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3833,Z7049,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4178 u86 86),(R Z7218 u95 95),(R u4 Z154 4)⟩,⟨(R Z1102 u24 24),(R (R (R Z4958 u45 45) u91 91) u109 109),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2189,Z5687,Z2189,Z2189⟩,⟨Z3072,(R Z6610 u108 108),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4392 u45 45) u109 109),(R Z7402 u95 95),(R u65 Z424 65)⟩,⟨Z1481,(R (R Z5088 u86 86) u91 91),Z1481,Z1481⟩,⟨(R Z2453 u109 109),Z5866,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3412,Z6786,Z3412,Z3412⟩⟩,⟨⟨Z656,Z4704,Z7582,Z656⟩,⟨Z1791,(R Z5266 u87 87),Z1791,Z1791⟩,⟨Z2670,Z6162,Z2670,Z2670⟩,⟨Z3645,Z6917,Z3645,Z3645⟩⟩,⟨⟨Z780,(R Z4842 u78 78),(R Z7818 u108 108),Z780⟩,⟨Z1970,(R Z5449 u91 91),Z1970,Z1970⟩,⟨(R u120 (R u88 Z2904 88) 120),Z6378,(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩,⟨Z3878,Z7076,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4224 u45 45) u87 87) u109 109),(R Z7259 u95 95),(R u65 Z202 65)⟩,⟨Z1299,Z5001,Z1299,Z1299⟩,⟨(R Z2237 u108 108),(R (R Z5727 u45 45) u109 109),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3158,(R Z6678 u108 108),Z3158,Z3158⟩⟩,⟨⟨Z506,Z4509,Z7442,Z506⟩,⟨Z1519,(R Z5139 u86 86),Z1519,Z1519⟩,⟨(R u64 Z2470 64),Z5992,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3470,(R Z6830 u95 95),Z3470,Z3470⟩⟩,⟨⟨Z672,(R Z4748 u78 78),Z7693,Z672⟩,⟨(R u4 Z1828 4),(R Z5312 u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),Z6206,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3692,Z6944,Z3692,Z3692⟩⟩,⟨⟨(R u65 Z854 65),(R Z4874 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2008,(R (R (R Z5486 u45 45) u91 91) u109 109),Z2008,Z2008⟩,⟨(R u121 Z2936 121),Z6434,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R (R Z3978 u78 78) u86 86),(R Z7123 u108 108),(R (R Z3978 u78 78) u86 86),(R (R Z3978 u78 78) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4068,(R Z7164 u108 108),(R u65 Z26 65)⟩,⟨Z940,(R Z4902 u78 78),Z940,Z940⟩,⟨(R u120 Z2059 120),Z5540,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2977 121),Z6538,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z281,Z4288,(R Z7323 u95 95),Z281⟩,⟨Z1340,Z5042,Z1340,Z1340⟩,⟨(R u106 Z2391 106),Z5809,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u64 Z3276 64),Z6738,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4629 u45 45) u109 109),(R Z7474 u108 108),(R u4 Z555 4)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5191 u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6052,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3543,(R Z6864 u108 108),Z3543,Z3543⟩⟩,⟨⟨Z721,(R (R Z4784 u78 78) u91 91),(R Z7743 u108 108),Z721⟩,⟨(R u117 Z1913 117),Z5364,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),Z6280,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3787,Z7019,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4132 u86 86) u91 91),Z7192,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4934 u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2169 106),Z5586,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3015 57),Z6562,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4344 u91 91),(R (R Z7365 u95 95) u108 108),(R u4 Z341 4)⟩,⟨(R u96 Z1433 96),(R (R Z5070 u86 86) u87 87),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2435,(R (R Z5835 u45 45) u109 109),Z2435,Z2435⟩,⟨Z3353,Z6768,Z3353,Z3353⟩⟩,⟨⟨Z602,Z4664,Z7518,Z602⟩,⟨(R u106 Z1746 106),(R (R Z5221 u87 87) u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2634,Z6110,Z2634,Z2634⟩,⟨Z3595,Z6898,Z3595,Z3595⟩⟩,⟨⟨Z753,(R (R Z4811 u78 78) u91 91),(R Z7783 u95 95),Z753⟩,⟨Z1952,Z5411,Z1952,Z1952⟩,⟨(R u53 Z2822 53),Z6334,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3841,Z7057,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4186 u86 86),Z7223,(R u4 Z158 4)⟩,⟨Z1155,(R Z4964 u91 91),Z1155,Z1155⟩,⟨Z2198,Z5701,Z2198,Z2198⟩,⟨(R (R Z3099 u108 108) u128 128),Z6630,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4404,Z7413,(R u65 Z431 65)⟩,⟨(R Z1497 u95 95),(R (R Z5099 u86 86) u91 91),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u64 Z2457 64),Z5914,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3418,Z6790,Z3418,Z3418⟩⟩,⟨⟨Z660,Z4722,Z7595,Z660⟩,⟨Z1802,(R (R (R Z5287 u45 45) u87 87) u109 109),Z1802,Z1802⟩,⟨(R Z2692 u56 56),Z6176,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3671,Z6926,Z3671,Z3671⟩⟩,⟨⟨(R Z784 u32 32),(R Z4847 u78 78),(R Z7834 u108 108),(R Z784 u32 32)⟩,⟨Z1974,(R Z5455 u91 91),Z1974,Z1974⟩,⟨(R u57 Z2918 57),Z6406,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3882,Z7080,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4232 u87 87),(R Z7263 u95 95),(R u65 Z212 65)⟩,⟨Z1310,Z5010,Z1310,Z1310⟩,⟨Z2241,Z5732,Z2241,Z2241⟩,⟨(R Z3205 u128 128),Z6694,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z515,Z4528,Z7447,Z515⟩,⟨Z1533,(R (R (R Z5157 u45 45) u86 86) u109 109),Z1533,Z1533⟩,⟨(R u64 Z2474 64),Z6002,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3475,Z6836,Z3475,Z3475⟩⟩,⟨⟨Z705,(R (R (R Z4753 u78 78) u86 86) u91 91),(R (R Z7700 u95 95) u108 108),Z705⟩,⟨(R u4 Z1836 4),(R (R (R Z5319 u45 45) u91 91) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z6222,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3725,(R Z6962 u95 95),Z3725,Z3725⟩⟩,⟨⟨Z877,(R (R (R Z4878 u45 45) u78 78) u109 109),Z877,Z877⟩,⟨Z2014,(R Z5493 u91 91),Z2014,Z2014⟩,⟨(R u121 Z2940 121),Z6496,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R Z4001 u78 78),(R Z7128 u95 95),(R Z4001 u78 78),(R Z4001 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4024 u78 78),(R Z7138 u95 95),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4884 u78 78),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2025,(R Z5506 u91 91),Z2025,Z2025⟩,⟨(R u121 Z2945 121),Z6508,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z225,(R Z4249 u87 87),Z7296,Z225⟩,⟨Z1319,Z5028,Z1319,Z1319⟩,⟨(R Z2266 u42 42),(R (R Z5790 u45 45) u109 109),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3211,Z6721,Z3211,Z3211⟩⟩,⟨⟨Z526,(R (R Z4592 u45 45) u109 109),(R Z7454 u95 95),Z526⟩,⟨Z1566,(R (R (R Z5167 u45 45) u86 86) u109 109),Z1566,Z1566⟩,⟨Z2495,Z6016,Z2495,Z2495⟩,⟨Z3498,Z6844,Z3498,Z3498⟩⟩,⟨⟨Z710,(R (R Z4761 u78 78) u86 86),(R Z7723 u108 108),Z710⟩,⟨(R u68 Z1854 68),Z5328,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2743 117),Z6242,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3732,(R Z6987 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4096,Z7175,(R u65 Z31 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4912 u86 86),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u120 Z2068 120),(R (R Z5560 u45 45) u109 109),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6546,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z302,Z4305,(R Z7348 u108 108),Z302⟩,⟨Z1358,Z5049,Z1358,Z1358⟩,⟨Z2408,(R (R Z5818 u45 45) u109 109),Z2408,Z2408⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z6745,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4641 u45 45) u109 109),(R Z7481 u108 108),(R u4 Z564 4)⟩,⟨(R u65 Z1698 65),(R Z5199 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6064,Z2576,Z2576⟩,⟨Z3575,(R Z6876 u108 108),Z3575,Z3575⟩⟩,⟨⟨Z732,(R Z4794 u78 78),Z7755,Z732⟩,⟨Z1931,Z5385,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6298,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3801,Z7039,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4158 u45 45) u86 86) u109 109),Z7198,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,Z4945,Z1082,Z1082⟩,⟨(R u106 Z2182 106),Z5675,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z3037 121),(R Z6586 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4364 u91 91),Z7384,(R u1 Z389 1)⟩,⟨Z1450,(R Z5076 u86 86),Z1450,Z1450⟩,⟨Z2446,Z5846,Z2446,Z2446⟩,⟨Z3373,Z6775,Z3373,Z3373⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4676,(R Z7536 u95 95),(R (R Z648 u78 78) u109 109)⟩,⟨Z1761,(R Z5233 u87 87),Z1761,Z1761⟩,⟨Z2649,Z6130,Z2649,Z2649⟩,⟨Z3633,Z6907,Z3633,Z3633⟩⟩,⟨⟨Z758,(R Z4819 u78 78),(R Z7792 u95 95),Z758⟩,⟨Z1961,(R Z5424 u91 91),Z1961,Z1961⟩,⟨(R u117 Z2846 117),Z6350,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3866,Z7064,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4198 u87 87),Z7245,(R u68 Z167 68)⟩,⟨(R u121 Z1268 121),Z4977,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2228,Z5718,Z2228,Z2228⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z6654 u108 108),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R Z464 u42 42),Z4477,Z7421,(R Z464 u42 42)⟩,⟨Z1506,(R Z5108 u86 86),Z1506,Z1506⟩,⟨Z2463,Z5966,Z2463,Z2463⟩,⟨Z3427,Z6798,Z3427,Z3427⟩⟩,⟨⟨Z665,(R (R Z4734 u78 78) u87 87),(R Z7601 u95 95),Z665⟩,⟨Z1815,(R Z5297 u87 87),Z1815,Z1815⟩,⟨(R u120 Z2703 120),Z6192,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3682,Z6935,Z3682,Z3682⟩⟩,⟨⟨(R (R Z806 u72 72) u78 78),(R Z4856 u78 78),(R Z7846 u108 108),(R (R Z806 u72 72) u78 78)⟩,⟨Z1984,(R Z5474 u91 91),Z1984,Z1984⟩,⟨(R u57 Z2929 57),(R Z6416 u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3889,(R Z7098 u95 95),Z3889,Z3889⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4037 u78 78),(R Z7142 u95 95),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u86 86),(R Z4891 u78 78),(R (R Z916 u84 84) u86 86),(R (R Z916 u84 84) u86 86)⟩,⟨Z2029,Z5525,Z2029,Z2029⟩,⟨(R u57 Z2951 57),Z6518,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z242,(R Z4256 u91 91),(R Z7302 u108 108),Z242⟩,⟨Z1328,(R (R Z5034 u45 45) u109 109),Z1328,Z1328⟩,⟨Z2362,(R (R Z5795 u45 45) u109 109),Z2362,Z2362⟩,⟨(R (R Z3259 u95 95) u128 128),Z6727,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4612,(R Z7458 u95 95),(R Z543 u91 91)⟩,⟨Z1570,(R Z5176 u86 86),Z1570,Z1570⟩,⟨(R Z2504 u128 128),Z6036,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3527,(R (R Z6851 u95 95) u108 108),Z3527,Z3527⟩⟩,⟨⟨Z714,(R (R Z4767 u78 78) u86 86),(R Z7733 u95 95),Z714⟩,⟨(R Z1865 u108 108),Z5337,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u117 Z2748 117),Z6256,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3775,(R Z6992 u95 95),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4116,Z7182,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R Z4919 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2083,(R (R Z5565 u45 45) u109 109),Z2083,Z2083⟩,⟨(R u57 Z3002 57),(R Z6552 u108 108),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z322,(R Z4321 u91 91),Z7356,Z322⟩,⟨Z1394,Z5056,Z1394,Z1394⟩,⟨Z2418,(R (R Z5823 u45 45) u109 109),Z2418,Z2418⟩,⟨Z3327,(R Z6755 u95 95),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4646 u45 45) u109 109),Z7491,(R u68 Z580 68)⟩,⟨Z1712,(R Z5207 u87 87),Z1712,Z1712⟩,⟨Z2585,Z6078,Z2585,Z2585⟩,⟨Z3583,Z6884,Z3583,Z3583⟩⟩,⟨⟨Z738,(R (R Z4799 u78 78) u91 91),(R Z7761 u108 108),Z738⟩,⟨Z1939,(R (R Z5394 u45 45) u109 109),Z1939,Z1939⟩,⟨(R u117 Z2785 117),Z6312,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3809,(R Z7044 u95 95),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4170 u86 86),Z7205,(R u4 Z144 4)⟩,⟨(R Z1099 u24 24),Z4951,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z5684 u45 45) u109 109),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u64 Z3069 64),(R Z6594 u95 95),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4380,Z7392,(R u65 Z418 65)⟩,⟨Z1472,(R Z5081 u86 86),Z1472,Z1472⟩,⟨(R Z2450 u109 109),Z5856,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3384,Z6782,Z3384,Z3384⟩⟩,⟨⟨Z653,Z4689,Z7562,Z653⟩,⟨Z1788,(R Z5255 u87 87),Z1788,Z1788⟩,⟨Z2665,Z6142,Z2665,Z2665⟩,⟨Z3641,(R Z6912 u108 108),Z3641,Z3641⟩⟩,⟨⟨Z771,(R Z4825 u78 78),Z7806,Z771⟩,⟨Z1966,(R Z5430 u91 91),Z1966,Z1966⟩,⟨(R u120 Z2897 120),(R Z6366 u95 95),(R u120 Z2897 120),(R u120 Z2897 120)⟩,⟨Z3875,Z7071,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4220 u87 87),(R Z7252 u108 108),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),Z4996,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,Z5723,Z2234,Z2234⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6664,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4494,(R Z7439 u108 108),(R u106 Z482 106)⟩,⟨Z1510,(R (R (R Z5130 u45 45) u86 86) u109 109),Z1510,Z1510⟩,⟨Z2467,Z5986,Z2467,Z2467⟩,⟨Z3456,(R Z6813 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z669,(R Z4742 u78 78),(R Z7625 u108 108),Z669⟩,⟨(R u4 Z1822 4),(R Z5306 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),(R Z6198 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3689,(R Z6941 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z845 65),(R Z4869 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2003,(R (R (R Z5482 u45 45) u91 91) u109 109),Z2003,Z2003⟩,⟨(R u121 Z2933 121),Z6426,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3930,Z7118,Z3930,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4048 u78 78),(R Z7158 u108 108),(R u65 Z22 65)⟩,⟨Z926,(R Z4896 u78 78),Z926,Z926⟩,⟨(R Z2055 u56 56),(R (R Z5534 u45 45) u109 109),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2974 121),(R Z6534 u95 95),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R Z275 u72 72) u78 78) u86 86),Z4266,Z7307,(R (R (R Z275 u72 72) u78 78) u86 86)⟩,⟨Z1337,Z5039,Z1337,Z1337⟩,⟨(R u106 Z2385 106),Z5801,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u64 Z3265 64),Z6734,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4625 u45 45) u109 109),Z7468,(R u4 Z548 4)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5185 u86 86),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6044,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3538,(R Z6858 u108 108),Z3538,Z3538⟩⟩,⟨⟨Z718,(R (R Z4777 u78 78) u87 87),(R Z7737 u95 95),Z718⟩,⟨(R u117 Z1903 117),(R (R Z5355 u45 45) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),Z6270,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3783,(R (R Z7004 u95 95) u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4126 u86 86),Z7186,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R Z4923 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2123 121),Z5576,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),Z6557,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z332 u72 72) u87 87),(R (R (R Z4337 u45 45) u91 91) u109 109),(R Z7362 u95 95),(R (R Z332 u72 72) u87 87)⟩,⟨(R Z1419 u32 32),(R (R Z5064 u86 86) u87 87),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2432,(R (R Z5829 u45 45) u109 109),Z2432,Z2432⟩,⟨Z3341,Z6762,Z3341,Z3341⟩⟩,⟨⟨(R Z595 u108 108),Z4652,Z7498,(R Z595 u108 108)⟩,⟨Z1739,(R (R Z5215 u87 87) u91 91),Z1739,Z1739⟩,⟨Z2608,Z6092,Z2608,Z2608⟩,⟨Z3591,(R Z6892 u95 95),Z3591,Z3591⟩⟩,⟨⟨Z746,(R (R Z4806 u78 78) u91 91),(R Z7778 u95 95),Z746⟩,⟨Z1949,Z5401,Z1949,Z1949⟩,⟨(R u53 Z2819 53),Z6322,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3835,Z7051,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4180 u86 86),Z7219,(R u4 Z155 4)⟩,⟨Z1146,(R Z4959 u91 91),Z1146,Z1146⟩,⟨Z2193,Z5692,Z2193,Z2193⟩,⟨Z3076,Z6614,Z3076,Z3076⟩⟩,⟨⟨(R u65 Z427 65),Z4398,(R Z7406 u108 108),(R u65 Z427 65)⟩,⟨Z1490,(R (R Z5093 u86 86) u91 91),Z1490,Z1490⟩,⟨Z2454,Z5867,Z2454,Z2454⟩,⟨Z3413,Z6787,Z3413,Z3413⟩⟩,⟨⟨Z657,Z4706,Z7584,Z657⟩,⟨Z1793,(R (R (R Z5277 u45 45) u87 87) u109 109),Z1793,Z1793⟩,⟨Z2675,Z6170,Z2675,Z2675⟩,⟨Z3647,Z6921,Z3647,Z3647⟩⟩,⟨⟨(R Z781 u32 32),(R Z4843 u78 78),(R Z7825 u108 108),(R Z781 u32 32)⟩,⟨Z1971,(R Z5451 u91 91),Z1971,Z1971⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z6382 u108 108),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩,⟨Z3879,(R Z7077 u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4226 u87 87),(R (R Z7260 u95 95) u108 108),(R u65 Z206 65)⟩,⟨Z1300,Z5003,Z1300,Z1300⟩,⟨(R Z2238 u108 108),(R (R Z5729 u45 45) u109 109),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 Z3171 64),(R Z6680 u108 108),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z509,Z4520,(R Z7444 u95 95),Z509⟩,⟨Z1520,(R (R (R Z5140 u45 45) u86 86) u109 109),Z1520,Z1520⟩,⟨(R u64 Z2471 64),(R Z5993 u95 95),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3471,Z6831,Z3471,Z3471⟩⟩,⟨⟨Z675,(R Z4749 u78 78),Z7694,Z675⟩,⟨(R u4 Z1831 4),(R Z5313 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),Z6210,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3696,(R Z6950 u95 95),Z3696,Z3696⟩⟩,⟨⟨Z859,(R Z4875 u78 78),Z859,Z859⟩,⟨Z2009,(R (R (R Z5487 u45 45) u91 91) u109 109),Z2009,Z2009⟩,⟨(R u121 Z2937 121),Z6442,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R (R Z3982 u78 78) u87 87),Z7124,(R (R Z3982 u78 78) u87 87),(R (R Z3982 u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4073,(R Z7165 u108 108),(R u65 Z27 65)⟩,⟨Z941,(R Z4903 u78 78),Z941,Z941⟩,⟨Z2061,(R (R Z5551 u45 45) u109 109),Z2061,Z2061⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6541,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z289,Z4290,(R Z7327 u108 108),Z289⟩,⟨Z1346,Z5044,Z1346,Z1346⟩,⟨(R (R Z2398 u78 78) u109 109),Z5814,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R u64 (R Z3285 u56 56) 64),(R Z6739 u95 95),(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4632 u45 45) u109 109),Z7475,(R u4 Z557 4)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5192 u86 86),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6058,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3563,(R Z6869 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z722,(R Z4785 u78 78),(R Z7749 u108 108),Z722⟩,⟨(R Z1919 u109 109),(R (R Z5365 u45 45) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2760 53),Z6282,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3789,(R Z7028 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4134 u86 86),(R Z7193 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4935 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2171 106),(R (R Z5655 u45 45) u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3026 121),(R Z6570 u95 95),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4346 u91 91),(R Z7366 u95 95),(R u4 Z345 4)⟩,⟨Z1436,(R (R Z5071 u86 86) u87 87),Z1436,Z1436⟩,⟨Z2436,(R (R Z5836 u45 45) u109 109),Z2436,Z2436⟩,⟨Z3355,Z6769,Z3355,Z3355⟩⟩,⟨⟨Z637,Z4666,(R Z7522 u95 95),Z637⟩,⟨(R u106 Z1749 106),(R (R (R Z5227 u45 45) u87 87) u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2635,Z6114,Z2635,Z2635⟩,⟨Z3596,Z6901,Z3596,Z3596⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4812 u78 78) u91 91),(R Z7784 u95 95),(R Z754 u95 95)⟩,⟨Z1954,Z5415,Z1954,Z1954⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6336,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3854,Z7058,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4188 u86 86),Z7238,(R u68 Z159 68)⟩,⟨Z1235,(R Z4965 u91 91),Z1235,Z1235⟩,⟨Z2204,Z5705,Z2204,Z2204⟩,⟨(R Z3100 u128 128),(R Z6634 u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z436,Z4412,(R Z7414 u95 95),Z436⟩,⟨Z1498,(R (R Z5100 u86 86) u91 91),Z1498,Z1498⟩,⟨Z2459,Z5927,Z2459,Z2459⟩,⟨Z3420,Z6791,Z3420,Z3420⟩⟩,⟨⟨Z661,Z4724,(R Z7597 u95 95),Z661⟩,⟨Z1805,(R (R (R Z5289 u45 45) u87 87) u109 109),Z1805,Z1805⟩,⟨(R u120 Z2693 120),Z6178,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3672,(R Z6927 u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u96 Z790 96),(R Z4848 u78 78),(R Z7835 u108 108),(R u96 Z790 96)⟩,⟨Z1975,(R (R (R Z5456 u45 45) u91 91) u109 109),Z1975,Z1975⟩,⟨(R u57 Z2920 57),Z6409,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3883,Z7082,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4236 u87 87),(R Z7278 u108 108),(R u65 Z213 65)⟩,⟨Z1311,Z5011,Z1311,Z1311⟩,⟨Z2248,Z5733,Z2248,Z2248⟩,⟨(R Z3206 u128 128),Z6702,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z517,Z4548,(R Z7448 u108 108),Z517⟩,⟨(R u96 Z1539 96),(R Z5158 u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2476,Z6006,Z2476,Z2476⟩,⟨Z3488,Z6837,Z3488,Z3488⟩⟩,⟨⟨Z706,(R (R Z4754 u78 78) u86 86),(R Z7701 u95 95),Z706⟩,⟨(R u4 Z1837 4),(R Z5320 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2739 117),Z6226,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3726,Z6964,Z3726,Z3726⟩⟩,⟨⟨Z882,(R (R (R Z4880 u45 45) u78 78) u109 109),Z882,Z882⟩,⟨Z2016,(R Z5496 u91 91),Z2016,Z2016⟩,⟨(R u121 Z2941 121),(R Z6498 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R Z4008 u78 78),(R Z7132 u108 108),(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32510 ok32510)
