import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s30129 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3342673) (lf 90119) (lf 90119)) (node (lf 3825541157) (lf 1080983764853276750) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 6051198666989325418510) (lf 14698504331) (lf 14698504331)) (node (lf 109412288176133264657432618) (lf 8560172052492199690288) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 1080961228892078224) (lf 1022439170599796748) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698569875) (lf 7305766415188206534670) (lf 14698569875) (lf 14698569875)) (lf 958563)) (node (node (lf 14161240211) (lf 14630838362) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 1022431474957811738) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 990874387567869974) (lf 122610245001371) (lf 122610245001371)) (lf 13872496543863466164280)) (node (node (lf 4228128791) (lf 8486466143189543338036) (lf 4228128791) (lf 4228128791)) (node (lf 13624713411) (lf 120952923586620) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 936838887815544864) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195173))) (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 368683) (lf 139652204838996) (lf 368683) (lf 368683)) (node (lf 114912724033677) (lf 8559964868217642598414) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 1044957166320730172) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787531) (lf 98965106835508) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550824099) (lf 882783600545136654) (lf 12550824099) (lf 12550824099)) (node (lf 14832804037) (lf 8559964871516177481748) (lf 14832804037) (lf 14832804037)) (lf 2023651)) (node (node (lf 5838921751) (lf 16107217008) (lf 5838921751) (lf 5838921751)) (node (lf 12416622745) (lf 124809334456352) (lf 12416622745) (lf 12416622745)) (node (lf 14832853197) (lf 828744798835245078) (lf 14832853197) (lf 14832853197)) (lf 8523604031)) (node (node (lf 10551960982613844475918) (lf 139650057355316) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 125908377215173) (lf 1044959921408114758) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394278) (lf 108856349261856) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375413))) (node (node (node (lf 188423) (lf 3228009) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651620) (lf 126459138850916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364581849158054887438) (lf 78069352366094) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 8523751535)) (node (node (lf 1187857) (lf 1144014369970962486) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 124804502355988) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967038151) (lf 8560081965106489327636) (lf 14967038151) (lf 14967038151)) (lf 16712114405)) (node (node (lf 12416393367) (lf 102266124582956) (lf 12416393367) (lf 12416393367)) (node (lf 1126004372998078618) (lf 1044959919126413348) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967070935) (lf 8117423158830949711894) (lf 14967070935) (lf 14967070935)) (lf 3416479)) (node (node (lf 88255274414894044227608580) (lf 112162668904506) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 963880284776317062) (lf 7231790286609372577804) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500738633) (lf 936857579513495584) (lf 66527500738633) (lf 66527500738633)) (lf 3440955))) (node (node (node (lf 1384583) (lf 3391859) (lf 1384583) (lf 1384583)) (node (lf 11142328850567661961254) (lf 16845135932) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 16174948553) (lf 8560036925811680657422) (lf 16174948553) (lf 16174948553)) (lf 62129454063665)) (node (node (lf 14027202705) (lf 131950455947342) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 124804636573718) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745049) (lf 7010456384819777716246) (lf 1745049) (lf 1745049)) (lf 7986798647)) (node (node (lf 981886983751221386) (lf 9371981911925203976236) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1040447) (lf 1130517867491098672) (lf 1040447) (lf 1040447)) (node (lf 1892579) (lf 936833390257373210) (lf 1892579) (lf 1892579)) (lf 3227925)) (node (node (lf 6912663591) (lf 7896161338824648720460) (lf 6912663591) (lf 6912663591)) (node (lf 14027399365) (lf 999876089398689804) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899561) (lf 8117396144929766834212) (lf 136904835899561) (lf 136904835899561)) (lf 3342663)))) (node (node (node (node (lf 286739) (lf 3490133) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 1117018059967332430) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 5682272792713718054926) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 8560289146082511536176) (lf 1941707) (lf 1941707))) (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (node (lf 3959873587) (lf 1022399588314824718) (lf 3959873587) (lf 3959873587)) (node (lf 64327672045637) (lf 8560145012202737745934) (lf 64327672045637) (lf 64327672045637)) (lf 974899)) (node (node (lf 10182836929063844724740) (lf 15301910628) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136309) (lf 124805575901216) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224362949183415074970) (lf 738672806287671318) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 16712114409)) (node (node (lf 6375858209) (lf 119858847760436) (lf 6375858209) (lf 6375858209)) (node (lf 14161633475) (lf 127558583386172) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 936839987327189024) (lf 1892455) (lf 1892455)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 125358687682646) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132676) (lf 6789095451536813932558) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693645) (lf 7674737355146901635140) (lf 7315693645) (lf 7315693645))) (node (node (lf 11611021453) (lf 1035926879268028468) (lf 11611021453) (lf 11611021453)) (node (lf 33538930286629) (lf 999877189246369806) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443416725) (lf 81367887249428) (lf 16443416725) (lf 16443416725)) (lf 2056403)) (node (node (lf 963853893275631750) (lf 16644087928) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622809) (lf 1022408385884373028) (lf 16711622809) (lf 16711622809)) (node (lf 14832804045) (lf 8191183113528157863958) (lf 14832804045) (lf 14832804045)) (lf 140203773386943)) (node (node (lf 2617548835) (lf 12214452278) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 1022439175968505948) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 127550328635424) (lf 1908841) (lf 1908841)) (lf 3359031))) (node (node (node (lf 1237127) (lf 3391851) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 136354743648356) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 936826793187606542) (lf 1712209) (lf 1712209)) (lf 7449927759)) (node (node (lf 5435957263) (lf 12483354682) (lf 5435957263) (lf 5435957263)) (node (lf 1098979476296319124) (lf 1022431474555158548) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14430036119) (lf 936830091722719252) (lf 14430036119) (lf 14430036119)) (lf 16443547829)) (node (node (lf 1515673) (lf 116559775957036) (lf 1515673) (lf 1515673)) (node (lf 33539064504365) (lf 1022421580158320678) (lf 33539064504365) (lf 33539064504365)) (node (lf 139652943790294) (lf 7674728322658879438870) (lf 139652943790294) (lf 139652943790294)) (lf 3178761)) (node (node (lf 125906229436579) (lf 8855401027962940342330) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575395639430) (lf 7674521151578461880332) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751456828358694338600) (lf 999913472794427424) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309885))) (node (node (node (lf 1384581) (lf 3539315) (lf 1384581) (lf 1384581)) (node (lf 11142328850567259275278) (lf 1022398488668962828) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 5839167571) (lf 828740400788733966) (lf 5839167571) (lf 5839167571)) (lf 132507191877809)) (node (node (lf 1812111379) (lf 1105998) (lf 1812111379) (lf 1812111379)) (node (lf 135802505339063) (lf 1022431474689376278) (lf 135802505339063) (lf 135802505339063)) (node (lf 2039961) (lf 8117261029244364079126) (lf 2039961) (lf 2039961)) (lf 16712130775)) (node (node (lf 14832279693) (lf 139649520484396) (lf 14832279693) (lf 14832279693)) (node (lf 140200551866551) (lf 101161714024504) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731139018789) (lf 6789149501329412243482) (lf 57731139018789) (lf 57731139018789)) (lf 3162391)) (node (node (lf 127005875298467) (lf 8486466156383682871372) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638077641) (lf 7674638245168773726220) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063144) (lf 1044925280483246116) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 16643981390) (lf 15637749927) (lf 15637749927)) (node (lf 100344827885064449117683724) (lf 6789077437138304417806) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958091) (lf 1044936275599523896) (lf 1958091) (lf 1958091))) (node (node (lf 13624369291) (lf 3342721) (lf 13624369291) (lf 13624369291)) (node (lf 3959840787) (lf 1022407284896333838) (lf 3959840787) (lf 3959840787)) (node (lf 12544308438262509879316) (lf 8191291195521168441358) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 679987)) (node (node (lf 12147925139) (lf 1144039658738401380) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 6644269088) (lf 12416639157) (lf 12416639157)) (node (lf 1567303803656110156) (lf 7010510428015306260502) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 2056315)) (node (node (lf 4228079631) (lf 125356405981236) (lf 4228079631) (lf 4228079631)) (node (lf 55531042054213) (lf 1044959920871243838) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563297027211302) (lf 1044931877552914464) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440941))) (node (node (node (lf 303109) (lf 3457381) (lf 303109) (lf 303109)) (node (lf 837764100167843978) (lf 139652339056726) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854107422429315212) (lf 7305604285601620901902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177933) (lf 8560226106682844512324) (lf 16175177933) (lf 16175177933))) (node (node (lf 1171471) (lf 1144013270325116980) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 1022399588717477908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 47834326425623) (lf 1044916484389994516) (lf 47834326425623) (lf 47834326425623)) (lf 9224480056518695862450)) (node (node (lf 1253401) (lf 17046683653) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 90166597746724) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376087639) (lf 891795194289553430) (lf 6376087639) (lf 6376087639)) (lf 1148555359906676926)) (node (node (lf 11476983971) (lf 8486529194683838267446) (lf 11476983971) (lf 11476983971)) (node (lf 47834057990211) (lf 639588115048153100) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731273498665) (lf 990896377800671264) (lf 57731273498665) (lf 57731273498665)) (lf 3506487))) (node (node (node (lf 598033) (lf 3539307) (lf 598033) (lf 598033)) (node (lf 1062946280693907620) (lf 9372026979807314968678) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396576851988690042896) (lf 6125057700878335901710) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 909391)) (node (node (lf 3288604689) (lf 1117004866834595916) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 1022401787874983958) (lf 1499191) (lf 1499191)) (node (lf 14430150857) (lf 8560181044298291658772) (lf 14430150857) (lf 14430150857)) (lf 8523817079)) (node (node (lf 6107127819) (lf 117659287601196) (lf 6107127819) (lf 6107127819)) (node (lf 4228341815) (lf 1022431475763118118) (lf 4228341815) (lf 4228341815)) (node (lf 1810641) (lf 8560289131788860375062) (lf 1810641) (lf 1810641)) (lf 3293449)) (node (node (lf 125906229502117) (lf 126456320278586) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 738667307118886924) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803303) (lf 1044957166320730144) (lf 136905372803303) (lf 136905372803303)) (lf 3195205))) (node (node (node (lf 1646737) (lf 3424633) (lf 1646737) (lf 1646737)) (node (lf 11216124826914660876304) (lf 1022408384273760268) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430150867) (lf 8191183109130111352846) (lf 14430150867) (lf 14430150867)) (lf 132506789224625)) (node (node (lf 10134659219) (lf 14228185172) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 1044959918186889238) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 747680004065984534) (lf 52232909840411) (lf 52232909840411)) (lf 17114783927)) (node (node (lf 14765211788) (lf 102266661453876) (lf 14765211788) (lf 14765211788)) (node (lf 12752191664) (lf 1022431476971077688) (lf 12752191664) (lf 12752191664)) (node (lf 130307766132933) (lf 999883785980313626) (lf 130307766132933) (lf 130307766132933)) (lf 3522847)) (node (node (lf 1035927981128999046) (lf 126457528238156) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6107537483) (lf 7674674273965792755724) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052578913616040) (lf 8560172045895129923620) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440975)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 125358553464916) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082829) (lf 7305586271203111387150) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056395) (lf 7674737348549831868472) (lf 2056395) (lf 2056395))) (node (node (lf 9887797105876965343236) (lf 11543814188) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12148170899) (lf 78071969841166) (lf 12148170899) (lf 12148170899)) (node (lf 14295916741) (lf 675621310113693716) (lf 14295916741) (lf 14295916741)) (lf 2007267)) (node (node (lf 14295670933) (lf 15436144742) (lf 14295670933) (lf 14295670933)) (node (lf 12416639129) (lf 138001460477984) (lf 12416639129) (lf 12416639129)) (node (lf 14832853197) (lf 7010555464011580047382) (lf 14832853197) (lf 14832853197)) (lf 2089211)) (node (node (lf 6375530511) (lf 9150666023434607001652) (lf 6375530511) (lf 6375530511)) (node (lf 97926681115941660810297348) (lf 1022439174357893188) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 999900278654697504) (lf 128108608413863) (lf 128108608413863)) (lf 3522863))) (node (node (node (lf 1351813) (lf 3424615) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 136354072559706) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 738668406630514702) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906480301) (lf 8560280156475442823248) (lf 15906480301) (lf 15906480301))) (node (node (lf 79174434898054) (lf 1080963975187660854) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973740181) (lf 1022408384810631188) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038389123694614) (lf 7674584206371291693076) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8121131061)) (node (node (lf 2214797333) (lf 98967589650476) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124557991190806554) (lf 1022425978070679588) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364418639) (lf 1044917583901851670) (lf 69825364418639) (lf 69825364418639)) (lf 25770836080)) (node (node (lf 55528894308389) (lf 9372026953419035902006) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821732469624815622) (lf 8117206980551277395980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755017) (lf 936856480001851424) (lf 66527500755017) (lf 66527500755017)) (lf 3277113))) (node (node (node (lf 79791760605869320014184452) (lf 3441009) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062946280693858444) (lf 136355548954736) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178579145) (lf 8560027918612425900046) (lf 132505178579145) (lf 132505178579145)) (lf 1974385)) (node (node (lf 11879456911) (lf 117656804573262) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 1022413882503069718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2040023) (lf 6125012669280108625942) (lf 2040023) (lf 2040023)) (lf 8523800679)) (node (node (lf 12550627467) (lf 8855464070661142249516) (lf 12550627467) (lf 12550627467)) (node (lf 8523341883) (lf 96763667513392) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 84666422132762) (lf 843875) (lf 843875)) (lf 3260685)) (node (node (lf 8412526040113556504708) (lf 139650460008506) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 882782497342226444) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803301) (lf 7674593222366639472676) (lf 136905372803301) (lf 136905372803301)) (lf 3162439))) (node (node (node (lf 7379454317793767374980) (lf 3219847) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686381) (lf 1022424876948422668) (lf 16174686381) (lf 16174686381)) (node (lf 14698602707) (lf 990869989521588238) (lf 14698602707) (lf 14698602707)) (lf 1085498367919390896)) (node (node (lf 10403111059) (lf 14362386518) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 84669039607834) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825607806998102042) (lf 855766396733489174) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 9372063017957162926262)) (node (node (lf 2214813711) (lf 1035926877187457076) (lf 2214813711) (lf 2214813711)) (node (lf 1507504) (lf 107758783856700) (lf 1507504) (lf 1507504)) (node (lf 128108474179749) (lf 8560289133987883630618) (lf 128108474179749) (lf 128108474179749)) (lf 3277089)) (node (node (lf 3288670247) (lf 14227767374) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 8560172032700990390284) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 7674701309857208188966) (lf 909355) (lf 909355)) (lf 3178833))))) (node (node (node (node (node (lf 155655) (lf 3375445) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 14630469710) (lf 7046766629) (lf 7046766629)) (node (lf 981896882577490058) (lf 6789068429939049660430) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958125) (lf 8117504237917893689392) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 1044959917515800588) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 7674701296663068655630) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 958547)) (node (node (lf 7748434236364146507923) (lf 1035953267681312868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 1022439171539320858) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 999881586956828694) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16712130793)) (node (node (lf 6375612439) (lf 8855401024664405458996) (lf 6375612439) (lf 6375612439)) (node (lf 14161584323) (lf 122052435230780) (lf 14161584323) (lf 14161584323)) (node (lf 8707908163813707907236) (lf 828753594659684384) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260709))) (node (node (node (lf 1335443) (lf 3293533) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 8855419057754612645974) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323533) (lf 693632410088325134) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 7674728344649111994430) (lf 7584194661) (lf 7584194661))) (node (node (lf 11610988683) (lf 963869285229969460) (lf 11610988683) (lf 11610988683)) (node (lf 12550824083) (lf 1022425976594284558) (lf 12550824083) (lf 12550824083)) (node (lf 14832803989) (lf 738671705165398036) (lf 14832803989) (lf 14832803989)) (lf 2023635)) (node (node (lf 84023517546404981246148614) (lf 16107044871) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16711622837) (lf 124809468690464) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 7231952421693516349462) (lf 14832804045) (lf 14832804045)) (lf 115457101795695841518534718)) (node (node (lf 10551960982613441822734) (lf 102266795671606) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 125908377247941) (lf 1022439175163199568) (lf 125908377247941) (lf 125908377247941)) (node (lf 8781695141208057757862) (lf 114354578489376) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391797))) (node (node (node (lf 319495) (lf 3309929) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 9371981942711529554020) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 855761998686978062) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7584211023)) (node (node (lf 1140973581) (lf 12482723845) (lf 1140973581) (lf 1140973581)) (node (lf 134702322458773) (lf 1022421578950361108) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577716439) (lf 7674674278363839266836) (lf 16577716439) (lf 16577716439)) (lf 16712114389)) (node (node (lf 1253527) (lf 112161729380396) (lf 1253527) (lf 1253527)) (node (lf 1126004372998013082) (lf 1022413883576811558) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17114587355) (lf 8191210135125922136086) (lf 17114587355) (lf 17114587355)) (lf 3514795)) (node (node (lf 99517145063587) (lf 1080966172667134010) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035937878814244998) (lf 675616912067182604) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642313) (lf 990900775847247904) (lf 66528037642313) (lf 66528037642313)) (lf 3473723))) (node (node (node (lf 1646727) (lf 3424627) (lf 1646727) (lf 1646727)) (node (lf 11142328842870677880846) (lf 124807724097604) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 16174948497) (lf 7674638246268285353998) (lf 16174948497) (lf 16174948497)) (lf 7583965233)) (node (node (lf 936845489248256140) (lf 638981) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101717107957911) (lf 137998776107030) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711852233) (lf 7231817313704694988822) (lf 16711852233) (lf 16711852233)) (lf 7986667575)) (node (node (lf 10403094669) (lf 131952938975276) (lf 10403094669) (lf 10403094669)) (node (lf 12819325111) (lf 1022438073504071728) (lf 12819325111) (lf 12819325111)) (node (lf 1859779) (lf 990876586591125530) (lf 1859779) (lf 1859779)) (lf 3277077)) (node (node (lf 88859811120682653817520134) (lf 8043735291414593568844) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646789) (lf 1044912086343483404) (lf 1646789) (lf 1646789)) (node (lf 136905372803273) (lf 8560118002699601379364) (lf 136905372803273) (lf 136905372803273)) (lf 3375437)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 15301640270) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140365) (lf 675618011578810382) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 936849882932019256) (lf 1941675) (lf 1941675))) (node (node (lf 11476787339) (lf 3244417) (lf 11476787339) (lf 11476787339)) (node (lf 3691405347) (lf 1022401787338113038) (lf 3691405347) (lf 3691405347)) (node (lf 51132995510293) (lf 8191237152325639897102) (lf 51132995510293) (lf 51132995510293)) (lf 1007699)) (node (node (lf 10182981044251920580612) (lf 15301640199) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511025036863824265240) (lf 124805710135328) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956382669815962) (lf 7674584207470803320854) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16712114361)) (node (node (lf 1812127759) (lf 8486529193584326639668) (lf 1812127759) (lf 1812127759)) (node (lf 8338874188302428700867) (lf 1022424880303865918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 1044926379994693664) (lf 57731273252903) (lf 57731273252903)) (lf 3309863))) (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (node (lf 11611234443) (lf 126458199326806) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 693632411967373326) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 8117459212916736180292) (lf 7315693613) (lf 7315693613))) (node (node (lf 13758505101) (lf 1035926879402246196) (lf 13758505101) (lf 13758505101)) (node (lf 33538930286613) (lf 1022439170734014478) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704470204565) (lf 882786895388737556) (lf 134704470204565) (lf 134704470204565)) (lf 1859795)) (node (node (lf 7896026202252887867526) (lf 16643981319) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9150418326558640242840) (lf 747687706351681572) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1826911) (lf 8560117995003019984918) (lf 1826911) (lf 1826911)) (lf 1148555360443678942)) (node (node (lf 11208532131) (lf 116560447045686) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 1044959922884509788) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243941) (lf 882809985133166624) (lf 62129454243941) (lf 62129454243941)) (lf 3408183))) (node (node (node (lf 1368199) (lf 3441003) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 9372063007504822370404) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434573) (lf 990869989521358862) (lf 62127843434573) (lf 62127843434573)) (lf 909415)) (node (node (lf 2214731789) (lf 1026932874287022156) (lf 2214731789) (lf 2214731789)) (node (lf 9002839869819446395028) (lf 1022438071625023508) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650839) (lf 990873288056471572) (lf 16577650839) (lf 16577650839)) (lf 16443416757)) (node (node (lf 1269787) (lf 8043744281021662281772) (lf 1269787) (lf 1269787)) (node (lf 173726931255340) (lf 1022424878693253158) (lf 173726931255340) (lf 173726931255340)) (node (lf 1827037) (lf 8191237156723686408214) (lf 1827037) (lf 1827037)) (lf 3211529)) (node (node (lf 99517413531813) (lf 117660227125306) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 8117243009348296425484) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487591464) (lf 1044949469739221024) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3350935))) (node (node (node (lf 1646725) (lf 3252619) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 1022399588180606988) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 7010591488410552565774) (lf 6107603027) (lf 6107603027)) (lf 132507057856721)) (node (node (lf 3422724115) (lf 1080980467862077524) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 990874388038123542) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117010369560772760) (lf 8191048005539336503318) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16712130743)) (node (node (lf 10335977612) (lf 7527091336166825705524) (lf 10335977612) (lf 10335977612)) (node (lf 139650796044470) (lf 124806918275128) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076773038304280644) (lf 8191102050933888303130) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211543)) (node (node (lf 819747502366670982) (lf 117661435084876) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1908937) (lf 8560081960708442816524) (lf 1908937) (lf 1908937)) (node (lf 8855486620552901755048) (lf 7674701308757696561188) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490125)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 17046683726) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947084) (lf 675618013457858574) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958059) (lf 7305793459875714990136) (lf 1958059) (lf 1958059))) (node (node (lf 7453250302387237781643) (lf 1105925) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 1022408384407977998) (lf 12282405043) (lf 12282405043)) (node (lf 12544308434414017740820) (lf 8560226076996030562318) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 111830139851395718072385586)) (node (node (lf 14295408787) (lf 1080990363466727526) (lf 14295408787) (lf 14295408787)) (node (lf 101717107974313) (lf 15234203680) (lf 101717107974313) (lf 101717107974313)) (node (lf 191321265094732) (lf 7674593214670058078230) (lf 191321265094732) (lf 191321265094732)) (lf 1040507)) (node (node (lf 6375563279) (lf 8855473082258443518004) (lf 6375563279) (lf 6375563279)) (node (lf 55531042086981) (lf 1022425980218163268) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 101159096746016) (lf 131407277777095) (lf 131407277777095)) (lf 3408175))) (node (node (node (lf 565253) (lf 3506533) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 7674539167076483022862) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177901) (lf 8191345268403510935620) (lf 16175177901) (lf 16175177901))) (node (node (lf 139279) (lf 100064618463286) (lf 139279) (lf 139279)) (node (lf 93091568007182266614972436) (lf 1022401787740766228) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232641372183) (lf 6125057704176870785044) (lf 52232641372183) (lf 52232641372183)) (lf 2007157)) (node (node (lf 1677910037) (lf 17046741118) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 124805576097828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451407) (lf 936831191234347030) (lf 69825364451407) (lf 69825364451407)) (lf 9408965512754617893054)) (node (node (lf 12013887651) (lf 125356540198966) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 6051171644292049518604) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 999903577189629984) (lf 66528037642343) (lf 66528037642343)) (lf 3522871))) (node (node (node (lf 335897) (lf 3285391) (lf 335897) (lf 335897)) (node (lf 8707655931444491223180) (lf 136354877866086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226540187664) (lf 6789140487533087719438) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 16175194343)) (node (node (lf 5436088337) (lf 13690830853) (lf 5436088337) (lf 5436088337)) (node (lf 31339772698647) (lf 124804636344342) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711868629) (lf 8560226080294565445652) (lf 16711868629) (lf 16711868629)) (lf 8121147495)) (node (node (lf 6107389979) (lf 9371909854331165917228) (lf 6107389979) (lf 6107389979)) (node (lf 69823216705591) (lf 1022438072832983078) (lf 69823216705591) (lf 69823216705591)) (node (lf 14899970256) (lf 747682203089240090) (lf 14899970256) (lf 14899970256)) (lf 3326217)) (node (node (lf 6641602578041397330052) (lf 131953878499386) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 747674506507845644) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404873) (lf 747687702123823140) (lf 132506789404873) (lf 132506789404873)) (lf 3260741))) (node (node (node (lf 1384601) (lf 3449251) (lf 1384601) (lf 1384601)) (node (lf 11879686313) (lf 1022413881831981068) (lf 11879686313) (lf 11879686313)) (node (lf 14698586323) (lf 8560117990604973473806) (lf 14698586323) (lf 14698586323)) (lf 1085498367919587536)) (node (node (lf 10403094675) (lf 1035945571099918422) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 124804904779802) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961290) (lf 792716001010778134) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 16577781975)) (node (node (lf 120956615032972) (lf 9371783757939645825076) (lf 120956615032972) (lf 120956615032972)) (node (lf 1556664) (lf 1022438074040942648) (lf 1556664) (lf 1556664)) (node (lf 130307766132901) (lf 8191210137324945391642) (lf 130307766132901) (lf 130307766132901)) (lf 3178785)) (node (node (lf 1035927981061849222) (lf 131955086458956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107553867) (lf 8560117989505461846028) (lf 6107553867) (lf 6107553867)) (node (lf 893003) (lf 8117504231320823922724) (lf 893003) (lf 893003)) (lf 3457359)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 126458065109076) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 7674521152677973508110) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056363) (lf 8117504242315940200504) (lf 2056363) (lf 2056363))) (node (node (lf 81000834017446539126980612) (lf 11543830572) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550856883) (lf 137998239236110) (lf 12550856883) (lf 12550856883)) (node (lf 14295916693) (lf 6789077440436839301140) (lf 14295916693) (lf 14295916693)) (lf 2007251)) (node (node (lf 7822230218758660702340) (lf 1144040758115811430) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622839) (lf 124807723647008) (lf 16711622839) (lf 16711622839)) (node (lf 1810651) (lf 7674638250666331865110) (lf 1810651) (lf 1810651)) (lf 2056411)) (node (node (lf 6375858199) (lf 131953475846196) (lf 6375858199) (lf 6375858199)) (node (lf 117111747289283) (lf 1044959921273897028) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 1044936275599491104) (lf 131407143297191) (lf 131407143297191)) (lf 3211569))) (node (node (node (lf 1613957) (lf 3457383) (lf 1613957) (lf 1613957)) (node (lf 33538393350157) (lf 139652607492186) (lf 33538393350157) (lf 33538393350157)) (node (lf 43435743043599) (lf 747675606019473422) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080994217999302828) (lf 8560289163674697580624) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 79174434898054) (lf 12214255621) (lf 79174434898054) (lf 79174434898054)) (node (lf 99517816152213) (lf 1022413882368851988) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038163) (lf 8117306064141126238228) (lf 14967038163) (lf 14967038163)) (lf 7852564565)) (node (node (lf 3825410069) (lf 7896026213243641315372) (lf 3825410069) (lf 3825410069)) (node (lf 105015911276699) (lf 1022431475628900388) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376054863) (lf 7231979443291280621590) (lf 6376054863) (lf 6376054863)) (lf 3162371)) (node (node (lf 55528894341157) (lf 136351656640566) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 8190993956846249820172) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642341) (lf 990899676335603744) (lf 66528037642341) (lf 66528037642341)) (lf 3309881))) (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 3288653839) (lf 9372063014101892137072) (lf 3288653839) (lf 3288653839)) (node (lf 16174948557) (lf 6789149494732342476814) (lf 16174948557) (lf 16174948557)) (lf 62129722499121)) (node (node (lf 14026940559) (lf 119855827861582) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407757334) (lf 828744801452490774) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761433) (lf 6493947550754970746902) (lf 1761433) (lf 1761433)) (lf 8523800663)) (node (node (lf 14698111115) (lf 125355869110316) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 1022424879364341808) (lf 516151) (lf 516151)) (node (lf 811075) (lf 855768595756744730) (lf 811075) (lf 811075)) (lf 3326221)) (node (node (lf 8412526040113757855876) (lf 954875276826361932) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399367) (lf 891789696731185164) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388489) (lf 8560036937906308562980) (lf 132506789388489) (lf 132506789388489)) (lf 3211591))) (node (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 132503030833297) (lf 1022425976460066828) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134467) (lf 999877188910546958) (lf 14430134467) (lf 14430134467)) (lf 1085498367650955440)) (node (node (lf 12013723795) (lf 14362402902) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1130507970409906202) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350227) (lf 882787994900365334) (lf 122610379350227) (lf 122610379350227)) (lf 2039929)) (node (node (lf 4228128795) (lf 12080234548) (lf 4228128795) (lf 4228128795)) (node (lf 1597507) (lf 124807723647036) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 828752495148040224) (lf 130307497435301) (lf 130307497435301)) (lf 3293473)) (node (node (lf 3825541159) (lf 1080981565829988430) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 8117459182130410602508) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 8560226090190170095654) (lf 811083) (lf 811083)) (lf 3211601))))) (node (node (node (node (node (lf 155659) (lf 3424597) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 1144034160575987790) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 666610814203101198) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 8191291214212866113584) (lf 1941731) (lf 1941731))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 1022398488803180558) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 8117423154432903200782) (lf 1744981) (lf 1744981)) (lf 974947)) (node (node (lf 1220629) (lf 1080989263955099748) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1130525562596212762) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 1044917583901622294) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 136905775456441)) (node (node (lf 4228128783) (lf 117659824472116) (lf 4228128783) (lf 4228128783)) (node (lf 13624729795) (lf 124809468690492) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 91263491948576) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3342685) (lf 1597587) (lf 1597587)) (node (lf 483371) (lf 119861129461846) (lf 483371) (lf 483371)) (node (lf 121509793800333) (lf 6125012664882062114830) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 7674737351848366751806) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758472331) (lf 963869285364187188) (lf 13758472331) (lf 13758472331)) (node (lf 6863008549520194945170) (lf 1022431474152505358) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443416773) (lf 747678904554356756) (lf 16443416773) (lf 16443416773)) (lf 2023603)) (node (node (lf 118209782145171) (lf 16107233392) (lf 118209782145171) (lf 118209782145171)) (node (lf 136901614280873) (lf 138003608223776) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810645) (lf 7674674279463350894614) (lf 1810645) (lf 1810645)) (lf 140204310388959)) (node (node (lf 158331889188880) (lf 9371783759039157452854) (lf 158331889188880) (lf 158331889188880)) (node (lf 7822338331541218279556) (lf 1044959922079203408) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076843046387410583718) (lf 120952453562400) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424565))) (node (node (node (lf 581639) (lf 3342697) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 131956697071716) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929432590) (lf 882783596853854222) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 925807)) (node (node (lf 2214731791) (lf 12483338298) (lf 2214731791) (lf 2214731791)) (node (lf 828761849185206420) (lf 1022424877485293588) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14967038103) (lf 8117396136133673811988) (lf 14967038103) (lf 14967038103)) (lf 16712114357)) (node (node (lf 12416393365) (lf 963864884029276204) (lf 12416393365) (lf 12416393365)) (node (lf 1126002723126591642) (lf 1022418281623388198) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17114587351) (lf 8560145016600784257046) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 125905424130211) (lf 12482887738) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466154191170060422) (lf 6789077436038792790028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 1044943972181000224) (lf 66528037642281) (lf 66528037642281)) (lf 3506491))) (node (node (node (lf 1187973) (lf 3473779) (lf 1187973) (lf 1187973)) (node (lf 11142328850567661961230) (lf 124808529403984) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1080978823225868432) (lf 8191147080333092323342) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 111225344864161882050265136)) (node (node (lf 1204243) (lf 1089614) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 1022424877619511318) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711852185) (lf 7305604289999667413014) (lf 16711852185) (lf 16711852185)) (lf 17114800375)) (node (node (lf 14832328853) (lf 9372026947921477763116) (lf 14832328853) (lf 14832328853)) (node (lf 17114325179) (lf 1022439173015715888) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 999883785980084250) (lf 1859747) (lf 1859747)) (lf 3293461)) (node (node (lf 100616656707747) (lf 8486457149184428113996) (lf 100616656707747) (lf 100616656707747)) (node (lf 15638012101) (lf 7231862344203410636812) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803241) (lf 936838887815741476) (lf 136905372803241) (lf 136905372803241)) (lf 3391821)))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 15435874382) (lf 11879653543) (lf 11879653543)) (node (lf 51132458639373) (lf 6124994650483552600078) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 990893079265771576) (lf 1958115) (lf 1958115))) (node (node (lf 13624270987) (lf 3277185) (lf 13624270987) (lf 13624270987)) (node (lf 3691405331) (lf 78071969611790) (lf 3691405331) (lf 3691405331)) (node (lf 64327135043605) (lf 8191246159524894654478) (lf 64327135043605) (lf 64327135043605)) (lf 811091)) (node (node (lf 10182981059645083369476) (lf 15301927012) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11511308765289750265880) (lf 124806381305888) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810525) (lf 6789149499130388987926) (lf 1810525) (lf 1810525)) (lf 16712016057)) (node (node (lf 4228079639) (lf 8855464075059188760628) (lf 4228079639) (lf 4228079639)) (node (lf 1613893) (lf 936853182742134846) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 936845484885409824) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326247))) (node (node (node (lf 106501) (lf 3391845) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 131955757547606) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 7010456380421731205134) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 8560181070686570725444) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758734477) (lf 12080685108) (lf 13758734477) (lf 13758734477)) (node (lf 31339638464533) (lf 1044959917650018318) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 936830091722489876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1859763)) (node (node (lf 963870386017198214) (lf 16644104312) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1531963) (lf 792723701014855716) (lf 1531963) (lf 1531963)) (node (lf 52232909938767) (lf 855766396733718550) (lf 52232909938767) (lf 52232909938767)) (lf 1148555360443678910)) (node (node (lf 11476967587) (lf 117659958689846) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 1044959923018727518) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 891817184522125344) (lf 66527500755045) (lf 66527500755045)) (lf 3424567))) (node (node (node (lf 1630343) (lf 3457387) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 139653278580836) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434513) (lf 999877188910317582) (lf 62127843434513) (lf 62127843434513)) (lf 8523735119)) (node (node (lf 3288473613) (lf 1035940073541779532) (lf 3288473613) (lf 3288473613)) (node (lf 1098977826827436180) (lf 1022439171136667668) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798001593970114710) (lf 1044916484390223892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1117027413064843444)) (node (node (lf 3959644179) (lf 8486466138791496826924) (lf 3959644179) (lf 3959644179)) (node (lf 1564735) (lf 1022425978204897318) (lf 1564735) (lf 1564735)) (node (lf 14967087313) (lf 8560226081394077073430) (lf 14967087313) (lf 14967087313)) (lf 3227913)) (node (node (lf 125905692598437) (lf 119859250413626) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528773) (lf 8191029985643268849676) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404901) (lf 999920069864292384) (lf 132506789404901) (lf 132506789404901)) (lf 3547567))) (node (node (node (lf 1253521) (lf 3375481) (lf 1253521) (lf 1253521)) (node (lf 7583703085) (lf 124803965255692) (lf 7583703085) (lf 7583703085)) (node (lf 6107619411) (lf 7305739393590442262542) (lf 6107619411) (lf 6107619411)) (lf 132507057856689)) (node (node (lf 5570207763) (lf 14227767301) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669463) (lf 1022438071759241238) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 8559982887014198624278) (lf 1794139) (lf 1794139)) (lf 17114783975)) (node (node (lf 120956615032972) (lf 100067638165556) (lf 120956615032972) (lf 120956615032972)) (node (lf 12819308721) (lf 1022424879901212728) (lf 12819308721) (lf 12819308721)) (node (lf 107598678076773038304280612) (lf 7674638252865355120666) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408159)) (node (node (lf 1035920284480454790) (lf 119860458373196) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 7231952416195958210572) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 8560145024297365651492) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 117661971955796) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939107644646129676) (lf 7010438366023221690382) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859787) (lf 7674728341350577111096) (lf 1859787) (lf 1859787))) (node (node (lf 1155085) (lf 1089543) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 1022413881966198798) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726246480931749908) (lf 8191345238716696985614) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2023669)) (node (node (lf 12147957909) (lf 15435874309) (lf 12147957909) (lf 12147957909)) (node (lf 136901614297269) (lf 16844816416) (lf 136901614297269) (lf 136901614297269)) (node (lf 191321265045580) (lf 8560036930209727168534) (lf 191321265045580) (lf 191321265045580)) (lf 1007707)) (node (node (lf 6375858203) (lf 9150620987438333214772) (lf 6375858203) (lf 6375858203)) (node (lf 97926090784102505085681668) (lf 1022431477776384068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 882806686598234144) (lf 131407277777063) (lf 131407277777063)) (lf 3440943))) (node (node (node (lf 1155205) (lf 3359079) (lf 1155205) (lf 1155205)) (node (lf 33538124898317) (lf 126458467762266) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535523139655) (lf 8117261024846317568014) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906676941) (lf 8117504250012521594950) (lf 15906676941) (lf 15906676941))) (node (node (lf 647183) (lf 963870384875814966) (lf 647183) (lf 647183)) (node (lf 93091568025196665124454420) (lf 124804502126612) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104422856248672326) (lf 738671706776043540) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8121131109)) (node (node (lf 2214797335) (lf 17046683655) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550600218) (lf 1022421580024102948) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376087631) (lf 990874387568099350) (lf 6376087631) (lf 6376087631)) (lf 8523817073)) (node (node (lf 8338730055520019054755) (lf 126456051843126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 639588116927201292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 1044939574134423584) (lf 62129454243913) (lf 62129454243913)) (lf 3211577))) (node (node (node (lf 598041) (lf 3375473) (lf 598041) (lf 598041)) (node (lf 1062946280693907596) (lf 9372063008604333998182) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716465226405969936) (lf 738668408241160206) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 17114734831)) (node (node (lf 5436219409) (lf 13691297868) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 1022407285433204758) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430150809) (lf 8560289130689348747284) (lf 14430150809) (lf 14430150809)) (lf 8121147479)) (node (node (lf 12550627475) (lf 119858310889516) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 1044959919260631078) (lf 516155) (lf 516155)) (node (lf 1859683) (lf 792718200034033690) (lf 1859683) (lf 1859683)) (lf 3195149)) (node (node (lf 8412490009117514285188) (lf 9372026955618059157562) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 828739301008474124) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404841) (lf 7231871364596804927524) (lf 132506789404841) (lf 132506789404841)) (lf 3293509))) (node (node (node (lf 1646745) (lf 3473785) (lf 1646745) (lf 1646745)) (node (lf 132503030833321) (lf 1022418279878557708) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916739) (lf 855761998687207438) (lf 14295916739) (lf 14295916739)) (lf 1085498367919587504)) (node (node (lf 12013707411) (lf 1080981567373705302) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 137999044313114) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357961242) (lf 828744798566613014) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16577781943)) (node (node (lf 14765162636) (lf 8486421107193269551156) (lf 14765162636) (lf 14765162636)) (node (lf 1556656) (lf 1044959920468590648) (lf 1556656) (lf 1556656)) (node (lf 134705812644037) (lf 8191246166121964421146) (lf 134705812644037) (lf 134705812644037)) (lf 3211553)) (node (node (lf 1384489) (lf 136353133035596) (lf 1384489) (lf 1384489)) (node (lf 5302214667) (lf 7674701295563557027852) (lf 5302214667) (lf 5302214667)) (node (lf 909411) (lf 8191345250811324891172) (lf 909411) (lf 909411)) (lf 3490127)))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 131955623329876) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301381) (lf 8117243010447808053262) (lf 121510062301381) (lf 121510062301381)) (node (lf 1663147) (lf 936853181466918972) (lf 1663147) (lf 1663147))) (node (node (lf 9887797121270329483268) (lf 837768495663366196) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12282388643) (lf 855762001170251790) (lf 12282388643) (lf 12282388643)) (node (lf 121510330785989) (lf 675621311992741908) (lf 121510330785989) (lf 121510330785989)) (lf 2007219)) (node (node (lf 1237015) (lf 1144040758250029158) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 124807857881120) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733455565) (lf 8191147084731138834454) (lf 121510733455565) (lf 121510733455565)) (lf 2056379)) (node (node (lf 6375858191) (lf 9372026952319524274228) (lf 6375858191) (lf 6375858191)) (node (lf 125907840311491) (lf 1022431477910601798) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 104457765879840) (lf 135805189808295) (lf 135805189808295)) (lf 3260721))) (node (node (node (lf 1105927) (lf 3506535) (lf 1105927) (lf 1105927)) (node (lf 59927477755949) (lf 8855473108646722584676) (lf 59927477755949) (lf 59927477755949)) (node (lf 52232104501263) (lf 792711602964267022) (lf 52232104501263) (lf 52232104501263)) (node (lf 1957999) (lf 8560289170271767347292) (lf 1957999) (lf 1957999))) (node (node (lf 9664848006) (lf 12214902838) (lf 9664848006) (lf 9664848006)) (node (lf 101716973625493) (lf 1022418280415428628) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134471) (lf 8560036929110215540756) (lf 14430134471) (lf 14430134471)) (lf 7852564533)) (node (node (lf 3825475609) (lf 100067101294636) (lf 3825475609) (lf 3825475609)) (node (lf 105015911211163) (lf 1022438072698765348) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523604055) (lf 7305766419586253045782) (lf 8523604055) (lf 8523604055)) (lf 3195139)) (node (node (lf 88253503491431971867082756) (lf 9372062982216054931510) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768159698950) (lf 666609712812425228) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227529) (lf 999906875724562464) (lf 62129454227529) (lf 62129454227529)) (lf 3359035))) (node (node (node (lf 1187975) (lf 3539313) (lf 1187975) (lf 1187975)) (node (lf 4228210727) (lf 139654083887216) (lf 4228210727) (lf 4228210727)) (node (lf 14027432081) (lf 747675607495917582) (lf 14027432081) (lf 14027432081)) (lf 7584161873)) (node (node (lf 11879456909) (lf 126452897726542) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730988573316399126) (lf 1022418280549646358) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1745097) (lf 6789095455934860443670) (lf 1745097) (lf 1745097)) (lf 8523800631)) (node (node (lf 14698373275) (lf 8855473077860397006892) (lf 14698373275) (lf 14698373275)) (node (lf 8523341879) (lf 1022425978875985968) (lf 8523341879) (lf 8523341879)) (node (lf 811043) (lf 882790193923620890) (lf 811043) (lf 811043)) (lf 3178773)) (node (node (lf 1368103) (lf 1080976068271784012) (lf 1368103) (lf 1368103)) (node (lf 1646791) (lf 936825693675978764) (lf 1646791) (lf 1646791)) (node (lf 132506789388457) (lf 8560081973902582349860) (lf 132506789388457) (lf 132506789388457)) (lf 3227975))) (node (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 1022431474018287628) (lf 16174686377) (lf 16174686377)) (node (lf 14430134419) (lf 1044913185855340558) (lf 14430134419) (lf 14430134419)) (lf 1085497268139327664)) (node (node (lf 14161207443) (lf 14630469637) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1022424877887946778) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350171) (lf 891795194289324054) (lf 122610379350171) (lf 122610379350171)) (lf 8121147449)) (node (node (lf 6375612443) (lf 116560312827956) (lf 6375612443) (lf 6375612443)) (node (lf 4765294659) (lf 108858295500860) (lf 4765294659) (lf 4765294659)) (node (lf 134705543946405) (lf 90163980304416) (lf 134705543946405) (lf 134705543946405)) (lf 3326241)) (node (node (lf 7046766631) (lf 14362001486) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 8560226075896518934540) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 8560280133385698639910) (lf 811051) (lf 811051)) (lf 3244369))))) (node (node (node (node (node (lf 548875) (lf 3473749) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 1035953265466703950) (lf 7046832169) (lf 7046832169)) (node (lf 51132727140421) (lf 7674512145478718750734) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056429) (lf 8560280138883256778800) (lf 2056429) (lf 2056429))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 675618016075104270) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 8191210130727875624974) (lf 46734814781461) (lf 46734814781461)) (lf 974931)) (node (node (lf 46732801155093) (lf 15301640197) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 1044959918455324698) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 6789140491931134230550) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16712130745)) (node (node (lf 6375612431) (lf 9371909858729212428340) (lf 6375612431) (lf 6375612431)) (node (lf 14161600707) (lf 127550328954940) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 882796790993436704) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162407))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 9371927891819419615318) (lf 11611234467) (lf 11611234467)) (node (lf 130305886822541) (lf 6493947546356924235790) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194605) (lf 8560226103384309628990) (lf 7584194605) (lf 7584194605))) (node (node (lf 112711552835723) (lf 981883683739484212) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 1022438071222370318) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 828743699054985236) (lf 14295802005) (lf 14295802005)) (lf 2056419)) (node (node (lf 819738705199775878) (lf 16643981317) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16711622825) (lf 127558583386144) (lf 16711622825) (lf 16711622825)) (node (lf 1810637) (lf 8117396137233185439766) (lf 1810637) (lf 1810637)) (lf 140204310257855)) (node (node (lf 1335331) (lf 112162400469046) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 1130531063778312272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 122052099407904) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473717))) (node (node (node (lf 1171591) (lf 3359083) (lf 1171591) (lf 1171591)) (node (lf 95119232770189) (lf 9372026978707803340900) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 891790796242812942) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8523735143)) (node (node (lf 3288473615) (lf 12482723847) (lf 3288473615) (lf 3288473615)) (node (lf 1098979476296319140) (lf 1022425976996937748) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16577650887) (lf 8560117993903508357140) (lf 16577650887) (lf 16577650887)) (lf 16443547861)) (node (node (lf 1253525) (lf 11543363628) (lf 1253525) (lf 1253525)) (node (lf 9224227823600260169882) (lf 91266109374502) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699612375) (lf 7305793441184017317910) (lf 140202699612375) (lf 140202699612375)) (lf 3383707)) (node (node (lf 99517413499043) (lf 116560715481146) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575462789254) (lf 675616913946230796) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108807456308923179341512744) (lf 990906273405468704) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522875))) (node (node (node (lf 1253509) (lf 3506547) (lf 1253509) (lf 1253509)) (node (lf 11142328850567661928462) (lf 1022395190134030348) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1728595) (lf 8560081961807954444302) (lf 1728595) (lf 1728595)) (lf 132507192074417)) (node (node (lf 1543675923) (lf 638983) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 1022425977131155478) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040009) (lf 7674539171474529533974) (lf 2040009) (lf 2040009)) (lf 16712130791)) (node (node (lf 14832328845) (lf 136350985551916) (lf 14832328845) (lf 14832328845)) (node (lf 17114325175) (lf 1044959919931719728) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 1044919782924877850) (lf 1876069) (lf 1876069)) (lf 3326229)) (node (node (lf 127005875314855) (lf 116561923440716) (lf 127005875314855) (lf 127005875314855)) (node (lf 1712329) (lf 8560036924712169029644) (lf 1712329) (lf 1712329)) (node (lf 9150666052579048063176) (lf 990882084149493796) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440973)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 16107044942) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947140) (lf 6493929531958414721038) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056431) (lf 999900278654730296) (lf 2056431) (lf 2056431))) (node (node (lf 11476885643) (lf 3309953) (lf 11476885643) (lf 11476885643)) (node (lf 3959840803) (lf 124804099473422) (lf 3959840803) (lf 3959840803)) (node (lf 12544308438262509879364) (lf 8560181040999756775438) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 811059)) (node (node (lf 10182981059645284720644) (lf 1144039658604183652) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11511308765289616048152) (lf 124806918242336) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 51133398294605) (lf 747680005542428694) (lf 51133398294605) (lf 51133398294605)) (lf 1121531563521933496)) (node (node (lf 6375563287) (lf 9150611980239078457396) (lf 6375563287) (lf 6375563287)) (node (lf 55531042021443) (lf 1130525565012131902) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798886) (lf 999895880608120864) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375405))) (node (node (node (lf 172037) (lf 3424613) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 136353804124246) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 7231817309306648477710) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177957) (lf 8117504248913009967172) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046280383705464964) (lf 12080701492) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538661720085) (lf 1044913187130769422) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 999880487445200916) (lf 1761367) (lf 1761367)) (lf 1728691)) (node (node (lf 963870385950048390) (lf 1144050653854679160) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638710399003) (lf 1022418281489170468) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364451415) (lf 882787994900594710) (lf 69825364451415) (lf 69825364451415)) (lf 1148555360443547838)) (node (node (lf 12013838499) (lf 119858981978166) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 5534662810227242549260) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 936853181466918944) (lf 57731273498697) (lf 57731273498697)) (lf 3473719))) (node (node (node (lf 335889) (lf 3506539) (lf 335889) (lf 335889)) (node (lf 792728653582860428) (lf 131956831289446) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418185) (lf 1044913185855111182) (lf 62127843418185) (lf 62127843418185)) (lf 1040495)) (node (node (lf 5435957261) (lf 1080976069815566412) (lf 5435957261) (lf 5435957261)) (node (lf 1098979476296204436) (lf 1044959918052671508) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1761493) (lf 8560172037099036901396) (lf 1761493) (lf 1761493)) (lf 2023543)) (node (node (lf 3959644171) (lf 9150548925446248644652) (lf 3959644171) (lf 3959644171)) (node (lf 4228341815) (lf 891803993939427366) (lf 4228341815) (lf 4228341815)) (node (lf 1827025) (lf 8191345243114743496726) (lf 1827025) (lf 1827025)) (lf 3260681)) (node (node (lf 125906229469349) (lf 125356808634426) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416071) (lf 8559964867118130970636) (lf 5436416071) (lf 5436416071)) (node (lf 136904835916005) (lf 1044956066809085984) (lf 136904835916005) (lf 136904835916005)) (lf 3178821))) (node (node (node (lf 1384593) (lf 3408249) (lf 1384593) (lf 1384593)) (node (lf 7583703081) (lf 1022407284762116108) (lf 7583703081) (lf 7583703081)) (node (lf 5839151123) (lf 7674674275065304383502) (lf 5839151123) (lf 5839151123)) (lf 132507057660081)) (node (node (lf 3422773267) (lf 14228168788) (lf 3422773267) (lf 3422773267)) (node (lf 105015642841239) (lf 1022439171270885398) (lf 105015642841239) (lf 105015642841239)) (node (lf 52233044189211) (lf 738672804677025814) (lf 52233044189211) (lf 52233044189211)) (lf 17114783959)) (node (node (lf 14765211796) (lf 7527109350565335220276) (lf 14765211796) (lf 14765211796)) (node (lf 12752191664) (lf 1022425979412856888) (lf 12752191664) (lf 12752191664)) (node (lf 107598678076771388835266596) (lf 8560081968405024210970) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490079)) (node (node (lf 8486322021408760414342) (lf 125358016593996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302231115) (lf 7305739392490930634764) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579047833768) (lf 8117450188125295378468) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408207)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 119860995244116) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082885) (lf 7231799294908138962958) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859755) (lf 8560172056890246201400) (lf 1859755) (lf 1859755))) (node (node (lf 9887652990688889487364) (lf 1035922481355735084) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12148170915) (lf 1022418280012775438) (lf 12148170915) (lf 12148170915)) (node (lf 14832804051) (lf 8560289127390813863950) (lf 14832804051) (lf 14832804051)) (lf 2056437)) (node (node (lf 14295441557) (lf 15436128358) (lf 14295441557) (lf 14295441557)) (node (lf 12416639145) (lf 124807320944672) (lf 12416639145) (lf 12416639145)) (node (lf 14832853205) (lf 792716001816215574) (lf 14832853205) (lf 14832853205)) (lf 1007675)) (node (node (lf 4228046863) (lf 126455917625396) (lf 4228046863) (lf 4228046863)) (node (lf 97926681079912863791333380) (lf 1022438074846249028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288199) (lf 936849882931986464) (lf 135805324288199) (lf 135805324288199)) (lf 3457327))) (node (node (node (lf 1220741) (lf 3408231) (lf 1220741) (lf 1220741)) (node (lf 33538393350181) (lf 131956025983066) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232238784583) (lf 8191048001141289992206) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906676909) (lf 8560226107782356140102) (lf 15906676909) (lf 15906676909))) (node (node (lf 79174434898054) (lf 1035927978913873974) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973740197) (lf 1022407285298987028) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248672278) (lf 7231862348601457147924) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8121131093)) (node (node (lf 3825410071) (lf 17046757502) (lf 3825410071) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 1022424878559035428) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523604059) (lf 999881586957058070) (lf 8523604059) (lf 8523604059)) (lf 25770836088)) (node (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 7674485122781442850828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243881) (lf 891820483057057824) (lf 62129454243881) (lf 62129454243881)) (lf 3227961))) (node (node (node (lf 598057) (lf 3408241) (lf 598057) (lf 598057)) (node (lf 1062944631225090188) (lf 139653412798566) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432137) (lf 7674584203072756809742) (lf 14027432137) (lf 14027432137)) (lf 17114718439)) (node (node (lf 9731956877) (lf 13691314252) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 1022408384944848918) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761481) (lf 693636808134836246) (lf 1761481) (lf 1761481)) (lf 8121147447)) (node (node (lf 14698111123) (lf 9371927868729675431980) (lf 14698111123) (lf 14698111123)) (node (lf 8523341883) (lf 1022418282294476848) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 828746997589868570) (lf 827491) (lf 827491)) (lf 3244301)) (node (node (lf 8412526037914533249156) (lf 136351925076026) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 76969840738316) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915945) (lf 7305658340891777351716) (lf 136904835915945) (lf 136904835915945)) (lf 3342661))) (node (node (node (lf 1646761) (lf 3187075) (lf 1646761) (lf 1646761)) (node (lf 11879686289) (lf 76972458213388) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 936826793187835918) (lf 14295916691) (lf 14295916691)) (lf 8892402629997261095088)) (node (node (lf 14161191059) (lf 14362001413) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322647) (lf 1022413882771505178) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584816600607743361050) (lf 82467398877206) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 16577650871)) (node (node (lf 2214813719) (lf 112162266251316) (lf 2214813719) (lf 2214813719)) (node (lf 12752191664) (lf 104460248924220) (lf 12752191664) (lf 12752191664)) (node (lf 134705812644005) (lf 8560226083593100328986) (lf 134705812644005) (lf 134705812644005)) (lf 3244321)) (node (node (lf 2751782949) (lf 139651667968076) (lf 2751782949) (lf 2751782949)) (node (lf 6107521035) (lf 7305793435686459179020) (lf 6107521035) (lf 6107521035)) (node (lf 909387) (lf 7305766428382346068006) (lf 909387) (lf 909387)) (lf 3539279)))) (node (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 8191029986742780477454) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023323630321834) (lf 999913472794427452) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9731940491) (lf 98964972617780) (lf 9731940491) (lf 9731940491)) (node (lf 12282388627) (lf 1022424877082640398) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 7674521155976508391444) (lf 117112149942421) (lf 117112149942421)) (lf 2056439)) (node (node (lf 5838675991) (lf 16107044869) (lf 5838675991) (lf 5838675991)) (node (lf 12416622761) (lf 124808529051680) (lf 12416622761) (lf 12416622761)) (node (lf 14832853205) (lf 8560081966206000955414) (lf 14832853205) (lf 14832853205)) (lf 2089087)) (node (node (lf 10551960982613844508686) (lf 136351522422836) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 125908377182403) (lf 1022438074980466758) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394310) (lf 107756703416352) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309873))) (node (node (node (lf 122887) (lf 3539303) (lf 122887) (lf 122887)) (node (lf 33538124849165) (lf 9150621013826612281444) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465414) (lf 828740400520101902) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7584211047)) (node (node (lf 9597698182) (lf 12214919222) (lf 9597698182) (lf 9597698182)) (node (lf 134702591025317) (lf 81370504724500) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134423) (lf 7674638249566820237332) (lf 14430134423) (lf 14430134423)) (lf 7852433461)) (node (node (lf 10268893333) (lf 9371765739143089799212) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078634) (lf 1022439172210409508) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8523604047) (lf 7674701301061115166742) (lf 8523604047) (lf 8523604047)) (lf 3293443)) (node (node (lf 88255274414891845003001860) (lf 139650191573046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 6493920523659648335884) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227497) (lf 1044942872669356064) (lf 62129454227497) (lf 62129454227497)) (lf 3391803))) (node (node (node (lf 1253511) (lf 3359091) (lf 1253511) (lf 1253511)) (node (lf 4228177935) (lf 139654620758136) (lf 4228177935) (lf 4228177935)) (node (lf 132505178579089) (lf 7010510423617259749390) (lf 132505178579089) (lf 132505178579089)) (lf 7584161841)) (node (node (lf 14026940557) (lf 131950321729614) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091763) (lf 82470016352278) (lf 105015777091763) (lf 105015777091763)) (node (lf 2040021) (lf 693636810013884438) (lf 2040021) (lf 2040021)) (lf 7986798679)) (node (node (lf 120409073868939) (lf 126455380754476) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341879) (lf 1022431476434206768) (lf 8523341879) (lf 8523341879)) (node (lf 1876195) (lf 891797393312579610) (lf 1876195) (lf 1876195)) (lf 3195157)) (node (node (lf 6912548903) (lf 13690847308) (lf 6912548903) (lf 6912548903)) (node (lf 15638012103) (lf 990868890009731084) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 7674674287159932289060) (lf 136904835899593) (lf 136904835899593)) (lf 3293511))) (node (node (node (lf 1812045835) (lf 3383707) (lf 1812045835) (lf 1812045835)) (node (lf 16174686353) (lf 1022438071088152588) (lf 16174686353) (lf 16174686353)) (node (lf 14698569923) (lf 7231979438893234110478) (lf 14698569923) (lf 14698569923)) (lf 974965)) (node (node (lf 12013756563) (lf 14630821978) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1022425977399590938) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 936831191234117654) (lf 122610245066907) (lf 122610245066907)) (lf 8121032761)) (node (node (lf 2214780943) (lf 8043744285419708792884) (lf 2214780943) (lf 2214780943)) (node (lf 13356277955) (lf 114355853721660) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 882795691481792544) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178789)) (node (node (lf 3288670245) (lf 1144031961552699470) (lf 3288670245) (lf 3288670245)) (node (lf 14698504387) (lf 666610812324053006) (lf 14698504387) (lf 14698504387)) (node (lf 614443) (lf 7674728336952530599984) (lf 614443) (lf 614443)) (lf 3260753))))))
set_option maxRecDepth 524288 in
private def p30129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23e447788ad08d21aec142869310c621cc4418e6a8b231bac3a088bd03c216423a0c6e70dd2245c1d988f888771b64326871306ba07846288dd708761d02794c31b0dd61c3a426c55f109920e641c88730fe1213636085d90afd1c46794803500723cd479c861b1eaa19c4129845b0ba2155c38d87190e221c7446a862911fe24cc462891711320fc411186470c02213442d881d09be239447785330f313d5e42d88309eab3ca401a803b1e6a174479c871b0e321c4430c860f0e3a19e4216855711fe24cc462891711aa1b6432382790c520fc444c822306ae1804426885b110a1c8c29988e48e9b21ac3a680589e67016479981bc9ea7050403c476990ee1da27a8c4e900f13d3e43d88610d251e6e06881a48ebf21e43af47558eaa1e6c1384f4d9e861d2a79ec77703493cee259843d11b13ca679a85e51e723cf438d87190c1e3ca433c8f3b1e9713a479747ad90e61eb27a4c6bd1e8f21cc43186928f4721ec3d14f459dae1c8a796c83b0f853b0e36f84b51d861632794cf3d0e323cb449b8f289e7f143c4fb4f2d9e6a17442d48f390aae3cf438d84e909b23c9c79f8f250db61c4438e88c912320d5c32387231e5a23a23fdc7fb1e8721e43aa4f3f91f63c92793cf3f0a5e3c9a79fca250a72280a79acf391e7a1c6c38c869f0c1e1a5c33a86730e1e3cd410c80e11e7e01e479dc9011e7624da7a0c34911353cee00d856708b6153c2a884df11ae0e9c4748f3b11e13cfe38d8719007623fc499845b0a9e154426f88d511ca23bc79dc3930a66143c7194f399e7a1a9c34f860f0d2e13a479c85d90cea19cc2bf870f0b020864070803b00f2006410c832304f2074a79ccf3d0c1e3cec79c82190bca19d279ec60f0bc60f9c3394f3989d23ce4274860f0cf224244868f2e9e7713a434b869f0e1e178c1bc8f39921224347924f378152095279ac69f0d2e05243874f338f021d2a488c27b00f1243e487891100f13cc606d80789e5f118c03c4f2d910a20ec7834f2b829201e2794c4e91e493c9e29989fc9e4b09fc13e80789e470cd478e84f89e430c1417e80f9028204a278fc2a305423b6278ec7c70f9a208278dc7190dda195c3964f098dc63c2277dcefb0e593c6625c880f90e6203a424c64308961804424843e9e2f20a43fa4f1581c201e2789c7cd0f8d3c463d7883b90b620ea787c35106611fb643f87ec9d8b15647624f0d81b202e2785c6150d561422784c12105b93c1e1d9858c9e0b0e6c0144f038e3a0a6c1b183469db70f9403c4e4187f611cc28e85089c7f1c7471f83451c820a841518eda8e9f1d3c02c4e3f8e3a1874116822f1c7d3c063bb87b790d61eda424c84910f61fba3ddc8270f753bfe23684b69dfb18c43394efb8d4a0cfa77cc27906e93bde42686009deb19543954ee79dce203a778c6391de13bce1148ef1815a095240bc87f102d3bbe3278e6c9ddb195439847b980b21ee41874eeb81f204ba774c47508ee00a2773c87311053b962ac85909dc71bbc3954ee18422082c2c048478ac215940f6481f86320dca3a3c747108e18023a1c743103d3b7e05682569dbb21ec40c4edb88020ffc0144ed987fa0fe40144e639cc6206276bcecf11053b562b1856500511fa642d87e88f3311ac28784f28e83156430088490e821e4c41b888104d2164421e87228e8b1d143cc4ebd85363af2769c58f1da31e54767c87310713b3611282609d97088413682609d93184c30182509d8f184c307833e9c8f391c3004ec587661642761c83b10b62042760c7231d5a098275fc601103a216c4264ebd8c26183c1b1833e9d7709e41284eb9844a0a2419c4eb78286049a75ac46909693826331865d1c113ace13583789d631c4c3918ead04cd1e5e42d87969d5f1c4c112835704d21c8c756c79710b62212755c0bf017a007403681289d5303c408d4ea7809607aa752c30d00b21ee63dc874f90a61d3a751c37f07851656025859503d90b3e01c820b0356075a162c2c50d3a0b3a750c04b041a07aa07bc4790a0903d607b80f50d613a7e14a833e9d3b049c37b81289d370a4c17f44c38976130c3584e998202126427f84829d2f00dc0a280788b3715842cd861e9d2b06ac0ea81d30d920b22749c1ab03a93a4610b85ec9d1f0b24365857507513a2e0268e8a9d0f083410582509b7f3a1c6df83d31b9536de6db83cf079a36e26dbcdc107a636da746cb1d079e2c7a745c38507813a2619e81b104613a1e1eb83d51b713a161ec83db08513a0e38e82290c3d3a06025820f00f139fe0b18ca89cfb0fec30f479b90f21e6a73dc04d07be01e273cc65f0cc6372a73bc5610e321bb4358478190f21e0273ac04b03de004403c4e73809608340f847d990ee1f623dfc45700f11db619c81a30f7e21ec3b64e7186aa02d40cf4e6f864e0ca403c4e6d8e261b74735c35f0e4539a61f480789ccf218c43987c09ccb1fac3008743109d1ef643f87bc9cc71d0444045e98bd2142a726c5570d7a18ac7264e61852a0b3272fc55f0afd39760db826b0481396e08c816e9cb30c8c1644e5782a60ce272ac55f0746161a729c8811ca321ec3df4e4f850e0cc2726c1bb0add392e0a9822509ea1a4419c4e498c022204723c87b109121f643f887c9c8b0c8c08c82c89c871d0c4434e418a121abc1a24e3f8a1217a623f84810051179e2f380770bd1) (ReplayFast.packedGroup 6 0x1a4a427c8650d25212e42f86928c0321443004753909e18023a8c84b0c0101663a980588e971d4402c47498e96016239fc74900b1002e39f800a8e7b1cf40054f51872618a435d8415012a095c0db856e8f8f1f1c3e68f4d91121c8a199c53706b2054c19986910e260cd42ff86890bf21c8c7a2c881103321ec40c84f886631c5c19843398e2e0ce2199c71706650cde38b83368e471c4c39144f98e2a13e2279c71509e513d638a84f489ef1c5427b456d8aae15b22b7c5570add38f60268e3c9d6f012475b489f8e32227a6a3c7191a8d3c360238f0c8e8315843a04ef38c723bca44ec63111393bb638c8eec9deb1c6477a4ee38e323b8a74ec0491d39165610685949e73082c7534ee18abe3b82754c0371d513a8e0268ea29dd7012477540f78e3603da74fc71d1d3d3a4e1058e929d13023c74441ed809607b20f7c04b03dd07ce02581f2878b01341e243c9809a0f221e1c04d07850f0602683c0878f01341e3472f8e321cba396c7190e591cc638c87308e571c6439547338e321cca0f8c04b03e1075601c81d48a0f1c6c28345058e3614121a3c71d068d142e38d850a8a071c6c28145098e3614220dac56503690e2e2b1838a817f011c05f45a78ac2169a094c049025104ae024812a825f0124097412d809204b205ec047017902e602380b8815f00d4057411b806e046a093c049024d16062af85808b0b157c2c245a58ac216922d1c5610b4516862b085a08b3f15842cf41d38072074a0edc03903b5075e01c81d683b300e40ec43a780760e9a1d2c03b07490eae01d83aa875300ec1d443ad80760eb219fc71d067d0d0638e834086871c741a143458e3a0d122c1c55f0b05161e2af8586811b011c0464e418e3639026d6c0391b592136317884c9e171c6c78548478096211a79ac3610a7a378a39dc73b00153c3e2c882689da73b4c787865d1b1a318c0bc8d6c9e1f35bc6c8817918cd3b4e73c865f0cc6324c0bc8d769ceb0f142b183870d6139ae30b822f045a1ac423ec47b08fa00a2733c5430805393e0ba816f010602ba721c6470b1d1fd6389864d08861c8c72187f4811b036c0464e3d870a0f0a046c08d017138ce38a87171399385e327853f016a39b475682689beb14fc29e89fc867b0cf430f42418c5606ec1204df18e2a1c4c51d4de38c961b643914dd78db21b6c5154dd59c7a37d42b48e328aff1b041f1857e9ba7139c7a8449d8d861274358431d8dd6179418e870e9b5b018400c81d69ac736b462184391b5d3576024804b0609333e6228cfb03163572629cd631a02062c62548a98ab2192c37081e10b1d229e0dd81e11ba5228e2b08c52913f1b946a3489d806a00ec22d843280b722a444e800f001a016c009806b0a8615144538161078a228c44f8153016a0ecc6184cb3844a393a629c5d10dce1d02628c26b04c130063298674965711b429784f48fe7216c3f94895806e00d4007800d02ea05ac27e816090c712f43584861854a1ac241ac717044a3c3a418c27904b11e9e01b803910c51e4629284ac8b630ac4418885b0f4d00ae01585d1006e016c008803900d207b42d888950056174448b864b0b5200ec42689090aae00dc01c86bd0f2222f437081e1050a2cac6ea8cb30b1e20d441b887f10f620ac430856d0d2618a4233848711aa23bc361852909591e4601d884d121200ac2d4831b06f21af42ab826b04f2226431582210ada20bc439879104820d241b9836311892f4641788730f2116c601b80390b622256456886386460b122d8c03b109a24240dd889904f200e401a82588b5f184c33c45918f2e1f0a133ce670d2507ae32586e103c23b4c133402b807200ec01581eb166e2d042b0891700b60044009806900d607b4594858b16720f1426988ef00561834339803b109a3144484443b83ee2d520dccf4d00b102de02c8f4d013900ae0f5802b00ca003402d80b6805706e401541eb8076213448485910d8a218a0dcc43b122e164436288ad00762134484805b002200e403485b103721c2c6f181fb03da376a05dc31b06c60bf205bc0bb016d041e22d8672816f02dc01a80391766032c61c40b7806a00e45e8402b807621344848591087616bc3628ccf10c607ac45e85910d8a22b436188ef112a019401b802b001a016c01c86fb063602dc6008c53020e3a92431c8ad0376226413c88629a8f19543964ccf816a2392431c035007219d430982528b5f245c36288ad0d8623bc01b803b0b5e0e444318ccf055a1c2c70b4bd1818a030c5e84c5188b60e4c46a4863807200ec2d783911be110ee2c886950ca6167c02d801300d613641e041eb8b221a5402d801100d20b4421d891703d61d0221dc2d10d8623bc34a803b109a2424033800f00b6004c03587110b1210ec4998ef50caa1514339812711ca0f0c47c845b02420ecc46a83931a8d10ee36288ad00762134484806500d2019c168806b0b1239d4006805b002600e4431867504f2226447283c3017610ea431c06500d2019c168806b0b1239d401a800d00b6004c01c861311ca0f0c05d843b113209e4129443b844218ac0dd843a8e83194c2d045918e22164449986e51dea19542a786728b2323942c8853909b223e22c8c64d0e2600ec42689090aae3ca445e86dd0e821b9c48b835d1e8a16423a0cf29117a1b7432687130aae1c3c26c84df0646)) (q (ReplayFast.packedGroup 6 0xec76d507b810202ba83cc1f903c541de2938fb0a0eb11b42348a16a0e71b5c36a89aca0e3031c0628d8ca0df034c0648c3c996f00bc0198031196d41b6173812ca0d708941324eab87b23aaa834c225110a1e5c1325067905e220a832c1a90379418e12481d4a0c32b3c1578b40911f0784447505f875e12e282ec36120b7193c39150598316310a82bc29b06c60d021a1c365068541562348ffc86870d041a186a50c261cb2829c629203d41463ac8762882b0fc420a504f82960d12826c0f90251412e14282d8a09308847f24f71862a3dc2823c12105b1411614d86b0a0871b2c3584e578c9e395a820c29b06c60cfa81fc3eb0be140f60dd86bd0ad940ee1428f46a0670d8c8194fd186220a4c7e850398d121c8a7b8c2931ee140de1b1903586220dca819c31b06e540c63698f46a05f0a740f6502d86220a4c80d502b86aa089443b502985260c5416350278d921ac2812c0cb0139408e0dd82b09fab0da414d86f11fa9408605a83b3088d13d623584f4a03f0e4c2b7501d83a20b3280dc1191fa140661f98651088d3fd614483511fe9405e0f08f08a02b1ecc3495013816a0fbc13490118e8a18027bbc6c91eed403e1b58372a01b39ac1a24e458d860a54722500b8d92397a7d6c6c11f5940262fd84f29d8f0d94398c72f0e621a9476350078dca1cba7fdc3651ff61cc2802c6e70b4d3fb63238fed110639b2801c0d30349296e36e86d714b540063268e6c9fff07441624ffd824212da7fdc6131d3d3fe609083b309713fde09f81269feb20843a18f13110e21dc2fc8e6c9fe707442c04ff18de616827f7c6e103c222a4788cf1105ad3fb62ac86e11e8d3fae14a83409d2b194474a4fe9845e0d0a4eec3f307e227727f3c26b1fcb02d432882649fc70a247844e598d8a39627f0c61d04a93f7e09086e31dfd3f761f980b50ca2110a7edc14302593f6610781f09faf1a5434e8fd59d8e1cb27e9c1b300513f4636582c89f9f0a541644fcd83a23f2e31b85869f9318d41d44fc784460a1c19b4fc5905e1f027e1c229067d3f061fd85210a113efe14a86b09f7b022c05f4fbb84523a7a7dcc22d045e3ba27dbc1c704a13d761fd8f5c9f5b1b9c7d64fb587060e927d9c6ed0cae1caa7d8c639015a10ba773c6bf1e8d202e77384b6900f0e4c31486bb08d2123c40388031eae202c2b584b50b523ebe1d7859e9f5b173c7cf4fab82ba0d127d4c3fb0c6a0e8c2a784289f3f167c2d286031dc23e7a7d3c1af03a53e9628d8fa382ba38fa7d0c3fb0a3205742844f9f9d4e06ac2c04f9d875e169a7cdc37f07813c1608c82971e0a12b27ccc81310a13e5e32b86ed07ba3e561f5859e9f27195c37685a70b3e08442f84f918782009c7534f8f82ce038a7c6c2111d4d3e2e07c8e9c8aff177c2bf4f898e260d6414387231e9e2202783c3931e0d323605a8c8c9f0f08742f54f8584520d127c1c21d0bdd3e061f9846d106e20f476e8f17102613e4223818b09713dfe3f980b5088d3df625a880f10350cce1ac87c706653dee04480be9ef316b4765c6291d953c1e2878f070f313dde0e882c69eeb220476e87989ee70d341b94f718d8a0b22786c0891e193dbe04480b89edb1b943954eb18dbe3ac4441451d8a3a3dae23985029ed30a1c19c4f678ad6123c40488329ecb18d436383a31cbd3d8e06d80bc9ec31fcc40e4f5f87e213ca7aec5190a053d6e308872a9eb3146c2814f558426076a7a5c21b0bd53cd62358f2387e613ca790c27704e601e2783c48f1df7201440d4ef781f2049a3cfc74b0f3e09c276fc54108f2140a765c3930ad53b0e11283389d83086c2f74eb98fe23ac640784b49d5f036405e4e958442216a1fbc3f701663a52755c37f07893a662a5872a9d2b1cec39f479987e21e6205bc02d016d3a3e38b8f2290930fbc4244e578e263b02725c03b1d1d1db638b876c9c870d547254e178ab23b0a6f1c4611e9532ce6ae8f209657193c75845e98e3617a2448c0391d29223e1ad8e168aff157c2bf41eb8ab207aa43fc6df1e0d21ee38c8efa90f3193c75748778e2e395a439c7131e6921c62ac8e4290d71c4c6f148698e2e32ca418c633106102ee14d80ba90cf1c4c59548658c8a3b2a429c0491d55212e31c8ede90830d3c75c47998e2a1e6225dc4bb1d310cd638b83348ad7155c2b54109805e04222c6c5590b1906fe01881be837b00c40de439780660e5a1cac03307290e660198398813700b404d4097805a025a04cc02d01310276016809c8247010409141e38086078a087c02f021d070601881c0821b00bc086410b805e042a1dbc045076d0ee602283b8876b01141da43bd808a0ef21ddc0450775163e2ac858e8fcb21ec3f2482d90f620b2414c87f1095202e43f880a8f5321fc3d447d390a61f4a3c1c8530f051d6642987588f3b214c3ce47ff90a61ffa3eec86b10811d8643587608f9b21ac3ee47b38f9a1eca3b8c7cd0ee1204e4148812901320a440447eb90521faa3b7c8290edd216e42d8ef6905f21cc43847a590e61e92402c87310092096439882e8f971f2c41247d78f961f5a422c7cb108920063e5880090871f2c44847e18f961f82413c82710851f2641387c88f3f209c3cf478b904e1e2a3c2c8270f09217e413888e8e7b21e439e47d190f21f4239dc8770e751e1e43b87868d2721a4349485190ce) (ReplayFast.packedGroup 6 0x14ec2988a04a3d3191413251e78ab218fc3a351e585360d8c7e14fc99f9210ba215c42b085e18d489a51e18ac6157c1d4419fa3c2067a8f1c4790a8e140a8f0c76f110d3a6e1888e9aa3bf029c1158092a3bb0ecc2d68e16a14f04cc85351db82820b9c09351d9884202ba855c1012155475e20591d380fa474a8eac5e71cab18d472a51d3818602628e8c6350b010ed621b83b4a13700cc1e9874e9c970f7403c42598e0e1c2c07a424f849e182c12c470587be007400b800f0046009485685791dd2075c14c86cb1c961ac4382909aa39f153c33c51cd8af217b28e5c1490e1a0caa8e4c14906551f6e1dc87db0731471e2cc81eea38b0f941d4513b83a644ec0eb51c382921c341f584eaa3830f7c1e050278526409a8dfc37f07b20e928dec0cf081202628ddc40b237301fc04c43b5879e0ed28dbc21d00f146d628f91b388e614228d8c6f10e5946be2ec862f0ce946b6870812885ef052474042ef85de0bdc35851ab87ba0f028d4c7750349469e25983b4a34b03c409442e985d20b7c35851a388e614128d0c04520f9467e007801700f14676006801500f1466e15f82b70d6146661e7843708a142767a1909ca32f0e041d3519587ce13041e04425884a12841d25193856e075a8c8c21d0bd90ae608d82b905821ac28c7c37f098e0f0284bc139212d021e04280870c3d46362629184a31700bc0d287750eee1d7c8c4c74d0006042a8c3c579074d42b61f290aca263082c89850d3805e434a04dc07d0812026a8a8c63322a146160a1904ca3070e543edc7d10fb546061c183aa9e7f3cfc51d50c38916430a8bfc0e9055a04228bec3e5213d45ee2bb82ce8f77050c26281288e971d2c3dd830aa2f301cc03b84ab0752009408d517781f23ada8bac1f7035206fa8b9c21d042a16028b8c3d91f3539a60708e68a2df15b48b6c82d106d3a1e74381eca2d7022476a498f8c2e263a5b5c31522852cbe024804b21092b065608b2f16d60abc55e5165818a2a924c7c257133209524c6c2ab027604224c5c55f0ac2262c4c785b31319458e8b18b9b07a62e9221dd16508762d02832c2af20c945a601c803504ad459e065908380fe025a4ccc55f0aca420a4cac99913292b068b38ac105522ada8b3c2ab055a2cca8b2c20303fa2ca28b1c3d707aa2e52799c1a91e6529f606580d314f942763af909ca2c30af48a1515f810202e28aecb4316ce07e45aa4b43840e07f45a1514b87ba452a19bc85b0f860cda8adc25b155926662d58998a287157c2b29142a2b315a458d479f81a21e7a8abc04500822b9a8aac5ff09ed454e2af8565042e075a129c21704a53d9e31483931ecd454613d8678a29f157c2b184a107514536413874aa29715842b184c10789452620e83e1074d451e13a821d0ce944fe01b913ea28b2e943318b66a28708540eb5141841a07b289fc0f301063b5289ec15b02ae00a27f9c6c91fe544ee31b8e5ea273050c264812aa26f0f74275513586fe0ea2899c20f03dd3aa609f8ea8a26306ac0e942a1854208b419f512f8b4e3e342cf512d8b0e085c72f512b8c72095a878c6b521e144a6372911ca24f0374070842c9c7f05742908e3e8cd319bc334861e8bd31874116822f0bd144960a5912388da13e2821c6530ba219ca238c5610de611c482151218a9e139c274867d9e4a19ee33e86030cf5041e318810690ff156443f511f8cba10fa88ec3650e59446e14286e3105144660a0812ca22f0d94803511589fe38fa79ec74d1e79444e31b8254a08b1c74822508b844e08ac8454e558d8e3952888c54101ed443e437856ca21b15047ae510b853203d4166510985360cfa883c5cd0ca619ca882c6551dc5440e2a28fb2909f216c42751019eae207287fc5430e55076e10b81daa1fb0f941d650fb850a20a2341c3e5074d19fe33f8683101e12da87cc2930d6143de1118330a1eb085c2f550f383a218dc12850f18b7615aa437c82d10dd43be14c8111059143b614b82c6a1d7057423c8fc09fe718dc7f950e99152078441f87b305b9439e2f2802b00f1439638487030d61438e09590e181fa03ec35850df8286132409450dd8bd640142f844338866182421550db854208b41a250d982121d9618587bb0ec9430e1e6837d0216430c1ca50d78c6e160286ac5930785165e2cb84c70789434e84a8748a1a308740a4870d2165433e305861d085d433615e811aa16f0f9431890b6a19718bc2f650c98aa219e2863c6c90b0d14761fd851ca18b180c308842ea1871f5c3b350c18e1a17ba83ec3d10e99108e149907c88331bc439743038832108c30f42fb86061a9417d50bf843a0fac38685f0a17b126425286b0a1770eb41d284eb003617846e950b99076213a85bc571074d42d614f8299065542ce14b829d065541ee06b907aa1630dfc1d290af899e3e6a856c579075142ae07f86b0a153036c05c50a781ce042a852c7030be2116c23183a700363b6a851c1af03ad42862bb81d6a13f15e42f8509d8212001404b509b8b2e17b284cc2ed05c61ac284bc0e9021542563af810aa123015402b81bf2122043a849c1e30f0e1dfa848c7850ec9423e16981a903c5423631b861f048e1602845c299005115d62ba84a507514226040908781ae02e2842c6ad0d420c02841c21303ad4206365811905920b3483fc21503a941f637582fc9db7))) (q (q (ReplayFast.packedGroup 6 0x41527d4c5231f510cce29b83329e0f1aec7834891841622427e9c6571fa5144609d851089df0f842774a278622289a868c13b22fd026e064809aa0cb07dc83250cd8c66451a860c139021542d610e90c09feb14dc7fa470582861c12255c2170955028610b80a082e70fa40b950a1842e4282859c215232542c609f91a4a15f085c8be50ad843a472a212c3e30849429631190f0931f18144c75091828a4332211c315084521fe324887ea0e318bc88350638426418a837c0c920e141b606a906ea04f050483650018a7e4002438c6d910e102ee37580ba90831c5c42044bb870612ea805c3d922693f761f1914e9f9b1b247e64e3d87b638f2388c6070e213ce60d58f389d470f647514e9380723a4a7e9c6ed225d3e6e855809102c131c60bf818318e1073e14c81ce9e3f3b6478f815506893dde7568fe49e5714d47ee4ee18dca3bd2734c2291a630d9443d4d2f9cc61c8a68bc29306223dda687c6f50b4d2f1e0b180e295c70864795479d8426074a3c1c21b0be11c16265812a8b2f3d3c3d582d68b270e948e883a88afb0f9c27544ab87ca473224fc49f09561ac22bdc1d32016075220dc6c10b01105e06d8f6e814315e40eb4085810a34bc1e98d33082e337c2a78cf71a6e106c0428d2f07a634cc67b854f1a6e036c0504511855a043a20bc0851a5e0f4c20b41c19f26179a042c1c119be021469883cf082f34cc2a78cf702fa34da138c01b075107060428d3107a234e41e78d330076015c1e58ae315c233dc1388c9d01e6129c0a3811b02c60a9c5e385111a12105c2b3857b0eea1e040e091750472343c68b804b04223c522bdc05500a2069220bcae115c60f2c0428d31079e34cc1e88d3904e2327407984a7028e046c2888d0902c62f1c67b805500a20eb420284170aeb3d0c8d44511828e129c2bc8217215a0aec16190a507061ac2138c0851a620f3c6998cf700aa014402b83cb0a22020c06f8421097a08cc2ba8d17034a1de43ce82710cb211922bac0851a620f3c69985110842037c1e88d39079619c42324511810a34c41e78d330aa204140ba44ef8076037c21080790983006c1d3441d8dd2133220bc4c1013902161e5837f010a105c24283a5083a337c8ca8d3708ba106c67b441d8796021420b848502961072260c233047206cc68b441d86fe0e9420e842102e1105e042837f00a20f2c20b8cdf232a34dc2608bc700fe42c4202841d1a6a13bc04c875b0f961442260c37f084210948df84a702dd12f606f91d8884f086c734441f8122023c30f441799ee105c1bf8085232a34dc20dc1871ede304a20bc37f010a465469b80db014233da0d9c0e1043619c414041738ce23b02053cd370143061c609408595c634cc1bf83cb07ae34e42cb8ae1010a46fc85e80a101fe129c64e83a70ae2159c24280a71a12013401d817300520244044808f1826187c67b81870b2634dc2608eaa814334cc04291bf094234d42538c9d090a01540288cdf01d2042c3b18759014246ec5e340a1814e342469983d71a7202148df848515c60dfc1e5859715c242f41d38567094e327466f81730ae215d4026803b014200a404380810b26304c75584c1032634da0b9c1a721a242441568d208143015464e8cdf01d2042c3b187830796165c6848ae315c2008c00e910b053e06cc8e591c71a42343c1569174810b0dfc1e58d3307ae34e42ba859700762b8c5708173084a106c21380a1094e42f404290ab02dd06ce03782110436343c68b825b0172304a042c04d036602147e941b3a1aa187a050c173084e0dfc1e58d3307ae34e42ba8597014e013401d8ae315c244d40508c9d028e03d408d80ab014a3b6c014917321d9028667b83cb226a34cc1bf8173084e106c1eb8d390aea165c0538d09009a00ec5718ae1083e12f426086b103660ab469091730e1a052485990b51cf6028401441b39a6e159c69983d71a72015402b81b3082e45d40df8d0f034e10ae77081ec882f01541e58ae315c21e0c3b18109030e039420b8c12836701345718ae10b32164c68780870c3e45d40d9878300521d8c0728108883f0f2c89a856707ae34e40538d0900aa01448e18eab1a4216641568d0f22ea1e048d441738a4e05ca20bc04d21aa187c0d9808b005105ce1bf83cb1a660f5c69c85750b2e013401d8ae315c205cc2158f9b07fa12f43588175028e03d408d81cf852e00a20b9c4a702e9029e1bf804d00760f2c5718ae1014e05cc69983d71a72461c2bc82170b2e42b485e84a7094206bc38290c5219e075476c86390c3d05ce053837f009a00ec1e58ae315c2107c858841d215e105c89a90ad0afa463c7cd8ea3097a1ac40d781cf005203d48558172839f073c7b18c12839f00745708ae3097a1ac40d783cb016215ec047861f0b36194c68781cf204e095407084db2339073e03981cf023605d2813c25b1a2e0384140457ba3be024c30985a12262082c8138ea6883f107c2bd83a6a15f0f2c85750b1879642c2053c3cb014e34cc21090b0814f0dfc8f8804d00760f2c5718ae107ae34e425391870af2085c2cb8705217a06bc0ea80a7005147c61e583a5215a108469c83d71a6547be3778d469f7f1c747df51ed8bfe17e43f9883b087e19742c64e839f0a3a0c8f5c15902aa3b52207c3ef081d289e14982c6940b0f6c1e149ff940a27fc29a8a26940b) (ReplayFast.packedGroup 6 0x99c43b52d186a20a240a9925097a33a4c180424197a20902874c26b21d146962d4844923494b3e29b8f7520b94b3631592cc9df7124477d84f2a03f18a480f8ecb036e16a47648674a59b0a1c1a490f1037643b2965c393091d4b2674982faa58f1ef441552c585260c4417e526182a61c5c81592510f82498427c4ead9fca3ab482e52c38b9a19d2960c65107de1d1a93cc3f324f14afe3098254a57b18bc72f518fa30e463c28152bb82b6100428552b98c660952931c55924c54ade2d6903ca56b0a840f652b382ba415a8bfc52122fd47ee0b78175010605828fbc1d323ee47ea958cebf24d54abe37883671a8d46060d786b087030e048c0850aa55b18741ff840122d200a292ac61124a93d6e2a391048a0b141428386a31eb54aae16c87b31029431e94c90c6a4ab11e42a3850aa3c7478c308928a9f3718742844f51807200dc16647338d4a1cca3bfc6f31f350a463f48f570aae18a492a8f50851f0a44147873b0efe06f279ac5331e69402676e90089e3f1c5c7288f1ea5531bd43a052a79cc63c8a27ace6309e94a9634d84cca54702b40b852a1883e058294fc15d1fd54a2e2a38ee29e3f4a2c7a74db1990a35040bf8db09d070a541148e831096071c78f521587c20eb24aec153242925664ac85ad12b94a769238430a1f71b5c87d529b8cae167a732c3e30759103e732840ea4bf11ac92f5299807600e42c3520d8abe4a62863d20d218d4a667df829508f63e6c8638159039211f2783c46b1e0d4a5e2408fc09b3f2f5c6d184091b3d4a56234923ea52705740b8529187f641da818c5592061397631786771cba1602735c6f71cd54a3e8df8e5e88af115c218528d88d24972945c5fd0d1e0cc2944c569072d4a1e36091f0a50b0a541a2528387ae1d32940c393081d411e3719046a4ff1b9c2cf44158726105293ec635083549ee1d98c80a4f3194442d5277809601342d352758a6a3cd2884d109136d21960f0886488a31fec22852738296453a938c1ab03d91b4e31f85b30da6163a937c6370b0549b628d815d222149ae0a99220a4bb156492e400b8f16002a430c025004e218224ac44b081d105624a8415020a02540b550298d8a40a2934c62b0ad5499e2ac864910b5224644882c4a4cb11e435852638c921d1a20ac50f0829429637a85a497e30e4c8524bed97e2101c5f644f78f8213dc930c5fb1e8d497e9289214a3b316848ec85a6a4bb1b7c7a3525b904a1d42925c527015a4934925525988d6191411287170c4a485491586850d1e494292bc6570dda168292ac21f10b5494e079811aa4a31c5c40d88211e8e3c4c2fe8338874b0f8c1d252158a1e4852927c6df0b563e061d98f8110fd493608a8caea457143c1f8922aa49718e430990c5225645a40e587bea493374462781991a09491e304861d04ad49168448170a3eb47d40b05243807200d4127523b82c203cc0ba50c7a18e48ec2c05241870648ea91fc6d5096d36960e78da488af115c1d4523d9f9a3fcc91dc3e5074948e6312862313dd48de0128160a46b42ac0b0501d8d92407273ec6311cf948ce2ac8a568adf143c2b7503b8dae40ea918d1bf0b0548be3798740a45b0374057522b9d7e4852914cfe524423b743c952278c5a216a912c163057a093a8edcc45033233ea6e6cc4119ee06646d34d9981f2476a694cc4b1a0206646e640a7814e060c0bf8c7a98e331c46cc8cf5033230fa638cc711a52061c6084caf8a4e02b40ba4bff993232bc0cc8bfea4472f845d8819917854886235853507e613e290fc5350f3148762d981eaa437296452285ad149d48662dd8a528b2f156437081e10b2d15be35d83930ade48562359214a42f3d5c3f48f50a42b0fc427b5213905220aa2b7d1010add484630183ab8c2210a21c0c3810755483e1f183a89b4b07241634d3582ea03747274c7998f236940bf8d34a41b0724014520b87020e92904c51b2221481e36085cf1f5a48162c0858507b20dfc31a83a4a407051c08d5201841e07b27cac4eb226e3e528ffc5ab14ad47f60a18128a2df45bc2814a438b66290a1c4c389090547ee2f78580a3f344b42f78e5ea3ef47c403b83e503a61602772c64907663e0477251f58042120a8f9c71508d63d3a8f8c587225a074a8efc83b1dc947661ef85f0a3a309e48e6c6330cf1472e112828904c3078416b8261238f1e5c3d74fb7844e3eda8ddc1410251022e7bd80bf01160d128d2c26b0cf5465628d9193a30e44f428285070902463e2008028a31707a40da518788fe0ffc281517f87f602b431c8430a2fb009c1c38fd2a2df1aac30f514f852a3e123dfc45d0f7d451e1ff8401227a00a4088816ea0230fcc8088fe4a26b18cc1148250866f1c5c19b5115843a17c2886c6e50e593c460f08f11221716b44545109845244220cfc64f0a7e02d40cf8722a20f11e488650f78c4616ac8b790f69e5f118479750f78b5622a27cec7f30f2e191405a8fe504d2198c0ee8f9d088943c6143834921ed43b635e87c30f823d5c3d2856d0dfe0ac2874c30706e1404e3289012a1cf04e48c550bb8bc6439a806c3e321753e6e38e900c8c3318647cd42b9828a0ae286cc13b21b142362af908c9f0314d47c04ffd8dc63ff27f6c7131fd939ae38e8e6a9ceb013473a48498c4a2122721c7171c85435637090e889f713ec88a50558dc6)) (q (ReplayFast.packedGroup 6 0x13340a190e1024d4d5e2d990b889ef0d4427b4835851220d29aac3e715c544162a29104a5f311ac97c4fff82323ffa1bfc37f074d4a3e7288edd251d4d4e3128942a6a3193491351a38a3e468a9a2c5251cb54d0625684dd074d02860d580a0a67f155c31492da9f533ea428e533ba216286a99bc61108614b6e38b864f044a216a158c6b505120c240dd90f106920ac43e0528f89f217fc43b4ff587c612b22fac73506a60a2494785f5146e4cec81545f58e6a4a3c2fa8a1d1fea0d4c36b91071c824cdc0a588811ca22102947cff50a4e0d4c38f86d70df60cb4168845b0c62227498483ab201e0dac18381491df20dd4135827d04fe3c948cf832b003208c42fa864f239623c448c81190ac2194c93b91fb0d3e39f21d5c63108b60fac1f183ab020d3fd639a86d7251e27cc2fa8a1d25b628dc1f885371fea054c27c846d099e28b299ec0b50fe94b6e2928921124a0d4c38f8289065a0b445079001110622043d68e51267a258c96d8541145a048416c8307201d4b6e23985250aa6465428183e709c2089c30484651e423cda2fac6d7065a1adc96d85f49eeb3dd4391533d844643c419c899b0296396a953d3390a664a9a947c71f065a0b4496882d1065a1c7c8078307267a4cfc37d928f2682133c2a453418a4a0cb4807855308c2118c0a4934104fa47248cf811923f54d06196931aa51f1b5c9a29341251d4d3e99c85331ee94d363cc89dea67b1c7c19682d125a20b44196871f0df6403c18384ed0bea146c99f86d7251e11cc420814b02e205bc28481190802225405752dd82422542947c35305124cf44f389f91292220c96e90f10f5a155c2ac897d05ae286450d81dd0d92194c9475343824228929a0c6b725b54cfe99f8f1311120d4c36b934126864d1499e868125b54cfe789888906a61b5c19684ed0bea4cfc99e533b8e6a1b5c789888926754d2e1c684aca6930c84807534786423cba9a2c32d0bea285a9a1c3530dae1f0478988892686285c99c89f8a6871b5c1448717065a1adc2fa846b1e8d17de78988890f8a1d0c236852f0e4617dc27c53419e26222499fc64f0e46133c6fa533da00227e299dca0f267319342998722a66f1cd45168a0f266b193429c8722a6670c246385331a3a219d42ea8f2ea657146c95d900ea647019c08a8d34a63f4c7c992925d912a0de22fac5f524ba4cac991871f05a21bec996532f8a324c2a996c27d2392403a95dc149264d49761a9925d05a24c8c992827904fa09fc38f836b25754c962a0851b264a4c7a990c6090c2219d298ac73513352256037806d065517d692e93210bea2252756c613225d17d675687350bea09e498a89509d5b09ac11183530e3e1b5c16886fb090a146c8078321264e14ac98a8ead13f94cae39a85f4912b1cd42fa837906420c7c37d84850a364c9c44a93291e5e4c5447d5329a38619ea2fac35305121c4c36b86b7145a14f423492e7101a203c2fa53278afa154a990d25d0e6a4c8c99093268497090c125861ea64f0d4c38f82d106d64c9c13c827d04fe4aee95d8372a64f258c13b931ea6431c7c168836b264e09fc13e82d10e3e0dac1198353201e4aee883854108f2146c95d80bf245a135c0ba93211d2d4c9e119854106e60c7c140851b264b03842a953238e3e0b4498d5321a60a23a298fd1070a82146c2a984d708c94c76765886f90de1c0298dc36b06e9497692e89cca6273a841bc525da626497298cc0f324054b3622d867aa4bb0d4c14487130dae1adc4c48309259a28942348735146e193c793872311061eb4407882f24ba0b5c25a8701146a07741d785a925cb194c2d152cd93121cd451b92cd12aa1c7c16892d186d63be2966c30906a60a2436b90f1259a1f0c3e08a3310761eb497282d725a228d2989c735262628da98bd1710b454c4e9899315144942e62ac90b911514c561a982890e3e1b5c168812125ce4c068078815060e4c02989c71f0dae0b44807832105a21c7c8078307120223fc1a9836b0c9e0dd41358f25239628d4988c5d30de6194c1df859ea61f0c1c1bc530d8a4e4c2e22d8552a09309b48245309814a0ff421751138452444a983c1470591369609f812a873b1b248778635085e10a4052839d1b4a00a2982c0b50a7e321a981c0b52031412e184904aa4ab495494552138d6e155c90950c78d92431a980c7b305b14bfe32986f30b9a167a979c289067145b6885916d1ef14b2e35b92caa5a3077437985cd0e81455600b92f289ef0a2438a815325a213dc8aa52e984f23bc430992e8a5fb18cc33a52fb8a5641522fac8830bea3d3a96ec64d20024b7444252c38ca64b0a97cd2d124d54bde29892d2a5d318cc13c867523a20fa49748378a52f04bc775929685631e9415852f58a424a8a979c05f02354b7e1ad855925bd4bc60ae8342a5df086474b52ed80da0a02975c62d24554ba6190831f1e4a01e422f8678a51f18bc2e6928ea427484c5f850cd842a3b2486652cd86a64b32947d28f0b454b9e29e9054a3bf477c40852e58dae078445486ff05ad3cb64208f2d1151223e110888ea58718bc96152e382963f02970c22525814b7e0f090128beb17d43915155a2aa0ce296ec7170446489e1f792269ef31adc7bc52db8a6e4b4a96cced104d14b5e10881f0a5ab078436952d386a20a2438b846b02a64b4427c85ff0bf6) (ReplayFast.packedGroup 6 0x28649358a0a89eb0b041a686c90d8a2924368890d12121b2c50c84f51f4a273c0ab89b30622282c3278379016a1c8c135906889eb14fc50542c185821b243628a490d96286436890351366055c4e7929f1fd628cc0a5864f06c214dc27a872285831b2448689090d96286428693351466143c4f7837306ea0b0418f8caf02ea02ac14083ab15c54cd636486c514921b2c50c929f139e055c81a89b2a667287450f85bb14314cb62d985ab14914cae4e689c7139e3c1c4e0531f8caa4c6e37290fea60f1c341bc530184f2176433d514da29a172a97cc45b25214b4e13c92b89e6f18cc79b5235883e48d2968c01d02514ade0448160a36f0fa48db52ab88e6145c28145818d8e1602950c6d1259d4a6e10681b11d4d4a5e3f984469e6707dc799528987c600ec02380d915c5497e38584bf0d6148ce0a59284a2cf04643658fce9e4711b42968f22a1170e3408284ac837306e48b347c98c621f224c3c1191f9a261c80e839f2115484e07390d2a3170fc442d50cd84ea43328a3c62b256d42d61ea92889cfb1c6c73e50b38db64cd2829c6bb20a53b2e35d8ecaa07b0a748c54ffd8c5640f27dbc3eb21693e760d790b29e0b1a747824ee38b5216b42cf8a56930f18dc08c8fcd03a2095c80e839f0146073a2d8c62b207a06ec2d849838b5a291a207c44b081d25fe2a186030c1221be87f86a30a0521462a28ee289ef0de413c8e4e86970de433c831f268d055e0ab834b0caa1adc24286d70df60a2438b910509ee146c2a193072576154c9938fb31ec6050c428846918e20c2437f90b9132d2146999898489ef055c1a5910509ee1adc36b82890e2e28949a1846906a2214418386ff06f209ac11290b9146a3ecc2958a031ffa3f943a288148697055c27b834b090a1bec437897f0a36150c9b0497f89ee055c4378a2506a211a451b86b726b6089432b86ed1f6614ac5018ffd1f3a2042428c35108d21adc36b828910a20b642ac87b1146a204c4c38fb290df4d7c411c4790a8e4a2c158c51b0c22140a0abc8230bea055c4d083090562293427b8a3b126e24cc35b86d70df60cb4168900f06a222544378a31265a2144961923290df146c2a0855326aa4c6a411c5f502ae268418484f714761b5c37d828905a20d4498f882282af17d41588a4d09ee28ec28d834b126e121436b86fb05120cb4168835102ae28c49b78469024214ac9808ffc82af146c76f91110c1210041ff8157218d0ac62fa86d7069627dc4bf89a1061221bc52e832d05a20d4415892d112d121be35b85bb10de2fc24bfc5570bea13dc51d851b069627dc49b89330d6e1b5c144832d05a20d444bf900f26920c1c18f88511e5e28c42a0855292ff146c49b89330e2e29745f89213105611a43de8a311dbe44449928609228e052c7db8339044625a2428c2890e2e11a409093768a273c5c3e244f78a2625fc23586b70dae4414428850f09ed21461a586b70dae4bdc4f5451388d60d2c35b86d705120d4496981530a56497c4bf8fb313e60d2c35b86d705121c5c9ab89f08697260c428834b0612121436b86fb0512144c2938351252e14ac2a18a25268611a49555297a576154c9938f63028631c24c1c4ed10a21adc36b898325ee4da291fc527015a18e4657817101e64a82575c6ed253521461a583090bea0a244bf8a3b06a21b5c8838823946211a40908a1305b214ec3d88813247d0fe622d842f086643141fc91c5020d1f2622d86788a27441c882935e873b0f8c275434b869617d44d08851080a1adc36b82890e2e260c4c2846925ee144c4c488230a86217c7d9873926ae265a1a5c8510a1a101435b84850bea1b5c37d8289073a260c9b9936d08d214ac2a192d30a26280c411835120aa217c3e48811101a1ce43cb8f1f20920d2a4c1c6b70dae0a2438b9107220a15149af8fb308d64be4507935714190e7628686b7090a17d436b86fb05121c5c19682d1126624dc1a8897f14760fec883932b26e614ac234812120aa203440a8f4f0f66155c16c8a4d0a9e0c1c1ce497f8bea1adc36b92f9142521464288527130625fc23484af0d6e1b5c168812109ee26242a192971a9e14ec4bd498390a2149c4bf8469095e1adc24286d70df60a2438b82d126da14ac2a18983268648fc4068f4f1fb62baa955d2ab247d4dde80a82d890a321444bf537587564d2427548518a4e11a425786b7090a17d436b86fb05121c5c19682d1130628ec94b812115d62144409932b130f14ac7fe498388d21adc36b84f692ff4dd42fa9377130e1adc36b898312fd4dde9bc910726ed4de62fa89a0a6eb4dd49b9c5270d6e12142fa86d70df628c49b9936ca6eb441c9ba9377a20a1adc36b898326bd4dd688386b70bea1b5c51d898388d613da4c0c5431eb925fe36b82890e2e25fc2a18fb31eba4c344c0846726ae260a9b9c54326d14dc61a48968a6df4c9c95d806700da051c1bc8175058a0924727536d8aa64c9c95d930d08ba01cc926936b85020de29b4ca2525f227f2983c5430a3643fc99392bb0d2a1a9498353618aa64c9c03a9360a40b3ce4902536784260de29b2c28906a205dc19c53638b9a160a207c3ef081d4d860368464a5b3078496c910aa6bf1bbc2a2872f1dc63ecc1a6863d146e28d450180b525aa08940f092d8a6bb1d14134535b8dae0a2438b8a3726ae28d29acc7190dde)))) (q (q (q (ReplayFast.packedGroup 6 0x3b7432791a50a364c8c28d827f04fa09ac34e8695044a3b347f281dd11d223941808f2f09ee42c42a0935ea34b08947f2934d140540e60d09019047a0d6435991a50f92194c81c930f0c8d469698781a10ff2406411e83590bea1b4435986950c8e40e43299277234a0de2927c6530c66490c99851a586220c7c19088bd134e3cbc33d85a9263940e60d085f5125626d2323c6d10b5a191c38090670e4540660d085f5203209ac39a892b136d40660d083590e6a40644428797044a407e7f28a0ea0330684368905c9f5f0fb499f4fab8d921b14365869d0d361a543188fc1220e0fe40b1933526e93c761128e569d67194c7d747f98ff2068436886cb138e17d44d58eb3129227e4188822306b2193439188850f2e3f9c1bc4eb38d96068448586cb03421fe44e385f5135609e4495c31106f11fe60d086cb0ff21cd43b88a1c8ff3068436587f912171cd450e47f9847a1b2c4a4862b03421b443898557206e193c82e8361044226ac442885b0f2e20ec99d86530ff21b2c3e48fe713f11fe647888ef13ce0fc47d28a168f8b1a7434a831106020de40258f248ee31b24362869b0d321a5c34a863304f2490c1bc919b063e0c841fa8ec91e5e118433a92770bd91d0e188836a8a4318cc13c901e8763088c1ac8334851f089493c426fa4a213e20d0c26f0d8a1a541478a5f14321b141478a5f0d96287c1378a390342275c0a992af137628444208f1d24d50686362826f051e297c34a815186ca351a077c0b502421b8c298846b0e2a155c7838fdf1022203440a87f31dba3d3c3b88f2b20324884077828b0342034c1e783b102a21cec3fc8454857f1b8c97b428f86c21b14147890b12cd0a3e3628a11016a09bc11e86cb143e0a3c3e28a390a6e3c1c4fa86310a42275c327869d0d2a08a48a7814b244248a440e88210e8609ac3cb8771110e094413481a320020afc0ee811d060226ea485c6c514221f1451c852113ae0a3c389823d0aae18ac93c8885200240dc4dd48898a4e10a242cc6dd0e451f16362852113ae24a44968fa48a431b1438986cb143e08f42ab86b30d3a1a6c34a85210f8a28bc36d84690a7a417444188871e8e1dbc14489bb10b228e49718a11016a21e40d181dd023a242a42cc6c50f8a28bc29e86db20ba220476e86cb143e054c44447c58d8a1b2c50f8859147214dc0a9892b20ba1a2481587c50e862222495c6c50d96287c4408edd111348845084859a20e148636289f50d8a08f414786cb143e09bc50886290c9e1c4c2ab80b507de4b0429f87531c8e20ac78b87931d96110c8d28fe487eb18cc76486788663148421442918e2619341f7885b0f86221481c8330851f1b14147822112cd0a3e362822513ae453c0a5826f0c661b2c50f828f147211ac2ff85f90e2624a4496823d0a6e13e440e8e8313ea143c148428f8d8a08944eb869d043e3eaa137c26f104a2164415887d1112493c3628a5926aa28e493992b313ae08f41ac86410c460a3c3328a11089642cc9ad428fa4e60c44759426f9112493c36286cb14b24d5451c92732566275c11e8a1f06b2188c49589270e26155c15386b30ad615b4765838f13ea441c5178a110db611a4859888511061e5c7a382251fca412496d826f07ea0a3a444d24f0d8a29649aa8a3924e64acc4eb823d06b2190431187130aae197c1128a111fca1d14444860121660fbc9ad52738d8a493c52c9355147249cc517910713ea26ec508835f0dba112c1f7853f267949ce92786c513761b7452c86cb143e1c4c11e85570d6611a4508853906be400409088851106221c3cb8f470ede0a244eb80b52092068c9398966a3bf477c25c535f8a36154a747c6990d2e3a0c747535b93ea441c51753558d8a1b2c50f924f047a155c362869d14b22844311935513ae0fcc321871306c24d6c910814b229e0d144b3821f04da40429adc713103a1d0c42d8887043e400482089baa6ab0fcc11e86230aae49ac96d881c90a7214c64452b18b5621fa927d35b26aa1b1434d8a59249e260451c524f847a188c36286cb143e155c34a87151422190c1f9924f06ca275c11292b0a49f190c3978f1b0a8a294c9278a2e9f031b7c7c0535b8d8a29649aa86c50d96287c4fa8a11089626cc1588a38936726cc90f535781c211929aac6c514bd10562358414a68f149c2a9533586224614448830085871484056929122fe0f840ba82c3022a3c841274e838c723a0a8ecc3df042e17c2834cf39039647627ebc66d0c3d3a0e9258e8286e308341b84e8fa49648fa738c69d0d3605741a2861d0a1534be29380ad0c720fe250cc65521fd0ac634d86950a860ac487f49b39ec23caa485c3110601219e39a8a44858314bc6978866847b1b243628a490d9628643598695058229345058fd713663f544e7823d0cb70d9c397423d844a0d5432880b5120e242c29585450a8628a451984690daa1c541f9815324d648a4747881d1036208492887970fe6203c3b8868f04d23cac22392951ce249e40fc83cf023e08f432d879e9faf1b243658a190d8a29241608a4d02ae273c27ac3651fad0b0636484f5146614dc16086c514921b443658a190d3a1a5482e888511021fcc76e9069139e0d8c4d98a0b244202d40a590191f0a0d1486d83af12b6184c897888f148141a636486c514921b4427a8a330a6e41744408edd0d96) (ReplayFast.packedGroup 6 0x31ea04ac28b058629744998937034208f436486cb0d361a6434a80950c62191c28c91071eba3f0480583f90a5619443f186530b4e39f408387c9253608441f2824501ba01e4744881e812b0a2c04a823d0aae27dc3148ecb105649cc4ec871725c10b0e1458095047a1b24365869d0d36201c408834105861c5c4ec92b3011626fc42e80b513ee2abc1c990fd15410b0e1a0828b0c8608f43118933126e02542ab869b086a3e6c16189d913ee089476583ef24b521768838f5d25f628c221ac28b12d20d04403881103421964321823d0c4602542ab869b1f3627640ab8223137e0c4481a8379069a09ac992904914621e4c3a286d50a763ad4723885d086a19921a0c807103a0a2c321823d0c4624cc49b85570d3a37c451d87e707e6487c9359221043e27dc4ec814b1c8e3a3c1a08793111225a2403c8911be2201a448c23d0c4602543598f570ad60e3414581a117e227dc3cb869b22fe25a47d089d902ae26fc81a8889869a4122403c23d0c463d5c14581a117e227dc49989370aae28ec1f98e951d1e25a21c7c28b14260a2c11e86c90d960e3c31587f99a5e25a21c7c63108b6184c145867904d637c430e821f047a155c1c7881d24d648844ec814b1fd60d343289010871f116c3188095047a1acc7ab838f0ad51f9e51d926b244248cc4ec47e39426295c9288a3086630fec19847718f2e3b32345c6d51d69191e1fd863108b60cc2220c9d902ae26fa04ac28b1426110404a85f38a7628c204ac4410516284c04a859f8a6a28ea04ac28b034208f42dd8a5d0b5a295c32985a9012a19cc30485218a363b7a220c695047a068414586cb144216b452b85210b76297432986c9201616a408389f70d36155c3a08629012a167c4b484410be63a4c6ea8f070a3628ea2f9c52b0be628c42a08f07147517ce36a8806888311045094095847a0a2c0d085bb14ba116c4fb86291426112436586950b5216b452b87411442155c34d809508824a043f387e3100a17cc11092c08be71a2c965444183ba143c51d8f9b13b21c5c111841186aa404a04ac28b034208f42dd8a5d08b627dc50983ef0d9628841c9862908921a542d485ad14ae1d043298933126e25a43198675041a3cbc22092810822143404a811502e91106145865107de1a540d0823d0a420ebc3f187ed016a11022cfc6330ce514862d685bb14ba295c3298ee287ef0d9c78d428b83420a2c29f83f70e6a283a1fbc7f90ee20fdc11e86470c520a2c0d0853f0e26155c34a89c511ca23a432785f5044a26a429083ed0c221d1c4158ecb1ef216a4506859f077e17ca290c28b0a56148434d8f588ff337d41454771851614ac73885208c8f0a2c29585210d363d7429f89de8be748bc0f384db1e5e19f2290c28b0a6e0a2c29f8a0289fb27342fa89ae87ef1b2c145853f13f10e3e1c68888870326dc2fa89d2851b0d5c78e428b83421b4411e87f90c8e1cd414589d3206e26dc327905d110a220c44087f31076203c76e910b25ce293c516828d13e63c1c81c428d8d3a1a548838a37141e11ac1f984f9016a111c0a583af068a436c756428b8342191c3fc86d10e2608f42ab828b118a23244e2828d139a0fcc78389c120ba22149748c7b12810a36323828b0ff206844e2864d0da208f436486cb0d661a7434a828d0c62116c28c910707f6272c214905d08d20e34805888323ba20144e884930ca6403c2d3810523a2470c448428d8c8e0a2c3fc81a1138a1934368823d0d921b2c34d89c107260a341c789cb0a82142c1c08401017e02d4645438f9382232446281a1047a1a6c34a846923ba274432988070a1a1424304840106961dc480c428d8516191c3fc81a1138a193446488c5047a1b143658695051a150427e89cb08d247744e88771071e0de418f83211e5e4ca21c7c65326463e52146c6470516232446286c50d961a6c28d935f0a064dbc23086090c22136c792834a851706843fc86d10e2608f42ab86b30d361a54327905d110a22047ab828b1dba18a43cc8f791d9614842d4828d1f36280a146c7f307de02d474a84471d66257a145c64f03421fe43688713047a155c3598f570f2e20ec2f992e311ce23a447188e513be0d7c736910b08b622045068653201e1f2493991d10b52174c1358a03128e49a479291f30c5608841c8838f02620a2c146856d1c8e395c13281f707ed17ce3b8883b0fe6193c81b81a10e2608f42ab869506c202d42f98447075e2cac63dc62b1d292cae368893d1286442c4af86530b4e1f240ee826b165517ce0d086d120ba220c40780b506c21e5c7ab90370ff217fc2f983ed07e63f9463d893d12aa250c97391a498f71a6c63d8f9b13d931ee135869d011608f4359863108b619ec2d492690ada0e3411b84290a9631ea971d037135149ce34d8f9aa4a311a48ee51a5a20e254281cc9d3124224947d28a36a03348b40b8500f8ca6041a7cdc51b02ba3e6c94247c5827a0694780830a8e870de43a183748c8f068480c823d06b217d419686d10e3e1acc34a903904d6469411187c5117e22f49a4900f1e4a0c1c72b864703ba26d42e98740a34b406413c826b03420d64368822520ba3eae44287971fca251a3e2d019207209e4196871f234a149c986889d07563eac2a484c509b61f128d2c1a106b21b4482d87f90622406481c827904d60d6444288810f2e)) (q (ReplayFast.packedGroup 6 0x3d622f2ca7908162e5209fc13f062226848a1898f0c2e157c75d90410bc93b8e7fd89a09d77185c3028eba95a3157c2b0821d07ca17b2545cad1151605fc5794b3d841a211a597d1eb0689179677e89d889a32d8c59e823914fd0c7630686050cf104fe356898f06f23e6c34c831d058e2cbc2f28ac1006e3aa4858813f09a23c922f2c699063a1ab416389a0863b263c2af8565063a084c13c81d4863b0c744c7860d0c0a3e8410b8ee2863b0c744c786a10d321c3c01c8b2f0c1a157c30285650bc617943e391510cf201e40a18f9a863b263c01c8b2f0d320c746f150198072185c30282550396037c03c501388420e9a488c55f0aca00e4109891103a9402e2b0856309920f127fbc58b22993fae2538a4a9f4318343028674925f24742d6892e9f3715842b2914121093de68ac8b08931f1a6452e898f0b523e82743d1ff1499263e7fb8f9b16ea3a1c15386a10d5a157c4c782fd059e2d041548b88931f0d8c4ec89331fee3e6c5ba8e87054e2cbc35086ad0abe15942b18b8905560aa41a48acf168225a4167898f0602028c7bc4f9b9d0e0a9c7fb8f9b22a62b047f58ea89dfb3fec4b4834916653a1e2af85611d0e26847988ff7165e1ab41a586170abe18142b28699058e43bc3e38ed501460952743cff7165e1ab434c893313420b24163900b03963bf47438277027e01e426b90b09dfb185c4998ff7165e1a8435686050ac215945b3825503da0c0477e80f101023b52805c6991fee1ab41638a5d0abe15944b481d5042609b45b34ff7862226842b0855f0636179c52e8a430622450c5a0861720822e248308ff71ff729340dd89689fef2e2430b860504a2095c49b89d906da44fc5c8832f160d3fae7cd85610abe179c7f4c4d321613f8e01882011e792a8630a860515413e867948a429e1715942b18f0a9f3f03443e24f9ba10a3e5610888469ef303c40144a438ac2290a785d13d1e15292e1f191e09487290c2dd85ab14a9290e2af85611486292a743c6170c0a15842b28e869eb3084c0ea496583762592743ce87210906e658d8a7915fa032c09c81b89e6700148604f3187d63d2a78ec0f922d53bfe1f585ea9dfb456c5aa4de785560ab46f34ee7850a0b5a771c6791d9b0fa4473490b9216287a762c3e71e613ace2f185e500f13ab6377847911c13a6e37385cf0b493a5632b86ed24ed3a3e2e8927e9d13083c7534e7d89b22962470c049009a133246fc8e111be00a2738c1d11e95068636085cf0341392e1ac905d1ca63b0a0cfc361033d375616981e29b3b03c47fb4d31809a392a697c0dd01c2433a696cf09238e09a2420c65103c23b12410c141209913e60a9846d09f220847898840993b08641404c8d8a763232397c5450e5d31ee1a88fe298eb02e47b78fe898d305e464345f98a4e10c22fbc52f08da17dc9478339110217e439143db87b60f12602c6db0a7a1c8a343c6df0d0d2fc60f48d0e965743c472990b2955f11ac7734aa1814a10c2473c5610abe17b2463cf010349224678d81ec870b169c2d083852381222610e832a90bb025479c8ea7041e0b1a3e3c21703a91b2e64e817f18091b2663a8d9d02fe34b2359cc6902fe3482343c6491d89196e32a8d308a33020c01444f58e364992207c6910d0e0d5c3e38ec2871f19241d985590ea2391c76787ef223e21fa1a5c095007200dc165428f8b4e47642d041a18dda195c0d08aea851717347cf81a1a40a1682077c367083102561a580ef14061a5404a80ef071e068414589c502ae14644d4423d86ce3a6a077c1a1071e0a3c2348095047a1a5407784f50a76103a27ac4f50a33150c32d44f587ee28d21a5c34b01dd103e32491dc8697025434a838f051e11a40d086d5047a0a2c9578367258a3a6c1fb872f0e5a077408e852b0c7a3bfc408880d10763b741a583f323ba14644e8434b941e1b4c50640ef812a1a541c7828f08d2068411e8557051603bc4d488bd134622fc29d8651044a0d548ee89b50cae43fc4d781530ad648a4310862304d60d2c42e40ef8516025434a838f051e11a40d0823d0d921b2c35986990d2e055c4e288c3118e0d6c090853b0ca24a548ee881113a21e5c32b90ff139a4cac077923f20922502147c28f071e02540d0840f09ea201a207c0950a8a3fec34a809503420e3c147823d220a21742a2872f069a1a6c2a28fb30b76103c0ab89c513a202d496a916d03d620f44e086631e2e260479589cc881f19143118557134626a438b82250ad626bc4c091e3134e14341c9840e90bb0e3c04a81a109ea214a403c8071359214e4db815713a5201e0ab89ca8b83010c799428f812a0d9c147456b8e2e10d2147c0950d2a1cbc2a185450a56351c11e8557144a28b44fe87150c460a3c81b89ca87230e442e0856a8ff3195477e47e78b5a21fa3f1c63925391b16236851982a613e221ac535051f054c1f9828f0f8620741a0c34120550e3e14580950d921b143658695138e0e3c4d5835507ee0d9c9578e9b0bce10644fc93330a8a02d4429438f8d960a2c4e38289069e068436b8225012a08f4359869513f2194405a92d91436195c7d990ff0a56151450b8a1520ea49821a0c69109f10a2e27a80958d960a2c04a8a208587194c89740958516284c145823d012a28ec29a8f0713ee0fcc6f882c314ba1b24365838f0fce20743fc81078aae) (ReplayFast.packedGroup 6 0x14624b9c1b900062a7c08286ad0d320b240dc810512ca2d6c2af82cf04b62d2a001c8290ec601240dc8b6d0276000c59b80391e3a2bf40748109123b0aac5bd400390521d8c48e8b5b01da2e5452386a7009206e45b6813b005e0ab4868810915fa000c0048f1d0e9200d43c08a79047206f248ec1b916da04144b28b3721a23c3457e482981da2b5c0768b950d4e06e45b6813b005e1d3c0218b4b105201dc4234829805e03b45ca86a703722db409d874f008a3a1c5c946a787960f3c4b940ed81da0e4657e8b1b02f23d8c54f430b80fe033404b40ed963603b40628417153d03b60dc8b6d027606940dc8b6d027604140178a630aaa157c2b087750eee1d7c3db80eb166e25945ad820501da0a9c084830f00061bec37f874d17360f2c74840ed83722db4082896516b6081409d802f0abe15842b2856322a6075c5cd807723422472075c7770f6e1dd43c0875f027600bc10082ad0a220424187830b0006002407680eb0dae1adc3a681bd037e20a4315882b072106e601781b9152a1a9c5ad8b1b027203443cd877716522e6c10e8ecd12362d2c4c181f91e792ca63538b5b040e2c6c0688139152a00bc4c1874c94a3081c8d046a794a21a9c3af855f0aca2ca453c80350106418c59b8b7b055e2c6c09c810901ca039c76a804915c92ca65c886a71e862ca454f807d012e08cc4c78f31166d2ca65c88b290d4e2d2459b8b1b02724274798c23f16f52e460dc80e114a2030c7b78a9e96530a9c8a18b37055e2dea528cb1b15fa04e45288b7a952b010c54a8f791695294607486a70ebe042415382af22862cda3b5c17d173106e64de8b4b14a22d6c12d8a9f21122e444de8b4b14a22d6c0fc80430ed600bc53c8b2903712e465288b5b137a2d2c12d8f7b153d2e2e205809c9653157c2b28233047241fc59b4a5196362ca454f8185171629440bc8ae51b322bf2594c6a715ae1d7c0238b49166e2c6c09c8b29006a020476a80e516f60abc0844b29937a2d2c353878115ae2d2459b8a7916522dea5a4c04704321a9c7a1855f0aca00e48a181d520c60a9c1198a79213a420c0998afd1e3a2b92594c23f20c92b5e5ca8a4781a62c6a3b5c3cb0ed51a9e35389bd841e211a4c1c5610ac60f2c3b5891117360f4448e4911843a1c3476646a796961a9c57281331306010c017891100e203043a4876b01b626f23b5c55f0ac21daa488c6a715ae2b92353c1410d4e2d2c021802f0abe15844888b5b03f2096c54f8127003a02e403880c101b62c6c09c87490ed71dac8b1491192220db45c54911869a24441b0813e92231a84306872c8d4f2d2c353891102722c6a488c2e7171600bc488825f017a2a7a4c1c04f148d24460a080490abe1584038898303ee07e40fe8b3716b62e6c4888f869307030403880430abe15843a4898317361dae38691908d4f0b445a580430ed600bc572813301ce048c2578a5116b607e456b86a704b62a7a56bcb29137b2b5c54f46a78d421ab435385610d3201c406080db1cea26f43a44b29963605dc7b78afc94a3294456bc17f16352a56021804116960bac5724a519d5e2a7a523c775034a2c6a4decb95079e2e4a4dcc081018202e24c1c3cb07a225ce8058b9292cb1ab434c82c9133125861e58ebb22c524fe06280d11529219e4338a48925f0844766491b86363de2460c5ad0b5629620f9c8c102ee05e4544413f83e60d6c09f41f383e604fe09f89be921f1a842af85610d323cc438741ef8ac2159410681ee91832b4c0c58a8e89df00dc2b28563011203cc014432f8ac2159410881ee85ab27649b889a083e70b541bc832f027e15840f988c103c2246c59741f38ac2159409f81f30c2e1ab41a28f0d15262c2c09f917702fe2b5a197c4ef0ac2159409f81f3065e2d2409f836a89df158427781e114ad13be09f832d0ac215940f9836b16910cbe0f089d085ab04fc7bc90850c2e1ab42af86050292243c5aa8b8909de08641b6833f17220cbc4cc832b137e2d0416a8ee315e245a402489731e4241842718ea8865f421448784ef06da2e443568617067e086409f8f7916aa1a640a483231ea224bc4c782cd16822e244b4823f1506058c583832f13b124be09f856104ee23044de807909ba11062208a2089df42144878b890c0a183433a8b67125e0c7c49f8a5d0c0a185c128916104aa0c7c19181490d421aac2af8699228a0f9c2a8854f09de406425688e1257524fe2af856503aa2d0411b8968925f42144878b67171204fc7bc8b550c0a185c2b091431682094411b896103c224fa487c13f1ef2421430686170abe18142b08a47121e19d44c18a5113720c8c0f09143165209444b2490f948e0c1c09f86170d5a1584135836d067e243c4978a511372275452ac6e10c960d3c8e5492f8432052409f832b0c0a4214306867300560f9c49b8f24921f08640a490850c1a1ab42af86050ac21a641918f51130619cc13f83e71e4a24bc48749bd94aa07844de4a43a1822c724c1ca430abe158452c898314a1433e2af856322914306585858b164d3de62b0856522653a1e2b08563078524761e18b92918323040f0891c948f157c2b08e86933b3de45934965948e25944ce4b2f8c2e1ab45974973869e25ca842c70d0ac2157c10e83eb0bd93fee7fe92c721e13e861f58eba9dfb08747664ebb8436239a4c7c55f0aca))) (q (q (ReplayFast.packedGroup 6 0x1454280471d8a085455b8239016e05b409a8f1d156100160018feb07c6052401d8e811572000412d8aba8003000c7ee8feb0a320f8c01d86150c0a0e9c21780e10bca0004567874d158e001410481fd157a0bdc55c4005810200040018feb000a2af409e83a714d2032c01683e30c0a3f7428c8615085e179456780e1080a46843ab91d323722a147b78ab2800b02041d380031fd6000453480cb005a0f8c3028fdd0a32185421785e5159e0384202803b25122b8c5428049007a01348e98ab1158e1d5c09a907c8003000c1f186051fba3fac28c8615074e10bc2f28a4b01021ab434c8001019603145418a67251225941658a7514de0ab422d84df041d00060018a4b090a00042ba8519080a0432000c003074e15844c5874900023a8c53d400193161d244b980810272000c1f186051fba146430a83a7085e17942028a4b090a00ec4ac91d3013201ec000800521a6264c0c183910092402c76a80f915fd0e462b08ea30721264e001856113263a8c20b8afe93272a8c8a58aaa9317000c1f186051fba146430a83a7085e17942028a4b090a0204541895923a62c1c20b8aac93072eb40c18af08e9301140408139005e18140018fdd0a3218541d3842f01c21014525848507c600ec1e889730d4e1d24869875f000a043c04c82a714d626640248a6f15c6144453a49738c0a000c7ee85190c2a0e9c21780e107c600ec10481fd12e629d417b8a7092e7000c1f186051fba146430a83a7085e17942028081204a08cc4c78b3d087515d600183e30c0a3f747f585190c2a0e9c21785e5080a292c2428081159629fc5d5874d0272032c5cf804507a215d404c9025000a08cc59e90d3131e10ea2bac0031fba3fac1d3808114fe032c56581390ae91d363a6800292b3032c84b90512371211e559908902f22a121d3c0dd0aca157c8318003065e0f8c7f5808100761ab434c82cd074e25649448ae3077601240268973108e2b9c5448ad515c210e415788a0908f020409c80031496121442390a692e70204552817f15d12566001808101ba0cbc4ac915f077525660018a4b090a0e9c04081390aca157c8318feb1582247608788478ebe46a21d3c0031fd615942af9063074e037419783e3010200ec56480d3108e01240a1900b15c601e45638abd03ea01141e788c1827a3cf2423c08100063fac1978ac901a615942af9063156e2ac44238f9b15822af40f7820115720b4c3e248478102000c7f5928902fe2a12414c55f0aca4574831843a89df1da427791568fbb03a486947cd840e07fc1028b4122c22dd23ddc21d1db5048e02481228f0303440658a728ed301140218b4c8b9707d4423843a8777034c8b243a7805e00c455b439195e20f44573420f8ac2262c3b488c10b76264a040c3bb00062a3c04080db065e433c7f58f6f02d904363ad87cb0a29042e10e8e968103011c01d86150abe18142b085650ac62c7c08583e5238a0e441d3848509a613943868feb1fba3aac5878ab5085e2c74746813b01ae020402290bb00f200a47a581f501ca2c3406a90d282172c7c023803b0d42183430a86050aca158c34c8b270ce619747f583e31fba292c55a8519085e121406b8081005203940858b0d25122c3c38786ff14b1042e2028b1f164e0f5c30a855f0ac2035410384550ffa1d843ee810d0216429c098813b15a601e4587900b041e08545218b09147a172c0dd907712b11dae32e91448ed315844ca898a8777000c1dd85611d462c7421c843d163e2c8c2af856307c20e9c202832f14da474c3ab876123c212148678feb156a05b4853918d15a50eee001856107763a8c58e474d8ac23a8a1edcea317390eee00183db07751a9e09992128bcb157c2b085e48777157c2b08563163e0f8419791e1074e29b4202802d00fa030c04c875707763e54585825b161a17963388f4a87771d843e68485007e2c9c1e88feb156a429c56983bb161e04ec104874c87770eec277c2eb1ef10eee59383d1075e290c58583bb04be12bc8138b1687b7000c1ed8fdd16410f6e1e7800307b613ba28cc55f0ac60f8c1d344ef95e613bc0648a6d00fa102c228809889df032401f803b0abe158c0b180ed156a2b4c09980e711d20f8c52583a7090a138405590d303ea01e21edc50d0d5618540a585090c2e1ab41a289c502a6280a1e2c6790bcd0e46306855f0c0a15842f38ebb0cf10cbe2af856307c2404a0dccba9173e12cc57640ed809203e428c4003963603b45cc8003030e2a7a076c0ed15fa000c54f918d163605fc57240ed80062a7c0bc8b1a800703b4572804700062b14277832e81db0e445ca804700062b140dc8b97006e03c40768ed5173201ec0408a790bca033c04c875b100246645c983dd20150e460238003158a13bc1c8432f95fa05dc58d41bd93da054c4e041b980062b140b28afd1636152c3b5412381e23b52076c0f10f7500262b0856307b5000e00181b916da0414102820116b6259459b400381da06e45b6813b00062b94073812302122b5c0044123837224745b6400981ce01045ca81b916da04ec01785610ac61d743b187690e9e0f2c8b183cf17260f14257812305a20b4c1978b4a800703b45ca81b916da04ec01780490d4e20a43b18a4700062a7c01f87490f0225cc59b82ad21a2042457e80e5001206f428c8f3114f114662b28563006a) (ReplayFast.packedGroup 6 0x1e1432787130442489c442905c8f4f23bc3d385f911aa0fbc47247a78a22248401a80390f4e1ff641888988f4f17e446a87fd072618a428889210f0a193c38982210ea2209472688ad065e236c1ec87a68ffb17e446a88471132088431687fc908f00e42888921006a20c23fec51112421ff43c2864f0e26216c44289290da2417429f88e48f0b155c2ac8909108e245a2fcc511124200ec318802b11ca24a444e87850c8e1b4428688ef11fe11ac1b092a68a2319644b987351252019403482810bf2235428888c523ca22f436e84df120623bc96788fe8a231cd449480650cb201a44b982810a2224242fc88d5130622b435e8965006e00d426f890302d623bc47f814b24b117e60328069050200d401c803b0c72491c2fc497392e6235401b80351317149c0ba49738e6a24a43208713006e00d401c8983115a137c477924311320884136890302d623fc0a592eb16b225cc59649838e6a1e9e3d3892892e700dc01a823f055e2efa4b2c35d117a0d5c8f288c481330aa404c4959806a00e4114912a927f194c74748478c5e211a481c037006a146c0ba48db806e00e4460c0951cc1211e01c803b26c5209e142878090030c8c3874511807200ec28847fd8076242442689208d4f0104353432f85260cba3efc9090b7624823eec52502e91e16291889c8f03155c7a4474d88da3e647ef47498326062c68145e5989a063c60545839af60abc6c945758d2a1a8c25645559ab6416467c45199b02372c2b48db88a231b047e544518a9e10ca1edc3b31d690f6645e815711890eee45e88ad061224a21d3c6bb1ecd0e561e184cc872300e401d8635072109067fe834904810e4694c85830d8217ba1bfc6f7012a0a4c27a434b87263932197c31106950c7602580490d5e1a8c18242f78a7a14fc46c41a98a6e14fc46d410da3a610e422840ed81b61192075c3d906fd02de754849b09521ac204cc2ad1999014637090b8809f0d9c39740098012000c060804f163e03248af8a8e809f000c004804f0aca157c8318001071a001c4ce8561167a02045218a40809f00240018b0d018e42245474009809e0334067800300020e3430a86050ac2026402880090aa2153c5698b0d163a2c845918007167a12cc2068a43086227a204ccb1f0d421aac2a78081099901460678003163d013e53680038006032c0628a671ec629f2001c00313720eea001c0c51372020455180010006001c55685650abe418c5488569006a03042b083e7009e2a2404c8a930b16240c5718f9b152e0b4c4d8404f87ce000406289b901022a8c1be8003000e2ab42b2855f20c62a442b4803500a2030435085610092050c5718079152e0834549858b140e013c3ea90b5080a11942a78ef50fbe2aac09f85390771013e0d48051009e1e2c3c2882703c645d418485c88133012c0f78ae31f3502062b085631409001e1f485e4800b001c1ca4003927e42243c040018102001409c802f0002000c28c84051496121405b832f0f0203ac3a680ed0eea1ddc04c8a7314a229ea076c081000602dc19780010f020bda075c081000602dc19780010f02001409c80ed01d646a4040800300021e0400281390a32101452584850ebe02640878a75054e0ab48a98a6e81d7020400180b7065e00043c08005027214642028a4b090a03aa076c081000602dc19780010f02001409c8519080a292c242891101d72a0c8d480999e861d7c7998098816f00040018fdd0a321854302842f021a03ac05b831d174a2d9c076820516e90c7605b800107220c74104820716ad0e46001856107ae0f441ed431d821a000c0028a4b090a439c04040b78c0a03ac08680031fba146430a842f016e0e9c18e80ed872201141e780ec874f00042b0856503ea07b48ae40ed8102001409c8003149612143ee86a7160e03b4578431d816e0e9c1e780450292181400080eb021a000c7ee85190c2a10bc040800502721014525848507c600ec0558e8110521f74353831d15ee03b456c43a7816e0524302800101d604340018fdd0a3218542178081000a04e42028a4b090a0f8c01d8561072202ac7408b43063a133c7558b5c8723000c1f180811742452c8058982863b00bc1eb866108aa1ff43b09188816f0524302800101d6000c7ee85190c2a10bc52583e3007615845af8ba5040e02ac7408b5100860c741e880b717390c7604080031fba043430285190c2a10bc0028139149612143ee86a7160203b457440eb800603ac3868ad081d704340018a4b07c6157c2b0831d0bce17ac26981f5042e3aac0758081000a04e40018a4b090a06948738775079e1d7c1d340eb821a00142aa8a6516e22cec0758390863b000418e43a7800a000c5258485167214445b74391821a020417bc00502720692086c0010102034c0688b5e800b000c5258561000a02de2678eaa800b000c7ee8feb0a321014040800115760344563800515920f3c05b845510021df43028615085e069409a8ab101da211a05bc00100063fac3318aba800b020400080031fd62aec0688519080a157c2b2832f14d200145678911157a04f40d287751e86027411982390f8e2ada002c0031fd6146405b8abd08ba001205bc3d10002000c7f58abb040e0cbc534802d0102011406888c0800b0f4400080031fd62aec103832f14d202047ee804501a21464202803b0292)) (q (ReplayFast.packedGroup 6 0x2bf614982c695ef0d5c82d4af384260b1a573c6e70b9e1b0438744b5927e0ebc25a4a95841649c24c0c26d0481175604380ae83cf079c2ea92a8924f29e433c491fa29e08a414a901d0c6e07440b18256920f1ad4887870091ef1c548c548ed815a491c7d8489f86ca227a471c5d91fe522ee06f846490830f84232480b876632322bfc57f1f6910d648a8435124e241c36088e30c92137c26c88ed11ee11a436f83b30a76385c75a85a910223ca441d88411175201629e81211016201247ec0dd0501234e1b28372918703d49014873850a3fba343c35d0d0d124e1ae9338886b249c2498434900b14f473644938062137c47690530d7620cc4048033005e1364249846911ed10d648a892711a6201447e843510e613642a448738a8a238c47b86df13723b942d581e1123e4abc45d4435900a23f438a855910e624c48038ee111c60d9448f88c30c4610d2439c87309b223da439c80511fa11b429788731d620ecc4714805930224c488388f7112621cc442883b100a238c958887f123e16a454a480591062014019802f0a3a3d7447684670d76124a4c0c0311302150c80384731dc20d9c476891f11761aec87b4ae586460de253dc27900ce17640e68a7b0cf52b8e36f83b30c9214b41f9846d1d7210fa091ce3508122fea006c00d02452b860068b2e95af00347854ad5801a3aca568c00d1a6119f6006867c958f003474144f7801a13da4c3c00d130d2b16006918e8eff00343bf4abd801a39aa55cc00d24192ade0069194956b003469a47bf801a1efa559c00d23252abe0068fa49557003479741cf801a073a552c00d15c52a8e0068fa2953f003471f45e9801a17a254bc00d2279109e0068426952b00348904a93801a3ee227dc00d09f52a46006900c88fb003423e4a89801a3c12542c00d1c9d29fe0068f2094fb00346e94a7b801a378a53cc00d1e4929d60068ed894e700347744a71801a3b52537c00d1d0129ae0068e7a805300340144079801a01e2534c00d1cdd299e48088fb11d226e448c468783c21a1a11bc23b046e2eca532c6ab26960002343c6871dae42ca531c5570d7a0a147a74a518cae07b2523c00d07ce3c5251ec279249d0a2e329828a944f1ba492f4a078e2a2aba4f4c35b202d17de36d85f68b8300c42e042c18db60b02027c6ef009d090611182408ed711243b543858c220e12207c64f081d26e63248f80936714c47ef456f8c5215ba45ec133117926c614a82c68e5f1bbc397423d8de208f24cac0951f9d264e04a8fbe930702545134973812a45e24b2c09521dd0b3604a82cc8593025416446cd812a1b324acc5471d5924ce04a90a08d2f1a5c34c869b0d2a12a415c492984f244d2490c7152021245e1aa926087f318c41fc49098e2a48aa481c6e11e2123fe38993508b631af42d848f986c24c12477c6092559239638a927891b71ae487d48d58d7240ea462c71b22dd186630a8618892b189424a48bd81ce04222ccc8b10b3239d2458c09522f522b6006914f012a04640ac8e61038e3ba2453c30505fa03f48dd489982f23072427c185032e33fa41ccbdf1b8e10246dd441d809a012423c841c906306140c08c1e8ffb1e648808eca8597025416547df898a3f6a3c8c0b50c8a111c22285ff0cc63f922fcc5d518010c2e11d830a8be300348db44f188d61b74320835323e61a4c42788811e261c8c27883388b270df41e683988b1b0854358919b214215dc2f891910ca62fc2288c4a7028e046c04a909107c613ac8e187070b260e0c15c44718e3a0a54238445780e201bc2f743f78b1a20e421f43d985f640bc17f43bb87a60f5c7164391805e00b45de432f850a0c2442342c7812a0b1a093c135027a304205cc09505320b32035c00d0f7e3ec2034c00d00f22b8c10d870e80cf18bc2ec841a80cb4504180405b801a01247a9403b9e563d84910403980420ff422b9308806f02541b682c50592084c0d781d48057174c3394013801a34d41ba40118c06184c12b400d801a025401b80391cc200ec01b800d012a3d44357801100720b14191892907b21e444774011865e0032007cc4f04b6362a006c06b11b6003c78d806900b60fdc0068065017222b401588e511aa245c1c889090bd616ac3fe889912b2231405a83551911003e1fb88db001a019405c802b00ce00e4034806b06ce0d94007832b11ca235449483bb07b202d44778e550fbe17c4639400f8a22236c1b38067001e049c00884d900d6004c1e18917001a019405c88e511f202d41d981211831144646d836711790fde472806500d600ac2028465001a02e4456803700720fdc05a8c57180e0abc63b43f78896016e0158920806b06140cb8cf280230044009806b07ee17e47e9402b8a220194006801100d223fc0158603006a22c49578ee122523a9c45180b900b500d60158603006a00e441885111206229c499889922520d2446249038a224abc49948a7917a01a40088ea7114600ec4268035007220c444c8909114e245a47fc06900ce236c957832b006e00d4007800d12060dcc0b5836502c1236e2888932913b1bc41b3872c908f1af48114099813238441578cc68ffb019401c8069046609b40dd82811bb91e9e0f086868f0b112c4d945f99f6615141e045118f4e144426788f88a231444490803500721ff447285390db617e446a85111242) (ReplayFast.packedGroup 6 0x27c0ba40c388ee032406148419182210248ec91d1891032606780c91761030e5ee80c3189111de06580d3018a2eda04fc477013d3196624865d189d11de0378061023211dc7358a8496931bac5a44a8999fe06646e4491d909e36ba460c17f03063192420cc0f030e347204fc119013e05d2259ccad0cba32c224bc13d026a326a1f2c04701ae01e205cd06f20da318a04fc087023205bc041849706260a9c24284dd09c202e415b809f00f2030406e80df0f8d02e608c84e1012a0b3405c88c10d5e12b41f284b30aa6150c8fd44b389c2046404a82cd0d5e12b41f284dd09be021c18982a7090a12cc737807901821f1e341891d0d53363432e8d908d07330432e8cbe896704640b780b9059a1abc26f8083156a39bc544449782320254162901b0d5e0a5c25681d51eca0e7c7438a8488ef0c7c80d4475884221021f2c3e1092d072661e8cf30332363a01ac03502fe346204fc119003201748408f651509021e043809f023205d408c8095015a02a438683eb09ca3ffc162901b042e1abc03c84ad00361a0a04fc087023202541918e59058a1abc14b84ad0af21f1a043c659010e12cc85f8fb7130e3a5473740879caa087404a811914ca196419083eb217e3edc1f286a90d5e11d423b82cd0ae607240ba8087013e01e4737c92d0e6a24da1f2cfb7217e0c8410e8119012a12b48578119059a025425683a3156a0f9272ac6590965021e74a8657010e00a2259c119012a406c16286af1d010c4e74183230625125e06f84b28627395424c865906263a0c85f8fcd092e05241f586af043a04641668175013e01e4136889a9cab0c4c741821d04d6196485f8fb7029239bc15b852507cb395408c8095095a05d41cf83e49cdf149432c81190626025473784ac87cb1a941f2805d1ce90f961f28edb233a49dc76480ae9d073a0c357901a810f021c20f816c9d1b3c6c39685e70c0647e264fccad193e05fc6034e8780ba073a741c3130232196474182c49807326c653817f18053a0e08c80950a4a137c740d0af095915c62b8863a813f01c402e809f222a07245394e7b818e312273ac09f039d39be85782cc9cd70a6435780a5151139862f78e9500f1393e16987649a8b18ec2ea431386260464242865f1cf20a9c7278cd299cf30cc5e7c17f19cd08e604b8bce813b08e404e4cd5807e3062668cd671a0a062c62743138a4a0c4a663c18702fe354265ec07d030e2f360bf8bcc994312f46448181184112f60bf81851a8912ce8ce84bc862732f40a4811902ea037c1f3816f090a133c2a78313194205241f382a7063e393c03c8ad10cbe374468284b31b89328665e811902de05d406f83e7099e153c650431380b60c4c6634ca182923f4418f8eeb00f22b4432f8cd519423344259c4b311f5331e07c812a997b197c08c82a7090a32f46cd8cc71c9f034448ec139123932f608c82a7090a393c7308137040a32f43b290a705a61d7c6c587750f3532f61028cbd19620b4c7cf4e61a68a0a9c730813b090a043c3af877520360a4c8bb879b1a09398680d829312ca046465084cf025d393e08c901b0526393a5fec66317f9393e79c82c499a7198c669476582761d940874e3f8d82397a716c6050c2a10b2715c09505761ac270bc24924593846021803f18752f565e981fb17a9381630f85012469378e09e8fe29bbb08249414c57854e0ab462b82490f392ee60bf8f0d17712af614d8abc900b1b6c4024b6d861207845b64241850e0d2412090e90b61374e6208d59031633da6e5cce11ab605fc6164bf797ee06440bd818d18152fde2aa817902ee30523a4c5e50e9205dc0be8c1e8bcb2fdc3a485e497ef308c66b81991ac9048e2248bf7024638aa5fbc40b080e2fda24ec6b1093a49026bdc38b039d1a9e24586a687370e6c0144a7583c214ec1d98a749aef07840908d1090031a9434e88008bc3179c1ef8ea323f1177e352869d0e1e177c2f080789adf11b47be8f22993b037464e4d5594c6220269ac0950ac21bd487c4d318abe18dc30f486f8c3a184c2a1886e94eb02d43288f091a5a1ebc2ff92968eb70f3c8d34247848e06b40e943b78266430a04dc3cd06fa10e404d83b70fc21d6a2cac1ab0b2a012c1f285791d26092c53a919699b7136c213474982f21d22666c07325d932363cb9048984f309c6aa817f19b530d623486e31ff10e3e8f6838e9767007c5d9411d823a314c0bb817f186930066dc840d17b925be4b5828912dd2fee06c8078977f15e40ed4bbd8092012c17d4bb3803a0a925d4c3af1f590846025821100f113c614484f09737088c9794b9981b20dd25cbc6dd1ee9231e104813d118e0c3a5cac23f0ad2256a5c9c07100ee0a025c8cb910cc6197c6bb4b919ada19746b74237846e315411c8bb496f7197c7024b71806600c40168be4934b0d541b089a496db1b7416b4b67894239925aec021004e08c25adcceb02fe30da5abc7c7058d0ffe1ff840100512d4614b81d4969b0c8c1b94b43851231ec0a98b4290ef0784325835b044a0a247878876969702fc05e801f00de3a9a5a4c095062a1c3a5a1d28f0f552cee1028f3c966f0d943974b2f8b563ff2596c1d5063e4d9a594c217043a0b2a3c0c2870f010e0e1f2838307512c6e10c8215049d2c2e57e82c7052e3a9a4c6c0e7131921262ac83b310912bfe2af86c10d61))))) (q (q (q (q (ReplayFast.packedGroup 6 0x96415c88c309060c9400d8a7c95231b0431a841b01ea424438749e193b642c40a3854b0a9e0a944f08a91211210cc1cec4a707392f3e0568280952342c40e54a8b87d635442f7821723a927862a5854f221a35b486249db8a9605ba400c12121a907ce0f98a8a84ab18e412a42bf8c064cda05cc0b919490a9615288010a9e150c2a5816f02e2051c858908909d63e5c1f18343057d1226124926e857f072c5af8c2f023a0d9c203865d13b6122415f4801854a1c6432c86e50a9e152c27384e902de05c484489e11da6200406e8061043209cc5f48069121e1ca43608d4493c31b94386870906f20dcc03480dd0e52005454889e09003422432c8ed301ba0a0453e824922aa200419182c696bf2d7c6198179179d30ce61981771835312e6928f1a84bf34fc689825f18352ff618d836707b1278e38780f505710a962a582a493c303741b68bdd00d232fc3878061009a4372152c0870e32196426f854f02e205bc0a384a70952126c08984dd211242c41a18c2713c22e44393872906ce33044f180dd0d623514152801914fd2fa61ba837301ba2a925c8c0dd193527861b989e10395245e236891680d3037403443918d522e440bb83911133198c5f443918d520e4432f8898960f3abc0e54b0180de02f2064c0c90cbe2ff24f2c65f1a990dde78d8f8306ed1a0e341865f19a50afe4f589c1134e0afc4f649e383e62c0432e8b0693c308641f249db93c6276c4f089b913c930f66738c52985f333c617817902ee305a5efc0c317be312c6e18dbb1b6e10240864c27984e30f2673c66319d1226644c8b90992719642b0855f1dfe1daa61ecb5f187a339a613c663184d318e631865f192530f661e8c0e99d319747034c539c06197c71c4c3d82f205dc3318c1a984f309c607cc3d02f205dc6074c3d987a062c6794c4981b201a25afccff1892062c6b0489982ee353208ecce9023a2264629476ba28a1dac32f8b5e8d5339e43544d01830206146094cc79a02065c6254c97998e325c6104ad79aea060c6724a4b810602ba1feca4b1b010086219802107fa3f220adcad70a02056a6c4c0f5057607543588027090534961b38d249b0f45c41d18f929b03181430a84289af7181430a843096a30b245a882c482071ab43558102839f073c1644d679a0a37440c78d669af303c46d24d6da112072a0adc15b09fe35ec35845bd98ae3cf466385bc9933010464c4d2b87c6482a64bc183192d01de03b8d2a80e3018c02f84ea80db01c403684ea9aa30fac2f78d2b80e613aa674c11d19d134967cb8aeb1f22495a528c1ab14a1348e10d83e48f7304f43dc4d21841a2c2a68fc6050c2e095a664c245049a187a547c6050c2e09522cdc6091fc1125e30192be87bb3e5c2cd4133892e04ca1e3c3dd078d026e0008a43151e2c7c58e809b14d9166e38c925715d63a2c2cd4979835a07624bac975089625e2661d19f233a0582654c6c721ad329e6998e1f033231da651c02914e60e2a1e8c3d507a238a20ebd13b0d8e075a2c1c5831946329c1548ca8997332e46618cc9055a379265cccc305560aa465c4d1d855a1d9204cc0991bd1346631393529a0f4cb490c8a4095c725ec4cb898915c62612676c9d11396271457189cc9987377c66182af1c1531be00f8c6e978300bc019802d178116d62da83bb1c6e0f347184c83830205fc64140c181823dbc0614cd5826a04f46954c99808a3352099c133193204dc6534ce3826a04f45e28d071a4634ac5ca8d20995b36046d18b951b71323e2018c4f804248da532ca6502ee05f46a84a6599da060c6bc45c3989e170c6824a3f9a9a060471345c3832e36d21ddc3cf077516f61e78c8e8b6b16f42e185b5147d0ede6e08cad1b7233fc1db8dc68aab1a6453241cb83961552660c0dd197e007c051879d1726333464d8584997f48b470b8fca995708c4637c02302c12a265448c4894e304d409e8d2487b31bc41ec4103820629c2430c56310c12f560b18bd498cf429c6554bfb80822fea617cc2f02fe338a604c1871811213e60d884f1a7d315e06983d71e79301e01980d318cd02e606880b897ef034c0628c0718ae31ba2aac55517ee308c0cb8cd6994b329405c4bd58b062f52658c1770302060c6b94cab8b8a043a24bc139092d329606a8e7a9937086c7304c73a276009c1e04c6787a63cf25d9cbb302c12fee021803f18192fae4cc8213230244ea5eec04b041a01e22e2c5c51a0e0abc69045838b060aac1568d7c97ab39fc65382a919451d66695817f18e5171615582ad1a110e466c68d6d02ee346a101c20303fa3762043c525010d001606183911c22001464c8cad194e32ac652813705a60f4c0fd874a800b04cc0878763027600146c48cff1b2e07ec727413b99f636546c380e705a607ec86c40058fa61d641e9909b000a2f52099c13b027204cc67a45bf87a60e622dbc5c50b7e16dc51f47c7959e197456443e5808e2fea002c409000a46f2189cbdd0cba2f8a0e5cbf71b9606140c08c08813f3c041874087810e0f9c08c809f0cb205d405680a908c9021e08c809f0396021c7f98313054e12140ba80a917d6138426e83e501721f1a0e5c1cb063e0b125f5c119015a0924260c095059a0b143578149095a3fd4260807897d3197468f48c184260864162447798c6197463340c997d619745f4409f8232) (ReplayFast.packedGroup 6 0x8648e440118026126c25484a70cb2039415287190d621374008823f1d190046152801309361c6425486b1094e19640eb85850022030431d87290405030600982a5002212a425385850a9e463406080f31e361cb41e38611049a276c5c8837305c2328432e8100849b19640ac82a11946018402e83b680230a94008872d047f0cec1b389da83af004c254849b094e1c6435882bb035e2fac0eb821506f10396152801302c60a947bd823f0aca004c15280f3028e137c08d86e501ca157c3568323012a2d5c387423f854a004c079814709be046c1918013054a137c38c86e5049a153c061854301ca1ca407981470236025437d8165231a1c7c32c870f0b520cf416386af052a080c0b08c4f0ae218ec00a91ab0b9e177c64c8bc7047e113c1c48c0114e206943bd885f0e6d113e70d8df31c6a371c71783cd1bc508fe64c80c30a860e242278489096631e453a823f17722f2a11fc23f081237ba259c40b080e2f946f18bec89132f7c201c40b080e2f621c4c9df13d627b44dc89f086ef31045eb810d1b410cf604a80f30576085c3588d890712278c2b9833c81cb004c32c80e51a3e2a3c8b0890e81cb0a94126801301e6051c26f811b0cb20c8c072431386260ddc28c8db9081a27ba1eecc2118c2316409a85c087a319741dd80c306260ddc6328dc517660432072c7190dca139c2a1872901e6051c08d80950e1e0f4491a89e3189e18dc35891ab01ca093c69085a71e950f4637280950e1e278448f90f51361093600982a501e6051c26f8b4d0235091663b817f1a65080e358833b246904065b88c9904060f440808245026a3cf2122cd0b179235245ca8d32820332b418940e58576085c851401395d642241528aeb02ce1964080801315d6039403b806d23860914056936a848b1964009810101ca354437686571e3601dc81f854300da0a9457580830e32292c12682451a62100c1c28c8f004e0da4750424d80260394084d1c306f1039632c82a50202004c2aa80e515163c6c37681090a861302084c3eb0e32009485586c707820702072c5550cb20a94080801307d62bac041871901ca48b476082450f063c6c32b86ed1a621b1c2808619197e0cec85e40e58cb204042aa82a500262bac04180e5015e01bc22b85431e361bb412640e58cb2040400983eb15d602a42708e61017308741bc4013854a2bac0b382a50202150c05c80770026153c1fe80e500da1964140918d02121c9c126c7190d0502e60728013080a153c2a182a515d604048c687190cb2121427084dd0aaa3d9405c80dd17ba021c5fd92571eaa0f1c64e813306e61c9c14081f5049a0d941b38c6f13b642f42da8cb71e7a034c5fb8ae2849b04cc259837718ce14543e5876681730a942a1918d0a9e02e408440e5802602b45754013854a2bac04181010026039491680af00da021c1b3925c81cb0a94575854300261ca4393854f010604048c6871901ca01dc3a78e17048a093424483dd1cca1b341e385b5196e32641b2836706da31bc91a8ea7026600244148a910d4d1d3e38c8c930d071d3c04a90ab09830d948fd4489848a34c4695848881cb1c641528aeb0a86004c39485550a9e020c05c8245049a187c1b28c8e8173121435480b90d0604e41b281a523f61dd407290948027150c1528aeb0106040438c801300ee01b452584c10d9a0dcc1ba8245049a1d843068725215647ec8208e9f23911d8639686a10ef913060388be906ea0f8c2444013802613742708543054a2bac04181010ec22fa41b9837500c2017470b82451986130482091c88efb1c6443d8c8f0c3d1d86654824906e91d3e1b391c906f1175e1f1843288ef2f240bf8bb683830fac0e0444d93ca346a1dbc28102131aa401ac10900690dde6e7865d1b8d097e1f58ec106ed0426331865f147d00d65c8803508ed0406152918d0e321c7c37d86e50a86153c2a584df09ce13a457580832112097c62781612356008c072810101fe2bfc90785d702662594533840507fa02ac65790e5198607640fa810906f21cdc44588430efa06945fb8760821332dc0998c991b7e12cc5ea83b702121d8c3a7844d12f5299e38c86e509ce13a404181610bae005c1bc8a7f1569175e00b870d0e16175a469c36506e9097e469870d15d6422415284e70a9e150c8c68fd5064e0d945f48c4b03e22e44533865d04bd1a9e00084b316421a9c5694bb3880e102c32e8bf89723170c32e891c95d7152c0ba4a9180023cf460383cd173929d64a8895f128e26e44aa47618f6e1d8418781091805278e27f91f493c31b94384871921560cec1b490e522fa120a4edc0ff010e2eca4b9c35b14e9175e85580690ed5097e641825e864b0d2467642a58cb20a942a1854f0a96276c0a390b113c21c9c19285d707d62a2c2758d87086642245c88c268baf42c40a386590bae01dc03684eb07c610cc05690890502309a2ebd0b1028e196426e84a70866422405680ab16be309c61789e301a62f74140803307a62fec0fa821918663cf2192d2450bae0f1c8588659184e2f3c6138b5f1932137c38c83fd0cb22a440b880ad01560c94140870f03ea25cc61789e31866301a4f1c65d19a1175e26f83fd09ce051c74a89e30bae29f4055817093c71c6457583c1004a0e1c08d809513c52f3e10d817101ba2f3a619ccd50cba29c2192c4df0e16)) (q (ReplayFast.packedGroup 6 0x46ca01ac2152391004620b8552800b004400281471f66196401a805103ae03b42be932702ca42c4757809a81db0014251865900223ecc01a805103ae42c411c8f651d5e341c1294051806a00140a380510afa19640088fb31aa24c9c0b290b10721014601a80111f66001432c80ed21624224155805081db001425184a7006a00447d98659216205b4028c011000a42c425180351f6619640d9805101da097a0d9c011000a128c2a9416d951610cc22e82a481db0fac22b829880a30f9c0764035800a06cc0b48011200e196400290b102da06cc7d98f6d0c0607040b1836506da3abc308850700a20254360870924060094907823f015a484422485e5006a094a11fc65900220ac40b640519f663db430180dd0dca1c3c02884750aa5070637284a7095201441b6870e836700440b68eaf000a42c432c81b302ca149c12681c10e12026a0e0c0111f66401c0b68659000a42c40d983671ce60db47578f6d0c1a1c6437284a30a4e093406186030c22184c0b28093078e32641a680f511861c3c1f5821b1e96146c12b828100ba431c1bd823f16be31c42f28749185e04f456b81a5180e1dcc0fd87d91ad6070466c423f8b5212741418b5f047e112c1c442578e1e0fac12b88c31ce21c3a0d9c16d00223db430686110c26401c3728005028e3ecc38c865906da0d9c1b2831302e203cc08d809509ce154c387824d1e9606cc15f857910950c4e254849b1ed61ac44ed817082db00447b68719000a18340a3837915ca096403bc4df02350016002801102d9014606e83eb0e12086c7a582810492161a002c0510a4e0014028831302ce00447d986591d5e154403b809b03af0fac76040778cb20014028855100220c4c75780dd02ce3ecc38c86e5200e3db4301809b07d61c34384821b1e960a041248ec706ce0b142c384a103ad014632c805100223ecc1928a8b000a0c4c06e8eaf04a602b414080771eca341a192c31300221964158c24d0aa50146002831301ba00447d986590dca401c7b690890c060144224824d084205bc1b2836d015a0a040d988c10426094c3878e3f05620cf401ac0a715c60c9401a433d97aa2b8a189c00500223ecc32c908906f23edc12f400593160012155ca8b04bd0016008800502db03bc7ed40978a4a154a002c011000a3ecc32c816d1d5e0934155852500ee01b46a882810466030c129865d1512327c23b8139034a1dd47a18097197a306c0c18c90855719640b6824d00a105b60088fb3000a19640b6806d1aa20a9605e825e82db00140088fb30cb205b41f584570a4a0a66232855282db1494008816d1ef6097e072865f04a7325c924424d87ce4d5a11cc55309ba4d5a11aca651acd072670086631c6101460088552800b001419180111eda001404a8f710dca401c30682390c22184c7d98645078e0d3432c82c9058a1c3c4ca82830d5e06bc14c82170b520fac2f581d10af201441c58d1906f204cc1358ccd26ae348c14080c30aa60174286802900f6024c0a5935f1c6607241c4823f08960fbc5448665034a215c42a87751ca21f947a18234847f26a4506880113f9072605381c8846b104c04b82350672479c4e842398e32050c8d641c1886e1d6a09dca0d07e628d2002c98b000901463088603057e1544216400589be00447b686031f660f1c80386e50df61c6432c816b230a070478681750aa2030c1b2836706da39cc09981d7178231c400280a709ce13a428d81a518de080c3ba879d250e1d7c7a58051193e32e44c688c71a9901460d2877719320eec2de8ddd1bc607ec6ed400598e237345ff8a89055625d44bd813b000a146c225848d090e38cc32e896f00a225aa101c27704e6330a0ebc3e31f6a2d9c1d286c110c107266538db70186367c1bb41c18022401c0b583651ef605d42a880e309ce13a428d8379064e330a080c51b1985039642081c8813717945af865d14c9004e129807880230a94009816300220a940098165028e026c07284eb0afa175a072c4a708a1026e00882a500260594079814709be046c37285430a9e139c219802107fa12ec4c98160806b256c2d5895e80230a9400981630cb203942a782a50026051c8c6801100ee01b427591371ede3e5c1f580c3193200d42b2855f0002324c0f68033050208cc68f809b22c230cc54885b7155a05fc57840358cb203942a78013054a00440368f6f018603cc0a3811b012a0a9c27583e307d63e5c1e5854300ee463438c80350e4a1c9c1b990910b0a0dd45c8810102c231bc20f81ed0c7608cc68384bd07b904067dd8280806b0a948c68013028e0394008913700da3dbc64c86590a9e030c079811b012a0a9c27583e307d63e5c1e581650a8601dc38c80350e5204042c28b71223a08f44f18161246a07c415c807b0c7608cc0e08c331e7a06942db877507ba3d0c0bf823883830f441894101802200d439482a50026051c079811b012a1c6415d86b1223a278a01ac013054a03cc0a3811b0e321cb43098e9f13c60ae41b94011854a3dec2a180130cb203942a782a502ca4634008855f2296070401a86050c2e095c253855f0ac21594350860d0e5a19640e0876b228210ec00080330012455c1b6810119c62a42080c3d1163d00d63b581191331004632c80e500221bb4393825f00221c9c378801301ca153c152918d02322e4401a83730183) (ReplayFast.packedGroup 6 0x450c38680d500020e340f98d81137a457430686150d5615842b184d90a9e0f242818f6d09de100c448813f1182233a0f9c52701ab07cc3508699260e1c3c8b086050c1a19d400080330c2a1aac2b0856309b20f2420184ef042a03542a789bd0a063db48ae8891027e000c79e81351e5235e45778af1118e2b6206ac1f3260e136410a86a10d321c3c2b08563079213bc8b086050c1a19d4000803301aa1dac794891b1b3a45744488a91026a2bb4574840713e50856302860d0cea1a8430a86ab02ca152c2a88e990a1603543b5813f0a7205a45c28b6516062a043e6823a83e7085498386050c1a19d40f983e7117605d210ac55103e707cc30686050cf24c1c3b5855502ea229c35086990e1e15842b184d9079213bc44482150af602a453e48898ac2158c1e4860d0c0a19e43b58001071a458c06a86170aca0944542806f03da457444888c313e6101c564848b21cd07ce983876b0d421a64387860d0c0a19e400080330ac215942b184d909be152c74c83c9114e2adc09f84ef0a72233c5d18b65175a2c8c09c888918ad024e049800d03e5239e09c81351561230600080331181233e302860d0cea2aec5678acd118f197c29c48c3800200cc5908acb1183000c09c8f3c914f00042af88eb119e0e4c4824769967a1da2445cd1f0002157c445457b80020e343028565042a15ea06ac003163e03545864899942e27e450d89b914292246000838d0abe1584521899d1481222e5848b1314da2e545934721967e1c8459a4889a2ba081c0ff8f7916d62d0243dc58b11e521de031806111cd21a64348b0f026e2b4a434c135027a2b72431c65510a9217e83888548ccf199c7eb46a784fe184c3058a79061619cc1f092bc8bef1a9c4e3442d885a17dc61f818b19e917de0bc817718210bfe2fb82fe8d671acc6c9485799be05fc6154841862e1bc442048558cf6432c33c445788ae27da429c679108719ec32985ec9083224418243c39d0a0f0a41cc735088116be3f28a5884cb193c13243b98c1616ba1bec37d079a460c1dc482986163d92403c1451111131e26388628cc3198422a4031805e00c465a48018b9e38fa01fc041007e304a3f2c85314390f6e36f83da8fb3088c38b92628f970a2416b424184823fea3b3c5a90ecd1e0e1438e4a8a7314e4299852f13f514e6500853914451e062ac864b11ed1df698a899e8ef728bc18489ac8ee71b8c41347679eca1c0a3b0c9f30e6a27d21c7c3b3071d1d6e69782808eab116c318842e8e9f07846fb474986120a142cb47378c9e1c92120c34d04811c9636d852f1ee91c26517880714291c0e683921a8283050487146a7943e17d44d5468384d64bf2338c07914f217e2332c1e9070918de5078735142118d61448fee859718d431b420b84160b2a31dc3f31d7e3c8a31bc3a30d8e47c230cc8831102402450345f7a4020c122f5c5bb1ff90a661d982988bcb0a1c2fb45e38e3611cc69a45df988a310461c8b951761175e37182891e8d0f3e1ab83cf10d1170671086ff1c1d16f630486110ce51306352870e831f35640c78cf6831b06342608db28b6f13f46ad819b19ad16d674493128b5709e497e458780020e347164585811e32aa185c5dd0bb601e20d6c1ad1eb108ee11d875506150636260818c8ae3389c6f58e1d17ea2e54711451985260b2228ac35b13490c0e00a8019015a08c41814185830a05ec63441859ae6061461b44c1898232c4675818919c114460168487122913f60c7819519f113060bd81771a8512f60bc8177182512ce06e8cc90ba9128e5f08bcd177512866438d4302fe36ca210c421198e36c224ec31125922bf20c6cd65031a340a243cbd3090e2f8a218c3571d850e6e31c859b1de210c411582270735123696e893c876f0d841db4489812a43e2243c58b17b511de06f8a4a8387070c16344758ce20de222fc0a901c511062208a5e88b30c6418b807888af27044fa85f5134d114638b8780862b0a4c18a90290dd62f42227c45f08b201e2226c3f31e8a4ce2138c5e304e10f6662681971a050dc61b38f1b07b20dc417d42c38de60b0a15ace4d21160ad221bc655239910b666e8c2902fe355a210c421030205fc64244219a82061460e4415947213f451d441387d60f9c33d440380020f541e68ba087ff1ae435b897c87fb102408643f788d63bea13ac27504f601e21eec6090c2219e21e8c0b510ed0f3e7298af685231934316822321e20a4478986851e9909c62ec827115a90eee1ab89d2876f0d544ea4395808e31221c8c5a10729095e69482571a9e05fc64a41938326310a1c4c389188e33f40c58d5e87130e24618817f19c90e260bc817718310dee19d85e516b6060c604425f91321132052c25f164a2bd40ca8b188073029401c43778d5e229a19ecfeb0a2104361e7810c814f029c6e640cd819e2e2a04ec0cd01390cee0a58748864b14d498143138dbe3b9215fc1f7211d082e1058a50856318a420a42ab83a241a2154c35b1a590a963288920853319241fb410d819e043212fc25f02fa062457d425f971e05ec58242578306061c60e424d842e06d211fc695254908e61f5870309d507067048b7b1c7505b60b6883883672fb4205840d1c2905b62018c008027038c00940cb827a04d469340c5818a032c5da40ed86760daa04dcccb198a0aa465d405187fe))) (q (q (ReplayFast.packedGroup 6 0x203c4d94599816a1e5c3f98f2b0cc647a22cac3ef2679163636b904a8b0f1ff4526457b8f0a284a1aec35d1ee90e36371838c8acb41741108e488ac70d8499e45618bd23c0a2afc36d067d00060008666898f0004263414180020502259c00109650c0e000830285df00041774555800238aa244c001091114e60008e048a5b00042ca450b80021752125c0010495140e000858c89fb000484c40b7800202da1bfc00106fd13d600084f489df000451344d1800248d2261c00126b1107e000841e893f000424f44758002264a21dc0012155100e000919a85d3000417442b980020ae212cc00104b10f7e000866887af000487043cd8002411207ac00101e90f0e00084c2876f000430f439f80021ac21cac31f06422aaa1c7c2251ed10e362ac901513d10dde184887285f718c482142e78c16184c33941d5873e0752158c00106ea0de4174836a84b73c9c4ff42438d22019211dc2890ed908565128a03146a26bc4e681ef851225ca0ecc62f0ced06567c582fa83271b7c1c7418f831e05f40c18cde82b706340ad85b7196233820c8c1890b6d06160c98185032a06240ce8c22830b064c0c28d65032231320c9c1d903de064c6ad41ef82fa061c61641d9830a36ca0dcc3110a31000e1e98002835b0f5c3304071850a01c20adc17d09f904fe35183768207090c0d640d58e36056a067c6bb0561024e371874c8103025455c407186ba2db2035cb2d03b1019636f91de808b0f7c2cc400d8a4e01aa004c52d1add001e29d8c348007102406791bd0ff61152000c0070d421aac2b0800305ce153c4708071008a000422d87668003000c173854f008a003430686a10e5604fc30a86ab11c2024c2818001001210340328f27150101961738003000e21dc306805d00c6119400a85ab015d011602680470d561a84470800710ee01245788aad17423cec5d6400d8d561a84470800710ee01340258049012615845d58b53173e06e443d4009800e157c2b088d1119a16b44654003800e183430285610aca0b9c06a8003164e040c33a808103e645045218b0f0dfe294a001c0d505ce011400680810806181430686750ed207cc1f38a790006000401986a10d5a15842b28131028601940f780091e79003604986150c0a15842b18215078608542a780070ac2003426787670c1a1a84395813f0c2a1aac04985031e4e2eb2006c60d0d421cac09f8093000e00041c686ab0476122c12d81470afa1334550800c84b7001c2af85610e062b3a10ac60d0d42153c395813f07ce000410a840d1176001c2af85610e062a0a10ac0070ec1035617380070ac2157c12d85e6808b18341738093000200cc30285610aca2c8410a80030cb202045cf8045079a03545d5867503e645045b98b53001204f437f8ff681ab00040498081173e0f3402286591642001c0198fa112223b344978b6316e607d410b813d0f3e134484480d485cf024c2a983950c1a181433983b7012600041c68d81000e0b9c5d2840713e61d8409f83c58a8a00121dbc3950c1a18143398214872b001c306855f0c0a15847d083c485cf001c2af85610e05096e0038efd08e908ee003890a842b001c2b0855f0bce024c3818baa8127024c00386a10d5614942a588e100e1083e00e922c83e703841f38aa4812715440494103800e157c2b08703164d024e00386a10c1a157c30285611d3204fc04981f31f4219cc08141f38d42183474c813f000e157c30285612192179c081c7030c1a18143398587000e00045d28a8308121d82049c1690c0a1a843068e99027e001c356855f0aca040c8318fa1059a19cc0498ac10ef9024e350860d1d321814081855f0aca418c35682cd000e3e84339813f01260374000838d12c2152c10c836d02922b443b48167027e1c8430686050ce6001c2e581f30f8e0abc460820f164d040e302860d0a96001c2af85612192179c3b5837506f2149c292816715c2040c83d85af05ce0dea081cae106f20dd400385610abe179c3b580a302060b9c2d741f38c2e1ab41a383b7162e23045614093800e157c049886681ab2d8c5a9825b154d024e0008b330ad22e22004c009041207f45a2400996ea07ec5aa400781aa157c2b280090d5a001c16390630c2e243c969898e80b7152c0b2837a800f016c00b800709be480a003c0d513320024560805b01aa1a8434c80090e1e001c4508561115626640248869009a00f400084d9114a0ecc5b78b9d16722c741008c0680b70354350869900121c3c1f5890f09d229e2004c32309ce137c02d800902920354350869924064554079806902e1016e30b800902ca1a640a480d50d421854273839502d2024a004c3230c0a035410c870d029200041c68615133207cc02d91271b022b441f389bd09de100c004405b83e6035455a80d51332086438681491a3e037456884ef080608541f389bd0013016c21d889111ce002400080331e79085606a82190292266468f80dd15a21c3448d843b1122000c0a48ad109de000401984e71522016c47341f38aa207cc06a89990c0a1c343068673123610ec64e888b00060c6c3868001071a458c01985610ac613641e484ef1522230409a8fdb156107ce06a89991a3e03740b380d504320524350869909ce152c1ca805b06f503561bc832301aa00041c681f31b020f9c10a8d7b01be137c8aa8a68842b) (ReplayFast.packedGroup 6 0x343a1c4c04d008e01241c446879e8222ba341c171263205d231bc53f0c6d19fe8ed81870306305a2cfc53f0b3d183631b8a1289370a2452a849b1fdd17ee4e9899b0692258a2f4c6bf251914162a185048b6f193c60244438c860fbc2258442817f02fc47c452391620e7a1cdc2890dba392a17dc523015a32bc08b811305f60e6a2c3cdbd191605fc6a5457981a22cea29cc91d1906213a285ca3b13fe1e62265cd3702ee369a1ebc3d709963f6a24fc4bf23f9126e2d48682885317ec89143838af20aec2aa849f07050ae62a983c3238504ae078812b0e0a0ae21fcc147216236740788ea91d3a12fc24443e989360e7a15cc4bf05710f1e1f482108783367407890b105da0b8c34b84bf073d0cc610e8a6a85f7137453f42a385160a8c9018cae8547149c114884b1de6084c0568caf022e1efc253843285170a8c0aa8f8484e3147c551419f93ee27c44ef86d9033d08562c38a2082e708540b9845b0c6213a426f828b066202ac138428b8516136416dc54926190a2e3728d470caa00dc3e4421582e6176426f852707f105ce966845b0b7a149c3aa863108521fe417d84d909be05cc030801b0032483c033824903a62d240ebc8fb126e23a448c8687117d05ce1e092cc806f00dc26f80370516075c1448173263e4c6c35583c70cae14e20b9c0370516075c144826b069a05cc112902b0f861f043cb8fe5101e13644d989fc82e70d941b3803702e61b9474c84d90cae08520b9c28b044a0d341b381d705121c5c1358eaf140602d47f287950f263944761814b02de367419d852b0a8a28949a186e320ea19fc5438f46806f0d341b2836706da0a2c0eb850b006e09ac0b98289044a40ac3e187971fca28440ab84cf13f105ce1448a03147217a41128a171fca1e4c7288ec30a4a052c0b781711b3a0464844842d0612262201bc50b0516075c1448367006e05cc7d9850d0a4a149c30681570b6d05ce1b38fdb1d5e0a2c0eb828906da00dc7d98c710aa605cc30686ff04a500de002850b0516075c14486a106ce0d9438c834d0a561ca4393803704f2163c38486e3024241d425b880d102a1ecc63d81dd05b608540a9928e806f28dc52c87e5051209ac1a6822520561f0c3568797010e00dc80f46ad8f861f043cb87ad1fca27f4508897b0cdb04842c6460d9422294c4b98a2e8a170a2c0eb82890d420db42a18fb30a160f1c29c827f04fa4cbc30681470a3613da306c54315564d7a2c7c4e109ba29e229cca2d149e25cc507450b8cb24c9400244d18a62245a1ebc3d71d6d08d60a9846d04690f1e7ad932483af0d9c0eb84d11eb6150c7d989b5135a3abc4d483c7101513460eb828b06ce09ac1a69105135e26b411281530a6211b44d482359fca0fcc40c8792806f09fc13c836d012a259408c803723f618bc29484d10a1605aa0ebc367136e1aac1b389b705160db4135834d137626a41128fe50f263b747288341135e150c7d989b5000a075c2d984db24aa3bdc11a434182a614d41f9834085170d9c1b289a3051614e41b284d9000a274a29cc28b0d420f0613f827d14f90b6e37686550e32495c2d383850ba60f045ae8000855747ec280816e85170d9414586ed13a21bbc367836d069a0aac13c894113ae272c11081e10c96048433487950f5a3b3c16d86ff0b1d0aae1b2828b0dda27441b38e7306da0d341558538846b08d430682528a7309ac4eb89d30d5a16cc05881ea85570a2c37783671fb50a2e1b3836504d60d3414582ab0a723ecc4e889d713a6271405a921c8a730a2c1b387de85571f7c77a428b86ca275c1b2836d0da627441b3834d05163ecc7578543139a0aac4b88309085a31bc6278fd30b6a495c2a291c08557195c29c827704e60aac58582c50b4e495c08a8a6a8a73274c7d9826b1282189c1108545139604844e280b5150e0a92145c36506da1b4c4e88fb306ce1a8413c827f04fa14e41848971012a150c4e6866d262201e408a84d505162d42336c36504f22504110826b069a272c4d988110b0b1e5c7f289c48a733abc21685391eb6272c4e28121016a304229cc27d04fe09e432b8fb30e3231bc2c28fd30b6a495c2e6866d0002174c53585391d16135436646d386ca275c0f083670b1239cc1b6836504d60d3435680b11e1a07ac36986ff1a1a05dc6b446d38dfe360a356c64b03c2162413586b10dfe22a4356883f0e8a19a411081d704f22502358cd8318b605fc68646ad83c21ab2350c3650d422322356c1eb1b1605fc68a46a186da0d9c1a686a08d57136400246a1917e0a2474a804b008e246437081e10c96089433487950f261eb472882dd1d864d940c58c3a8d3336a463e817f1a7119de4e6895506922622339c095157a4102334c37306f20d34628412f87ae04ba148c34906ae0a4211ec349079d082e11e86f106ce22749628293062242c410545d586be3ddc80040fb825e03ec2ea4667a1120cea08ec17102de42246ce811c8cc72aac493466183c21b4c76888648c3f16cc4dc46178c861d1a30ac4d709b629e2306cf0d06f10426084867a8c0b0f941bd419188d201f63278804800701f4001418d9f6a2bfa0adc18d0322056a004c3b3001117a64d78a3902ae27322dbc5b7142d17566ce9119059116de2db89e68b9711841ca899506f2045453c457f8afe2bfa2dbc9ab142a11b42988f5f1036)) (q (ReplayFast.packedGroup 6 0x3eb419391bf18e5151605a864b0a7a0ecc43f8445088e16a422485ff1fce19ea22cd131246100ae015865308b201bc2a2402b8ca6118401545cb84fe09f4026459586f200dc1b9408b816a15240458c1e85d30ba4151458f83ae215217dc6d120ba419c3804015802a0bea2bec0150b1d09c600a8270854700541514561802a19ca1cac0150729153600a86148a8b00543314505802a172a27dc0150ac107ce00a81f288fb00543534465802a20a222cc0150ce10c2e00a830a889f00549774439802a113a213c01508b109d600a827480a300540284013802a004a0e7c015039d01a600a806881ab005406a441d802a336a1dbc01514f50ea600a87ba87130054456400d802a00321b4c015148d0c7600a85f0821700540854303802a28f217bc0150cf90ba600a8ac6858700544c34299802a23ba140c015158908ee00a877e810300540404237802a2ada118c0152495080e00a8ab283df005455741d7802a2aaa0e8c015154906a600a8aa282af005454f4101802a2a5a03cc015084d018e00a8a9280c3005427d405f802a11f202ec01514fd013600a8a7c8097005453c4049802a29ca014c0150051011e00a8078807b005453440198306310a00bccd902fe309200ac047002a00f4224805d00c623a43278361216622143cb87f300be1194492801720923cac44d890102ba4bd200bc05f124a018c01e805d08ca011c474801506c242cc44287f30f2e0124224804d00960184464822520923cac05a8fe511362404222826b015a45fc00b824f092e168c00c909e80bf011c474801506c21b6c024803d0892116c2ca88d6808f011c47d404980be011e0248101002a1c7c01e804702ae133c26c855111e239bc480892508b6235c287825682af0404267815711e104062a7803c80d705e40bb8c2080bf0bdc00a401b9876062c6a94019809a012c8024017883a23a200ac937007a017c00a854f1dc1005602f80491d2a01845fe803d002a153c88b401589b23a5400b80150032006c35588c9122623d445c81ef11bd017e74a803d00be017400d806100c606a422d8655255e01ac13c85ab1cd217b41bc832b21e648f4292934510de330a035c1a90caa4abc882803d1d2a112403581010a86286428d886f12fe4bc477688c50d9e141433a834d11920fb40a585a903a223744798897116e02d429d8121044608ea0e8cf2d116622d429d829882033a54480891911d223ec080831280d706a432a92af007a116c38c844900be017400a80190036018433780371dda15342a18e67076e08c41a1814b150a0dcc195811900d506a674a803d00ba018403185ef08ca074414080370a4e017c00d806100c602b40b8817506e606a41958ff3057a04641d487e28353017c03181a901de150c10141d180c600f402e846500be07440eb89590a3a15f20ebc05d00c23b1c02f80470092018c661837a83a3018c01e805d08ca149c2a18719007a017c02e806100c60dd4394836519860c0c0b8406b91e223a401d8900807b01ac01e892480d701ac02380491cde137c49b88f106c223a429f80b503a2235c22583ef0f0a110c5af87f512021fbc0a5815d0d12394476188c883a323a41b086410a4e154c26c854911f64a44602889b020f3234442406b807a01aa080c91903c222fa035c8e900d63a5400b801503a2244c08085450a8623d40b08106820301ac08041d1800a15144ac8017002a011c024816106f5041e1d983888203017c02e804700920184031855302020dea035c1071d2a012c02481a903a20d94397806b11ba35dc46c406b808e01240eb80b500d6048460a41d186ca041c0d48e95116e013402388b3016a075c64083b30e5e01aa0d4c6f106d21c12083c34d020e074400c8049177a0a6c420410786aa2322035c8b503c223ca01ec8e900d608dc0eb804d007a011c024889305d224dc08388bf0d5a2ef418889190db2077c77c8d63035223ec85983b3110a34f4712883b026a315c43f41a9863a013402486f7099a15046ae81a905361a1c464410783ae013400c82d1020e0784161891883af013402580470871041e16882e9126e1c4c026804b11f6075c859907125ca194c49f8885121a16a48e8892d1eae226c2fa8ffd020e232445783f3253e2402174c04d00963a548f792af123223ec45f83b30e9d08de1b08937255e07461ad88be80d71a8403080630e421a84474805f00320184031892d126e1b44326806b113618cc8e882790c1e184c329867b04a20de448c85ed126607442ac88af06561ae41b182e90a7e23242338f8880d724dc496805d002a006402382330e5608843a388bf111e2464838806b016a175411b826b0f9202ba3a3c06100c61ab448c885504d614fc3a3472b846624dc36886531232088444788bf06c6232429f86870e8609ac3a34687915e1a1c1e746a191d21a8449b874d0c06184c3aa889b04421caa3aad30104f209445728dac8e570d34395474d869a474444d82210e551d1e1a68f7710d51cae026893f123215640b984d911ae23ec47f888521651a864748655009a24fc44f86a106ce24644648679117e1c5c3108631044a4b7c46b47218d423a5443147058536357221ccc5f1bee10e46fc46df8da20f3a20ec3b31231055e0268049083a11e4936892d099a23240ab86f7117d1b4e10487c48d5b013402586978ca6) (ReplayFast.packedGroup 6 0x3e417f40d38e2a13c2068c09501a9024e38a8092819b076442f40b78df620e2056c46b0c31028638a863a813b364c67b82d31b0902260aa836a80ff138c27280468073293401c8a3a80f724f44d1834912d901e61aa89a280b30e8418592bc80af0d541b089d880ab242c5104053815a093c47687e307c20172022c1470739010e18f9367058d010651a850f143500ce01381d4805f0154588802f15be060c5c180330a962e02019c04300822c440178adf1e1a2d640198b7903062e0c25d804514ee2dfc029840b00ae2afc25380f324061e6c04a803316f2129c0a38b7f1622034c53087750ef23d0c3ff809d035a2cc45c382bb0aaa0f0c11c4057962229dc5bf840b01a600cc5bc802f15be014c80187750ef23d0c3af87ff019a027445e81ad04662cc41538bbf170d011602080430112421a021cb11005e01ec56f4041962200bc0208ade80672c44019804516fd00ce588855b0aae010c1e98397081229dc0198abf0b7e122c5c0802f15be059c020c17715f100ce02180330ab6155c02b8b8707aa0e5c588807916d202840178adf0082014c2ac855703e62d6410380d100b2211432f85c680f32c442ad85570086015c5c383d5072e051c019802f15be156410480e716b201fc5bf83e701c20da45ee8213168e2cc437f82bf0b9221143c64057828e00cc02b80b716fe01e45ac80db16d22c44073c02f15be0104029857881b702dc5bf855b0aae010c02b8397028e0c742a880df1702103453b40b78aae156c021805700fe0e5a050cb7f00ff10242038a7702d22e0202bc3d316fe01565888045805e2b7c0bb817f15f2105c54c4043806600bc56f87d50f9e1e2c58880430796015c1e983d516fe2e1c02a8abf008a036c03dc17f153101560178adf008215742ad80e70e7605fc03d90a9153101160178adf0aba15640a3810b04222da46ea8b4680872c443eb8033005e2b7c020805302ee05fc0c08af915322ddc7868b5901a2016410281f9040e07fc5b48b47170e2cc40d582e51f1900be588802f22ee1f7c57c817d170500be5308143008a01540178043168e0bac5b485190272082410082050d3603f425f8b8716622d641f582cf035614b42758573100210aa021c02f00aa29840fd81f703fa010c5b48b31170e1bdc25f84c905c613bc1f58502808707ec0fe8b6923862e1a017c0b705a215742ac80a1168e078c3c387890086011455f802f0ab6461457c80e90e7a01fc53b918516222afc017805323fa00940b7842516f215445bf80d307a61cfa05bc2d10aba15640508b4703c61e343f080450ab612bc26284c917062df41da83bd16fe10f454c9089082e05aa050cb1102860bcc5bb80a102f6413457c40a1898a03c202ac045157e0b44530855d0ab212145888055094a126427e82ef16d214645bb81390eca0ab4598810f03c602dc5a380a1170d043e3c4875f212e2be48c680f183122e0a02acb11090a011455f814305a215742ac855716f201541758b47021e0af202acb79025603c45888485008a2afc168855d0ab2155c5b4813900aa1b1c0df8b47057b078c3c4875f0fa2425c2c98af916fa13248c241bf85a20b3c68e8b3080ab2de40958139090a01141688a610aba156425680550ab6155c3c487d10b7e15445bf413994c207ec1048201168e2e1c59882f105f2148a095c0fd093d043e029855b0aae07d402b81f907322d643e883690eea400c5bf40f1890a011455f82d100a615742ad85590aae0a9c28c82eb168e043c3ae87630f0e1f4c0f18057073102de1688a610aba1564252849909fa2da4104805583c62d1c17882f9073d0116078805516d2050c53081f5040a07ec104820116b22d1c5c38b3106d20bc417c80b707060fac2aa8b7f16f2011c1f284bf01ba2a640228a7707fa2df2078c0f105a229842ae85590aae04ac7548485094e2de405b8b4703c61e243e8859321be2df205bc2f105f202da095ca6102320fe202aca610781014e530855d0ab2014c5888139027a04d455f8b6915be015416882e305d60bb405b8b47212606fa02acb11026a2b7c09c8abf01e204f45b48055026229842ad85590aae35e40959139095e12142538b7d0fb62de20dfc55d0aae0a9c15e81bf16610f363208643142509be37a829f073d090e57385cf064617ba067c973024214ec1d9824281730d541f9853502a615ac34686810d0a1a3c1374039819e149c01c856709da0eac1e692cd0172087a1e6c527261615342a4421f88b605cc42187c8807300e410f89690c560f342ab89d914ba40cc110826d137e0d6c1528a128073033c2b384ed0c720a8c0568527007217c210fc9a1079a28840678a5d13b20a8c52f84952082087c4b486230aae17ac415848f0c19125623585570e2a16ec4df88db10563ff44b4448f8e2a0fcc30b43cd94ba155c311856b1425033e51080cf13ee0fc428783cd0452284c93a8393103a1fa490b84950c6629721e6c9d913ee15bc40183cd0c2a15a44d086bd144211ac287848e8c2b15bc41589f720a628822b7c9f7102e257451040cf92d227dc4d08a210376143c1a5856f1066052c3f58809019d17d629886c4879b28844fb8ecb1056284c40b921e83cb07940da4063a0821bd403183cc83b317640ec443ba3f610ec0b745f1a47605c207ac0f5087605aa2f7c6c11e52139c57384d9240e)))) (q (q (q (ReplayFast.packedGroup 6 0xdfc495848903720444080847f21620454180932703d213fc0148171014623f20d8d049142506360938735137e06344ec81b1256628ea0d8c36306ea1cd409381ed0c7e15642c481b11462187c50941b18e6a049c8f289690c4e196426781b083db052c82b41b18dee47944b4805517263334110890913ee07ec037845d03fa07b40d8904083fb1bdc14d8363060a13149a341fb85360d8c2138bdd05f906360938735137e1c5c19681270e6a196402b822503f607f44d082870c1a063488381f90c4a0fbc93387c30672052c90441fd83f60cb4093805706fe063639a8127146216cc32c860d03fe21fc1d9883d1e2e06320fdc735065a049c0fbc0571476078e0cf8a12838f092447e4127824e001402791030e5e05b41a681c70b6603f44d4819f135d071e51a8a0d03870d540cf41b3850e1342093c1b3037e0d341b283c505a2070c4e689c51f66274409380050b6619841bb89c710a225044b88785046227020e1c159000906fe3978004836706fc3978f1b038606cc4da89a3135216cc97889b9135d06ce78d80ef0a863f544e881b31389070e4d68fd5139506fe1b38365134506ce30f89cc81ff1abc14e80ff0501069e2fa8e631809067e0cf87c3103a0d020cfc2250b31063605a8645088a1e4432e87951d9e21fa0c0c38114b905b628d911122ee146c2a0823724da056426c84cf26be16bc23084631dbe184430e86090a82461c23c84db03ae06040b686a50bf2281426641818c2218740b69321078e09320b6c41d17ba084c1c886a50369025e023810d012d056626785210c224824936814b09b2196494580b7088226ec4eb8637073503de28d80f6826b1bdc27a4127899e001207dd0b1037203ea091c14b1ed1046e1a8866c821f02d44e1410b8de60efc1f585a4812f0a5c0e140338066046408740338a0a040c1dc865b021e133c14a867b0592052408580970a4a00cc239854880670a5459482cd012a06fc256802b060600cc85b410f8206104c08582950a0a0ee41a2867b012a1c7408782c902920ae459480471ef63e3a087c14702ca13ac1e185528207043c08a811b021e0a54163827f012a040c1a28f6f0005046e13f810f0a0a0a54227855f07d60b9a087c295012a0b24166855f0642040e23e8102821b0c8418f80468203086457940f984ea4732075c0b51421034605a8a12819706341d640c39bce37841578e0c80bf2b9402f40afa40612a41f4405f86f208a495c8255092e444c127871d16363e7419f83451b32479406580c30bce02bc0ac91c9038e100c1c4805f00da3dbc3818252815f093c889822904aa2c6c7ce834523ca032c0578b6702e902be8f280af049e444c24b859b0452095495c8b1b1f3a0d1406580c30df21a8c34a871d051605648e484c7038e043a061cf39051e1bcc0618149207e168c89b85250ae9032e91281450655030e85780eb0b4502be24b83650e663f0a020ccf7178633ec6828b9519dd00762fb844080071534858805b0a9a42c413e814706d209fc568804b07d60b9c2be83e3079609e42e586590aa60eac00e8a4b01e6494c04a92bd00060dcc24e9091015e150c78d871f0a56030c29c842103021ce444687ff08aa114c09183b3008102be74f85150ae210840fb840708ad000e153827904fe292c061814b0aa632642de8659006e0db42a4871b252613fc07c810101a20dac0d382f505a234d40018915023602bc36986b103fa078c79e8789026a032c0938f43178a06cc8e94003833e10d408d80c31932000c1048ea50f7204dc0b6848719fe33f40868c0a833f046c37f80038d62162c70c8bef1c26000c636411b818602bc3ac813d034a1f143ba81fb1e8631846fd8dfd23ae2f9a057c16d033d00760a3804b07561534858827d06d209fc1f582e70afa0f8c13c8171015e007c00e811b012a4a1495e8f59130608e41b9859506d508e61b681ca842300dc7764205840a08441b0820589b2146c355825b0a4e137c27384e9144227dc102850b1e0e189402e881d149a25a412182210f02295a108c4d90a361aac12d852709be190410889eb142a06047ba82431bad084632084d90a361aac12d850d09be41d410286db058230141358885110622043cb880f1dba12dc279818b0bfe47a2102c54b0aa24c1c0e041ff8c6e17cc30641f98ec227da0fbcd3b18fe05fc6d540098a963b842a8850d09be05cc26c81f90a36002451d8a2113ee28c42358f5f1e0e206c526880f20e2284c1ed8a568013146c0044181944a27ac50a8f07145100260fc855109ce13a426f817309b2002451289eb142a3c1c0ff8a288013154428684e709d2137c0b9907503fe002450b89ed14660e9c2d482f6801313640b984df09d2139c286855103fe1b6c0fc85cb0cf616a42e8889903ee06040048a0a83ff176417b41f98a963b8426c851b04b507de51a8a411e0e27c20ecc04504b20cf20eac1d50a6e14f44a541d592ae14c44a941bf88ea40dc37c41ad9ca60ec20d5c46d168506063fe89eb13e226e44ef417da16241340b541698b4e47042d04167886e152209cd0fd242a19ea095c5cb06360de2087c38b0051042e2e58ae481fb0a24112864b03c222a479690d5107e062c9ae40f988fe0e2a078c5cb06f203a6193832903ae172c1bc870d0cf5039e34e84c081b71c5c2eb40598d8e016206ac29f0046) (ReplayFast.packedGroup 6 0x18c3d7403b801a0d54508819f02da28e200ac5431f65003e0068659007619040298527002a015404389d7011a28e48838a2f1bea1b6c2348359180a220472880a3001e267c1a4809712ce17f409192a2801f003401d865900a6023451c9107145e003c30640a3801a00ec3208659002a015404389d700a6023451c91071bea28bc36d84690c1a00bc04b899f001f003c0358966812f1afc7c4408d801a00ec04389d706ae003432c860d010e067c4eb40878cb20034306805300760ba4046896713760d7c0839000802b003432c860d00a600ec05189bb0dba025c4eb81571472124c00686590c1a00ec04b89d700a6055c51c853307e6028c4dd86dd002a259c043899f090a10143208713110a220c4408f570fe63b7405b8827165e39347fe846d06fa447a05bc1571472219c26782cb145e449486d40a3801a014c00a8659011a275c04bc00d010e267c029801512ce1964306803b06ae2cac2678a2e811b149c820836306e60dd418b875a8117054c2f2406b86c2041c2db40638cbe1dc202fc37f02d9014e006865903f2014c51c803b06c2017c1f8800d007619040318a2f0a5e1b6c39188811dba448c0a59057034e275a031c659099e02da02fc03b0c82003432c89bb0dba017c51784cf00aa14dc1ae405f807600344dd864100af11b44024053801a19640fc803b03de275c1ac805326be183431b85410896015a029c00d03de275c32c81f900a6267c28d83e700be133c45d868280bf00342a7823700460a1c01d83590a36190451791fd180a2204728843102960cec046850680af28bc1f786db2679014e32c800d010e015401d81ef13ae0d6431286410e26014c9af860d0c6e15041f78a2f216611a44428805032626ec0518a5280a7146c2a783e7230e08dc02980e100da24ac0b64053803e025c0868147039d00ee0068a5e801f146c0d4871b07f608c492687430496014a006c735024e00ec4d0800d05a2003c51d81591462048432c860d03fe015c1ad858d0f5e1ec43f9876f1026110c0d1905513ee052c720805480af1cd409380d08077003409382d100c61cd4093800f03de28ea007c735024e015c4ec803b001e247c52685bb09da017c12d808700d5017e0078735024e015c4ec803b229e003416891770e6a049c007805713b200ec48f8a4d0b761964006808b04d6247c14a80950e3a0f0c02f8043211240fc129408b8116135c26d805d00be4224072408b923e0d6c29580d103d6295c238806b842a0ba44fb403b801a1cd4093865900ae2764007835b052a02544b4826d0cc2088452b803b08e208ec02a814b2452284a01dc735024e13b412d805713b2003c14a80fb001a28c4090808b1425003e006835b001a1cd409389a10cb2003c03581150aa6112401d84ed04b60444518403b899e015401d8a12822b049c32c85270a4a07e405bc0550f0a1832035c735024e0034168865900d6149c29281f90af60152035c14b02de05c46ce8666801f1cd4093805713b200344d0830905a2152c05b814b02de05c486d8d9d211216d40e5842d06da201c607865f00d6003a088c2850d721c5436b812108da16343d58edd08523d3a05bc735024e268438a84ed001a19643068549099e01542359221103a206c2cc85fd11a9018e04380b680af1cd4006812706a2078a006c1270e6a19640068a3b0c1a018c4ec8057033d018e0938735031a295c4df83cd0cb218340318055001a28ec37a91e503da25a40689221044209b440e87970fe6098c19281dd075e3af42d3406380c61cd409389d9001a07da031c735024e003451d89bf031a295c81b8111149a1b1c0314111a3ca25a411086271342155c2dd8ffd1056123c509400d824e1cd44df92b3024e1cd44df818d14ae003408886590a2e03442f189a10c1a11cc38d89d900ae089408a8a4d1f521b1c0fc826f00a20a040a5852b1ed2144c2214115844a1cd409389a1050e0f3432c860d0a2e04548da8edf029628c40ff8f690daa1db43e187c108a21e5c3f984b10f21045631185570e2e049c32c83ed07f61d4c0fc8f17088614ac11b41118e6a049c32c85e313421ae4239871b0dea07a414e839f0d8e293431185bb2566276402b8225130225a4113903d036e0a3c2b68611105646d43de8122801b1cd40938659137e063452b80a313424acc4ec851b00aa015c1128115036200342a08521026a080c30e86110d9a07a481e85771fe100360938735137e045418c8317060e4acc32c8057031a295c05189d90a36015435b8a3125761b54234852b0222183406881b9088627dc1fd800c837319143f887f7105e1d14380865f20d506c614387170a361adc37a86af053a0b7c170823701a2150451883850daa11a4284814b1ef63da454e8266822b1cd409389bf2566276432c822500ae063452b80a31342146c02a86b7022a1abc14e829f046e18342a08a310daa11a4088829906f21424135814b1fca16447b441158a36049c39a89bf031a295c37a81150a821484101861117e207a42648300822b1cd409389bf2566276432c82250c8a015c0c68a5701462684143871700aa1adc37a8a310daa11a41bc8eaf022a0c040ee81e90cd208dc3ca87930a5603444078f471ca22a3425b81771ed1045628d8ea9230a05ba088c9d913420a1c4b482d51e3e1e4c0d840a38a361c6c37a82930622)) (q (ReplayFast.packedGroup 6 0xdb403580991e1a1acc100816518f2029c079801b0df600dc58a8bd7188233dc09b80dd0eae1edc18682d1013a039e076820d034e07c206ed1d70a9e368a04dcd7d18aa05fc68440999fd23aa2018c5830d661b2c15685c502fe315200dc06b0036037401b836d009a137c27484d90436083413980e701360dac29386eb03320c0200dd08901ba172c37d836d06c6064c02684e909b207d410d820d025a2fec3598151014e058c2a7813300620c3c3da875f003639fc45e8cf68037006c122403180622f5465c8c57013104765188a15144a26b43278b9680d701ac044c27704e60132035c4df0b9601ac0448677264a146c04dc5cb006e0db41b58ccd17261bac34180dd00d22f7434e83011d5241340b740898112172c035809b12e217ec1a6819f12f5026e2e585fb069a026c045834909b2254204dc53704d6250431382210136417434282a51389026e4a08221110a16644e2406b8112172c1b6836303de137c03589b71336287451b864f013501ae044836304d601ac4b68939044217544bd406b81120d8c0f7836d09be0d34135811d127a13644d6806b1351047608e895504421754501411d8c8214dc73688850f2e026c4a4904913f1026e29b8e6d11060a1436e87130d7e11ac7f6882709b220145158ae71451015e3278056811300dc16a8363006e172c52e89a103de28ec102808909be288434180391e7e064c47e821b24f9022601b811d0112172c1b684df24061a0c0c9809a8357051c568419787d6065a087c10f133d069e37380ae83334b449164197828e01720c9c213038d063e4e889970692257a0c6cdf5142505e652b89bf14aa27620aad2c30bba163a09fd04120ae0d8c30e822f045a05541b9881f00520ea4198802b07164ad423d813e821b04348564177a5b6221457b40ff809603fa0adc31106dd040606a84d900be040447e8171024e13640068a59099e015435b846b020a14342488803102e49d4306409f89b6135c04a871d052a0f0c2a98165206e04041eb8604803704f404f9002802f056c00d8177002d056e6788cd902f230320a8cdd3097a215a09dc27b1e6d025e23486db0a7a025a09ac2930dd60c6c21180fd81fa0c02046c5570119043e1a489d681d70614060815081ab00dc02040838b9a04d2020c37500823bb42a186552362063c78d872f1ce609ac04189d11346271406789ca810714ac1128355010626b44d48235135d020e0418a2514560f444fe408386aa14ac090815b03c204ec27c8a34808306fc7578193136e06340e581bf032626dc0c684190a96150c8d886030de2063c7578f1b0e5e1c640a58c4f18de03541e482ff00521a74149808306e2086418d817501d62e4c3ce91f71d8217ec08781d91a020102087ceaf04d6065c4e8810f138649ec4e44197844a0cd43e18797203d063620c854b0a861bc40c78f1b0e5e063439784190a9642c40b74193837e3c6c39782d101b5063e0608d47030901e61ad8078831b42c406a91fa830b2cdc1b28fd51e36001406dc185145903061b286e5001a036c37886ed018206164db8a0f019e293a060c3730dca1bc401980c111a5056e3ef8d1082b34b5c739932081b7036c37886ed0dca1bbc35283651f86251449d894f129a02d41ad81e102b2317c7ec92d718d61bfc64441599f7a3dec1a340db9d8e1bbc0ac89eb01b60d9411986f10dca1a942a588d3067e0dcc6668b931a5e0864086832a81b70d9437886a508b6036a0acc40506ca1bc437286ef0d4a1c6419f860b0c2618741ba873106e612cc006854b043205d40a2832b006628b20abc5cb235d04d6329862f0d8e4af42c08f39245e4c5a067c1e10c96033a01dc03b02d903fe1bc8303219a163c0eb804701fe117a05bca31016e284a093c00d146d037e06f83e7007900660cc8018824b051c1b4412387d6052402340418b8601040cb85de822b19fc2c34111831e132c6b841078c961b8413040a5820e05c40ad816b014a14941fc4107a112061207fd0891d5e125a07ed02721621462061c4d90019026e061809a81df00342d740e589c20392075c1750d06051c072c4dd00b903861b48552805b038401685110f8a2fca070cf3d0e96366a06dc033067e0dcc85682e6816f26fc3d38a56814744c40ed8740811b11a435d80da810f46d48d18609239d018e0dd88250f4a0ad2029c4010c3a1a740b684db03ae079c71e823f024a0794014403ba222150407f8134802b167c50185371425003e59b85ae801b003c006801513ae0d9478d8a53007628bc3778a110e5a184c05a9041068626ec7bd8373054207841ad913318bd00ee0068a11001a00544eb800f25e20d9478d8a5314723f5418981e1137500560068063145e005452986450076003c105835513760a240294063801a0054529864500760254007865914220d540cf8a390a8e4a2c92a847906fe130c301814b13763a8c2f08f2d1cbe1c0a00ac00f001a3ecc32b8f1b113a0d344dd8015145e151c508819f147100561448f1b069a3ecc29586570dda1b8c0908015147240ac0d5846d0f820774407905f0b4d00ee007800d06aa00ec4dd80ef1422067c2a18a3880770b44006899f001e0d54143803b145e1b8c090805314a63ecc37686570a56018c0ee85a7075e150c51c902b08da3c643e04063844a267c14380eb0551014e4f480fd03c2) (ReplayFast.packedGroup 6 0x1b8c82e88830f5a19b44cd80570d220b64183803080af01f45164037850a14f438981210dc60b4482e88830f5a203c3b989e9097229145d48a4e806328b429e8a5902421b8c82e8883101e4a548b38a1c805b283c52e90011106203c01086e7145a0484507853b0dc60b442428469006212e41d78fad0b4e29142ab86bb005900c65168a0f143a11a44db80370062297201bc037148a28b44db8121143a11a4507853b03ba015c527805b00ba068452c405d83ba048494a88150f663c24336828313360d94150885c80b70d340204037936e00dc1a6835f0082297201bca2d143a283c4db812108d214ec0ee8057149e00dc78487b11026415202bc3b30c92019201bc9b7050a266c04a8283143a1aec2ab8a2d141e1c7401680370b3a0e7c1c391aa806f26dc142899b012a0a0c01b8a5d1cee025438e80c1025e28b4507853b136e04848978b4b22fa02d40118c1f00c2120a01bc9b7145a283c50e846900631934402402d8a7611a44db81210dc6184c32b8a5d20ba0d8405a87131102221c7a7876f0506413c0d14007865a060452c8a2d14ba14f44db8a0f2002220c003802189be2872003c7ad18f6077440781210dc611a4003808d0972293c52283af1d3500765078a2d136e007451b85431f66036a00ec53b00820fcc1b284f913a5000e001827f00020dcc29383ab03a1000e010800106e600b438f857d0b9609f4001854d2392040c28a864f00390086016827d0002207c0eb80030c9e40d438f857d04f2172c13f826b006214342a680550042096c02b83610e46221444087971dba394402d89cb006e270202dd06b1c8602c433b86c880af4104305813f05cd00b602b805b0a560004016935e80b7015c29582110a9a096a02bc54d00ad00c613c80311569015e2be82790b9609fc000804106e6000c05e8549257614344fb8a3112d2284c51d862d0442194405a8aa90141000e13c827f0a3602f40018ab480ab1b4436d8a2e80971afc50f404393ae0a44508403f80022c1a016c1f306e50086094820f02f90006000836d005a14640188020803b1c2420a801d0e4a115a01bc9c70e4a2732018ceaf000500b60008021020600dc1b540218062000401084d9005a00dc1b6836b01f6260c09a8085062900c6016800106da0d8c4ca8295199a2e4c6ce804307ca016c010802d199a000414a804309b200dc07081a90a9100860068a59005a000401b836d006200fc02a80ef0d6e260c28c8293199a2e4c1098193020a13ac092805f0202049c079816502c20384010852b03f2277428783f6807f00041b6803f058a064c3ee403f82320002018c02d00020db44ca8295199a2e4c0218125013e459c275402d84ee09cc0268037001a00c44db836313a60894000836d0a32260c0c98a5d0c9e345c52c86d1124609dc13982a7069a09ac07281470356065c02a805d0796135c516853d0b6e395c442888303ba1e5c40790a520d64a543818a4f0166047c0ef802c806300041b68037069a0b441b5832d132a453c044800d14b6297432780e5028e059402a82e900ba06a40fc84d72072096c7ba401b8aa611dc34140018062006c006800114b200dc4cd8a5d0da200fc4b180e500aa012c4e981ef0546049c96781f88097003452c86d10c6e0f3a01fc00d14b200dc52e86d104d6193c110803f13a608f4199853d024e4c94516403f801a00fc52e403180360034000803704d600c426b84db00ba29744b185fb044200fe1b189b70baa1832018c01b001a000452c8037069a09ac01f8031136e0d8c4cd8a5d12c628b44e9853d0da241740728287044a392c442888300aa1e5c407826503164a52018c00d05a20dac0f78030807f003411985fb06c607bc4db8031824e297402b8a2c800309e400d803706da0d34135854d0afa00041b58fdb03de00c41ff803f134225b44be8191130900fe01f825b00961dec08e8a31135a088417d89eb050a041c2d4900f1455012e8398df120ea012c4d789ab137e4b3c16d89a680970c24142866d02421eac56d8f4e807f24f40ea8309050a2544246895515b6024a018ca2f14be26ec83a807c805f043c4b3400184f200dc000836305aa15341a6826b005e00c44a089cb044216dc2c2888480630d2411289511f5616da017c279006e000416a854d069a09ac4c289390b6e088444287971fca25ea000c57d0a9a09e413f801b006e0db41a68001133e00c4341803f21120d8c00184f702de4c2c0a591850a561acc37e89a1127225c432781ad0e4500060178031000200fa018c54d04fe00dc1b6851b0a96096c2e083eb017a012c0a180a680030d8c017857d0a9a09e413e827f06da1a0c844800309ee05bc98591850d6600c437f824722623e9c3ce830100461a7c15580010d3100be017857d0a9a006c01b8a2f00d60d8c52f8a1f13ae193c04b406b8a9a006c517857d006e0d341b581ef007e149c52f89f5143e1cdc51c403f806e0dac0f7854d1fb615f434190890a92029a00dc4d9003600fc0b59185003600fc0b58f0d02ea01ac2a580a6807f006c0358099007e04442a58170807f026400d806b0b963c340b2803f0136084c03b827700fe1a0a03bc0f3199a01da042cae7152900fe1b6806b01323c343598201007e03cc00d86fb006e0274062813d034a378c3bb80850f6e05fc1868a9b05a20b4c0738c5c813b))) (q (q (ReplayFast.packedGroup 6 0x8e11b802323f900be29d8848802f03ac017854b008205bc07880bd005e038485880410a9605c40079089028a054400b88070232470a00bc0bd0006021402e811d00d60194092807b14de495c00b81e1031d0106017854b011205d4044802f00821c9c2a5805f0e3210ec04a854f01aa017c070808501de04dc07e8a4a8113017c0b180f3256e0354017854f00ba038c02dc03f001d00be070805f010a1c6405880c11f66016c7ed80e5008a051c073816301e605942f892b70aa64c9c048808f083e095c03080a7022a022408c80af024201d4017818f081a094c2d689ee81cf016c072814701c23f6c7d980b1010a0dec0018109160204ba072c0e11f660304058808500060424007814909d604bc292806f01b62a1202fc003020a038402f810909d605240074061a446128c0c18187175d006600c80e680bf039402087270a3a1bb437286f10d4a1a5423980850006468c28b897f09ba4aac437918700be01840a184e102a602cc9a0821701e606d414040fd817a03c444a800e813706346fa85f280b71bc404d401980b6006460a818719f1039e0ac84a0806b00d40068032806b003407e91e5006a003a038c9a700e227c2009c51708e6137426f84e10026056c0af80f902160174073807f042e17b425586c702c612b20afc4df0019004e27084df09ba004c27084df09ba46d4308800d01f1004e00680f900fa042c02e86131ef6004a0adc4e109be137423991b51f8210040068611022203e4916415990620f620abcd9d02c60dea02dc01903120674605400780b6001a0aac6590309054e0aa80068007000c00340ff81fe001a0a1c159000d020e0418006827704ec0034087810e001a019c033000d04fe34b80068147028c003413d90a6001a029c053000d0026004800681d303a400340f981f2001a09cc139000d04ae095800681e303c4003413782ce001a02bc057000d013e0278006826b087c00341338a8a001a097c58f000d00ae0158006825b4be40034037806e001a093c173000d00c60188006824b0e5400340cd819a001a091c465000d048695c8006823f055c003411d8b56001a088c3dd000d043e21c8006821b238c003410b84ea001a084c413000d041e1db8006820b4c7c0034103896a001a080c1e7000d03f6494800680cf019c00340fba552001a07bc647000d03be3e4800681cf0fd400340e59432001a070d105000d0376917800681b7433400340c5a5fe001a060d30d000d02fe77c8006817b4abc00340bba586001a05ace5d000d02ce0eb800681633b8400340af87be001a050c84d000d027e4518006813b1c44003409b9dea001a04cc5cd000d025e2ee80068127176c003408d8bb2001a045c5d3000d02263358006810b1954003407f8ca6001a03ec633000d01de318800680eb18bc003407388b6001a035c463000d0196230800680c319e4003405f8cea001a02ec67b000d016e001837480b314fc2b140198336006202bc07500b1013e00192cc807f08740914037869e126a018c003021100b618d800e804302ac341400f86e600041bc4007800e003c01f8561001e00c452c802d004228dc00389d3009e2974368835902a6103c01b403f804228dc00384cf143a11ac0188a59001e013c52e86d1005a00fc4e9835902a600da01fc007099e28740188a59001e013c52e86d105a2008451b836322120dd41b98c9d0d064b3c29389f280631364003400f800e13640038a0f099e003c52e89b72002220476e88850fe60d7c0108a370c9a29640c086d7005a001c50e8f751e6a48844f9850d02960ba44b1817121b605bc05585b51b3a0c94447803f075e293c1bc86f30b4a042c086400f800e133c007402d804228dc29a8a0e8043001c010816d009e297429f8a0e8043001c2a0800702da283c0108a5d005a274c27d815f06c602fa016c00706fe266c0108a5d050e00b40a580f6805b392c3688e7c8043208c003ca2d005a297436d853d0042077400389b700620d8c02b4031945a00b452e853d0db600840ee8007136e00c482b805793a621e405a8a0e806300b452e8a2d0a7a1b6c1b0802103ba001c4db814b0062274c9598a3708da00de2268a0e8063193c39188811ca20a341c7826b02b6266a016c007005a26da010c007136e008452e802d86ce0102010ca2d0a7a00b451686db000e26dc0109037205a274c50e8af71106203c1ed8a0e804300b4516899b0042274c1dd87130db62bdc44182870bd22874725814b110a1fcc327808b146e46d41f69021141d0086018802d0b12001c4db836323ca02ec82b90410042182c116869523ee01cc18b81948063266c0168589000e26dc5168a450062274c1b191e5017641044b187030bce25e41b081bb1bd900c636d871315ee0a1c44288831c9617a4228814b143a11b451b8e41236a3ebc4f9402d800e26dc52786f5005a0a4c18880fd258900b64cd8361145a001c4db8a4f0dea00844e9808b146e1c6c36d82871c96052c28d802d02de1abc24080ae805b0e142844021800e26dc1b1829b1966415a00ecae500022d32003c2d1000e007452e400785a21c7c010800713a50086516853d0dc64174441880f0242008450e8469005a12e2010c0211c8a00c2016c0310e3e28b4507802d0766293a010ca2d0062266c0108469006d00c61688a5907020d7c516853d0242) (ReplayFast.packedGroup 6 0x1ec142846708d201f428f86c304e2018c02b87c1106900be005807b0d7a0a142ab911b0f4201c4423401f801601ec37180250d7a0a1401e855709da1c54236911b0d26298c3d087b3101a007c0348007001601ec37184af004a0a1405a838d0206014a00fc32f0152004e02f866c8017007c03e800b09be01a2005c065004a1ae401780610daa002c013806f0366015a005c047000e01bc02b8065004a0a1c017801f00fa137c034800b00a601fc0808013236a052c02880fb027e022c04c9171012203dc270802d016618a407c80a9017243b401c405180ca0094037805703ba02c4112865106aa3c3c1c7401380261bd428f8501070a07a4028811302dd004e37a851f040619947b5400b800e0194012802f00c2002c04887e7106e20b48a3803d025a002c048802f00c21f9c76786490ab201bc02b8717005a0fbc31482250ea1002e00f807d00ca0094017806100de015c7d4802d0016004c01e400b800e0fbc36383b30c92156428f82870e2e088c1a4862d0fb20cdc3a987510f1e052c78b8ecf234646cc43f852b0c2216a4005843e80cb007c816807c8073009402b803d01523f1a017c01f099e01f200fc007005e0194242801e806301fc04c811c805f001c0328061006200b402383ef013600bc02983b30c9204ac034868b10221fcc0588446805f001c01c8031005a00f43168065008e1c6c03f86f5018202442ab802f03de122402b847f0e2e088c0b481dd082100be0038031005a1214060809107261bd401e80250172028c1a5882b0f7a000c037813900ae02a40178d7e8183001c00180ba80cb010401c403180720104003848500e600c201cc007025601a435b806f00ae000c013846b014a1214495802500720a1c05d804700a640c440d926a800f030c003402380be01e200fc03b00ca00c2009c01f0a9e004a00bc0170045026e00b809a817b005c0bc40b9802e3b8a05bc017016d005600b8014816b005c12d40b1802e034201cc017007102be00b84408153005c16a40a7802e1d0a052c0171be1025600b89348123005c526408f802e1be2044c01706d5021600b854880fb005c510407b802e26fa034c01714bd018600b8a3080af005c4ec4053802e295a023c017142500f600b8968804f005c51d4025802e2682010c057008d005e0308016801b0c2436b81e11dcd002e22480b4800f0034002c4df001e00060008149000a042407484ea800b000c000c00d000a15448e187070e160c6c005871d0282001c00086a904be060c2a581c0801700142a891c30a36149c2a5803d0016008400080d900d1008679381c0800b00341918005004200f2002c00d0646001406f8682800b014c191832706361c2c383802d000a470c61e803d09ce021403d8e65074a009401392030112181c03e841b0816074c05480c88113032c1ba80ed02dd02168e186a9081a101c06480d718c601f40a0817f04bd01f65d3865f16c1014e191814900a500f6273803c80f7072432f865d1bfd01de2bf80a0805f43c40bd8fc680171914030800b008228ec4ec802d0c4a02e4509400b80c200b400589d906d601da005c061013628c44ec8717126224d4016862505a201ec1a68225005e284c06883ef08861fbc3fb8e511c8e1d142ad855d0d1e3f941348ec320f2053c0a6800a805f089438b802f142501ee03089d9005a01de38b822506aa1894509809b01a20fbc22584430fde391c5c68f63153901860618004809b0fbc1f88a02805b00b44fb804d002e27b40aa8060807704ac01d800e809b150c00f404581e200d2016c04d008a00b44d3404d801a01dc4e08359009a27ac29e86db008a269c57b88850f2e1fcc41d807b047a250c007807d13be0c64015813313e101ee0068045134e25dc001892a80ef011403789a6809b01144d3806f009a01044f680619382070c4ef404d808227b429b84d913ea1b4402289a7000601bc49589c1037a1e0c4bb404585a2269c026804501e2190403b885911061eb40304077808a14ac00f84d913da14bc4f54061934e0114078806100e30c1c007406180c22704112801d12ee0a1402686dd1dce07844f884df13ce090c35f923913de155c06989ed0082411c4f54061803a25dc02686dd0e3e1c4c0f7800f13da0c1c77381e113e2137c4f38243002a416c2358d5513dd0116006871f08ae193c0f789ed006a250c4fa89a7009a1b740018033001e25dc18385371dde220c3d6866d00e23b9c4f580bb03ba27bc06e85a90089013602f8353138101167fe82411056270443e805f10b1006608b8525099e04a4022825700c2103408a401180ee10ba003c007018601ec0ae801101d61522008c07b00de00448bb801880230134008807a809b01ec037854b22ee001c1ba83730032003406c8219009901ee03d854b014901ee03d9245039501ee0378d9d02dd01be8198363001a001a02fc34d000e3dcc02f834d00d22e6463a4069814a0064061882080bf0d34003800d069a0dcc2a58329069a2d341ba805389ce137c385870700d21a0a020c541003d00ee18c80fe804701bc00185ed0d8e0ac200fc01f0a3600ec8c38521046e154c26784d909b61b340118053038a02ca011c0c3003f008c11b801f26be42a41bd801902ba010402f806b00ca0dac213800e808308dc00f935f2152008c1bd815d003200141b5802d0019)) (q (ReplayFast.packedGroup 6 0xc007844912f600344c286db00b1000e00380010016000c016851b0a4a00244c4897d2542267a007c005000e000402e85a90016193c00887130aa60fac295800d130a1b6c009800f060e1c340a4899f01fe24e42b2868105f5004e000800707d6000c016862d0c5224e44c880f1001e00ec04b91c8801b002c1b0800c80230004001802d07de25ea006c001000600b400584d90082133c4cf898912fa25ec368934e80070014003804f0a4e01cc088801100b500060038003001e001c000800d06320c5c059805c800b001c0014001800213640024001800e0034001805d00d6013c15380130aa2003c8e480db150a0004267801b00290006003800d000601740098551001e013c03582a72392036c542802d0002005452581131ede006200ac17120f6055a009c007001a000c2a7805c801b003c0a4800b002e003428d8014801b0084153801f001e005c0128525043a0cac037801d0da20034009401d802e149c01682a7003e003c10e832b00de010a006c0070042088400b8527005a146c026800d054e007c0078025014a143410e832b00de0c1c2d4823d138a273400e8f3501322074933802280430a9c00f800f002e0094292851b0a1a0874195806f128e25544b38941129214cc3688020804b001c001821d0656042401d400d800e005c293802d0a4a146c28682a7003e003c10e832b00de0c1c2d486210c5a18a4015800d004a00ec049801505f62922012c94712be25544a089490db214cc010c287015a2bda00bc0070006003c10e80b302220a9c00f832b00de154c1f5803f0a5600ec00b80210132033431e8011005a002c012862d0046259c4a086d9004e419c57b4025814a007c2d4804d0046156436c8029004e21d4012885b044a2712014c967047a275a013c00f060e16a435c8700804b1b6443a886d1076499c43e887104ba416a011c2a7031e294c36f89d08023001c05580108043002c003800f043a0a9c00f832b07d600ec0128967000e0a9c00f800f043a0cac05983eb007600944ad855700de154c2958003027a188409a802d00420fbc36881770045009600382a7003e003c10e832b00de02cc2a9852b07d600ec0018135005a0084148800f043a0a9c00f832b00de275c011c007054e007c007821d065601bc05983eb0076000c09e8621060e16a4368801c8043251c4e2801f0b5208f412086d11411005e00382a7003e003c10e832b01660fac2a9852b007e000c0378041002e01b4077812f010e00b40a58375069a0b9468783af0016015401087831389008600f805507de19343918f7f1109005e003807f0c1e01b41f58553010a11cc00b401f8e1a003a00ec9d7139e25040dd89068027002c4e3823d129100361ff804b133d002e0038013001a047c0038013001a0284033800b1e72027c00e801f00423aac030803d005a18b4029855900f618f405b80470442078476783ef07662d3c3a84021800e027404686c100ce01d437484d300ee1c3c0d782b722e6074a00fc007024e00360108053001a0184005807b019e011a006c007003a004c03a800b003e02bc012800d00a6026437980c501ba020422c400d800e002c00f80af00be01a4014807b004e1ebc0068022804f002c03d81e10c961e5c0588268804b001c005801f015e017c034807d0d6e01ec87580a5004e11ac01080530e92008e01980248043001c00180bb0025007e003801300ea1b1c00f83a30a5213548968123021e02ac219401f800e007c014800b00f601a436b801d007a004c016862d0042008c01880530ab20784325802f0c0200943a2803304d2015c14487b31e262e6c0c582dc8063001c041402f8ab2192c00687b30c0100a600e8221007900861f78046803f1c5c052827100ad0076003801300ea007400f8029000604ec12881cd09aa0082014c0290025007e00380130062004c00f80298052002c01a80ae803f0184009801f0053001c083401f800e014c325800b00f6078400982c3004a0a1424286e3003a01d404a8069006a1ae4184805700f2000c05e86350f961c5c11282510276081c2dc87af0f56165c0db81cd00421e5c3d1846f026209a415980c721a500760038013001601ec30d86130c3a08a4115822700f20074012801f0d8e00bc024803700a6047c034808f06ee21842d48029211a03d201bc0070016004c30982290106007a017c0070c2608a400f80130016020c003800b00f6014c3098229003a009400f805709a601a41848036803f001c009800b023e02ba00ec0070026002c161810d015d004e003801d0016022405f8012803b001c02280138122007403486b5002600f40038003001601ec03486d706f200cc1ba8307024a015c057834d00ba149472d85a902961c047e28b9a803b0074009c01300c213640098061001601ec0128285012200f4315855700d20c2436b801f0152017c110803903ba0b5c3d7804711ca00ba01cc007004a002c03d80690612007c054828500be240c02986f300fe00f47f885a70b52011c1d78ffd10561fb4192802f8082009a00fc007001601ec03486d7004a0c24142803d065e16c43d085a90b5a1ea402980dd03ba008c16b40138122007c017800b00f600f40128069065e1e843d480130236015a00fc01f004e07bc054402f8122007c0138025007a00e4017871703de015a01cc6bd0016) (ReplayFast.packedGroup 0 0xa001c0008033014d000600080110016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30129 : (runProg 6 (evenMask 217) (s30129,get4 s30129 0) p30129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [39] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6071 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6095 := (m.poolC false [6, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h23 h62 h64 h78 h87 h94 h96 h103 h108 h112 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30129 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),(R Z5728 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),Z6887,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2736 53),Z7665,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3882,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1231 u87 87),Z6018,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u121 Z2128 121),Z7002,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4644 u62 62) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z6270,Z1391,Z1391⟩,⟨Z2336,(R Z7198 u80 80),Z2336,Z2336⟩,(R Z3076 u44 44)⟩,⟨⟨(R u15 Z711 15),Z5385,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1692 65),(R Z6553 u94 94),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,(R Z7405 u80 80),Z2608,Z2608⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R (R Z5788 u62 62) u126 126),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1963,Z6915,Z1963,Z1963⟩,⟨Z2753,(R Z7766 u94 94),Z2753,Z2753⟩⟩,⟨⟨Z258,(R Z4272 u103 103),Z258,Z258⟩,⟨(R u121 Z1279 121),Z6071,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2173 108),Z7051,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u15 Z512 15),(R (R Z4714 u62 62) u126 126),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1432 96),(R Z6334 u80 80),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u78 Z2383 78),(R Z7238 u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u15 Z730 15),(R (R Z5417 u62 62) u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1752,Z6646,Z1752,Z1752⟩,⟨Z2661,(R (R Z7446 u80 80) u94 94),Z2661,Z2661⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3795,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,(R (R Z5855 u62 62) u126 126),Z1098,Z1098⟩,⟨Z2000,(R (R Z6936 u80 80) u94 94),Z2000,Z2000⟩,(R u53 Z2808 53)⟩,⟨⟨Z334,Z4368,Z334,Z334⟩,⟨Z1330,(R Z6130 u94 94),Z1330,Z1330⟩,⟨(R u108 Z2220 108),Z7116,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z580 68),(R (R Z5113 u62 62) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1496 u94 94),Z6394,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u112 Z2428 112),Z7261,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3331⟩,⟨⟨Z890,(R (R Z5530 u62 62) u126 126),Z890,Z890⟩,⟨(R Z1813 u103 103),Z6740,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2680,(R Z7468 u80 80),Z2680,Z2680⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3835,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u23 Z1151 23),(R Z5914 u94 94),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u112 Z2073 112),Z6969,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2878⟩,⟨⟨(R u68 Z379 68),(R Z4540 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1369,(R Z6194 u94 94),Z1369,Z1369⟩,⟨(R u112 (R u108 Z2281 108) 112),Z7179,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z651 u79 79),Z5186,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u23 (R u15 Z1573 15) 23),Z6472,(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7301 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3415⟩,⟨⟨(R u23 Z935 23),Z5663,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u68 Z1857 68),(R Z6790 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2707,Z7518,Z2707,Z2707⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z5740 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,Z6901,Z1937,Z1937⟩,⟨(R u117 Z2740 117),Z7685,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3886,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1248 57),Z6034,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2153,Z7007,Z2153,Z2153⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z461 u14 14),(R (R Z4686 u62 62) u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1398,(R Z6294 u80 80),Z1398,Z1398⟩,⟨Z2346,(R Z7205 u94 94),Z2346,Z2346⟩,(R u108 Z3092 108)⟩,⟨⟨(R u15 Z715 15),(R (R Z5395 u62 62) u126 126),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u65 Z1703 65),(R Z6562 u94 94),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z7417 u80 80),Z2613,Z2613⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R (R Z5805 u62 62) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1971,Z6921,Z1971,Z1971⟩,⟨(R u53 Z2759 53),Z7797,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4294,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1299,Z6089,Z1299,Z1299⟩,⟨(R u108 Z2178 108),(R (R Z7072 u80 80) u94 94),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z541 u79 79),(R (R Z4722 u62 62) u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1439 96),Z6350,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u78 Z2392 78),Z7245,(R u78 Z2392 78),(R u78 Z2392 78)⟩,Z3257⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5462 u62 62) u103 103) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,Z6690,Z1762,Z1762⟩,⟨Z2666,(R (R Z7451 u80 80) u94 94),Z2666,Z2666⟩,Z3572⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3803,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R (R Z5860 u62 62) u126 126),Z1114,Z1114⟩,⟨Z2030,(R Z6940 u80 80),Z2030,Z2030⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z341 4),(R (R Z4416 u62 62) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1337 u94 94),Z6146,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 Z2224 108),(R Z7131 u94 94),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u108 (R u68 Z592 68) 108),(R (R Z5155 u62 62) u126 126),(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨Z1505,Z6414,Z1505,Z1505⟩,⟨(R (R Z2453 u79 79) u103 103),Z7266,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3351⟩,⟨⟨Z899,Z5555,Z899,Z899⟩,⟨(R Z1817 u103 103),Z6758,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2690,(R Z7476 u80 80),Z2690,Z2690⟩,Z3603⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3841,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u23 Z1155 23),Z5958,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u57 Z2086 57),(R Z6982 u94 94),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2895⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4548 u62 62) u103 103) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1374,Z6210,Z1374,Z1374⟩,⟨(R u112 (R u108 Z2287 108) 112),Z7184,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u78 Z696 78),(R (R Z5192 u62 62) u126 126),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1592,(R Z6493 u94 94),Z1592,Z1592⟩,⟨Z2576,Z7321,Z2576,Z2576⟩,Z3422⟩,⟨⟨Z958,Z5675,Z958,Z958⟩,⟨(R u68 Z1863 68),Z6823,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2714,(R Z7529 u94 94),Z2714,Z2714⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5750 u62 62) u103 103) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1947,Z6906,Z1947,Z1947⟩,⟨(R u117 Z2744 117),(R Z7695 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3892,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1254 57),Z6046,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2159 u44 44),Z7024,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u78 Z472 78),Z4692,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1421 96),(R (R Z6309 u80 80) u94 94),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2370 u14 14) u48 48),Z7218,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3105⟩,⟨⟨(R u15 Z719 15),(R (R Z5406 u62 62) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1726,Z6594,Z1726,Z1726⟩,⟨Z2639,(R Z7432 u80 80),Z2639,Z2639⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3780,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1070 u87 87),(R (R Z5816 u62 62) u126 126),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1975,Z6925,Z1975,Z1975⟩,⟨(R u117 Z2782 117),Z7806,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z281,Z4310,Z281,Z281⟩,⟨Z1310,Z6102,Z1310,Z1310⟩,⟨Z2204,(R Z7080 u80 80),Z2204,Z2204⟩,(R u121 Z2945 121)⟩,⟨⟨Z546,(R (R Z4729 u62 62) u126 126),Z546,Z546⟩,⟨Z1469,(R Z6361 u94 94),Z1469,Z1469⟩,⟨(R u15 Z2414 15),(R Z7250 u94 94),(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z849 65),Z5494,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1776,(R Z6716 u80 80),Z1776,Z1776⟩,⟨Z2670,(R Z7457 u80 80),Z2670,Z2670⟩,Z3578⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3809,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1124 u94 94),Z5865,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2052 u48 48),Z6946,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u53 (R u23 Z2822 23) 53)⟩,⟨⟨(R u4 Z351 4),Z4504,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1341,Z6170,Z1341,Z1341⟩,⟨(R u108 Z2270 108),Z7156,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u15 Z614 15),(R (R Z5163 u62 62) u126 126),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u15 Z1565 15),Z6426,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u112 (R u108 Z2491 108) 112),Z7290,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,Z3357⟩,⟨⟨Z908,(R (R Z5579 u62 62) u126 126),Z908,Z908⟩,⟨(R u4 Z1828 4),(R Z6779 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2697,(R Z7486 u80 80),Z2697,Z2697⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3860,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1208 u32 32),Z5978,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2112 121),Z6989,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2904⟩,⟨⟨(R u65 Z415 65),(R (R Z4584 u62 62) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,Z6226,Z1381,Z1381⟩,⟨Z2310,(R Z7189 u80 80),Z2310,Z2310⟩,(R u121 Z3038 121)⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R Z5338 u62 62) u126 126),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6510,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2598,(R Z7359 u94 94),Z2598,Z2598⟩,Z3467⟩,⟨⟨(R Z968 u87 87),(R (R Z5700 u62 62) u126 126),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u53 Z1879 53),Z6833,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2718,Z7544,Z2718,Z2718⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R (R Z5777 u62 62) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1954,Z6910,Z1954,Z1954⟩,⟨(R u117 Z2749 117),Z7712,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4182 u62 62) u126 126),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1271 121),(R Z6061 u94 94),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2164 108),(R Z7038 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u78 Z485 78),(R (R Z4704 u62 62) u126 126),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u96 Z1426 96),(R Z6316 u80 80),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u112 Z2376 112),Z7229,(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z723 15),Z5412,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1736,Z6618,Z1736,Z1736⟩,⟨Z2649,(R Z7441 u80 80),Z2649,Z2649⟩,Z3543⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R (R Z5835 u62 62) u126 126),Z1088,Z1088⟩,⟨Z1984,(R Z6932 u80 80),Z1984,Z1984⟩,⟨(R u117 Z2789 117),Z7838,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4356,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1317,Z6118,Z1317,Z1317⟩,⟨Z2215,Z7089,Z2215,Z2215⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z557 4),(R (R Z5086 u62 62) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1473,Z6374,Z1473,Z1473⟩,⟨Z2418,(R Z7255 u94 94),Z2418,Z2418⟩,(R u64 (R (R (R Z3288 u32 32) u48 48) u62 62) 64)⟩,⟨⟨Z879,Z5505,Z879,Z879⟩,⟨Z1789,Z6727,Z1789,Z1789⟩,⟨Z2674,(R Z7462 u80 80),Z2674,Z2674⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3828,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1128 u94 94),(R (R Z5869 u62 62) u126 126),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2068,Z6957,Z2068,Z2068⟩,Z2859⟩,⟨⟨(R u68 Z366 68),(R Z4520 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1364,Z6186,Z1364,Z1364⟩,⟨(R u112 (R u108 Z2274 108) 112),Z7175,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z633 78),Z5179,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u15 Z1569 15),(R Z6453 u94 94),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7297 u80 80) u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3376⟩,⟨⟨Z915,(R (R Z5586 u62 62) u126 126),Z915,Z915⟩,⟨(R u68 Z1848 68),(R Z6785 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2703,Z7495,Z2703,Z2703⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3868,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1223 96),Z5998,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2121 121),(R Z6997 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z424 65),(R (R Z4614 u62 62) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,(R Z6253 u94 94),Z1387,Z1387⟩,⟨Z2321,(R Z7193 u80 80),Z2321,Z2321⟩,Z3050⟩,⟨⟨(R u15 Z707 15),(R Z5368 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z6537 u94 94),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2602,Z7395,Z2602,Z2602⟩,Z3472⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5715 u62 62) u103 103) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z6861,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),Z7599,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3707,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R (R (R Z5730 u62 62) u103 103) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1919 u103 103),Z6890,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2737 117),Z7674,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3883,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,Z6022,Z1235,Z1235⟩,⟨Z2131,Z7003,Z2131,Z2131⟩,(R u57 Z2917 57)⟩,⟨⟨Z436,Z4676,Z436,Z436⟩,⟨Z1392,Z6282,Z1392,Z1392⟩,⟨Z2342,(R Z7199 u80 80),Z2342,Z2342⟩,(R u108 Z3086 108)⟩,⟨⟨(R u15 Z712 15),Z5386,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1694 65),(R Z6557 u94 94),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2609,(R Z7412 u80 80),Z2609,Z2609⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3747,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z5792,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1966,(R Z6917 u80 80),Z1966,Z1966⟩,⟨(R u53 Z2754 53),Z7770,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4278,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1280 121),Z6074,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2175 108),(R Z7068 u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u121 Z2937 121)⟩,⟨⟨Z517,(R (R Z4715 u62 62) u126 126),Z517,Z517⟩,⟨(R u96 Z1433 96),(R Z6338 u80 80),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u112 Z2385 112),Z7240,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3237⟩,⟨⟨(R u15 Z731 15),(R (R Z5429 u62 62) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1755,Z6662,Z1755,Z1755⟩,⟨Z2662,(R (R Z7447 u80 80) u94 94),Z2662,Z2662⟩,Z3564⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3799,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,Z5856,Z1103,Z1103⟩,⟨Z2001,(R Z6937 u80 80),Z2001,Z2001⟩,(R u53 Z2809 53)⟩,⟨⟨(R u4 Z335 4),(R (R Z4413 u62 62) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1334,Z6134,Z1334,Z1334⟩,⟨(R u108 Z2221 108),Z7122,(R u108 Z2221 108),(R u108 Z2221 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u108 (R u68 Z581 68) 108),(R (R Z5136 u62 62) u126 126),(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨(R Z1497 u94 94),Z6402,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u112 Z2430 112),Z7262,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3337⟩,⟨⟨Z892,(R Z5538 u103 103),Z892,Z892⟩,⟨(R Z1814 u103 103),(R Z6749 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2683,(R Z7470 u80 80),Z2683,Z2683⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u23 Z1152 23),Z5923,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u112 Z2076 112),Z6976,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u64 Z2879 64)⟩,⟨⟨(R Z384 u80 80),(R (R (R Z4545 u62 62) u103 103) u126 126),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1370,(R Z6196 u94 94),Z1370,Z1370⟩,⟨(R u108 Z2282 108),Z7180,(R u108 Z2282 108),(R u108 Z2282 108)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z683 78),(R (R Z5188 u62 62) u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1580 96),Z6478,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7303 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3417⟩,⟨⟨Z941,Z5664,Z941,Z941⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z6791 u80 80),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2709,Z7520,Z2709,Z2709⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R (R (R Z5741 u62 62) u103 103) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1939,(R Z6902 u80 80),Z1939,Z1939⟩,⟨(R u117 Z2741 117),(R Z7691 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3889,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1250 57),Z6038,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2154,Z7013,Z2154,Z2154⟩,(R u57 Z2924 57)⟩,⟨⟨(R Z462 u14 14),(R (R Z4687 u62 62) u126 126),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1415 u32 32),(R Z6298 u80 80),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2347,Z7209,Z2347,Z2347⟩,(R u108 Z3094 108)⟩,⟨⟨(R u15 Z716 15),Z5403,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1706,Z6570,Z1706,Z1706⟩,⟨Z2623,(R Z7421 u80 80),Z2623,Z2623⟩,Z3505⟩⟩,⟨⟨⟨Z35,Z3775,Z35,Z35⟩,⟨(R u117 Z1059 117),(R (R Z5809 u62 62) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1972,(R Z6922 u94 94),Z1972,Z1972⟩,⟨(R u53 Z2760 53),Z7799,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4296,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1300,Z6090,Z1300,Z1300⟩,⟨Z2182,(R Z7074 u80 80),Z2182,Z2182⟩,(R u121 Z2942 121)⟩,⟨⟨Z543,(R (R Z4723 u62 62) u126 126),Z543,Z543⟩,⟨Z1444,Z6351,Z1444,Z1444⟩,⟨Z2401,Z7246,Z2401,Z2401⟩,(R Z3258 u128 128)⟩,⟨⟨(R u65 Z840 65),(R (R Z5471 u62 62) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z6694,Z1763,Z1763⟩,⟨Z2667,(R Z7453 u80 80),Z2667,Z2667⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3805,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,Z5861,Z1115,Z1115⟩,⟨Z2033,(R Z6942 u80 80),Z2033,Z2033⟩,(R u53 (R u23 Z2819 23) 53)⟩,⟨⟨(R u4 Z345 4),Z4492,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1338,Z6154,Z1338,Z1338⟩,⟨(R u108 Z2225 108),(R Z7133 u94 94),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z599,Z5157,Z599,Z599⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z6418,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨(R u112 (R u108 Z2481 108) 112),Z7269,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,Z3352⟩,⟨⟨Z901,(R (R Z5557 u62 62) u126 126),Z901,Z901⟩,⟨Z1818,Z6760,Z1818,Z1818⟩,⟨Z2691,(R Z7477 u80 80),Z2691,Z2691⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3854,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,Z5962,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6983,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2897⟩,⟨⟨(R u1 Z395 1),Z4576,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1375,Z6217,Z1375,Z1375⟩,⟨(R u108 Z2292 108),Z7185,(R u108 Z2292 108),(R u108 Z2292 108)⟩,(R u121 Z3029 121)⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z5315,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z6494 u94 94),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2581,Z7329,Z2581,Z2581⟩,Z3424⟩,⟨⟨(R Z964 u87 87),(R (R Z5678 u62 62) u126 126),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u108 (R u68 Z1864 68) 108),Z6827,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨Z2715,Z7533,Z2715,Z2715⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5752 u62 62) u103 103) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1948,(R Z6907 u94 94),Z1948,Z1948⟩,⟨(R u117 Z2745 117),Z7705,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z225,(R (R Z3966 u62 62) u126 126),Z225,Z225⟩,⟨(R u121 Z1265 121),Z6050,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2160 u44 44),Z7025,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u78 Z473 78),Z4696,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1422,(R (R Z6310 u80 80) u94 94),Z1422,Z1422⟩,⟨(R (R (R Z2372 u14 14) u48 48) u62 62),Z7221,(R (R (R Z2372 u14 14) u48 48) u62 62),(R (R (R Z2372 u14 14) u48 48) u62 62)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z720 15),Z5408,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1729,Z6602,Z1729,Z1729⟩,⟨Z2645,(R (R Z7434 u80 80) u94 94),Z2645,Z2645⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3782,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,(R (R Z5826 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1976,Z6926,Z1976,Z1976⟩,⟨(R u117 Z2783 117),Z7812,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u23 (R u15 Z289 15) 23),(R Z4328 u103 103),(R u23 (R u15 Z289 15) 23),(R u23 (R u15 Z289 15) 23)⟩,⟨Z1312,Z6106,Z1312,Z1312⟩,⟨Z2207,Z7082,Z2207,Z2207⟩,Z2946⟩,⟨⟨(R u4 Z548 4),(R (R Z4730 u62 62) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1470,(R Z6362 u94 94),Z1470,Z1470⟩,⟨Z2415,(R Z7251 u94 94),Z2415,Z2415⟩,Z3263⟩,⟨⟨(R u65 Z854 65),(R (R Z5497 u62 62) u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,Z6717,Z1782,Z1782⟩,⟨Z2671,(R Z7458 u80 80),Z2671,Z2671⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3823,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1125,(R (R Z5866 u62 62) u126 126),Z1125,Z1125⟩,⟨(R Z2055 u48 48),Z6948,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u4 Z352 4),(R (R Z4505 u62 62) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1349,(R Z6174 u80 80),Z1349,Z1349⟩,⟨(R u108 Z2271 108),Z7161,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u15 Z615 15),Z5164,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1566,Z6434,Z1566,Z1566⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),(R Z7294 u80 80),(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,Z3359⟩,⟨⟨Z911,(R (R Z5582 u62 62) u126 126),Z911,Z911⟩,⟨(R u4 Z1831 4),(R Z6780 u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2698,(R Z7491 u94 94),Z2698,Z2698⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3861,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1219 96),Z5982,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2115 121),Z6990,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z418 65),Z4604,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z6234 u80 80),Z1384,Z1384⟩,⟨Z2316,(R Z7190 u80 80),Z2316,Z2316⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5339,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z6518,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2599,Z7367,Z2599,Z2599⟩,Z3469⟩,⟨⟨(R Z969 u87 87),(R (R Z5703 u62 62) u126 126),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u53 Z1885 53),Z6837,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2724 53),Z7553,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),(R (R Z5781 u62 62) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1957,Z6911,Z1957,Z1957⟩,⟨(R u117 Z2750 117),Z7719,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z251,(R (R Z4184 u62 62) u126 126),Z251,Z251⟩,⟨(R u121 Z1274 121),(R Z6064 u94 94),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2166 108),Z7042,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u121 Z2933 121)⟩,⟨⟨Z490,Z4706,Z490,Z490⟩,⟨(R u96 Z1427 96),(R Z6318 u80 80),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z7232,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z724 15),(R (R Z5413 u62 62) u126 126),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1743,Z6622,Z1743,Z1743⟩,⟨Z2658,(R Z7442 u80 80),Z2658,Z2658⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R (R Z5837 u62 62) u126 126),Z1090,Z1090⟩,⟨Z1990,(R Z6933 u80 80),Z1990,Z1990⟩,⟨(R Z2805 u126 126),Z7840,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R (R Z4361 u62 62) u126 126),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1322,Z6122,Z1322,Z1322⟩,⟨(R u108 Z2216 108),Z7091,(R u108 Z2216 108),(R u108 Z2216 108)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z560 4),Z5093,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1485,Z6378,Z1485,Z1485⟩,⟨(R u15 Z2419 15),Z7257,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3317⟩,⟨⟨Z882,(R (R Z5506 u62 62) u126 126),Z882,Z882⟩,⟨Z1790,Z6728,Z1790,Z1790⟩,⟨Z2677,(R Z7464 u80 80),Z2677,Z2677⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3830,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u23 Z1135 23),Z5870,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R u112 Z2070 112),Z6960,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2875⟩,⟨⟨(R u68 Z367 68),(R Z4524 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1366,Z6189,Z1366,Z1366⟩,⟨(R u112 (R u108 Z2275 108) 112),Z7176,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z634 78),(R (R Z5181 u62 62) u126 126),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u23 (R u15 Z1570 15) 23),Z6462,(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7298 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3380⟩,⟨⟨Z916,(R Z5653 u103 103),Z916,Z916⟩,⟨(R u68 Z1851 68),(R Z6786 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2704,Z7499,Z2704,Z2704⟩,Z3644⟩⟩,⟨⟨⟨Z175,Z3875,Z175,Z175⟩,⟨Z1224,Z6002,Z1224,Z1224⟩,⟨(R u121 Z2123 121),(R Z6998 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z4616 u62 62) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z6260,Z1388,Z1388⟩,⟨Z2322,(R Z7194 u80 80),Z2322,Z2322⟩,Z3052⟩,⟨⟨(R u15 Z708 15),(R (R (R Z5371 u62 62) u103 103) u126 126),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1659,(R Z6538 u94 94),Z1659,Z1659⟩,⟨Z2605,(R Z7400 u80 80),Z2605,Z2605⟩,Z3473⟩,⟨⟨(R u4 Z978 4),(R Z5721 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z6865,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),Z7621,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R Z5731 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,(R Z6891 u94 94),Z1924,Z1924⟩,⟨(R u117 Z2738 117),Z7675,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3884,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1239 57),Z6030,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z7005,Z2136,Z2136⟩,(R u57 Z2920 57)⟩,⟨⟨Z440,Z4680,Z440,Z440⟩,⟨Z1393,Z6284,Z1393,Z1393⟩,⟨Z2344,(R Z7200 u80 80),Z2344,Z2344⟩,Z3087⟩,⟨⟨(R u15 Z713 15),(R (R Z5388 u62 62) u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1698 65),(R Z6558 u94 94),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,(R (R Z7413 u80 80) u94 94),Z2610,Z2610⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3749,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R Z5794 u62 62) u126 126),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1968,Z6919,Z1968,Z1968⟩,⟨(R u53 Z2756 53),Z7776,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4280,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1282,Z6078,Z1282,Z1282⟩,⟨(R u108 Z2176 108),(R Z7069 u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u121 Z2938 121)⟩,⟨⟨Z535,(R (R Z4716 u62 62) u126 126),Z535,Z535⟩,⟨Z1435,(R Z6340 u80 80),Z1435,Z1435⟩,⟨(R u112 (R u78 Z2387 78) 112),Z7242,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,Z3254⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5430,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1760,Z6666,Z1760,Z1760⟩,⟨Z2663,(R (R Z7449 u80 80) u94 94),Z2663,Z2663⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3800,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1105,(R (R Z5858 u62 62) u126 126),Z1105,Z1105⟩,⟨Z2002,(R Z6938 u80 80),Z2002,Z2002⟩,(R u53 (R u23 Z2810 23) 53)⟩,⟨⟨(R u4 Z339 4),(R (R Z4414 u62 62) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1335 u94 94),Z6138,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u108 Z2222 108),Z7124,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z586 68),(R Z5139 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1498 u94 94),Z6406,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u112 Z2433 112),Z7263,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3339⟩,⟨⟨Z894,(R (R (R Z5540 u62 62) u103 103) u126 126),Z894,Z894⟩,⟨Z1815,Z6753,Z1815,Z1815⟩,⟨Z2684,(R Z7472 u80 80),Z2684,Z2684⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3839,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u23 Z1153 23),Z5931,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2079 u103 103),Z6979,(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z2882⟩,⟨⟨Z387,(R (R (R Z4546 u62 62) u103 103) u126 126),Z387,Z387⟩,⟨Z1372,Z6202,Z1372,Z1372⟩,⟨(R u108 Z2284 108),Z7181,(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u78 Z685 78),Z5189,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1583 96),Z6482,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7304 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3418⟩,⟨⟨Z945,Z5667,Z945,Z945⟩,⟨(R u68 Z1860 68),Z6798,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2710,(R Z7525 u94 94),Z2710,Z2710⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z5745 u62 62) u103 103) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1942,Z6904,Z1942,Z1942⟩,⟨(R u117 Z2742 117),(R Z7693 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3890,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1251 57),(R Z6041 u80 80),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2156,Z7019,Z2156,Z2156⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z465 u14 14),(R (R Z4688 u62 62) u126 126),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R Z1419 u32 32),(R Z6302 u80 80),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2348,Z7216,Z2348,Z2348⟩,(R u108 Z3098 108)⟩,⟨⟨(R u15 Z717 15),Z5404,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1712,Z6577,Z1712,Z1712⟩,⟨Z2634,(R Z7428 u80 80),Z2634,Z2634⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3776,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5812 u62 62) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,Z6923,Z1973,Z1973⟩,⟨(R u53 Z2763 53),Z7801,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4306 u62 62) u126 126),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1302,Z6094,Z1302,Z1302⟩,⟨Z2187,(R Z7076 u80 80),Z2187,Z2187⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z544 u79 79),(R (R Z4724 u62 62) u126 126),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1447,Z6353,Z1447,Z1447⟩,⟨Z2412,(R Z7248 u94 94),Z2412,Z2412⟩,(R Z3259 u128 128)⟩,⟨⟨(R u65 Z843 65),(R (R Z5479 u62 62) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,Z6702,Z1764,Z1764⟩,⟨Z2668,(R Z7454 u80 80),Z2668,Z2668⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3806,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1118,(R (R Z5862 u62 62) u126 126),Z1118,Z1118⟩,⟨Z2040,(R Z6943 u80 80),Z2040,Z2040⟩,(R u53 Z2820 53)⟩,⟨⟨(R u4 Z346 4),Z4496,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1339 u94 94),Z6158,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2241,(R Z7135 u94 94),Z2241,Z2241⟩,(R Z2998 u126 126)⟩,⟨⟨(R u15 Z611 15),Z5160,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1553,Z6422,Z1553,Z1553⟩,⟨(R u112 Z2482 112),Z7281,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3353⟩,⟨⟨Z903,(R (R Z5564 u62 62) u126 126),Z903,Z903⟩,⟨(R u4 Z1822 4),Z6761,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2693,(R Z7483 u80 80),Z2693,Z2693⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3858,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u23 Z1186 23),(R Z5970 u80 80),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u57 Z2095 57),Z6985,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2898⟩,⟨⟨(R u1 Z396 1),(R (R Z4581 u62 62) u126 126),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1377,Z6218,Z1377,Z1377⟩,⟨Z2295,Z7186,Z2295,Z2295⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z5325 u62 62) u126 126),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u96 Z1637 96),Z6502,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2582,Z7337,Z2582,Z2582⟩,Z3462⟩,⟨⟨(R Z966 u87 87),(R (R Z5685 u62 62) u126 126),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1871,Z6831,Z1871,Z1871⟩,⟨Z2716,Z7537,Z2716,Z2716⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R (R Z5759 u62 62) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1949,Z6908,Z1949,Z1949⟩,⟨(R u117 Z2747 117),Z7706,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z228,(R (R Z3967 u62 62) u126 126),Z228,Z228⟩,⟨(R u121 Z1268 121),Z6054,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2161,Z7031,Z2161,Z2161⟩,(R u121 Z2930 121)⟩,⟨⟨(R u78 Z478 78),(R (R Z4701 u62 62) u126 126),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1424,(R (R Z6312 u80 80) u94 94),Z1424,Z1424⟩,⟨(R (R (R Z2374 u14 14) u48 48) u62 62),Z7225,(R (R (R Z2374 u14 14) u48 48) u62 62),(R (R (R Z2374 u14 14) u48 48) u62 62)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z721 15),Z5409,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1734,Z6606,Z1734,Z1734⟩,⟨Z2646,(R Z7436 u80 80),Z2646,Z2646⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3784,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1084,(R (R Z5830 u62 62) u126 126),Z1084,Z1084⟩,⟨Z1978,Z6928,Z1978,Z1978⟩,⟨(R u117 Z2785 117),Z7819,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u23 (R u15 Z301 15) 23),Z4336,(R u23 (R u15 Z301 15) 23),(R u23 (R u15 Z301 15) 23)⟩,⟨Z1313,(R Z6110 u80 80),Z1313,Z1313⟩,⟨(R Z2210 u44 44),(R Z7085 u94 94),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z551 4),(R (R Z4731 u62 62) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1471,Z6366,Z1471,Z1471⟩,⟨(R u15 Z2416 15),(R Z7253 u94 94),(R u15 Z2416 15),(R u15 Z2416 15)⟩,(R u64 Z3269 64)⟩,⟨⟨Z859,(R (R Z5501 u62 62) u126 126),Z859,Z859⟩,⟨Z1787,(R Z6721 u94 94),Z1787,Z1787⟩,⟨Z2672,(R Z7459 u80 80),Z2672,Z2672⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3826,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1126 u94 94),Z5867,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2056 u48 48),(R Z6949 u94 94),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u4 Z353 4),(R (R Z4506 u62 62) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1358,Z6178,Z1358,Z1358⟩,⟨(R u108 Z2272 108),Z7170,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z631 78),(R (R Z5170 u62 62) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u23 (R u15 Z1567 15) 23),Z6442,(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨Z2507,(R Z7295 u80 80),Z2507,Z2507⟩,Z3373⟩,⟨⟨Z913,Z5583,Z913,Z913⟩,⟨(R u4 Z1834 4),(R Z6782 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2699,Z7493,Z2699,Z2699⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3862,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1221,Z5986,Z1221,Z1221⟩,⟨(R u121 Z2117 121),(R Z6992 u94 94),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z421 65),Z4608,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1385,(R Z6236 u80 80),Z1385,Z1385⟩,⟨Z2318,(R Z7191 u80 80),Z2318,Z2318⟩,(R u121 Z3040 121)⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z5358,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z6526,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2600,Z7380,Z2600,Z2600⟩,Z3470⟩,⟨⟨Z970,(R (R Z5705 u62 62) u126 126),Z970,Z970⟩,⟨(R u53 Z1887 53),Z6850,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2726 53),Z7561,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R (R Z5784 u62 62) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1961,Z6913,Z1961,Z1961⟩,⟨(R u117 Z2751 117),(R Z7735 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4258,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1276 121),Z6065,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2167,(R Z7043 u94 94),Z2167,Z2167⟩,(R u121 Z2934 121)⟩,⟨⟨Z493,Z4708,Z493,Z493⟩,⟨Z1429,(R Z6322 u80 80),Z1429,Z1429⟩,⟨Z2379,Z7235,Z2379,Z2379⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z725 15),Z5414,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1744,Z6630,Z1744,Z1744⟩,⟨Z2659,(R (R Z7444 u80 80) u94 94),Z2659,Z2659⟩,Z3548⟩⟩,⟨⟨⟨Z88,Z3791,Z88,Z88⟩,⟨Z1091,Z5853,Z1091,Z1091⟩,⟨Z1995,(R Z6934 u80 80),Z1995,Z1995⟩,⟨Z2806,Z7849,Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4362 u62 62) u126 126),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1328,Z6126,Z1328,Z1328⟩,⟨(R u108 Z2217 108),Z7105,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z563 4),(R (R Z5100 u62 62) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1487,Z6386,Z1487,Z1487⟩,⟨(R u15 Z2420 15),Z7258,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3319⟩,⟨⟨Z885,Z5507,Z885,Z885⟩,⟨Z1791,(R Z6733 u80 80),Z1791,Z1791⟩,⟨Z2678,(R Z7465 u80 80),Z2678,Z2678⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3832,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u23 Z1140 23),(R (R Z5871 u62 62) u126 126),(R u23 Z1140 23),(R u23 Z1140 23)⟩,⟨(R u112 Z2071 112),(R Z6961 u94 94),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u64 Z2876 64)⟩,⟨⟨(R u68 Z372 68),(R Z4536 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1367,Z6190,Z1367,Z1367⟩,⟨(R u112 (R u108 Z2279 108) 112),Z7177,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z635 78),Z5183,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u23 Z1571 23),Z6466,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7299 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3412⟩,⟨⟨Z917,(R Z5659 u103 103),Z917,Z917⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z6787 u80 80),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2705,Z7510,Z2705,Z2705⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3880,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1226 96),Z6006,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2125 121),(R Z6999 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z4641 u62 62) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,Z6262,Z1389,Z1389⟩,⟨Z2325,(R Z7195 u80 80),Z2325,Z2325⟩,(R u64 Z3059 64)⟩,⟨⟨(R u15 Z709 15),(R (R Z5380 u62 62) u126 126),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u1 Z1663 1),(R Z6541 u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2606,(R (R Z7401 u80 80) u94 94),Z2606,Z2606⟩,Z3475⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5723 u62 62) u103 103) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z6872,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),Z7628,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3712,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z5738 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1935,Z6895,Z1935,Z1935⟩,⟨(R u117 Z2739 117),Z7683,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3885,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),Z6033,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,Z7006,Z2145,Z2145⟩,(R u57 Z2921 57)⟩,⟨⟨Z456,(R (R Z4685 u62 62) u126 126),Z456,Z456⟩,⟨Z1394,Z6286,Z1394,Z1394⟩,⟨Z2345,Z7204,Z2345,Z2345⟩,(R u108 Z3088 108)⟩,⟨⟨(R u15 Z714 15),Z5389,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1700 65),(R Z6561 u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R Z7415 u80 80),Z2611,Z2611⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),Z5795,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1969,Z6920,Z1969,Z1969⟩,⟨(R u53 Z2757 53),Z7785,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z264,Z4282,Z264,Z264⟩,⟨Z1288,Z6086,Z1288,Z1288⟩,⟨(R u108 Z2177 108),(R Z7071 u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z540 u79 79),(R (R Z4721 u62 62) u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 Z1438 96),(R Z6342 u80 80),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z7244,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3256⟩,⟨⟨Z811,(R (R Z5452 u62 62) u126 126),Z811,Z811⟩,⟨Z1761,Z6668,Z1761,Z1761⟩,⟨Z2665,(R (R Z7450 u80 80) u94 94),Z2665,Z2665⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3801,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1108,Z5859,Z1108,Z1108⟩,⟨Z2003,(R Z6939 u80 80),Z2003,Z2003⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z340 4),(R (R Z4415 u62 62) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1336 u94 94),Z6142,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 Z2223 108),Z7126,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u108 (R u68 Z587 68) 108),(R (R (R Z5146 u62 62) u103 103) u126 126),(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨Z1499,(R Z6409 u94 94),Z1499,Z1499⟩,⟨Z2439,Z7265,Z2439,Z2439⟩,Z3341⟩,⟨⟨Z895,(R (R Z5549 u62 62) u126 126),Z895,Z895⟩,⟨(R Z1816 u103 103),(R Z6754 u94 94),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2689,(R Z7475 u80 80),Z2689,Z2689⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3840,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u23 Z1154 23),Z5954,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2083,Z6980,Z2083,Z2083⟩,Z2892⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4547 u62 62) u103 103) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z6206,Z1373,Z1373⟩,⟨(R u112 (R u108 Z2285 108) 112),Z7182,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u78 Z687 78),(R (R Z5190 u62 62) u126 126),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1586 96),Z6486,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2560,(R Z7305 u80 80),Z2560,Z2560⟩,Z3420⟩,⟨⟨Z952,(R (R Z5670 u62 62) u126 126),Z952,Z952⟩,⟨(R u108 (R u68 Z1862 68) 108),Z6816,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨Z2713,(R Z7527 u94 94),Z2713,Z2713⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5748 u62 62) u103 103) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1945,Z6905,Z1945,Z1945⟩,⟨(R u117 Z2743 117),(R Z7694 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3891,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1253 57),(R Z6042 u80 80),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2157 u44 44),Z7020,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z466 u14 14),Z4690,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1420 u32 32),(R Z6306 u80 80),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2353,(R Z7217 u94 94),Z2353,Z2353⟩,(R Z3100 u128 128)⟩,⟨⟨(R u15 Z718 15),Z5405,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1720,Z6592,Z1720,Z1720⟩,⟨Z2635,(R Z7431 u80 80),Z2635,Z2635⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3778,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5814 u62 62) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,Z6924,Z1974,Z1974⟩,⟨(R u117 Z2780 117),Z7804,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z277,(R (R Z4308 u62 62) u126 126),Z277,Z277⟩,⟨Z1305,Z6095,Z1305,Z1305⟩,⟨Z2189,(R Z7079 u80 80),Z2189,Z2189⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z545 u79 79),Z4728,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1450,Z6358,Z1450,Z1450⟩,⟨Z2413,(R Z7249 u94 94),Z2413,Z2413⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z845 65),(R (R Z5486 u62 62) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z6714,Z1765,Z1765⟩,⟨Z2669,(R Z7455 u80 80),Z2669,Z2669⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3808,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1123 u94 94),(R (R Z5864 u62 62) u126 126),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2042,(R Z6944 u80 80),Z2042,Z2042⟩,(R u53 (R u23 Z2821 23) 53)⟩,⟨⟨(R u4 Z347 4),Z4500,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1340 u94 94),Z6162,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z7150,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z2999⟩,⟨⟨(R u15 Z613 15),Z5162,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u23 Z1564 23),Z6423,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u112 (R u108 Z2485 108) 112),Z7287,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,Z3355⟩,⟨⟨Z905,(R (R Z5575 u62 62) u126 126),Z905,Z905⟩,⟨(R u4 Z1825 4),Z6762,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2694,(R Z7484 u80 80),Z2694,Z2694⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3859,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u23 Z1189 23),Z5974,(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨(R u57 Z2099 57),Z6986,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z2901⟩,⟨⟨(R u1 Z404 1),(R (R Z4582 u62 62) u126 126),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1379,Z6222,Z1379,Z1379⟩,⟨Z2299,(R Z7188 u80 80),Z2299,Z2299⟩,(R u121 Z3037 121)⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z5328,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z6506,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2585,Z7341,Z2585,Z2585⟩,Z3465⟩,⟨⟨Z967,(R (R Z5696 u62 62) u126 126),Z967,Z967⟩,⟨(R u53 Z1874 53),Z6832,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2717,Z7542,Z2717,Z2717⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R (R Z5766 u62 62) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1951,Z6909,Z1951,Z1951⟩,⟨(R u117 Z2748 117),Z7710,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4172,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1270 121),Z6058,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2163 108),Z7034,(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u78 Z479 78),(R (R Z4702 u62 62) u126 126),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u96 Z1425 96),(R Z6314 u80 80),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u112 Z2375 112),(R Z7228 u94 94),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z722 15),(R (R Z5410 u62 62) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1735,Z6614,Z1735,Z1735⟩,⟨Z2647,(R Z7438 u80 80),Z2647,Z2647⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3786,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,(R (R Z5833 u62 62) u126 126),Z1087,Z1087⟩,⟨Z1982,Z6929,Z1982,Z1982⟩,⟨(R u117 Z2786 117),Z7821,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4352,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1316,Z6114,Z1316,Z1316⟩,⟨(R Z2212 u44 44),Z7087,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z554 4),(R (R Z4732 u62 62) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1472,Z6370,Z1472,Z1472⟩,⟨(R u15 Z2417 15),(R Z7254 u94 94),(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R u64 (R (R (R Z3287 u32 32) u48 48) u62 62) 64)⟩,⟨⟨Z864,(R (R Z5504 u62 62) u126 126),Z864,Z864⟩,⟨Z1788,Z6725,Z1788,Z1788⟩,⟨Z2673,(R Z7461 u80 80),Z2673,Z2673⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3827,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1127 u94 94),(R (R Z5868 u62 62) u126 126),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u112 Z2067 112),Z6953,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z361 68),(R (R Z4508 u62 62) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1363,Z6182,Z1363,Z1363⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z7173 u80 80),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u78 Z632 78),Z5171,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u23 Z1568 23),Z6450,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7296 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3375⟩,⟨⟨Z914,(R (R Z5584 u62 62) u126 126),Z914,Z914⟩,⟨(R u4 Z1837 4),(R (R Z6783 u80 80) u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2701,Z7494,Z2701,Z2701⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3866,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1222 96),(R Z5989 u94 94),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2119 121),(R Z6995 u94 94),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2908⟩,⟨⟨(R u65 Z422 65),(R (R Z4613 u62 62) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1386,Z6246,Z1386,Z1386⟩,⟨Z2320,(R (R Z7192 u80 80) u94 94),Z2320,Z2320⟩,(R u121 Z3041 121)⟩,⟨⟨(R u15 Z706 15),(R (R Z5361 u62 62) u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z6533 u94 94),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2601,Z7386,Z2601,Z2601⟩,Z3471⟩,⟨⟨(R u4 Z973 4),(R (R Z5707 u62 62) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1891 53),Z6856,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2728 53),Z7598,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z5786 u62 62) u126 126),Z1023,Z1023⟩,⟨Z1962,Z6914,Z1962,Z1962⟩,⟨(R u117 Z2752 117),(R Z7756 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4270 u103 103),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u121 Z1277 121),Z6070,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z7047,Z2171,Z2171⟩,(R u121 Z2935 121)⟩,⟨⟨(R u15 Z500 15),(R (R Z4713 u62 62) u126 126),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 Z1431 96),(R Z6326 u80 80),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u78 Z2381 78),Z7236,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3211⟩,⟨⟨(R u15 Z729 15),(R (R Z5415 u62 62) u126 126),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1746,Z6638,Z1746,Z1746⟩,⟨Z2660,(R (R Z7445 u80 80) u94 94),Z2660,Z2660⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3792,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,Z5854,Z1093,Z1093⟩,⟨Z1998,(R Z6935 u80 80),Z1998,Z1998⟩,(R u53 Z2807 53)⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z4364 u62 62) u126 126),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1329,(R Z6129 u94 94),Z1329,Z1329⟩,⟨(R u108 Z2219 108),Z7112,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z574 68),Z5101,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1495 u94 94),Z6390,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u15 Z2421 15),Z7259,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3325⟩,⟨⟨Z888,(R (R Z5508 u62 62) u126 126),Z888,Z888⟩,⟨Z1799,Z6736,Z1799,Z1799⟩,⟨Z2679,(R Z7466 u80 80),Z2679,Z2679⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3833,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u23 Z1146 23),(R (R Z5872 u62 62) u126 126),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2072,Z6962,Z2072,Z2072⟩,(R u64 Z2877 64)⟩,⟨⟨(R u68 Z373 68),(R Z4538 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1368,(R Z6193 u94 94),Z1368,Z1368⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z7178 u94 94),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,(R u57 Z3013 57)⟩,⟨⟨Z645,(R (R Z5185 u62 62) u126 126),Z645,Z645⟩,⟨(R u15 Z1572 15),Z6470,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7300 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3413⟩,⟨⟨(R u23 Z924 23),(R (R (R Z5661 u62 62) u103 103) u126 126),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u68 Z1854 68),(R Z6789 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2706,Z7516,Z2706,Z2706⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3881,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1228 96),Z6014,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2126 121),Z7001,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4642 u62 62) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,Z6266,Z1390,Z1390⟩,⟨Z2334,(R Z7196 u80 80),Z2334,Z2334⟩,(R u64 Z3070 64)⟩,⟨⟨(R u15 Z710 15),Z5382,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1689 65),(R Z6545 u94 94),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,(R Z7403 u80 80),Z2607,Z2607⟩,Z3488⟩,⟨⟨(R u4 Z982 4),(R Z5724 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),(R Z6886 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2735 53),Z7661,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30129 ok30129)
