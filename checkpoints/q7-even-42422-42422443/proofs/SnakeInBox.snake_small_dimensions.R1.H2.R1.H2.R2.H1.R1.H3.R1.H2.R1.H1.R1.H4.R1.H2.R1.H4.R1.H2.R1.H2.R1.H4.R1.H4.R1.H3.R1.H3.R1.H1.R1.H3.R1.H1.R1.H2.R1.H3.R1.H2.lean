import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s28495 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1024123) (lf 846759199626461206) (lf 90119)) (node (lf 88255274414891845003001860) (lf 963872583764852794) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 8855473082258443518004) (lf 4765294659) (lf 4765294659)) (node (lf 52232641437727) (lf 855765299705135124) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 1812062219) (lf 3277079) (lf 6936768496512700645414) (lf 1812062219)) (node (lf 1417261) (lf 981897977390645326) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 16107044948) (lf 6107537483) (lf 6107537483)) (node (lf 62129454243881) (lf 1022420480646676518) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14161207443) (lf 3211609) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 1080990363332509798) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843434513) (lf 9150611993433217990732) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980484269) (lf 7969660049559096819724) (lf 16980484269) (lf 16980484269))) (node (node (lf 270349) (lf 837756401035460638) (lf 270349) (lf 270349)) (node (lf 1515577) (lf 9372080983420424912926) (lf 1515577) (lf 1515577)) (node (lf 66526426865737) (lf 9372081014206750490710) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056419) (lf 7674728318260832927758) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1335443) (lf 14093884496544902398014) (lf 90166262005786) (lf 1335443)) (node (lf 10847144907794660253702) (lf 1106004) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 125907840311491) (lf 7600977394952135344186) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101272273) (lf 1022424877619511318) (lf 15101272273) (lf 15101272273))) (node (node (lf 7527046280383705464964) (lf 3391789) (lf 8560136023695180660784) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 125353386082388) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 136354072559706) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899561) (lf 1044959919931719728) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268893331) (lf 3457381) (lf 10268893331) (lf 10268893331)) (node (lf 12148170899) (lf 8412553054010376405022) (lf 12148170899) (lf 12148170899)) (node (lf 8265082710607389065360) (lf 8265123242996786741326) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16040911055) (lf 6936696424625011425292) (lf 16040911055) (lf 16040911055))) (node (node (lf 52231030448159) (lf 1008893186875850782) (lf 52231030448159) (lf 52231030448159)) (node (lf 94905178124558541550665754) (lf 8855355984270085161004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117012018962432152) (lf 9298276031209849946212) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7852564533) (lf 1044916484389945364) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 581639) (lf 16712081633) (lf 118753564753946) (lf 581639)) (node (lf 3825541157) (lf 16107044869) (lf 3825541157) (lf 3825541157)) (node (lf 118211393151171) (lf 8265123232001670463546) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076773038304280612) (lf 138001460477978) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7600770206283894702214) (lf 3440955) (lf 936853182406590526) (lf 7600770206283894702214)) (node (lf 26941189316623) (lf 1144031962022789206) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027697804) (lf 138553901154406) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056429) (lf 104460249186366) (lf 2056429) (lf 2056429))) (node (node (lf 5972959257) (lf 3539313) (lf 5972959257) (lf 5972959257)) (node (lf 103916265447573) (lf 7896125284738862252062) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385285) (lf 1117010363385823316) (lf 5973385285) (lf 5973385285)) (node (lf 16175194289) (lf 7305793435686459179020) (lf 16175194289) (lf 16175194289))) (node (node (lf 855771900802154638) (lf 11543814188) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8389107771) (lf 139649654702126) (lf 8389107771) (lf 8389107771)) (node (lf 8389353557) (lf 1022421578413490188) (lf 8389353557) (lf 8389353557)) (node (lf 17114800375) (lf 8560081965106489327636) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1253511) (lf 3260681) (lf 7969849211738563002400) (lf 1253511)) (node (lf 1400875) (lf 963882479369502796) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 139651667968076) (lf 7047028805) (lf 7047028805)) (node (lf 57731273252903) (lf 1022425977802244128) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805715087) (lf 3342663) (lf 1044949469739335760) (lf 10805715087)) (node (lf 7010555477762724118670) (lf 1026943869403299936) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858267791) (lf 1026932871938080844) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194637) (lf 1044959922079203408) (lf 7584194637) (lf 7584194637))) (node (node (lf 6107389979) (lf 3416479) (lf 6107389979) (lf 6107389979)) (node (lf 16577454265) (lf 9298122870339612098590) (lf 16577454265) (lf 16577454265)) (node (lf 135804250415303) (lf 1144040757645852756) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007735) (lf 675618015739559950) (lf 1007735) (lf 1007735))) (node (node (lf 123156108083344) (lf 1008901980485435399) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638576082975) (lf 123157382692916) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332690034767) (lf 1022421578547707918) (lf 53332690034767) (lf 53332690034767)) (node (lf 16712130793) (lf 792716001010728982) (lf 16712130793) (lf 16712130793))))) (node (node (node (node (lf 286739) (lf 2072827) (lf 891795195900248086) (lf 286739)) (node (lf 125905692565667) (lf 1026922976333217799) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 112162668904506) (lf 14161584323) (lf 14161584323)) (node (lf 105785658228184424664121374) (lf 1022431474555158548) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 11476787339) (lf 3490079) (lf 882796792738512934) (lf 11476787339)) (node (lf 33538393350157) (lf 1026933973664432206) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893214411) (lf 119861129461846) (lf 13893214411) (lf 13893214411)) (node (lf 108807751456828358694338600) (lf 1022431475763118118) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5704687637) (lf 3391835) (lf 5704687637) (lf 5704687637)) (node (lf 1080961229026328744) (lf 1144040758115811430) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 101553901283135817486237712) (lf 9372081008709192351820) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584211023) (lf 675616916227932172) (lf 7584211023) (lf 7584211023))) (node (node (lf 499733) (lf 10603446279) (lf 499733) (lf 499733)) (node (lf 11511308765289616048152) (lf 112161729380396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297584074776) (lf 8486529214475047567450) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859763) (lf 972855591146553358) (lf 1859763) (lf 1859763)))) (node (node (node (lf 106501) (lf 17114783935) (lf 846773490995822618) (lf 106501)) (node (lf 15503532199) (lf 14362402902) (lf 15503532199) (lf 15503532199)) (node (lf 1026930679425286276) (lf 927843783457488954) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709555343520) (lf 124804636852246) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 43433863553039) (lf 3408175) (lf 8560136028093227171896) (lf 43433863553039)) (node (lf 130304812884133) (lf 139646903238740) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167947789) (lf 126458870415456) (lf 5167947789) (lf 5167947789)) (node (lf 9150634525732254580904) (lf 1022431476971077688) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671546515) (lf 3457383) (lf 10671546515) (lf 10671546515)) (node (lf 12550824099) (lf 112160789856286) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609772716176) (lf 8412724217184495861838) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040714415) (lf 8560009903114404757516) (lf 16040714415) (lf 16040714415))) (node (node (lf 34636696870927) (lf 1035914784640122910) (lf 34636696870927) (lf 34636696870927)) (node (lf 105016045559987) (lf 102266258800686) (lf 105016045559987) (lf 105016045559987)) (node (lf 6376087579) (lf 9372063008604333998182) (lf 6376087579) (lf 6376087579)) (node (lf 16712114357) (lf 6936696429023057936404) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1630343) (lf 139654890127584) (lf 747685505382268960) (lf 1630343)) (node (lf 7046897705) (lf 16644087928) (lf 7046897705) (lf 7046897705)) (node (lf 7896134315035445444742) (lf 8486529196882861523002) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705812644037) (lf 138002668584986) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1187857) (lf 3309887) (lf 891820484667686980) (lf 1187857)) (node (lf 91277957943849737030778894) (lf 1026940568519524359) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523139655) (lf 139654083887216) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056431) (lf 1022431477776384068) (lf 2056431) (lf 2056431))) (node (node (lf 12416393367) (lf 3473779) (lf 12416393367) (lf 12416393367)) (node (lf 103915996881045) (lf 8265069173412979130398) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974708232082422267924) (lf 1026940568519524436) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175177937) (lf 972854491634925580) (lf 16175177937) (lf 16175177937))) (node (node (lf 855771900802154638) (lf 963864887183458348) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8389107757) (lf 8412724199592309817390) (lf 8389107757) (lf 8389107757)) (node (lf 1024091) (lf 1022435872064864268) (lf 1024091) (lf 1024091)) (node (lf 17114783975) (lf 8560117993903508357140) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1253509) (lf 3162383) (lf 7969930276531855818784) (lf 1253509)) (node (lf 3959775267) (lf 1026932874152804428) (lf 3959775267) (lf 3959775267)) (node (lf 13490512069) (lf 123159127523406) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288199) (lf 124805307940896) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11879456909) (lf 3178833) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 1144037459580928096) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071971074416656582) (lf 1135019264605585484) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7315693613) (lf 127558583386206) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214813709) (lf 3359103) (lf 2214813709) (lf 2214813709)) (node (lf 12819259543) (lf 8855419026968287068190) (lf 12819259543) (lf 12819259543)) (node (lf 135804116066455) (lf 1144052852273938516) (lf 135804116066455) (lf 135804116066455)) (node (lf 811091) (lf 855761998686928910) (lf 811091) (lf 811091))) (node (node (lf 11476967587) (lf 12080685108) (lf 11476967587) (lf 11476967587)) (node (lf 1432179320012783646) (lf 136351522422836) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 69825498701911) (lf 936826794463068174) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905775325369) (lf 82469680529430) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 792721498568917018) (lf 1204357)) (node (lf 6641602578041397330052) (lf 13691297868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 119859250413626) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338081) (lf 124804636295190) (lf 6510338081) (lf 6510338081))) (node (node (lf 3020038157) (lf 3227941) (lf 1044926379995152422) (lf 3020038157)) (node (lf 90673421238057828838834188) (lf 1117005966212005966) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198019) (lf 131955757547606) (lf 13893198019) (lf 13893198019)) (node (lf 136905372803303) (lf 1044959919260631078) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 810731505810817156) (lf 3539291) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1080961228892078224) (lf 1144052852743716988) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595533) (lf 1144027563506171982) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735119) (lf 846753699786342412) (lf 8523735119) (lf 8523735119))) (node (node (lf 18144022454287) (lf 927828393717252126) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622837) (lf 119858310889516) (lf 16711622837) (lf 16711622837)) (node (lf 123709622509721) (lf 9372081016405773746266) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389599349) (lf 792714901499101204) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1155205) (lf 17114833137) (lf 846777889042399258) (lf 1155205)) (node (lf 15503581351) (lf 15033171973) (lf 15503581351) (lf 15503581351)) (node (lf 56630151028807) (lf 1026922976333430842) (lf 56630151028807) (lf 56630151028807)) (node (lf 811043) (lf 137999446966298) (lf 811043) (lf 811043))) (node (node (lf 96217938927759) (lf 3309873) (lf 936849883871707192) (lf 96217938927759)) (node (lf 8707709976289488486564) (lf 1026938371710943318) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 139653010145376) (lf 112713566560397) (lf 112713566560397)) (node (lf 909411) (lf 972880880249536572) (lf 909411) (lf 909411))) (node (node (lf 7895918115861830975622) (lf 3457387) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286629) (lf 119857371365406) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107619411) (lf 9371972923417646891086) (lf 6107619411) (lf 6107619411)) (node (lf 62129722499121) (lf 6936768482219049484300) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 52228882882575) (lf 1116979577932939294) (lf 52228882882575) (lf 52228882882575)) (node (lf 1126003273486450858) (lf 11677630510) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16779010250) (lf 1022399588180606988) (lf 16779010250) (lf 16779010250)) (node (lf 1135043461982748852) (lf 720657310548230164) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 598023) (lf 3195139) (lf 8560081971703559094304) (lf 598023)) (node (lf 15637749927) (lf 16912449543) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489704943750) (lf 117661435084876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307497435301) (lf 127558583386138) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5435957263) (lf 3195205) (lf 8560226106682844512324) (lf 5435957263)) (node (lf 97318524477583) (lf 1080983766396960858) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104501263) (lf 927853679062138956) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859755) (lf 1022431477910601798) (lf 1859755) (lf 1859755))) (node (node (lf 14563877013) (lf 3408249) (lf 14563877013) (lf 14563877013)) (node (lf 9002857885867424759956) (lf 9371873817837565493278) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 1144034160575987796) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175145137) (lf 5903624714399380570126) (lf 16175145137) (lf 16175145137))) (node (node (lf 10625756950164884619280) (lf 1080958476085460999) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 139100905971885) (lf 9372026949020989390894) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389402701) (lf 1022399588314824718) (lf 8389402701) (lf 8389402701)) (node (lf 2023655) (lf 855765299369590804) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1384593) (lf 3326223) (lf 1044923081460269088) (lf 1384593)) (node (lf 12550774955) (lf 1035940073541779532) (lf 12550774955) (lf 12550774955)) (node (lf 14027399365) (lf 136353267253326) (lf 14027399365) (lf 14027399365)) (node (lf 135805189808295) (lf 1022420480512458788) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14027202705) (lf 3293521) (lf 14027202705) (lf 14027202705)) (node (lf 62125695688749) (lf 1035953267681312868) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071971074416623758) (lf 8412697194487219961932) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175177957) (lf 6936615359831718608908) (lf 16175177957) (lf 16175177957))) (node (node (lf 221205) (lf 3473791) (lf 221205) (lf 221205)) (node (lf 16577454231) (lf 8412724190796216795166) (lf 16577454231) (lf 16577454231)) (node (lf 9076770979996205891734) (lf 9298140915524447191126) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023669) (lf 720654012013346830) (lf 2023669) (lf 2023669))) (node (node (lf 8338730055520019054755) (lf 1144013270325116980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911243935) (lf 7896134304032744914996) (lf 105015911243935) (lf 105015911243935)) (node (lf 69825498701855) (lf 137998239514638) (lf 69825498701855) (lf 69825498701855)) (node (lf 136905641238745) (lf 7010483406417541988374) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1204359) (lf 1139548161054703804) (lf 891800691847462938) (lf 1204359)) (node (lf 1368103) (lf 13825531982) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 131953878499386) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510288977) (lf 1022408384944848918) (lf 6510288977) (lf 6510288977))) (node (node (lf 112711552835723) (lf 3227943) (lf 7305757426680649449520) (lf 112711552835723)) (node (lf 103915460059301) (lf 117656804573268) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504331) (lf 123159932829786) (lf 14698504331) (lf 14698504331)) (node (lf 136904835915945) (lf 1022425978875985968) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10256524826167014998022) (lf 3514795) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3959840787) (lf 95668115193886) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573265) (lf 8855401038958056620110) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114734831) (lf 972854491231764492) (lf 17114734831) (lf 17114734831))) (node (node (lf 34636831121431) (lf 963857187447488519) (lf 34636831121431) (lf 34636831121431)) (node (lf 1116994424494424216) (lf 131952938975276) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930329) (lf 9150621013826612281444) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389566565) (lf 891794094777647124) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1105927) (lf 17114734817) (lf 104459913379866) (lf 1105927)) (node (lf 3288670247) (lf 15301910628) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 8043744288718243676218) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 124806918242330) (lf 1859747) (lf 1859747))) (node (node (lf 113810124955787) (lf 3277113) (lf 972880879913992252) (lf 113810124955787)) (node (lf 8707709976289488437388) (lf 1080981565829988359) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 138553766936676) (lf 130305886822541) (lf 130305886822541)) (node (lf 614443) (lf 138001326522428) (lf 614443) (lf 614443))) (node (node (lf 5972893719) (lf 3408241) (lf 5972893719) (lf 5972893719)) (node (lf 101716973740197) (lf 131951999451166) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569923) (lf 9372081009808703979598) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510795824) (lf 7674692288364302270476) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 88521357582479) (lf 1134993976576671774) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094124085) (lf 125356003328046) (lf 4094124085) (lf 4094124085)) (node (lf 6510305357) (lf 1022408384273760268) (lf 6510305357) (lf 6510305357)) (node (lf 8121147479) (lf 6494001592850987663380) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 335897) (lf 3383707) (lf 8560118000500578123808) (lf 335897)) (node (lf 12416589993) (lf 17046683655) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 126457528238156) (lf 5973286983) (lf 5973286983)) (node (lf 8707908163813707907236) (lf 1022418281220735008) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3288604689) (lf 3162439) (lf 8560226107782356140102) (lf 3288604689)) (node (lf 96218744414351) (lf 1144034161046044762) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644899552838074382) (lf 9298086866831360507980) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023323630321834) (lf 1044959921408114758) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3959676955) (lf 3187075) (lf 3959676955) (lf 3959676955)) (node (lf 12819308723) (lf 8043744273325080887326) (lf 12819308723) (lf 12819308723)) (node (lf 103367511405016791359471638) (lf 1117018059967332436) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974965) (lf 675618011176157198) (lf 974965) (lf 974965))) (node (node (lf 1008894837821472912) (lf 11678031918) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 138551150198956) (lf 113261777895476) (lf 138551150198956) (lf 138551150198956)) (node (lf 696397) (lf 1022407284896333838) (lf 696397) (lf 696397)) (node (lf 13872496543863466164312) (lf 8560181044298291658772) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1646761) (lf 3326229) (lf 855774095462613028) (lf 1646761)) (node (lf 11745452171) (lf 1144026464598868044) (lf 11745452171) (lf 11745452171)) (node (lf 15638077641) (lf 14630469716) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 1022431475628900388) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3408215) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 1117018060974129252) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434573) (lf 8855446073854818779212) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484325) (lf 6493920523659648335884) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214764557) (lf 774706000279355399) (lf 2214764557) (lf 2214764557)) (node (lf 1107989974287270038) (lf 9298185920734395400222) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332287348821) (lf 8486529212276024311894) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056439) (lf 792711606051405838) (lf 2056439) (lf 2056439))) (node (node (lf 55528894308389) (lf 12482723847) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 1144013269855010868) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451407) (lf 1022405086275698708) (lf 69825364451407) (lf 69825364451407)) (node (lf 16712016057) (lf 747680007824130070) (lf 16712016057) (lf 16712016057)))))) (node (node (node (node (node (lf 548871) (lf 1040507) (lf 855766398881218582) (lf 548871)) (node (lf 88255274414894044227608580) (lf 963872580610506759) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5570601027) (lf 9150620987438333214772) (lf 5570601027) (lf 5570601027)) (node (lf 69825364418591) (lf 1022424877485293588) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 9597722763) (lf 3293463) (lf 828753597209968678) (lf 9597722763)) (node (lf 26941055131685) (lf 981897977524863054) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107553867) (lf 16643981396) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642341) (lf 1022421580158320678) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 945853788350218387) (lf 3277145) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 132503030833321) (lf 1080990361923141639) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192781) (lf 8855473095452583051340) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906480301) (lf 666609716973174796) (lf 15906480301) (lf 15906480301))) (node (node (lf 499745) (lf 837756396002066439) (lf 499745) (lf 499745)) (node (lf 66524279119913) (lf 95669054717996) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426865689) (lf 8855446081551400173658) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056403) (lf 882783598598979598) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597587) (lf 14093884496544365527102) (lf 846767993437601818) (lf 1597587)) (node (lf 11342766243) (lf 14362001413) (lf 11342766243) (lf 11342766243)) (node (lf 125907840344261) (lf 918836584202731578) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709622460577) (lf 1022425977131155478) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 918828891447050372) (lf 3440941) (lf 855780692532379696) (lf 918828891447050372)) (node (lf 103915728511117) (lf 126452897726548) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448837) (lf 138553095848026) (lf 5436448837) (lf 5436448837)) (node (lf 9150666052579048063176) (lf 1022424879901212728) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 118207768879251) (lf 3359079) (lf 118207768879251) (lf 118207768879251)) (node (lf 1532083) (lf 8855274911780210950174) (lf 1532083) (lf 1532083)) (node (lf 8855378520966094717072) (lf 9150566958536455831630) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16040911023) (lf 7231844329804901122060) (lf 16040911023) (lf 16040911023))) (node (node (lf 17044242358287) (lf 1008893187010068510) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124558541550600218) (lf 981879282807242796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187843141784) (lf 9372063007504822370404) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7852433461) (lf 6051252713483388846100) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1171591) (lf 1144052860462170336) (lf 127550328913946) (lf 1171591)) (node (lf 7046766629) (lf 16107217008) (lf 7046766629) (lf 7046766629)) (node (lf 127007486173379) (lf 8855419042361449857082) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076771388835266596) (lf 124807723647002) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7600842263877932630150) (lf 3473723) (lf 972881979425620030) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 1008926172224684122) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062962225558880396) (lf 139653412798566) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941707) (lf 124807321206846) (lf 1941707) (lf 1941707))) (node (node (lf 5973155865) (lf 3359091) (lf 5973155865) (lf 5973155865)) (node (lf 101716973625493) (lf 9371864810638310735902) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385237) (lf 1135024762163740756) (lf 5973385237) (lf 5973385237)) (node (lf 16175177961) (lf 8560172032700990390284) (lf 16175177961) (lf 16175177961))) (node (node (lf 87971601760398) (lf 11543830572) (lf 87971601760398) (lf 87971601760398)) (node (lf 4094074925) (lf 9371873826633658515502) (lf 4094074925) (lf 4094074925)) (node (lf 745557) (lf 1022424876948422668) (lf 745557) (lf 745557)) (node (lf 16712130791) (lf 6936804515414115024916) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1384583) (lf 3293449) (lf 855771896439357472) (lf 1384583)) (node (lf 3154485291) (lf 963882479503720524) (lf 3154485291) (lf 3154485291)) (node (lf 5973352521) (lf 13825114190) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798918) (lf 1022431475360464928) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879456911) (lf 3457357) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 1035951068523839584) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967695) (lf 1035940071327039564) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194605) (lf 124809066037336) (lf 7584194605) (lf 7584194605))) (node (node (lf 50031738740763) (lf 3441021) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416508055) (lf 9371909846634584522782) (lf 12416508055) (lf 12416508055)) (node (lf 119311441649815) (lf 1117024657037197396) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 720654007852548110) (lf 974947) (lf 974947))) (node (node (lf 1335331) (lf 1008901983103090734) (lf 1335331) (lf 1335331)) (node (lf 69823216705583) (lf 125356405981236) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 1130507969604599822) (lf 69825498701915) (lf 69825498701915)) (node (lf 16712130777) (lf 846759197344481302) (lf 16712130777) (lf 16712130777))))) (node (node (node (node (lf 548883) (lf 2089211) (lf 936831192174034966) (lf 548883)) (node (lf 125906229436579) (lf 1080966172666970119) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 113262180548666) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 1022435872601735188) (lf 1843297) (lf 1843297))) (node (node (lf 13624270987) (lf 3277089) (lf 891803991993270310) (lf 13624270987)) (node (lf 90671650296583557193433100) (lf 1035941172919189582) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980291) (lf 123159664394326) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404901) (lf 1022435873809694758) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 83418980840614172431630340) (lf 3440987) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8855234388183685070992) (lf 1144046255673950320) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 101553901350691461298487312) (lf 963883575726997582) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584210991) (lf 720652908340920332) (lf 7584210991) (lf 7584210991))) (node (node (lf 499725) (lf 10604306462) (lf 499725) (lf 499725)) (node (lf 1405189058262794264) (lf 113261241024556) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 103972048137830297449857048) (lf 8855473103149164445786) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1728691) (lf 6936651393026784149524) (lf 1728691) (lf 1728691)))) (node (node (node (lf 172037) (lf 17114718399) (lf 936845484885409818) (lf 172037)) (node (lf 11745419427) (lf 14630821978) (lf 11745419427) (lf 11745419427)) (node (lf 1026932878448541828) (lf 8043708259921224646714) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859683) (lf 137998776385558) (lf 1859683) (lf 1859683))) (node (node (lf 43433863667727) (lf 3457327) (lf 855785090578890808) (lf 43433863667727)) (node (lf 130303739076749) (lf 981902375437156438) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 131956428636256) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579047833768) (lf 1022435875017654328) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 118208171532435) (lf 3211625) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 113260301500446) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 9371954909019137376334) (lf 1728595) (lf 1728595)) (node (lf 9372026984762097385646) (lf 6493992581253686394892) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 52228882915343) (lf 1035914782559158279) (lf 52228882915343) (lf 52228882915343)) (node (lf 105016045559979) (lf 8855274920576303972398) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825607806998102042) (lf 9298276037806919712880) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980549861) (lf 7010483405318030360596) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 139271) (lf 139654621692128) (lf 6789194540624220913696) (lf 139271)) (node (lf 11342766245) (lf 16644104312) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 9372026955618059157562) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705812644005) (lf 124809065988122) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1140973581) (lf 3350935) (lf 8560181070686570725444) (lf 1140973581)) (node (lf 105015240155307) (lf 1026940570868416602) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232238784583) (lf 138555109113976) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958091) (lf 1022435875822960708) (lf 1958091) (lf 1958091))) (node (node (lf 14563877015) (lf 3539315) (lf 14563877015) (lf 14563877015)) (node (lf 134702322458773) (lf 8855364983772758523934) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 1080983764853276756) (lf 1761367) (lf 1761367)) (node (lf 16175177905) (lf 1044912086343991308) (lf 16175177905) (lf 16175177905))) (node (node (lf 104464276177038) (lf 1026915281966759980) (lf 104464276177038) (lf 104464276177038)) (node (lf 103916399665325) (lf 8486511175887282241582) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510256205) (lf 124803965763596) (lf 6510256205) (lf 6510256205)) (node (lf 17114783959) (lf 7674692292762348781588) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1384581) (lf 3244303) (lf 936836689732173856) (lf 1384581)) (node (lf 3959775243) (lf 1026932871938015239) (lf 3959775243) (lf 3959775243)) (node (lf 14027399367) (lf 125358150811726) (lf 14027399367) (lf 14027399367)) (node (lf 135805324288167) (lf 137999447474208) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14026940557) (lf 3211601) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959233624260750) (lf 1144037459110920199) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 936862535504150670) (lf 1144026463994544204) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389501005) (lf 5460875833932270125068) (lf 8389501005) (lf 8389501005))) (node (node (lf 4093911067) (lf 3383707) (lf 4093911067) (lf 4093911067)) (node (lf 12013854871) (lf 9150566932148176764958) (lf 12013854871) (lf 12013854871)) (node (lf 1108004270019068102) (lf 8265123247394833252438) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 811059) (lf 78071634018318) (lf 811059) (lf 811059))) (node (node (lf 12013838499) (lf 918833288956182580) (lf 12013838499) (lf 12013838499)) (node (lf 12819325103) (lf 138550545711156) (lf 12819325103) (lf 12819325103)) (node (lf 53332690001951) (lf 1022431474152505358) (lf 53332690001951) (lf 53332690001951)) (node (lf 16712114409) (lf 1044917583901573142) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 1335429) (lf 14020088513050675347516) (lf 828750296124751898) (lf 1335429)) (node (lf 8412490009117514285188) (lf 13691314252) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 123157785346106) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 137998775828502) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5167521805) (lf 3309861) (lf 6936804530807277813808) (lf 5167521805)) (node (lf 90673421238059478307602444) (lf 1135020364721520718) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698537163) (lf 136353804124246) (lf 14698537163) (lf 14698537163)) (node (lf 132506789404873) (lf 1022418282294476848) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 98966046916740) (lf 3277151) (lf 98966046916740) (lf 98966046916740)) (node (lf 1466419) (lf 1144052852273938439) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 8043744299713359953998) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523735087) (lf 882782497342177292) (lf 8523735087) (lf 8523735087))) (node (node (lf 34636831121435) (lf 86870344761374) (lf 34636831121435) (lf 34636831121435)) (node (lf 16711622825) (lf 123156845821996) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043081) (lf 8486529217773582450784) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121131109) (lf 828743699054936084) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1220741) (lf 17114833121) (lf 101161378447386) (lf 1220741)) (node (lf 8486285992611741450374) (lf 15033475168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 1080966172667183162) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876195) (lf 124805575901210) (lf 1876195) (lf 1876195))) (node (node (lf 113810124972175) (lf 3178809) (lf 972878680890736696) (lf 113810124972175)) (node (lf 8707655931444491223180) (lf 1026938371845161046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 126459138850916) (lf 130306155323589) (lf 130306155323589)) (node (lf 909387) (lf 1022435875286089788) (lf 909387) (lf 909387))) (node (node (lf 1677910037) (lf 3539307) (lf 1677910037) (lf 1677910037)) (node (lf 33538930286613) (lf 123155906297886) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698602707) (lf 8855473096552094679118) (lf 14698602707) (lf 14698602707)) (node (lf 62129454063665) (lf 792710506539778060) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 52231030431767) (lf 1116979578067157022) (lf 52231030431767) (lf 52231030431767)) (node (lf 1126004372998078634) (lf 117659421818926) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 137453652033738) (lf 124803965206540) (lf 137453652033738) (lf 137453652033738)) (node (lf 2023543) (lf 8560009907512451268628) (lf 2023543) (lf 2023543)))) (node (node (node (lf 204817) (lf 3326211) (lf 7674674284960909033504) (lf 204817)) (node (lf 11879653541) (lf 16912539772) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 119860458373196) (lf 1646665) (lf 1646665)) (node (lf 134705543946405) (lf 1022407286104293408) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 2214731789) (lf 3260741) (lf 8560262135479863541828) (lf 2214731789)) (node (lf 105015240155279) (lf 1117012563281772634) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465414) (lf 7896134317226884448332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056395) (lf 1022435875957178438) (lf 2056395) (lf 2056395))) (node (node (lf 12416458905) (lf 3424633) (lf 12416458905) (lf 12416458905)) (node (lf 9002839869819446395028) (lf 963857187447930910) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 1135030259721961556) (lf 52232641372183) (lf 52232641372183)) (node (lf 132506789224625) (lf 6493920524759159963662) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 123705863954585) (lf 1144008872278605868) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916332548268) (lf 9372080992216517935150) (lf 103916332548268) (lf 103916332548268)) (node (lf 794701) (lf 124804099424270) (lf 794701) (lf 794701)) (node (lf 2023639) (lf 7674728321559367811092) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1646737) (lf 3178773) (lf 747687704405524516) (lf 1646737)) (node (lf 11611234443) (lf 1080976068271767559) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 138552290541646) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394310) (lf 1022421580024102948) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1204243) (lf 3342673) (lf 1204243) (lf 1204243)) (node (lf 62125695688721) (lf 1080989262411497479) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071970524325265550) (lf 8855419052257054507084) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980517101) (lf 639588119208902668) (lf 16980517101) (lf 16980517101))) (node (node (lf 4093861901) (lf 3506559) (lf 4093861901) (lf 4093861901)) (node (lf 16577257623) (lf 9371954882630858309662) (lf 16577257623) (lf 16577257623)) (node (lf 1108004270018969750) (lf 9371927891819419615318) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2007267) (lf 8560009904213916385294) (lf 2007267) (lf 2007267))) (node (node (lf 1351717) (lf 1144013269854748679) (lf 1351717) (lf 1351717)) (node (lf 140200551866543) (lf 9298086853637220974644) (lf 140200551866543) (lf 140200551866543)) (node (lf 52232909938767) (lf 1044959917650018318) (lf 52232909938767) (lf 52232909938767)) (node (lf 136905641238713) (lf 720658410059857942) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1204363) (lf 2089087) (lf 936836688792256538) (lf 1204363)) (node (lf 10846892702916925472774) (lf 688133) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 97926681079912863791333380) (lf 136351925076026) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510288929) (lf 1022413882503069718) (lf 6510288929) (lf 6510288929))) (node (node (lf 112711552868493) (lf 3260711) (lf 7674692308155511570480) (lf 112711552868493)) (node (lf 95119232770189) (lf 119855693643860) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043708269824413548682) (lf 125358956118106) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803301) (lf 1022431476434206768) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 84023517438318590189256710) (lf 3375461) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482931) (lf 8855220868584682405918) (lf 1482931) (lf 1482931)) (node (lf 123709085556937) (lf 9150548944137946316878) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194319) (lf 76972122390540) (lf 16175194319) (lf 16175194319))) (node (node (lf 52229017165847) (lf 963857190736281630) (lf 52229017165847) (lf 52229017165847)) (node (lf 1531963) (lf 136350985551916) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570696) (lf 9298194966416557129828) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389566549) (lf 936830091722440724) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 122887) (lf 16980582641) (lf 107758448312346) (lf 122887)) (node (lf 3825541159) (lf 15301927012) (lf 3825541159) (lf 3825541159)) (node (lf 118211393167559) (lf 8265105217603160948794) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876069) (lf 124807186710554) (lf 1876069) (lf 1876069))) (node (node (lf 113811198697611) (lf 3309881) (lf 882809986878046270) (lf 113811198697611)) (node (lf 1433647) (lf 1080981567373705302) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697860) (lf 139653278580836) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 109412288176133264657432618) (lf 1044959920737026108) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3825410069) (lf 3441009) (lf 3825410069) (lf 3825410069)) (node (lf 103915996995749) (lf 136350046027806) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569875) (lf 981902372551442516) (lf 14698569875) (lf 14698569875)) (node (lf 16175194345) (lf 846753702068322316) (lf 16175194345) (lf 16175194345))) (node (node (lf 105014166282391) (lf 1144001175697211422) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860085) (lf 131953073193006) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389402715) (lf 792710506875322380) (lf 8389402715) (lf 8389402715)) (node (lf 8523800679) (lf 6936723450620822208532) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 598057) (lf 3178761) (lf 846764697184600096) (lf 598057)) (node (lf 15637815465) (lf 17046757502) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 131955086458956) (lf 7047028807) (lf 7047028807)) (node (lf 9003056068993060733092) (lf 1022420480244023328) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5436088337) (lf 3211591) (lf 972886377472131142) (lf 5436088337)) (node (lf 105015105872015) (lf 1144034160575987719) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 963882476215369804) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941613) (lf 1022435876628267088) (lf 1941613) (lf 1941613))) (node (node (lf 6107160603) (lf 3219847) (lf 6107160603) (lf 6107160603)) (node (lf 12416606359) (lf 8265105202209998159902) (lf 12416606359) (lf 12416606359)) (node (lf 103367511432038389123694614) (lf 1144039658134208596) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958563) (lf 5903633721598635327502) (lf 958563) (lf 958563))) (node (node (lf 123156108132504) (lf 11677319175) (lf 123156108132504) (lf 123156108132504)) (node (lf 1135011022429913260) (lf 12080283700) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1024085) (lf 1022408384407977998) (lf 1024085) (lf 1024085)) (node (lf 13872496543863466164280) (lf 936830092662407188) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 7379454317793767374980) (lf 3162391) (lf 7674728330355460833316) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 113258623828046) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 15033172052) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243941) (lf 124805576376356) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013707411) (lf 3424599) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795094032) (lf 1135032459483644004) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 44535523155985) (lf 9298167931624653324364) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906676941) (lf 6789068428839538032652) (lf 15906676941) (lf 15906676941))) (node (node (lf 4093911061) (lf 783713199668314119) (lf 4093911061) (lf 4093911061)) (node (lf 1107986675349635222) (lf 9371972897029367824414) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526426882133) (lf 9150611998930776129622) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023651) (lf 7674692289463813898254) (lf 2023651) (lf 2023651))) (node (node (lf 55528894341157) (lf 12483354682) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 9150566944242804670516) (lf 17114325151) (lf 17114325151)) (node (lf 52232909873183) (lf 1022407285298987028) (lf 52232909873183) (lf 52232909873183)) (node (lf 16711884985) (lf 6936768487716607623190) (lf 16711884985) (lf 16711884985)))))) (node (node (node (node (node (lf 155659) (lf 1007707) (lf 882787996645490710) (lf 155659)) (node (lf 125905424130211) (lf 981886979388424199) (lf 125905424130211) (lf 125905424130211)) (node (lf 13356277955) (lf 9150666023434607001652) (lf 13356277955) (lf 13356277955)) (node (lf 69825364353055) (lf 1022425976996937748) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 11476770955) (lf 3326231) (lf 846767995719483430) (lf 11476770955)) (node (lf 33538393350181) (lf 1008919575154917454) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521091) (lf 16912449620) (lf 6107521091) (lf 6107521091)) (node (lf 62129454227497) (lf 1022424878693253158) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1220629) (lf 3293529) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 1080990363466727526) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461298487368) (lf 9150621000632472748108) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584211047) (lf 8559955859918876213260) (lf 7584211047) (lf 7584211047))) (node (node (lf 4093812749) (lf 10603446277) (lf 4093812749) (lf 4093812749)) (node (lf 66524279119897) (lf 98967589650476) (lf 66524279119897) (lf 66524279119897)) (node (lf 103971162662587912732344344) (lf 9298167939321234718810) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056371) (lf 936826794127523854) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1597603) (lf 115457101795695841518534718) (lf 91265773649946) (lf 1597603)) (node (lf 127004935774371) (lf 14362386518) (lf 127004935774371) (lf 127004935774371)) (node (lf 918844288368394372) (lf 8043699252721969889338) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101272225) (lf 1022431474689376278) (lf 15101272225) (lf 15101272225))) (node (node (lf 918828891648401540) (lf 3457325) (lf 891809489551409200) (lf 918828891648401540)) (node (lf 130304812916909) (lf 131950455947348) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 139652607492186) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063144) (lf 1022425979412856888) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10671562903) (lf 3408231) (lf 10671562903) (lf 10671562903)) (node (lf 1466531) (lf 9297996769550045495326) (lf 1466531) (lf 1466531)) (node (lf 8855446076609906966672) (lf 9298140911126400680014) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114718415) (lf 7674566187574735667212) (lf 17114718415) (lf 17114718415))) (node (node (lf 34636696870935) (lf 1026907585385365534) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178115550791936065562) (lf 8486511174787770613804) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454455960) (lf 9298240003512342544486) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16980582645) (lf 6493974571253223391252) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1237127) (lf 139654890193136) (lf 738678306127511584) (lf 1237127)) (node (lf 3825606697) (lf 16107044871) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 9298140900131284402234) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307766132933) (lf 124807857881114) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7600842271574581174406) (lf 3506491) (lf 1044939574134685758) (lf 7600842271574581174406)) (node (lf 91277957943850287122169894) (lf 1008926172358901850) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062963875027648652) (lf 136355548954736) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941675) (lf 138001460740158) (lf 1941675) (lf 1941675))) (node (node (lf 10268893333) (lf 3391859) (lf 10268893333) (lf 10268893333)) (node (lf 134702591025317) (lf 7896134291938117009438) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 1144031961552699476) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856721) (lf 891789698342109196) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 104464343359638) (lf 918828890909671468) (lf 104464343359638) (lf 104464343359638)) (node (lf 68723570810925) (lf 8043744282121173909550) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389353549) (lf 1022425976460066828) (lf 8389353549) (lf 8389353549)) (node (lf 16712130775) (lf 7231952420594004721684) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1646727) (lf 3326217) (lf 7674728328156437577760) (lf 1646727)) (node (lf 3959791659) (lf 981896877879017548) (lf 3959791659) (lf 3959791659)) (node (lf 7047094345) (lf 117661569302606) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798886) (lf 1130517866417356832) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14026940559) (lf 3440975) (lf 14026940559) (lf 14026940559)) (node (lf 8781442908838841073806) (lf 1080987064797626464) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 113813078204559) (lf 1080976068271833164) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501029) (lf 138003205570648) (lf 8389501029) (lf 8389501029))) (node (node (lf 50031738707979) (lf 3473789) (lf 50031738707979) (lf 50031738707979)) (node (lf 16577405095) (lf 8265123216608507674654) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415255) (lf 1144046255204073556) (lf 135804250415255) (lf 135804250415255)) (node (lf 974931) (lf 792711602964217870) (lf 974931) (lf 974931))) (node (node (lf 2617548835) (lf 1080959575597105159) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705567) (lf 126455917625396) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690034719) (lf 1022424877082640398) (lf 53332690034719) (lf 53332690034719)) (node (lf 16712130745) (lf 855766396733440022) (lf 16712130745) (lf 16712130745))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056411) (lf 972859989193064470) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 1080966174210916410) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161600707) (lf 12482936890) (lf 14161600707) (lf 14161600707)) (node (lf 6510338137) (lf 124804502634516) (lf 6510338137) (lf 6510338137))) (node (node (lf 909820592747806859) (lf 3178789) (lf 936839988267057190) (lf 909820592747806859)) (node (lf 90673421238059478307651620) (lf 1080977169192976462) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698520779) (lf 125358687682646) (lf 14698520779) (lf 14698520779)) (node (lf 136904835916005) (lf 124805710594086) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 99516071190675) (lf 3473755) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080961229026328720) (lf 1144046255204073479) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901350691461164236816) (lf 981897974504915022) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735143) (lf 792710503452590092) (lf 8523735143) (lf 8523735143))) (node (node (lf 1302559) (lf 918821194328277022) (lf 1302559) (lf 1302559)) (node (lf 12416622761) (lf 11543412780) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509769) (lf 9150621008329054142554) (lf 123709622509769) (lf 123709622509769)) (node (lf 9224480056518695862450) (lf 675621314274443284) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 303109) (lf 1148555360443678910) (lf 972874282441244698) (lf 303109)) (node (lf 127005338427555) (lf 14630469639) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026932878649892996) (lf 8855364999165921312826) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 827491) (lf 1044959918186889238) (lf 827491) (lf 827491))) (node (node (lf 81604190059559036492267526) (lf 3211569) (lf 7969876246530466807864) (lf 81604190059559036492267526)) (node (lf 130304812884109) (lf 981902375571374166) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082885) (lf 136354475212896) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052578913616040) (lf 124806918553656) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14429642899) (lf 3359083) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 10603888670) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 8486529207877977800782) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 7674584201973245181964) (lf 1974385) (lf 1974385))) (node (node (lf 52231030431771) (lf 1080950780913909790) (lf 52231030431771) (lf 52231030431771)) (node (lf 9224227824150620029098) (lf 112161863598126) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 137453652033738) (lf 1022395190134030348) (lf 137453652033738) (lf 137453652033738)) (node (lf 16980549813) (lf 7305631310497920057364) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 204807) (lf 138555110064352) (lf 6936768493214165762080) (lf 204807)) (node (lf 11879653543) (lf 16912449541) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 113263388508236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 15234482202) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 2214731791) (lf 3547567) (lf 7969930296323065118788) (lf 2214731791)) (node (lf 97318524510351) (lf 1035947769988956250) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523106831) (lf 139654620758136) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958059) (lf 124807723860036) (lf 1958059) (lf 1958059))) (node (node (lf 10805780629) (lf 3252619) (lf 10805780629) (lf 10805780629)) (node (lf 6936804533563976614036) (lf 9150512888952648220702) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775721031) (lf 1117012562409111636) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507057660081) (lf 5534689832924518449166) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1318945) (lf 1026915279751708679) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 8855473078959908634670) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389402709) (lf 1044959917515800588) (lf 8389402709) (lf 8389402709)) (node (lf 2089207) (lf 846758100114833428) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1646725) (lf 3260687) (lf 8560226086891635212320) (lf 1646725)) (node (lf 11745468587) (lf 1026932874287022156) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 126457662455886) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 1044959918857977888) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879587985) (lf 3244369) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 1144037459715145824) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 8486466156383682871372) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389500973) (lf 639588114645499916) (lf 8389500973) (lf 8389500973))) (node (node (lf 270363) (lf 3408255) (lf 270363) (lf 270363)) (node (lf 12819161239) (lf 9298140884738121613342) (lf 12819161239) (lf 12819161239)) (node (lf 972895731106496662) (lf 8412697199984778100822) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 679987) (lf 1044913185855062030) (lf 679987) (lf 679987))) (node (node (lf 11476983971) (lf 963869285229969460) (lf 11476983971) (lf 11476983971)) (node (lf 12819325087) (lf 139650057355316) (lf 12819325087) (lf 12819325087)) (node (lf 69825498701903) (lf 1022435872199081998) (lf 69825498701903) (lf 69825498701903)) (node (lf 16712114393) (lf 6493974572352735019030) (lf 16712114393) (lf 16712114393))))) (node (node (node (node (lf 1597573) (lf 16980549821) (lf 846764694902669338) (lf 1597573)) (node (lf 8412526037914533249156) (lf 13825515598) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042054213) (lf 125356808634426) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018337) (lf 1022405086409916438) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 5167751181) (lf 3162407) (lf 7010609521500759752752) (lf 5167751181)) (node (lf 103915728511147) (lf 1144027563976278094) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893197963) (lf 138552827412566) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404841) (lf 1022420481317765168) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 98966248267908) (lf 3318163) (lf 98966248267908) (lf 98966248267908)) (node (lf 3959857203) (lf 94568603549726) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573321) (lf 8265105228598277226574) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449731119) (lf 891789696731136012) (lf 7449731119) (lf 7449731119))) (node (node (lf 52229017165851) (lf 86870478979102) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622809) (lf 125355869110316) (lf 16711622809) (lf 16711622809)) (node (lf 136903762043033) (lf 8855464099248444571744) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131093) (lf 846758097832853524) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1351813) (lf 17114800369) (lf 936852081955274778) (lf 1351813)) (node (lf 1384489) (lf 15033171975) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 1116994970223018042) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 124805710135322) (lf 1892579) (lf 1892579))) (node (node (lf 113811198713999) (lf 3211577) (lf 882808887366418492) (lf 113811198713999)) (node (lf 8707709976289488486540) (lf 1035945570965700694) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 131956697071716) (lf 114912724033677) (lf 114912724033677)) (node (lf 909355) (lf 103360737558588) (lf 909355) (lf 909355))) (node (node (lf 2214797335) (lf 3285391) (lf 2214797335) (lf 2214797335)) (node (lf 31339638464533) (lf 125354929586206) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 9371981930616901648462) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992464) (lf 6936804511016068513804) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 52231030431759) (lf 1134993976442454046) (lf 52231030431759) (lf 52231030431759)) (node (lf 1548349) (lf 119858445107246) (lf 1548349) (lf 1548349)) (node (lf 137453652033738) (lf 1022405085738827788) (lf 137453652033738) (lf 137453652033738)) (node (lf 8523817079) (lf 6493992585651732906004) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 335889) (lf 3416479) (lf 7969822190140798730272) (lf 335889)) (node (lf 12416524453) (lf 17046683653) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 123158993305676) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229124) (lf 1022408385615937568) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 3288473613) (lf 3293509) (lf 7969930297422576746566) (lf 3288473613)) (node (lf 131404458762415) (lf 1117012563415990362) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364581849158054887438) (lf 8043708269816829296716) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056363) (lf 124807858077766) (lf 2056363) (lf 2056363))) (node (node (lf 14563942553) (lf 3449251) (lf 14563942553) (lf 14563942553)) (node (lf 9002857884217955877012) (lf 981871586225848350) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 1035953265466703956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16174948529) (lf 6936642382528994508814) (lf 16174948529) (lf 16174948529))) (node (node (lf 123705863954577) (lf 1144008871808172039) (lf 123705863954577) (lf 123705863954577)) (node (lf 1135011022429913260) (lf 102266661453876) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1024097) (lf 137998238957582) (lf 1024097) (lf 1024097)) (node (lf 2039929) (lf 7674737328758622568468) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1384601) (lf 3195157) (lf 6936768495413189017636) (lf 1384601)) (node (lf 11745452195) (lf 1117004866834595916) (lf 11745452195) (lf 11745452195)) (node (lf 15638012101) (lf 139651802185806) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 1022425978070679588) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1543675923) (lf 3424597) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 1080989263955099748) (lf 62125695672361) (lf 62125695672361)) (node (lf 1712209) (lf 9298140910026889052236) (lf 1712209) (lf 1712209)) (node (lf 16175177933) (lf 666609712409772044) (lf 16175177933) (lf 16175177933))) (node (node (lf 221197) (lf 3539327) (lf 221197) (lf 221197)) (node (lf 855785096216887446) (lf 8486529181489698734110) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1108003719927611542) (lf 8855446079352376918102) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007251) (lf 7674593210272011567118) (lf 2007251) (lf 2007251))) (node (node (lf 29140078338083) (lf 12482723845) (lf 29140078338083) (lf 29140078338083)) (node (lf 140200551866527) (lf 963869282075836468) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451415) (lf 1022399588717477908) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905641107641) (lf 8560009908611962896406) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1335435) (lf 14093884496544902529118) (lf 87967238717466) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1089620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 138550948364346) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510223393) (lf 1130506870629826582) (lf 6510223393) (lf 6510223393))) (node (node (lf 774698310208405636) (lf 3309863) (lf 7969840213335401267248) (lf 774698310208405636)) (node (lf 103915460059277) (lf 123154362794068) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 126458467762266) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 1022435874480783408) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10256777027746147745798) (lf 3391845) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550840499) (lf 6862999530218191224862) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353741) (lf 9298122896727891165262) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194287) (lf 1044912086343434252) (lf 16175194287) (lf 16175194287))) (node (node (lf 34636831121423) (lf 981871586225405959) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638710399003) (lf 138550008840236) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008925627905540248) (lf 9371981942711529554020) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389566517) (lf 972858889278275604) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 188423) (lf 16980582625) (lf 108857959956506) (lf 188423)) (node (lf 7046766631) (lf 15436128358) (lf 7046766631) (lf 7046766631)) (node (lf 127007486189767) (lf 8855401027962940342330) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139018789) (lf 138001326243866) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 113811198828687) (lf 3359035) (lf 891817186132803646) (lf 113811198828687)) (node (lf 26941189349415) (lf 1117010364258517078) (lf 26941189349415) (lf 26941189349415)) (node (lf 936861435992506508) (lf 131956831289446) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1958125) (lf 936853182742134846) (lf 1958125) (lf 1958125))) (node (node (lf 5972893717) (lf 3457393) (lf 5972893717) (lf 5972893717)) (node (lf 103915996995733) (lf 138549069316126) (lf 103915996995733) (lf 103915996995733)) (node (lf 981902380672499858) (lf 1026938369496236116) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507192074449) (lf 8560136003903971360780) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 105014166282383) (lf 1144001175226662919) (lf 105014166282383) (lf 105014166282383)) (node (lf 4094124077) (lf 136351119769646) (lf 4094124077) (lf 4094124077)) (node (lf 794715) (lf 1022413881831981068) (lf 794715) (lf 794715)) (node (lf 8523800663) (lf 747678908312502292) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 79791760605869320014184452) (lf 3211529) (lf 8560136014899087638560) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 927853682350473292) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 136353133035596) (lf 5436416069) (lf 5436416069)) (node (lf 9003074083391570215076) (lf 1130507970812559392) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5436219409) (lf 3260743) (lf 972891875030270032) (lf 5436219409)) (node (lf 131403384938639) (lf 1144034161180262490) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300559) (lf 981896874993287244) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194661) (lf 124808529166416) (lf 7584194661) (lf 7584194661))) (node (node (lf 3959644179) (lf 3375485) (lf 3959644179) (lf 3959644179)) (node (lf 12819308711) (lf 8412679154799943008286) (lf 12819308711) (lf 12819308711)) (node (lf 119311441748167) (lf 1080990361923141716) (lf 119311441748167) (lf 119311441748167)) (node (lf 958547) (lf 6936651389728249266190) (lf 958547) (lf 958547))) (node (node (lf 123156108132496) (lf 11678048302) (lf 123156108132496) (lf 123156108132496)) (node (lf 138551150149804) (lf 117659824472116) (lf 138551150149804) (lf 138551150149804)) (node (lf 1024077) (lf 1022413881966198798) (lf 1024077) (lf 1024077)) (node (lf 13872496543863466033208) (lf 972858889681436692) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1138699) (lf 3211543) (lf 891802892481642532) (lf 1138699)) (node (lf 12550758539) (lf 963883578881130574) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 15301640276) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 1044959919126413348) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161191059) (lf 3473751) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914660876304) (lf 1144039658604183652) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434569) (lf 8486529206778466173004) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906676909) (lf 6936642381429482881036) (lf 15906676909) (lf 15906676909))) (node (node (lf 270357) (lf 810734803271188510) (lf 270357) (lf 270357)) (node (lf 1107989974287171734) (lf 9150620975343705309214) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 66526963769431) (lf 9298194958719975735382) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023635) (lf 855762000834707470) (lf 2023635) (lf 2023635))) (node (node (lf 88253503491431971867082756) (lf 918836587491065914) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551768223) (lf 8855464075059188760628) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825364451359) (lf 1022413882368851988) (lf 69825364451359) (lf 69825364451359)) (node (lf 136904835801273) (lf 792716004097916950) (lf 136904835801273) (lf 136904835801273)))))) (node (node (node (node (node (lf 286731) (lf 1007675) (lf 8560172038198548529174) (lf 286731)) (node (lf 99517413499043) (lf 1008908577555300359) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 9372062981116543303732) (lf 13624713411) (lf 13624713411)) (node (lf 105784551419033653416149022) (lf 936830092997951508) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 13624254603) (lf 3408159) (lf 855775194974240806) (lf 13624254603)) (node (lf 26941055082509) (lf 1008919575289135182) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521035) (lf 17046683732) (lf 6107521035) (lf 6107521035)) (node (lf 66528037642313) (lf 936839988602601510) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3556974613) (lf 3342681) (lf 3556974613) (lf 3556974613)) (node (lf 797232803100295312) (lf 1117019160485757030) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553310987325458780586000) (lf 9150666036628746534988) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523751535) (lf 6936651388628737638412) (lf 8523751535) (lf 8523751535))) (node (node (lf 172045) (lf 10604290078) (lf 172045) (lf 172045)) (node (lf 1405154423310975000) (lf 102266124582956) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 103972048106303450790821912) (lf 9371954915616207143002) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1859795) (lf 8560226076996030562318) (lf 1859795) (lf 1859795)))) (node (node (node (lf 7158066364012550996100) (lf 17114783983) (lf 1044926379994693658) (lf 7158066364012550996100)) (node (lf 11745435815) (lf 14362001415) (lf 11745435815) (lf 11745435815)) (node (lf 8412634141899923931268) (lf 9150503897146556252218) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101206689) (lf 1022435872735952918) (lf 15101206689) (lf 15101206689))) (node (node (lf 1171471) (lf 3522861) (lf 972874282844225584) (lf 1171471)) (node (lf 103915460010125) (lf 136348502523988) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448781) (lf 125359358771296) (lf 5436448781) (lf 5436448781)) (node (lf 8855486620552901755048) (lf 936849884207251512) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14429659287) (lf 3424615) (lf 14429659287) (lf 14429659287)) (node (lf 1466515) (lf 9371783745845017919518) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906933904) (lf 9371927887421373104206) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718383) (lf 720652912501719052) (lf 17114718383) (lf 17114718383))) (node (node (lf 52228882915351) (lf 1026907585519583262) (lf 52228882915351) (lf 52228882915351)) (node (lf 94905178124557991190806554) (lf 6862999539014284247086) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1794139) (lf 9298276032309361573990) (lf 1794139) (lf 1794139)) (node (lf 16712114405) (lf 6789122476433113088020) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1368199) (lf 139654890193120) (lf 7305658338692754096160) (lf 1368199)) (node (lf 7046832169) (lf 16107233392) (lf 7046832169) (lf 7046832169)) (node (lf 127008023109831) (lf 9371927876426256826426) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132901) (lf 124808529051674) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7600842271574514024582) (lf 3522875) (lf 7674737355146901635140) (lf 7600842271574514024582)) (node (lf 91277957943850287122169870) (lf 1026940570734198874) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1695823) (lf 138554572243056) (lf 1695823) (lf 1695823)) (node (lf 1958115) (lf 1022425980218163268) (lf 1958115) (lf 1958115))) (node (node (lf 10805780631) (lf 3424627) (lf 10805780631) (lf 10805780631)) (node (lf 134702591025301) (lf 8043708244528061857822) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704818709) (lf 1008926169741606996) (lf 5704818709) (lf 5704818709)) (node (lf 132507057856689) (lf 936825694615896076) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 104464343359630) (lf 918828887084204039) (lf 104464343359630) (lf 104464343359630)) (node (lf 8389107765) (lf 9150566940944269787182) (lf 8389107765) (lf 8389107765)) (node (lf 745549) (lf 1022431474018287628) (lf 745549) (lf 745549)) (node (lf 2040055) (lf 7969822183543728963604) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1187973) (lf 3195149) (lf 891800693458386976) (lf 1187973)) (node (lf 3959808043) (lf 1008918475643289676) (lf 3959808043) (lf 3959808043)) (node (lf 7047159881) (lf 119860592590926) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563297027211302) (lf 1022435873407041568) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805715085) (lf 3457359) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651726) (lf 1135030260460388448) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405532684431) (lf 1117004865827668044) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315693645) (lf 1044959922616074328) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214813717) (lf 3539325) (lf 2214813717) (lf 2214813717)) (node (lf 16577405079) (lf 8412697169198452523038) (lf 16577405079) (lf 16577405079)) (node (lf 118211661586583) (lf 1144050653250650196) (lf 118211661586583) (lf 118211661586583)) (node (lf 974899) (lf 846754799297970190) (lf 974899) (lf 974899))) (node (node (lf 11208532131) (lf 837768495663366196) (lf 11208532131) (lf 11208532131)) (node (lf 69823216607263) (lf 131953475846196) (lf 69823216607263) (lf 69823216607263)) (node (lf 53332690001999) (lf 1022425976594284558) (lf 53332690001999) (lf 53332690001999)) (node (lf 136905775456473) (lf 936831191234068502) (lf 136905775456473) (lf 136905775456473))))) (node (node (node (node (lf 1138821) (lf 2056379) (lf 1044917583902130198) (lf 1138821)) (node (lf 125906229502117) (lf 1144016568389681159) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161633475) (lf 117660227125306) (lf 14161633475) (lf 14161633475)) (node (lf 6510338129) (lf 1044959918052671508) (lf 6510338129) (lf 6510338129))) (node (node (lf 1155085) (lf 3195173) (lf 972868785286086694) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 1080977167783411719) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 126458199326806) (lf 13758980235) (lf 13758980235)) (node (lf 128108608659625) (lf 137999850127398) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 83572884127876) (lf 3490139) (lf 83572884127876) (lf 83572884127876)) (node (lf 1080961229026295952) (lf 1144050653720461432) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085573325) (lf 1135020364117213262) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449927759) (lf 828739301008424972) (lf 7449927759) (lf 7449927759))) (node (node (lf 18144022454295) (lf 927828393583034398) (lf 18144022454295) (lf 18144022454295)) (node (lf 12416622745) (lf 117659287601196) (lf 12416622745) (lf 12416622745)) (node (lf 136904298930391) (lf 9372063002007264231514) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007157) (lf 720657306387431444) (lf 2007157) (lf 2007157)))) (node (node (node (lf 565253) (lf 17114833145) (lf 96763331870746) (lf 565253)) (node (lf 15503515811) (lf 14630838362) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 9371873833230728282170) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 124805307432986) (lf 843875) (lf 843875))) (node (node (lf 81605370651179753903570950) (lf 3244337) (lf 7969930289725995352120) (lf 81605370651179753903570950)) (node (lf 6936768500368374268044) (lf 1008923973201428566) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 138553498501216) (lf 114912724082829) (lf 114912724082829)) (node (lf 892971) (lf 1044959920468590648) (lf 892971) (lf 892971))) (node (node (lf 14429708439) (lf 3391851) (lf 14429708439) (lf 14429708439)) (node (lf 31339638579237) (lf 117658348077086) (lf 31339638579237) (lf 31339638579237)) (node (lf 6107603027) (lf 9150611994532729618510) (lf 6107603027) (lf 6107603027)) (node (lf 62129722695761) (lf 747674510265991180) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 34636696838159) (lf 1080950781048127518) (lf 34636696838159) (lf 34636696838159)) (node (lf 1126004373065261234) (lf 113261375242286) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16779010258) (lf 1022398488668962828) (lf 16779010258) (lf 16779010258)) (node (lf 16443547829) (lf 7674566191972782178324) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 335879) (lf 3162371) (lf 792721501656055840) (lf 335879)) (node (lf 12416524455) (lf 16912523388) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489772093574) (lf 13690896460) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 134706081079461) (lf 16845094938) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 3288473615) (lf 3178821) (lf 936856480941473860) (lf 3288473615)) (node (lf 105015240155303) (lf 1080983766262743130) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784527) (lf 139654889193596) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859787) (lf 1044959921273897028) (lf 1859787) (lf 1859787))) (node (node (lf 12416393365) (lf 3375481) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424759972) (lf 9298086841542593069086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775720983) (lf 1135026961187029076) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175145169) (lf 666610811921399822) (lf 16175145169) (lf 16175145169))) (node (node (lf 6509830175) (lf 1035922479140667399) (lf 6509830175) (lf 6509830175)) (node (lf 139100906021037) (lf 9298194936729743179822) (lf 139100906021037) (lf 139100906021037)) (node (lf 794709) (lf 1022398488803180558) (lf 794709) (lf 794709)) (node (lf 16577781975) (lf 8560136008302017871892) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1253521) (lf 3293455) (lf 972865486751203360) (lf 1253521)) (node (lf 11611234467) (lf 1035940073407561804) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 131955220676686) (lf 15638012103) (lf 15638012103)) (node (lf 131407143297191) (lf 1022408385884373028) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027071633) (lf 3260753) (lf 14027071633) (lf 14027071633)) (node (lf 26941189365777) (lf 1035953267547095140) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071971074416656526) (lf 8265123241897275113548) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7315497005) (lf 6493893502061884063756) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111373) (lf 3441023) (lf 1812111373) (lf 1812111373)) (node (lf 16577454247) (lf 9371927861033094037534) (lf 16577454247) (lf 16577454247)) (node (lf 1108004270019068054) (lf 9150566962934502342742) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 111830139851395718072385586) (lf 7010483402019495477262) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013887651) (lf 981883680853491719) (lf 12013887651) (lf 12013887651)) (node (lf 17114325179) (lf 8855355988668131672116) (lf 17114325179) (lf 17114325179)) (node (lf 53332689936415) (lf 124804099981326) (lf 53332689936415) (lf 53332689936415)) (node (lf 16712114361) (lf 6936696430122569564182) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 1138823) (lf 16980484285) (lf 855771894291628058) (lf 1138823)) (node (lf 8412526040113556504708) (lf 13825064967) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 126456320278586) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 1022407285433204758) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000834017446539126980612) (lf 3211559) (lf 7231970450385677025328) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 117656670355540) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504387) (lf 139652339056726) (lf 14698504387) (lf 14698504387)) (node (lf 136904835915977) (lf 1130506872374657072) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1237015) (lf 3342687) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 6641611579735509680158) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353743) (lf 8412679181188222074958) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 936825693675929612) (lf 16175194343) (lf 16175194343))) (node (node (lf 18144022421519) (lf 963857190602063902) (lf 18144022421519) (lf 18144022421519)) (node (lf 136901614280873) (lf 126455380754476) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930377) (lf 8855473106447699329120) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131061) (lf 855765297221812244) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1613957) (lf 17114800353) (lf 103360401735706) (lf 1613957)) (node (lf 2751782949) (lf 15033491552) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 1135009369000935482) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859779) (lf 124806381305882) (lf 1859779) (lf 1859779))) (node (node (lf 96217938911371) (lf 3227961) (lf 7969885255928744820796) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 1080981567239487574) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 136354743648356) (lf 130306155323533) (lf 130306155323533)) (node (lf 811051) (lf 124807186989116) (lf 811051) (lf 811051))) (node (node (lf 3825410071) (lf 3375473) (lf 3825410071) (lf 3825410071)) (node (lf 33538661720085) (lf 126454441230366) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 9372062995410194464846) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 828739303558807564) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 86441664369572614550798350) (lf 1134993975837704199) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 33539064504365) (lf 123156980039726) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510305365) (lf 1022407284762116108) (lf 6510305365) (lf 6510305365)) (node (lf 8121147495) (lf 7231862348601457147924) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 598033) (lf 3514795) (lf 828750298675085344) (lf 598033)) (node (lf 15637749925) (lf 17046741118) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 125358016593996) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229092) (lf 1022413883174158368) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5435957261) (lf 3342661) (lf 936857580453101638) (lf 5435957261)) (node (lf 131403519221903) (lf 1135026961791287386) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 8412643151291691417676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1663147) (lf 138001997611078) (lf 1663147) (lf 1663147))) (node (node (lf 14564139161) (lf 3473785) (lf 14564139161) (lf 14564139161)) (node (lf 9002857885867424645268) (lf 1144001175227105310) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 1080989262411497556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8892402629997261095088) (lf 666610816484802574) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88521290481808) (lf 11677319173) (lf 88521290481808) (lf 88521290481808)) (node (lf 138551150198964) (lf 112162266251316) (lf 138551150198964) (lf 138551150198964)) (node (lf 8389304397) (lf 1022405085873045518) (lf 8389304397) (lf 8389304397)) (node (lf 66527500640313) (lf 891794096388620308) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1646745) (lf 3277077) (lf 7231916400593078714404) (lf 1646745)) (node (lf 12550791339) (lf 1144026464464650316) (lf 12550791339) (lf 12550791339)) (node (lf 14564335817) (lf 14362001492) (lf 14564335817) (lf 14564335817)) (node (lf 9076870067985174806694) (lf 936838889090973732) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812127763) (lf 3359063) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672337) (lf 1117018059967332359) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412365) (lf 8412724216084984234060) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177901) (lf 5903624713299868942348) (lf 16175177901) (lf 16175177901))) (node (node (lf 499739) (lf 131950321729543) (lf 499739) (lf 499739)) (node (lf 1107989974287270054) (lf 9150611968144450551838) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1777753) (lf 9371954913417183887446) (lf 1777753) (lf 1777753)) (node (lf 2007219) (lf 6936768483318561112078) (lf 2007219) (lf 2007219))) (node (node (lf 55528894275619) (lf 12483338298) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819226783) (lf 1080962874132299828) (lf 12819226783) (lf 12819226783)) (node (lf 52232909938719) (lf 124804502077460) (lf 52232909938719) (lf 52232909938719)) (node (lf 16712016089) (lf 738672808569372694) (lf 16712016089) (lf 16712016089))))) (node (node (node (node (lf 1597579) (lf 14093884496544902529086) (lf 1044923081459761178) (lf 1597579)) (node (lf 10847144904496058220550) (lf 688135) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681115943860034904068) (lf 139650460008506) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332287299617) (lf 1130507970141470742) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918813498284261508) (lf 3375405) (lf 846773493277622320) (lf 918813498284261508)) (node (lf 103915728511141) (lf 125353251864660) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436448843) (lf 131956025983066) (lf 5436448843) (lf 5436448843)) (node (lf 136904835899593) (lf 124806381682736) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10256777031044682629126) (lf 3424613) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148170915) (lf 102265185058846) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906966728) (lf 9371909873022863589454) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718439) (lf 6493974566855176880140) (lf 17114718439) (lf 17114718439))) (node (node (lf 52229017165839) (lf 981871589245796382) (lf 52229017165839) (lf 52229017165839)) (node (lf 94905178124558541550665770) (lf 139649520484396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454570648) (lf 9298240002412830916708) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 7852564565) (lf 81370168901652) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 319495) (lf 16980517089) (lf 114355518177306) (lf 319495)) (node (lf 3288670245) (lf 15436144742) (lf 3288670245) (lf 3288670245)) (node (lf 127008023060679) (lf 9371909862027747311674) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280644) (lf 124807320944666) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 6420178585566483398790) (lf 3391803) (lf 7969930293024530235454) (lf 6420178585566483398790)) (node (lf 26941189349391) (lf 1135024762768031830) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707800064226900869260) (lf 136354877866086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941731) (lf 1130517868430622782) (lf 1941731) (lf 1941731))) (node (node (lf 3825475609) (lf 3482023) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447589) (lf 139648580960286) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369477) (lf 1035945568885194836) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194321) (lf 855760901323079692) (lf 16175194321) (lf 16175194321))) (node (node (lf 105014031999119) (lf 1144001175831429150) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570860077) (lf 138550143057966) (lf 68723570860077) (lf 68723570860077)) (node (lf 6107603021) (lf 1022420478901846028) (lf 6107603021) (lf 6107603021)) (node (lf 7986798679) (lf 6936768486617095995412) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1187975) (lf 3227913) (lf 7674701306558673305632) (lf 1187975)) (node (lf 8560118009301034123428) (lf 927853682484691020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973286981) (lf 138552156323916) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 1022424878290599968) (lf 1892455) (lf 1892455))) (node (node (lf 9731956877) (lf 3293511) (lf 8560262142076933308496) (lf 9731956877)) (node (lf 131404458745999) (lf 1026943869269082208) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967751) (lf 1008918473160163404) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389533805) (lf 138002668699728) (lf 8389533805) (lf 8389533805))) (node (node (lf 3959644171) (lf 3391869) (lf 3959644171) (lf 3959644171)) (node (lf 12819308695) (lf 8855401012569777553438) (lf 12819308695) (lf 12819308695)) (node (lf 119311441748119) (lf 1117019159478976596) (lf 119311441748119) (lf 119311441748119)) (node (lf 958515) (lf 7010438366023221690382) (lf 958515) (lf 958515))) (node (node (lf 1008894837821472912) (lf 981880382318559239) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1564735) (lf 119858847760436) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 1022418280012775438) (lf 53332690034775) (lf 53332690034775)) (node (lf 113643491687329514818043960) (lf 720658405899059222) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1006739467) (lf 3227927) (lf 972867685774458916) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 963883579015348302) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302231115) (lf 15435874388) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 1022413883576811558) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013723795) (lf 3178841) (lf 12013723795) (lf 12013723795)) (node (lf 97318524526761) (lf 1144039658738401380) (lf 97318524526761) (lf 97318524526761)) (node (lf 62128917192783) (lf 8855464088253328293964) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484301) (lf 7674512144379207122956) (lf 16980484301) (lf 16980484301))) (node (node (lf 4093911053) (lf 810734797835190279) (lf 4093911053) (lf 4093911053)) (node (lf 1107989973884518550) (lf 9372026940224896368670) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526963769429) (lf 9372062999808240975958) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023603) (lf 7305793436785970806798) (lf 2023603) (lf 2023603))) (node (node (lf 88255274378863047984037892) (lf 918836587625283642) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1144019321196232862) (lf 9150611980239078457396) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364418639) (lf 1022420479438716948) (lf 69825364418639) (lf 69825364418639)) (node (lf 9187586568371679461560) (lf 828744801116946454) (lf 9187586568371679461560) (lf 9187586568371679461560)))))))
set_option maxRecDepth 524288 in
private def p28495 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaca91ec4db22a9229649f88a4a47700c401b851d098948e62198ed49e3f40447d2816f1e3d48de38d851709e143ee13390fa8d231a443e18926a2db0a5436c4969902645b44b448e7927e239a91ac5f5103948ce2618a10a46315743c6522f806200d4180826d0565228e48f8955114548ae3d4922aa45b0f5c15b5129a2521dba915c033006a0c6c1c88352a45308dc7485227859a0b4c1d9522580ce01ac18349278e2e19d232ac6330ca92396493895511c9488e19183768cab1e9c34d8654924324fc4904ebf87c63afa910c70d0cc5217e4a6885f00b9487e58c83e3163d48761678232a43723fc43dc95910f548662cc807aa40b054c902494592c225143b7487592b621d22ddc5bb243121be458891510dd33be6a385d719dd48662e285c119bd485e90b85df0bc2178c68f5217a42e34ac2f98d76a42f17d42fc8d14a42b34842ff8d6aa42735cc2f38d26a42317a42f68d1299f748449098cfb0b7e354a909c5b70b7233a2908cd8519ea172c6a748b785f60e2c457c8b7115d483e22684f2a41b0114023837ea4171e844a3c955128e1dba434c95910d147e690591f91ae1482e2fa85ff1a4945e63df855522f2198a904c8eb10cf256c4335207825e0dea902c0ed00f5480e022804706f54806077807aa3ff162c430c05d10c2240a448c94d11212bfe57e8aff00f547f6072807aa3f7055c03d51f98bf234728fbc1370286155a463c3a3118e16aa8fac533081a11228f9c23f03f916b64068725092620b43be85ac918f231c4668910a3e303b40ef48fb92aa23ea8f7c0f100f547b646688c6925324fc494496992d222f440fc803103e1d9c1cf51eba24225728f4c6c10d7a0fec87151e780f20c428bdc62f22f547963dd870d1039478e07180c0a3c31b3c3c385b2a3bf10cc33151dd82da3e5e0be8f96a3b709641cc51d98a2213b28ebc4890975475623a807aa3a70ca419591a4a3a3218402e51cf901e1b5c13d827d21cd22de4a688b6920b241445dc9151175473633686a8a3971c1c40e493192621aea8e4c6f7092646b24afc80f0b5e1e2c1d9485590aa257a8e3c4f90e7147161919186a38702f427751c184e20eb22dac80f093216d48e048239006208a8e0c80f04fa0ec28dfc07300ee07628dec44703b9451638d9144a1f3203c87c51bb84fa46e61f69198875b203c19183aca36f15e42ab50f3901e0c8c1f683ae8b3f203c879459b8b3601dc2cf51b5901e0fd4416430d825e0712184c30d00e20c228d9c80f07de438a8d8c80f21dd46be3e9812f06fd15ce3e9837e8adb15cc3be856ca35b1c6c36c4491892a124401351ab90061eec386881e8ccf18bc33351a98c6a1c8422387cf0ced24b6128824b0cad243e31a86390465216642c892d0d75215e42b890ea34f258448451a58932125c01351a3891e122c01345258a4a24228d0c3cf0e020ac28cfc67b0cc946768bf896ea33718dc31c8026a333203c19183b2a32f1ef42ff881c91c724fc471519592be258449c5193a1d624da8c8c7032289463e383918d9006207a8c5c6330f561be432b5189817a09dc1f882e6a30f1f4c0978378a30b45b44b4518386f246063c58574a2ff2554493517d84c60bc4162492f925e1aea8bdc4330ccd45e6494893f11f945de074830ea2d320948b482c4875b0fb41d65119a23220928bac6af0d721ce415f84d6a2e714b42aa51718a661f4c0978574903b200c40e516f82ae0e628b6c96b12b922ae49f88aaa2d7200c13383e3059220948b4c8ab127e25c28b3c0c7018a006c037813091730e2c02e88b910c324d44305165864e1e340808378a2c710142254357806a092c0f38214869b0d343bb8356a2c303b40f0409d80620a8c04e515f8a6616ba8aec0fd01f61e328adc31d075945663e98130a0b30c6c1bc505180661ea408a41dd8fa20772825d059209609248285059848a091c82c51578066053c03d51558c6a19bc36c515383ce084a8a8c351069a1ea43d782570d51453e024840b091211228a6c04704da09bc119514b8c6618dc2135149849a092c158514788d211ac25d5145901e09c436c51438e42450624486d8a27f011c127807aa27b09141c3513b84da1c0c24686d8a273054c0eb5137809211bc03d5135854e44ba899d12f013e1c0c158513181ce075a897c0310139223e4ad888e91b3054c0ef48bf92b22362443c8bf12c2221a896c3e1015606da895c47900f544a64a389551181449e07c8112a20b2034882512580de1672891c72909e544864b588bc8a4b21544b6451f8a3e01cc292511f825e072a2dac78b0b694476220802685231bbc148511b90060f8c38982671046446687f83a28c8718b43d086e90c85445e097856ea22b0c741aa51138c661952888c7d30f19443e406848d0b65443640486ff091a20643ba85b2a217200c1f28159077a09941d1510982c60e9a883c3230f19441624985aca1e3203487851038f3a1bb41e28812a203203c19183aca1ff25b487ec961117d0a4604a8290a1f70c541cf50f9864609dc1d6464383f6190a87bc4750d5543d6434895911d143ce19183aea1e3124c877c5330b6943b635d896d125f258449750eb92d625a2874c3f703b5439e2d985390a76009a0eec6350e4608c433b41db83b601bc0ee50e588161142871c7cd10591a96037807506211a8e35180790d49) (q (ReplayFast.packedGroup 6 0x4b9e39087cf088e19ca972c47b0d594b8e0fd87a10c811ae635c83a6a5c30f9c41052dd87ce4b7296fc3bb12854b763898822a4bf0c6c92f52db8f6e251a96cc3250465254e1f0826712a54b5e3d7878ca5ab09b436c4ba18dd62e82969c72707e620b2932c31d24ca456a968c4830e2a1362967d26507614b36287848925371c8494d52cb8f5e444a964c083004d2f363898bcc8aaf15ec2ab52c7841e195a5d0c6ed17414b163e78674a58719e433a42c781561c5416352c180ea16928dbc52d236d4afe36b82b4a57b120c055871509ad4aee07384bea57319e432b42fd915e0bf295bc443004d4ad60378528a56705641d052b185521b62943c52d250d4abe10792ad8dfa1972955c6fb08514aa61e68818a54f09941d152a58e521b62951c31d0f194a8604480c6a53f09c48ad529d810a44ba94dc44709d14a662048424a52f43fc41052958cf210bc3395185a30a204a949c7230ce54a460f58210a51f1014224528d8e3e1f24236847b0ce54a2e12886aca513234420d52878af61552942d10909d94a0e4ac92818fb249fe47b894ea4fb1bec2119112a4f725144b6527984ee0baa93bc381069d489e37c9226a4eb055c2d252738f2619f43ed48b191622172938c14f022149b633e91798dce45e292fc7a906a1494608e887b10a5489e3d59112a443143c24484e8a43b0394062520f91ce2432902c0ef03b147ce12d86a6a3bf1e542bf87d8a2fb217445882fca2f3105c31f517584b61aaa8b5c0e3018913ae36584eaa2d3101422651678af61f62463c807118d44ce38a9174a22f200c8b45109808649b287dc63324a1439e00b920e92d718bc8bc4961901a439a4adc031226525663df91de92ab1c4c8b54953900e44224a6c62f24bd252e3e991169293203c9134943900e43ea49fc62f244124f6023921c926b09649024933805a47ca491c70b22f9247602291668747201c1d1463f8c5a18fa331c62f0cc507fe01681fe840300b410041fd805a07f220dc02f083510660178418883b00bc20e40978052025a08ec03d0239046e01e811a823f00f408f4119807a0462085c02b021502b601d80ac815f00ec057421d807e087210fc03f043d086e01f821a883f00bc20f4203805a080a110c03f044110de02084368873010421c4435808210d2410c80310411996317866491432584450491992c22472431c96b10c523de4b5892291df25ac47b48d3926a234a44dc935113521b649a886c91bb24d447748cd926a237244cc94d113121fe4a6887e914f2334453488992322222498c93f1261247e49f893c922f25544a948f592aa23d248ac955123d232e465891691af232c46b49079196241a479c8cb11e5238646588e09193245446448b1922a22c244ec9151139224e48a889290a3256c42848d192b62342427c959109d22564ac88948edf252c3b7486592921dba431c9430edd1aee49986ba80bb219402e485d90c6017242dc85d00b9214e42d805c801b214c006485190a2003288cc3e30e26200c0b082672231467e382862f233d49be2fe83e502c60e843b6880307461ae43b386b5104a25b4484c961121216aa1cfc807073d0e9e40383a68743201c1d043a5900e0e92412c803104916ae40285aa8c8318b4320525d8092497226dc04909b5496e021925aa3c7010c8f149278c6a249a927c511249d48ee37a923aa3eb01248fa5159808a456204ec0e9013924b6319892ca2c701248b151a184e246828c4c7292311465e3889196a1df2034877515f901a457a8adc80f22b5454e12591528467011c119444d80921132228c04908a1112e024844a88930124224444f8092113a872c04921c920b6405882ca1c7202c8714213806a084a2d8c80d0b6116be40685ae8767203c1d945b3901a16ca051c0310145027e018809e83e318e40f844118c6e1042089c0330225043e019810e8187010c06140c78086031a33bc6350ced449e01991268263011409840c58086031205fc043017d030602180c0814300c405040a580620292088c0330221045601981148caf18cc32b465b8c66196a33ac6350ce919ce31a8672842300d41084215806a085210bc035042d109e01b8426884b00dc212442b806e10aa214c037085110b601b842c875f203c1d743b1901e0ec2881c8012205196631986588cbb18cc32e48199012206268ec8011a3919563788654a45f1bdc91751e1901a4782487c047121d452e01b914a909f213c006526d817e0224935c08b0db122f645e896b129e1f62934ccc7177e0bc45ce5267889a18dc206878ca4cb1b4413e827b0f1a498e29a8537004d498636886cf011a466a24dc40f0936006c29e525f8e1a199226dc4db24bb102c225525b8116030292cc043008e0b92348c63504621a4268ec805100e31125b0cd1d0bfe18145b04d1d969e180c68e52578dd207ec146525586460fb48d75247a48e494e024856ca4a318e43688215056535f63dd87bd1af90e4e1ca8392a497049c9254bcf8e261c345e7520f803e125490752478f8a15b42b7840d089548660aa81e099eb165c90c4ce9a48e33a42e18cf4a49f1c6c926c48909dd492e2ca856c87270e4c03d524982fa06047815045a08a3ec419a9056a48f17642e38d4ea48b2cf40e78caea4871b943cc826707c61c4c4b4c80112d149063cc86e510272004409523f84e2) (ReplayFast.packedGroup 6 0x32ac5f086cf0c6618d40ae86a708f211d40afc4bb18aa176463d415d8c6a32a43198ca7146a28c436386d10c5608d4128815d07be0f8c1718bb682bb19ec36e870d0f761e8418a8803235625c44b7896d1242247c4a390fd0c7e190439a87370806250c1d081f701ba0be40af815d10a222b2a10d41728412b7e319863500da01ac01886a715bd50c60be81811b5d50863bd877328265082571cae31b695086a1081e1285f50543ff542d83720de2a15c6330c6e50a62398428a843504c90c4ae595ca36d40b68db295cb0604571c1751c5d2b7e36786330c6a00dc5718adf15ca130c33d8a671b9a12a47675417a82e054c03381e0a47305b472848b191620be2645c63519521dec36386cf0f0e15ac2748c8b284248e4634542786ae0b8aa12c0eb0a41508e119837aa8431b3c3c385b32429507e2ff8b489a2b181468a541d84aa085290ac81b242e4852a0dce591ca60cd46fc54199daa3b8c2a88e28a82f504c9bb54158c6618d403b80750d4d504e03880ed01ce43eaa08c07103c1503e658882f195950360788526a8171eac40c52c78e0e1ed48c64c418f5e4b1a61dc5f50bc630ea61ccc390bd231028e6c46f23994bbe1cc87d525de0472430c8610b0924161c589050b0d502642e88bb2279116622c84010a8a10e42c38903919a240aa03c6fd2225501623685a0a39b09448e64af78fae18f457b5403880a10a2a00c8d312054d4624984ee8ad3159c2b4878ca2b345649a853ff83ce08429fec0e9225d4fee19187d106f14fe632e825722254ece38182b68fdf1e4c9d947e58fca1fbc3c652bb81de4aea9fbc0e709814fd602280430395474e8e993eea7e7473c1d853f1891a16c29f7d1cf0765474e3c591d2a7db03b490c53eb8e3246ca9c6c25d02a64e329f4c85712e6465a9f3d185103925663178958a7cb051c09851b58e4a46d29f1d3c90e694a0e384862f0cfe4a0a9f0c72521c54f7e47b895ca3a7474c2d953dd888e1f3c2b552358f7a48d29edc22f06f5441e3e39106a36346c436b83b2a7b31a0c3ec51438c6a450a883c80f220d4f5e24690ee92a3254432053d584a60c1a9e9c31b0fa60de29e8c9510fb14f3e190915d06a94f368c686b5073d4f2e3ed93c9922e24ea9e3c859113d4f1621991970bfe25c447384d2a787202c3e69356a7831c1c37085030e694efe33c82ed0e6d4ef63e8878ca3af143c8eb527792e225bc49089170c821f6c0f99276a75f4ebc4b853bb8bb62ec29dcc91912714ede994896ea76b1a0c32089510fb54ece341863e92a324644a8520582aa48124a0c8a712814ec637d84bb0986444c07586a10d3e01ea9d7c91f0e6d4eb63be87fea7571f1c1c8905887771e741dd8812a58f1bf49635265901e49929d4c3fb02614d669ac84248fcf1fc43f3878ca74f008400d812326354e968ae9396a5fb1134224914f25f94e8e08080ff0f194e8604180df225e027c89080bf273f1224394936ea73b007407081b9045602fa9cdc545273303d408544c5898a1b0c25e5397829a043a9cac2dd26dd4e4e330821ca28310a421286fb2281225643d88950232086c0c682bb017d4e4601480d710a519a6334856108994e3e36286d709811cf623c85290e8a1cf436c538d8ff20e629c5c1f908394e263d7865ca70f238444244f18a8a100420c44eb89d613c29c2c041007a40229c1c71f10594e060788528a6ff01bc2d1537d81d6149a9bdc07900ea1672979c07525e54de608c800904354dde0a981e0a6eb11bc227524d8e4a49329b6c15526da4dce03981e0a6e31af436584c0a6df1c0c96a536d82aa168a9b5c67b08354da607c810ea6cf039c90c536586364cca8c0c7d3025e46048d753638fa21c8c1188674a6c31c043d68818a6bf12bc25b86d886fb0904016803d026e47421bac37d0efe0dd29aec13d01ea154408e535b94f617e454d53598b3a143c224535786361e320f5c1eb04290d2e12b802122ba0d2c9aac64b04294d4e270844ea6a30dac3c6534f8c9a10a29a6c7d30add244e4368912a69721ec08e53498dfa1b6414d8656a68f10142125345864e009a7dbcfb710d54d0e3248428a683227411051218106037c060481fa1d6448440f533f8f121dec1bd533d900e4cec49888c312e2207a99dc7630ed64ce68c69337a1fe0e7a88ed263263615ac095911ca66b094c10a53338f8e0dda998c197026a4c8c07b886b10fe046a8eac03723a94cbe041912ea65b08e410f532b8a6615ba994c9170fb544a68948942a64f218c4a7532586c20d744935323810202ba7dbc87f0231142e015802f005a3eda282c50500ae142a990c7d10ced4c7e2318ee0a63b079410f4e8b9da63a2c3308ee691e3224c47845798af215f46414c07a63a301c3d18d66a63b1e543cb8bf8a637498c2b753198f7646ac8ce893ea62f1e2c2b7516988d245a298ac91712dd4c4e0f281fca6230a84109530f8f0e15ba986c3b907862e1a985c429097544b6889927d22d1221e1f08267225a221c1d15309901e0c8c888530782a20452982c27122014bc619192f0a607039c052530181c2031297fc721045e19da97ec7210db14bee06f80a4a5f31c4c41252f783463dba97ac32306f14bce037830ea5e30fac13b83b2a5df486c2c352ed8f6a2082975c23106fd48269048096a4bf0e4492f52e980de043a88bc713222d))) (q (q (ReplayFast.packedGroup 6 0x344252807f2412142226ec4dd09c61b6267dc4770c4214a2477c725105915663dc852d0f2a1f744a788ef0ab133be1e893608b7716ec67d8cef0b9a174466e45bb8b7633ea357cce90bb617242ee8cdc85af139427386d8859b0b3416b86d88527154408d428b85161abc149545d88de19b492e545b8c960d5aa2cc03f28af217445d838688b700fc22d866110ba087e44e821ea8ab113c228807328a7007c061512580e64492a28c233003a02fa100c23703ca0802a27c25d04aa195a895c0f12255513604080aca8970d1c56f42b785620adc074809ea87b1544716491992322492654d149127a0de2653cca70cf632a2998c0cd266150e675d816b1ca150de021805f05d60c3aa19c0cd1bd550763998e62a4534b0470a4d558cfe35526acc77b0f1206f40dc837e9a0f18d49148d59082e341c682c67b1a0948a6341867d1a06105c6ae4ea39d463b3c22e8ee09d4b3a949148e7ca837037c04180bea82700d401882b6a81f18cc31c9334a6e701dc9b9536981ba033c6f5530b86a20de4960c14526d1486e076814d03c145f61fe882ca297053407381e09d571f5c662420d80ea083408a415d8e021dcc0ae88189d4b090c11e8e6e9d4711942308ec89bff37fc0bd816b1bed37fe6ff81671c7539fe3198637085537d606980db1b8d365600d810e9a7f34fc6a04d4d802e017c04f4d3d8686364a699c0830185345e68b8ea104723a4268bc247047a39fa0afc15f1cd1334e70285511be92ffe038806f07312ff61608df297e301dc03c839883f337e40b88e2e82bf05b4726415d82be0f440ae883d1b2a07e441f86330c6a07dc5f8943d107e2ffa5f8c83f17fe07dc319863517e22fd633f8cb297e31a0c0fb41f982be057430583d10d8e1b3c3c386350c6e1c040a98d4d0c4e075c312883d107e36541cc894b00f20964127844d09d207e476d8ee31dce3a747458ed30e66132c69941f982a60e6431b80791a9a1b3c319930b0d8e1b3c31b863502a60e6403c844d09d236540eb8d9322962b7c5fa8bf103f213ec70281711c892fd676e8ec91da23b842a0854d1a7e356227dc4cb0a9a342a0fcc6330c6e10ac2858e0d1daa39ec09e804103f2154471481b91bde133463141f988c6336c5fa8d3d1a1607e427d886097e32ff45f88ecd0a8a38325f8c4cb0a9a2fc25fece050a8a3b1a5f8c63317e2334ca1b8d1682bf05740af862517f9357e0a381bb03ad35360339412986b35340b08c3497fb2ff40af815d07a220f441f8d5e9d271b1c36784f509d21e1c2d98e291c46132c2a68d130b5238426afcdfb1abe382e70581711c95357e6fd86350c661a8c6af8e0f0a8637ec70781871b9a0a9ca078bda9bf7053408a4d5f8c6a1f5c6af8cbf1ac319ec6624d5f8c6632da6acc6330c6a358c671cd590cf6357a5fec15f02ba1b3c31986350e0220f441f86270c4a1a8c7548eab1d5e2ff46b08ea309761504670cce719c619f46704d619d523aac756877b0d8e1b3c3c386330c6e10ac214914709823a94274856b0546132c2a68e930e663462602c11b243616125fec6330c6e1274251842b1d45057e0af8bfd1cb1300e33d8cbe97fb05b471c415f82ba0a040af824925822ff409f8c030fae20fc57282a7054605f46fd8dfd1c1600b43108e0908ca1ccc522917c9807057441f815d17ff20f46b04bfda582057c0ae83d10c6618d46fc883d107e061c6da82a70546506c72b8bfd18062ffc33d8c0497fb18cc31a87d71cce1884731873317fa19f460052c182be05741e892c1107a20fc6b087d7282f4c1c73352c187a2057c0ae883d107e05b46b087d7260e392a315cbdb17c6105c5eb415f83ee05743198635107a20fc351415d87a21b3c31986350e0205743ea840302be4b04a0b941d1cda18ac354847b08f211d47338e631cbe12ec251854119bd18ae0af94170e020f44960941d1cda1dec3c4807504a218ac0af870107a2100c9609417283a39b4a1c941b17c15076a1981daa82f100c0ae86330c6a365e6cb8ca8a583100c31a92c119514c662389434a583057c38083d1282e05743ea8d951cda100c3198d978cfa329a6cac6330c6a097435480770731364e319863928392b960e68ae49917322c6c986831b2d322e33e867f1b29057e0af840302ba18cc31a8ca7195219f491c415f880605743ea86330c6a1c0464586a908f211d4367815e991705743ea86350c661a8c418825104ba4b040ae87d50c6a18cc351867908061dec3c4874f195232c41bb83df263210bc64552c182ba1f5431a863308f64b04354544989c2112aa23c63d1cbd511609a811aa887234c440517d81b245f2a20c5bd18f150fe2a38e0a9a7f18cc31a8d3f0cfa34f2987c77b261d50f665e867d196950ee05984eea87318cc31c8257042950de08484171c0550d631986370851480e3bd8789240550ce6b2941303c201d40a394218ef61e2431a863906f20dec1fb8232a81f39f470783351d5d3596033806903c1358631a86330d4632fc65b8cc50cf607da6adc5cf14390576201815c95bf053c08a48d780ba235c20f4a3588e203ac25a8528946318cc31a8d5b1aca19ec6b047a192da43f41d0462b822203e41bd44038b9e16f48f08c7882bb0f3c1e883b50c6618d43808281195a503c41d8adf194e32a46098cab0cf6508457282a302ba07de91c8e6c82bb) (ReplayFast.packedGroup 6 0x924850810d08de426423d909d0aa211d484b840108f2426c02d805901e6047444088cd086a132c84f410d8242424c12490a1048241d411d908101fe3fec02d805900aa08d4079802100463a5474b838301fa0d2c81487710cd6161c15d87c70fa60dbc354844d212a18ec323864d2132069484b8401023221f444088d110da106ca26849d1eee0b64a3f8f31056a1294108909b021a0394a3b43838242424c12490a1048241d411d9081046a00840118e951d2e3efc9a790970ca608549aa863b070608cc193839508b21f9c3c687d30c9d116615d8121212608ec84080ff1ff6016402a80f31d2a3a5c3be916520520b6c7bb81a31f6e51321cac1212126008412490a101fe3fec02d801b00320044011909d072a426419c841da4c64d321cac54508024d74a21841c8707008c0909093048241d412490a1269e425c7df823b210203fc7fd80590cbe19b484c8509213a0e542a8838308b1142601181212126090483a824921424d3c84b823b210219b484c8401004208d432982150d1a197c7df864f0242424c12490a1048241d40108235042a191c9aa82110476420407f8ffb00b60164079801b0032004474a8e970a96498c21c850911c20ad444290290236063c82681552411194e01181212126090483a824921424d3c84b8fbf0476420407f8ffb065a0c841a891510ee21dd43d4866d21320e5484e85750c9f16840aa817d2099161e0108233064e4ef2284d14d0cd60c9c3c643958802016c02c83952736151431d887711a610721cac55100b601649cd854510e621dc43c88bf11a6241c2c285870faa14221b2c01b225d0a6ea0085848243006c00c80110042008c74a8e97064e048483a8237048642048508365072a19b419c92630f1a1fcc8e692d7053619260ab94788537048483a823721020d9400d802100220064011824321420e54336833924c60a6a20fc4bb0b750e560909075046e42041b28243214203fc7fd805b00b208d40798e951d2e426420f839507221fcc3fe915d213a3efc2a892ef0a8a192484b441fa132048483a823721020d9412190a1064e03fc7fd805b00b208d4079801b0032004401080231d2a3a5c20f815708f61a7c2a59263023a1e344409343119a425c20084390cbe1aa496b9478883f426420f909c8a13016c11a8401086a10e420c865f09ee1aa423c909a883f03cc07f8ffb00b2154408e887d11a221d40909075046e42041b282432142142432490970802107c02d8059273615149c5464980463a5474b8475085219248ae948a8a13048483a823721020d9412190a101fe3fec02c80231d2a3a5c19693cf0f5e0d1c7df939b212e0d0e23a8428824303fc7fd805901e6008c09087d106ca1f4c840823d21421a7c84e83392132154408e887d10ea2344284832d06863efc9cd934f212d142602d82350042085431d864d212e100420e8545083f2b7c7df433988de1132090c327046a008474a8e9729220ce43c682150f4e04848b7829b81fe15ba090ce971d2a0c9c09094910f1a008411a8339042a194c84b863b0f4e428411e908101fe3fec02d805901e645bc84e9493213214240108235042a194c84b863b0c9e084402d80231d2e21f44688541083e128c254909b1e6211ac14d844d247a1122a49c4010aa2047443e88d1083a1514a258fbea92303f4a45cfbf291305c481454878422501c10a464b8ff61682090c64b02411a7e0ab87fd0d3d192e74a8e9706963efc011832d06720e441c78537269e425c325909d0d3f11ec2d0464b81fe3fec02c80f3273621cc43d8509823a13c62a7909e82433a5474b834b1f7e0c9c11a8021042a192c326878d212e14dc814812102a65222090c0ff1ff6016c02c823501e6008c1cc868d0ffa1a7c84e844d0a8a42642a892ee81ff08d474a8e9701fe424c1b18367210208f411b90a1290e41d207fc0ff1d2a3a5c11d82410492420483a90a106e604821a6c019002211c49004121a8b64e8a07fc23501f213c41a6802101fe0d443d782130502008ca4590a1269e425c84987a9065a3efc81481210a1252260b3904c8a1308ec84091cd213208d4a448019002201ec356920901c203bc3968f311eee426c266850889e3522c85084f1046a3a5474b83630fa24204a43823720e9523e073912e89e313c4850948b847a09248408363212513c619680f91f7e016c02c823501e6006c74a8e9729164e8c3d787a909e21aa2a46c0c11eed522e07c80ff0ee20d9c1a8548980b60164079801b09e301cc237847908f611d484c909b213a425c2a2810b10ee234c278849d094a027c7985487820200849d1833926a94b5e18d92d69227101423484248c1311cc2ce40af81a2133c30785a9015e244c30454858f9623baa41c45708690dc61b483710f1952062368448a8ff020c06f809ea8fb10042a98434a8f703e40df8130937f0d841ac878c937726fc4dd807aa8f309741cc54778022006403d5475801e005c03d5469a8d2043a1a2d15d021d0ce61a283390f1951ce22b84cb0a0d51c603780730b4951be3fd8bff243151b623b80ef0a4124964a289250ccd51ae0889469a0a24572a33c7c50f861132a32c7210ce949c61a09270a8c7021404386d8a69f11d49a753ff84964ffaa30c4cd015d517e0d19322886f10043308436a6c3037c89752098062039c03d450988ba)) (q (ReplayFast.packedGroup 6 0x21ca1a6c0d106994a0e0689460886f118421b44f1892e13c2939c62528dd48f611e9392a4031edc93942a181d20a826b6c46f1ad9193e1e6864e8527123c14951fb828a51ea8e8c62328d908de11b93128fdf1b743f751cd87224d924acc70f12b1458e3e892fea2a7094c9884ba18dbe2e824a6c7bb129924fe3dd893e927b093449e4fb781be3eda8a8c08326c1453623494029a67037c699514987f64f82895c7c9270542863d792aea13f11a494744db88d6136a84ec46922c5426e01a9152a1331ca405e82eaa12f17ec95e469d8d3a49f284ac47b0b49424e12c91fa8543094c15083109ff7053c7fd5081884a0834214485388c60374429504d81d60292814c6ff10313feea258344823b154407b811c9f6f020c89089038e5202fa2c2c54d0c263edc48185849f6f153426584349eef01e4039830e90bf00f409c885e9e63084496582129d2f08f431e81e503fd3a563d386569b0b09e416e926a9adb19b42254d538e361d5c36184ee9a8f163c2b649078c26133c28348ff8dee1d5a469d0f50a0d232e36686d709e522fe07781e080230544008810e85631af436682b09167101c212427f83de09fa449c7c50ae922260779218910b0394061487d84b644aa43dc0ef0a5121e638d84890dea1b62439c14724010a6e14d841890db203c95147f58c6e18d43c3877b0ad61fce235844a8fe31fc45b18b510be62dba3f8c7f11a3e17ec6b947f18c0217dc69347e9829a075a3b0d45f01ee3eda174c07326fd0b8617486cd05c11aee3b187610d751f9e317870510b119ae34693628cd31dd440c46538df2502a327d15b0f5a193636288188c97203425b91e128c5043608684ba8c0f08240f84589a556130225ec4bd09821beca0141b7836e22244b94587829a043c07e85b289e314e42d943a187720e8207fc5bd01fd11666a385db1b09108e3df857b25050d2e3c593ee868f1e449f342938132080e139808c84033e2486e84cd21b50436381912f098903fe2e485c31aa503ee27591691226453c39084ee81274d0446f405980b23fec07c948a80b3024c03a80791d2a3a5c07d854b00b204cc09b81391f7e424c84e810d0b41016607d809300f2152c03a8201213a16843f18293212603ec2a5809300f201d4100909d0b421f54038805901e6006c74a8e9701fe094412b87f1210241d48ae81e51f7e40a419a8389116621ec44a811903463dda07fc0fb0a96024c03c8023214203fc110824b20ea080c31d863d0852425a101c0fb0a96080484e8293214203fc049802300f20884125834b00ae40a483a844d0cbe424c03a85a10faa01c402c801b1d2a3a5c344892b111e0d1c8ae8fbf066a080c0b78281225e3cc21a5d0290046024c03c80fb0a9603fc8508201213a01d41a5846508c2426c9ac90968697427c0d38093004601e407d854b01fe08841259075005a0d2a07fc0fb01fe42621a3c0fb0a96024c03c8075040242742d081170eea1ddc3d4811502050a4e07d854b012601e403a82010c964272110c44928ca1132100c4f101f5048631381e081f703ec211904d0c4e024c08fc075282103ee84d80fb02663efc09b909308464134100902901e6048408f420181260974850825520ea093c84080790046220c4498221212e18f4100832d1bf508866fd842508520d1c106c6fb0cad03ee01e809300e20164079801b004652247df80fb01fa40a414982210b12116408d888110f647449c8802d1e6244bc106907488b3024c038801b031a068ca464221a052024c03880f300363a5474b80d701a23cc47bb93a1225e51fc0c6909f0e06046c44288cb044242048a4826d08b2030a110c0f31d2e03447bb80d71e623a549d0818d023622144658883113a427c814822108b3131c2c34221812601c400d912f00f201640118d33057609b4110895b0cbe095c22584588b1340a426380f30242046c44288cb213e161e30785a90c0d14260f2821a8a0b4d7c04f4459a13219848504011803200440a8847700f5108e0b69028812740a4049816d20990d2e01e834a872b11b403d434d81025182149c45308ca115c85090991d2a3a5c22e8463212e0d3484e4093a91600640a6809324120a4c798434da68619a43c6429382ea40a2049c0732916053404981e0821b1fa43fa915c8127024c312909c8127114c049909b291603e47fd9029021a42642349097024213c407c8ffb027203cc08d8885120e427c30985410b0904860d3909e821b522c07c8ffb0272024c84d80f30aa24d2c086909708ea428407c8ffb0aa210bc09c857708a601cc01e902901fa016400d88e911fe4e44798809f213e15b42d7849d0846132c30985a90a0a16243418d6c821b03e47fd85510272114c03980f30036100409088bf10f6043421a4121880200bc07c8ffb0aa204e401e805901e63a5474b8853272203447988f772742427c0c684cb05264e1ca414093a916053407c8ffb007a016400c8011024203bc1a6909d00f6425c09c845308d600bc84c855108020e5446788530a82024a1cad48b01f23fec079934a8127006c20c849d013e024c7984383831a075a090c47702410dbe3a286ac8697016407991d11102046215cc1871e610abe15786c50571043614984c7099a0432090c15501de51da086c18d291903fe2a9909e80b704749c3843880b303fc7fd81212126) (ReplayFast.packedGroup 6 0x548e3888605103952e631794b88ccf1c343334b5b8bea2d6aa90d51d1215547e2ed8caeaa3b1ee42bd852d11f6245c2aa929522cd546e36e8930aa3303840605517849a0c2a9a2c32526895006a4b9400aa2b0cec3c64355806a00cc1aa533b8e2211fc99e511f8f5a4d5a427c7cb10590c660a2933a862f0fdc88f41fd86320c5c427888d03f9544e3018d6aaa231c6c28887568edf200c3b7541f8e264632493c7d1124d345668a8603283d345668a8b5aa79b1a0c3f7927f8a821f6238ec80d0e3a44ea900d19d0ccd1dbe358876f128e47b44b793cc8d631adc3584d218cfa480493f894c96932d24a8886050bfa3482a88cd870bf634aa5a4cb7316ca17e45a4550f80fe032c04b550d8ade15b429a844aa92334cc0e14307849a0c1a443c159110d51b6a4883b287eb0fd4a36534b8a224d2a7c4c0ab0c023e22a85c6f50a22524aa84c511091212faa83c3fb21c54c161e793049ff70d3c7fd8354aa0b51c490c550382aa077aa56d09508f652b22acc11707021562339c71f0ce54b56380815d25a95406239842ca9ff1f2c8be54fd8f561be432e5497806e00d432e5401a802525aa7dc3fb225545f6393917ca9f30fec09781c8a4eb2fc493a45578a5a155aa7bc1e7056553d63ec85410c7d53ce317870f090624c2a78c12d0a6e040aa77c68b26c54b6e31792daa9db518c05154998982526426154eb8d9e1e328e9c3ed23a553a62878628a92309c41ee4321a9220e9218fc31f0641539e3908672a69313c4977532b8e6643128d2c58f0f8a4caa171c11704320dfa0f4c01d064a469411581e90d96124c171422d845a4d223d4c7c70f520e443ff51018766440418e83dc883718f420d53ad8eea4eb2a72c10913e1538e33c8413222550de2879436a9c30c749a654df8e2a24c229fc7d90a7e1fbaa6ec047009219daa6dc6d70565536610d889b91362202a6bc079046553560f38232a9a71c1433f87b70cc9534637d9112a99f19fc3db87daa99b1bec32c546186465182a65c16328f5529631794a4a993457408954c7864a4692a62c4930b61530e24991c2a8871e7c370944322f153061fb92eaa97f1ba431f54bd825e070aa5dc5330f1952e63878858a96f00942109360a2cf1e548b353c78f2a4f1aa5ac709295552ce21484c4a96308c41bb54af8fa208c41bd51678f72459a4a0c9410e7152b603a86ac86c30d847fd54ab89f21cd2a54c7090d061b7420b84f90fde4ee69dc8734a94f05845b754a58f7e251a961c8ab123e0b1439b82192585528e10c838106ed528638f87c90ce9527e3928daaa93b201c4858911128e47b435b83a69f8f11cc2124fc59f8e3f126d5c4891b5512f6262846909790abe01a8031055d526e39383f921c5525e9c494970cad155e3dc8556a933146c214549788ea1092a4ac50f2927122426054918ed624c2a46cbff22710a3e04a86ef051d3fb68279011034e3fb2a45c2c728f6469c45454898dde24c2856c4a70a193f1e2a1854721593f167e285411f8d520e138831d07960ec294fc3cb253d51ee29785fb28df120c2d551c78e12471a6d5c50f09dd36962d785b10f161b5c1d84d9f9b56367c33e8da49b4f1a0c6d3546d87661b3436b882d0efa16caa30c3ef07661b348d944b9896212e436c53b58dba4ed2a26d463013d214e4348852a3830f3c8e0544b8dba1a0c3f79443a7721cdaa1bc489238503a607480a4a8231af436584baa79f1bfc8eb464d8c9a0ec29e5d3cb02fa4f3aa05c70b0e6d500e3e18674a803082c01350f987d643e29fcc05d11e6141a9f7c07300ee075a9e7d3cb02e240429e5cf9102da3e929e3c7b90af61f729e2c67903e6195a9dfc15102214ef60248445004d4ece36585b2a76301cc92352858d9a1b4436b9284a75f052c09853a78d4a4e6e07681d6a5d71f449754d9d8cfe36729c9c0f1062114f6207853c92bf257c36b85b09aff363c69b85f31afd0b8e17191e305d54e4600f80c086530ca41d9538ba7f21aac88953838f6e1c1433f866524fe1f6a87bc65721ee19729bfc6fd053e195c32e847522e94d9617580e30621108e3ca8422a6c319749fc8210a6bb24a433353598f6a1ef46a053558dea1c6c244924f09d245448a684bea3871ca48e1534d84ee0fc41d9534b89121bd492791510981052611892ef06fe0ddc011814902614d2639182e3277e19d29a1c6790e6d456e13b915aa68302cc275533b81f204c28d2c275045607c2190c78b064246942d953358b5e16c429d8499004d4c4e11781f0a6231c0c2614aa38c6a2a8c8cd52ff8d064edc9634c338e0e1b749638683275d231e61981611a95208613192568ecb17f40b1882310421ad43598765118d4bbe0ee936325af11bc22451458dee124c8a241b78e26181405581b710494b3e38193b3266a0ad2965c6e70dba339295ec2f104c64f1c1474967a7961cda15bc01d04de0ada453c3c504c60bc48819257114e259a8c2d18523190eee1dd91eb25bd4ace18a83b9256535563418d54924b18bc492490582862412957c7a72761116e40792ce8537117c14d423d847a116a955c063286d499e319934898770124933490788c6241a3b0c1a30ec102be04080ae868f1ed41a345598af6156261ccc3b18714a8e03493a6a51f1c449e2512d8df644b2358c6b1267543ee35f90fa823b04e408e4873808a)))) (q (q (q (ReplayFast.packedGroup 6 0xeae4278c1922be33246d2895f298a0eac8dc8b4a9a331e948834b5f808a01242ba4b4b96be180c2ff8b4a96bf2d7c3028d18ab1b143c262505f8e06475a427cc1907de56344274d758c26417a427c84f2b9e574459c86012ada35d2ae8c5ef0bce2d7aae7d3e118dd563660c83f50efe1e2cac641b787ce06da510ca1d144201eaae6c09f014a1bdca31439580920e52ae5c27d2331565e3808818916f091445b43a1862a0e82953c3bd254d2ffe5ff9376904b0ee43b246b9840e565a35ac7130eb11ace0c88f7c874f17d429886b30d720e9c4b686b5104951be298946e92831b8438582f112820a3aae4c46b0899571e3de8603104945ee3df917aa9d72034a7585b2ab8b14b43de876e8f5f08bc99045398a7214ec36187aeab87125405c84f2aa3718b4a8d55ad81c60c3a99bc2672b5925a631a86330d511d664b487590ebe4cda3acd18d0eb225a2ae0c6df102519de33b867508164b5a12bc257042556fea31809ca2f71c3c8bd52b9902e4ae439b54bb901a52eaadec72d1095239633388e509b150ee3d6803500660d4a289c513287556ee65285e118e9484e90b92129ff71eb47fd55978416565a3d7c499091a1ebaacbd09b0cee565c33a50bf8c2e42faabbc4892aed56e6341867d19791db6403876ca7a347ac920476d8bf61db24a9c62d27a224dc5aa476d82c6120cad388c3121a254c3b685aa96ab1c245aa53d1900e4f42adbc6bd09d156d637a851d091a12eaad9c5cd199d4a1e3dc9286ab63038c16883069a4f17bc6934919a4da246433e893eaa6f1c4ca9b54ab8bba313a5aac68329552d4ead88b550bea2d4aad8c5fd0c0634eaacdd437176155a6ab48c84ab1f15fca99544ba8965502a7ac6e50f6a19f48f2897112de248448b94f48883110427447adab1e1eb4ab887ad0eea443cab4558f8f5a32143d6958f0bba566c62753158f6a550498a93d8ab5f17c496e55ad87c20e8a673c5db0bba339aad5c4472a9a4a6c8b1812d09212d362fc8b4cab531b5c27282ea85c70b8c2ad55a784ce537aad2c71910595276a4e85aa875b09c41e583acab4725c496e55a18eea1dc42ba559f8a2e530aacec11704324d769ae855a96fb19ec5be48238e0e208aacdc775221d528e33d90d0a56f1c8411784ef09d202e495b478f92c6245c4b289290f6e1e3c3bb87710cca528c3ed55998b9a54caacbc46f04ae1ab2a58c7770ee252c2acac5d718ad25363db92811299562638885f91039512e4b8896f1242245cac44d638dba1a0c6b153b78f6a4edcaa04bc38e121c2c5e14d638e6e512c49d8541122e4f626aecca10d06326a6aacd571ac619f46ae4ce39aaa338aac9cc8118fa1a0c6415591aae2563e64285c918f155c62ed9570ab1b16cc365882c9b4319fc33d8da0ab1714fcaa055898f6a4f32ac3c72509d15616274958388da1132ac0c4932ac155fe2f487bd239555f63e387feaaf71ed440e4317817a0c5aabcc1f323154de63ab86f3108d22668b3931524691f063e0882c90ff21fc44c937880ff01fc056487790ee042a2b0c56109d552de244851109754a9613b92a48ecb0f943b2511f9012447a20dc46108350ca637d94b684f709ec194490781a2241a057c1ab015d4a8e03092a28ccf1eec33355098dea542296ac80925a9516636891b8a2f31e7c8bc5313864a4c4a971c6e925c549de31293eca4931e4c93b4947805a516235bd2491f62061c79346738f9219ca1d2c90b1222251c8f686b7074955de28884e8aaeb170c2ec8c52aae7170c6b855718b86328aab7c8331072331aab6c839192155ae2e68c5eaad3176c2ec8c5eaacf1be4a4b55658d161962ab1c06f0a41558605e9122a7931a0c9ec93c92abd4f8e382867f27c5557e38484ff0e694f8e9f191dea64f18b499393d8aabb32ec3418cc8a38f1b848e3554d8f9e5532aadcc670bc631a2aacc405084d1ae687e91a70d71555e27f8738aaab1c1c39a513b901a18d4391913a99a333448788cda980b04e460255538a02134aa71c73529c612aa1d0c16107411ae635c85aaa7b31e4c9ec4cd789fe140c66b55479012551a937c49509dd1d9693790ff0ec923163018d708d6747b44ba88c510ae14c42fa88250d6616aaaa8c67f12b1553e1cd83d2aa9b111c2ba554b8bfe3222210c6fb2346009c21084baaa930f0c13182f1051d500637887af8f5e5002aa3c72925a94f363ca93ccaa8b1e5420b87eeaa5b1ebca9655438882104294ac47f0e6a4a54269535da6ba23f2116c27504594f4613395248fdf1a0c9e887eea913201c132847f291149b63ca926caa831ed48e555338b8654ca292c525246949963d683cd24c954fe3839234a6ab14449aa4321877a09943718320aa7b0f7c963553ba1fe4b1a451c8a324ad539e3e894e6aa73498c2b85533aa663262a9bc3e7231954d61e7832304e20ec2a99c5d927e231523d0c71102b20f9430287a1104954c638b87d12a3954b62bd852d0f2a23d448b952d0a9154be18a87b526730f8c3898267267154b6a719166a52f0f948858603252d54ae2999308aa5305641f287a1231914fe34186dd0f6a1e544b8896f0a7e248448b95278c820cbc3ed453f8d0618b43da88030f2a25c44b78921122e14fc4a3484f909e1b2c87755258e2a11fc42c54df8906537a3eec22b06ed160e3768346870b1e542c183850fb9) (ReplayFast.packedGroup 6 0x4c7c23384651db54c7e98f8ee6a2c3054c8b054099caa19847364e759d8e18f473a5383a3c216ea99fc259272548e61a08adea407105473651f1837a2362201c77b0f0e06ec2b74357a6ee07840a381db00ea5082109c357042620fc2018cb0a26316f465249d3a45e274a874cdb51cae0a1c7294ecf9c22374c0cb8e2e9d4309441194e859c6638dc1438db29cdf24544b191029b47093448742e585ca0ffa6cec07300e225a26b1c5c9194934d636386bf0c4e1d5a698cc871977170c652474f8ef61dcc3a787fe99530acc1ec4947896a109a47bc6350c6e158c22648b99cde18f47424597828e075a229c77b0f1218d431c8379127a4cfa20ad4471ca50d9638287091a69085e1f583d28427085c1c08cc90c6618d431c845306ca0e441c686a3108a33340ae82131cfa05745cf863519861edc3198cbb0f261c1436e84530d8e1b449c1896704320bb41788287178237348a882e486cb332410b836502ba0d5a1b2cbed1b26114c3198cbb0c6a2e7c0fd8e7d0ff21a8a12bc1bb03bd085e10b86330c720d5c0ae82570c6a1a8c41e94150cf2332436786bf1976330c65886dd0e0a10541b2891512761cd427a8503097631821b2cc8702ba2e7c3198cbb0d7e1dcc367878925c645e45f68c6106a612ec261810f01d60d9220ac633082a085a2c0c633082b18dc1a143578d9e1e1c64385b32ae1085e664821706ae18d420a88b90b2e36747578e7d1dce32a47508c87028609046ce86dd0f3e15046618b9f199a18fc3db82f703f6160448d894711ee467a654c2ed0c6a332420a85971986333438287b71ac6321a45cc41510960d5c66486c70d9e18cc31286211172368c2778ecf195234c47708ee9099e37ca767c6c70d9e13bc31a8d9d1dc23ba46f984cf18e922e631a941d0b2e367491c45978c6632ea20accc90b2e1dec3b987d50ffe20f420a84538c6618d465d867b198510561ab8cc908a637cc20a8e6d02aa22e47508ecf20972f041788b9e9d9f1b1c36890e905cd22e63bd8789061203b48f8831107ee089c1bb441580763abc10b8e7d048200b4066813f0c66105465d44539d5e085c73e8241005a0d5c3198da31d42412c736813f01b232ec52c8415990e22e42298415286a3b3a825c15501c21dec3c481df1b5306f4a164da39d220c226cec6830cf636a2654c6330c6a32a22cbc597108932a66ce8da28b2f1dec36786bf0ee61ffc42485970c4250d425d8ccf18c2175c6434bfd8cf6510a1abc15d0ef61dccaae835694631b3c3c386858b661aba1abc15d1089085e3bd87890c6618e4342821506ae085c03c837b02ba2ff407c812d025221143bd87890ee61e0431a8c3b0d8e1b3c3c387ff109218842d984e9286a1fc45184bfd8c7218cc342821702ba1dec3c4803524061e1c3b9919b17fa0264a7586ae97fb00d490186390c661a1410b815d0ef61e241ab837b06ee085403a9261037e04c4422877b0ee61ffc2c788488d0b00d490187890c6618e43b98bfd06a21a141299153042632a407c926101c63a441874ca98ef61b443c486bf0c6a18e46544e918ef61e2416982d106ed1a163c4877317fa0d44a3686d10c661afc342814d1d22426c125890f056a50c489846858f121dcc5fe8351065a33243bd863325824cfc84d815d0d0a5024a1a84730ffe2112342c633209632ec3429438a81318cc31a8cbb1986296452a8c870cf63abc7508e6d1d9e04fc06c8415281156ee3bd87870c4a15aaa9cc6330c720a7c1298212a8631b1c36883f7284206e41734e918ef61e241bb837b028e06ec36386d107fe0b9407081d697fb0d24a36877b0f1218cc31c95bb108a0574109909b04a60ddc1bd8e9107ee06fca9c8ea117fa2f02748c07500e2075c1ff8e9103f24544a1855bb869251b401a877b0f1218cc31c87730ffe57740ae883d0426426c12983772b760deaa0ece6d283a395aaddc07500c601e43678787286a1674097812d07fe466c2d98a311d2202ecadd8b48abbb1dec3b9955d8ffe1b3c3c386bf109218842cb955c94633ba47068ecd0a8e28c2a36c77b0d9e1e1c31986bf0c721dcca3683cb079a084c03c884510921ffc310955d8b6650d425d86aeaa735574666546d8f121b441d84ca999524cfa984c62524314a0636786330d7e18dc2389255898210aa332c7b70f2619f494086649d231b1c368822705c92ff65fe8e90a38b51c48d8c4770a4d053e8dd91b12bae516492a83ed238a093c3e98323241a51b4117814f24c60e643d69308a8db49541f691c5049e0c8ca3651fd88ee47f2994d5c10d064ca44b14667a3ca4674333414f87da47140a781572bae495412787d30646483409783b328da53c413e95389a9f175407f85cf1a9d54e63e9822f277a54e28d8d5dd07da0c8c98291b12b2157761f683232362577441e95e5abc6510463d55e38b9e170c64c55e18bc6577e5da82f11721577687983ed025e4eac1ee546da69a09ec11943afa8da0ebaaedc025045e112aaecc6fd0d1a3a52aebc3ed064646c4aeaca2b143b170c50e5111a68a4442ae9c7710eea2d7a870c50f09d5423686b908d105e198435590e0aba31f2c2998b5eab9f0194030859ca3b31c6c024804309124762abdc7112af5558638f87c929b94cd603080650b414b56236847709d1441e8e195c92ac12d2e39182310cee4b52427c4f12669)) (q (ReplayFast.packedGroup 6 0x35aa213c55110c10d0e06d943283f31b1c36784e91a6506ee3bd87890c6a18e411982db06f101f6773943d1db1002e6b581f90a1a01f4070877b0f12002c312847526ee36a2005c38301c2075c0dd80e10ef61b3c3c38635031a16cc0de81b90ade45a421393770c16189c98f86bf0ee620640058e5f0ef61e1c2b78403068605dc759434386863a4c712400b9cbe1dec3c3856f1c9639147088e4d1c8e100c09c8c0500161612213c7890ef60de21cbce4b084e39420ddc38301c21dec36381d703c206f4313882d072e06ec69a84fbaaba3562213c7d71c710e5e368878901c20e0c0eb81bd076607843128043006e1dec3b987ff107a0f5c1cb834100f6336494041bb8d9e18cc35f8637108a05748a8925480fb35ac03e81f90a1a06ec213838303c239fc6e786c70c66189c3128deb1bda37bc6d58543229a379cadd84fa837737cca158ded08ce06ec6f08427285637b40a6877b0d9e1e1c31986bf0c6e50d4215914d021e4b042c384711bce006c0798dd10ae2374c6f584c10aa244bc0d2861902ba3014201c5db2ae506ee0a6942b0d9e1e1c3198637084e07840eb86270b66100c0dd842b229a37ac8708def1ba6379c72f85a90996344a213c6330c6e01cc213450d8b0235aa1a1c0f7180907e603e8d6b0c6618dc6eb8343263239b469e8e53048600b402180371cc611940fc942b1cce37e472b941d1b260374286889110be385407c919b010643a41b18e551b8608da286c0dd11da50ac73386190a1a1274253947f1b6937e60fc8e63008600dc31c86371bf2035c6da8083004e03e422981f9008618dc31c80371cc637e406b8db50106009c07c8e152856399caae80e30ef61e1c31a825922ae11a473094090ae215446474df99a7a55740fc8e55007e39b473184651ca6090c0168df910ba227472a8e6d048618cc8a69409263937e6a158e67027248a26c9ce591cda1dec3b985770fae1ffc6c94d3d9cda34f472c93190ef618cc31c87732856399c3ff87d71b26454ca9c8db51cb605cc7174d938d8e1afca0e8757198934f66c98d3d067e35c672d81891bf1097612e9156884f109c36786bf01de4fda66cc6390c6e010c0418cd89a17138484e4cd9804e33563c387890372040a645cc8b19592b8e0a381d892673b842668ed891d3131c2f68b4891a7131c2f6921490e303bc0eb4257828e095a283c6330c6a1d4c8f9434d81ce1fa2083c0e702aa075a03ecd6b0d9e1e1c03e8e2f15c6251c73185b3020e12742838e61069a39a2283c0a70d8e1b3c31a8506820f251c73180a70d8e1b3c3198637084e01cc23480a509da39840ae810680fb35ac03e8ecc90d301840f04107899a041a03ec0a71ad61b1c3678635128e01f4283c4ef213911d60ec838380ee50d2083c10719b2172466a41078b8e1774692407d9ad6251c701847500fa50ac0838383093a35c21c1c7870ef615ac3c4877329d61b3c36380a709da0e0c7688ed31d5a43d44834383869a3b6c2a685a91a250d360d580d1069a21c4479860f28e5041e3c3877b0ad61e243b994eb0d9e1b1c05384ed1c9639142a68d130b86342a03ecd6b08ea251c70180e7007618cc31b8e0b08e60554213849d11a639147238df701a2183c22b81890a0e38ec47688e911e62244434807d07064a0a03ec02b00fa001c897809d05020a9c71b8e33047e24cc083805c91a706ac0b88e091c0a0344307845711a60d32705c7890ee61dec3c394eb0ad6382c36786c7014e13b47068e451c8e37dc2a184fa9c1b1b3c36380a709da05c42d48e050a9a344a23ace4d08ea05c470644759c9a05dc75b8ed5128e3b7422b80d10ef61e1c70186330c6e50ac2b58ee30c323ab443888f30a0e127421384751d553ab6068932328be063418c8e929d573ba476e8ee301ce1dec36386bf0ee6029404f82a300363a7c3ab92710e661ffc7558eac9c07251c31a84c7213a380a4a3c6330c6e11c44a34ecda50250d2444c62311113b2690892149c07380c76e84cd1da9397ea0c8e5f0a9a153c7114e5f9da6154c7134e43a86a01dc0874e03899e13447684d718c6e35ac319842a9ad735ac6b88e4302da189c72f4d719ae2397c0b68e429ae31afc36784bb2272380c2c393970d5e390c00d815d014635c2763c77b0f0e011402485709c43010c9644c8b8c6618d46454de581f2466a6e1c32d224d36566ca912e9ad7390c6b58d7182ea370a6b5cecd1c8616a436787870b6644e470180330ef61afc31a86390c6e3794021808322a251fc013815d097603e47108ec71ad615d423594489ad735ac2ea8d709bcb390c89c8e030ef61b1c36787871bca3b2426384ef09e603acab8854b258238848a5856f266205440ec8e5e9d9344e470192c11c863b346f281ab0b521b3c3c385b30ef618d431b8e211d8e452c5b28b590c1e15bc2ba8ec908ee112a8a5d1391c06452c0e155c9829a22faab8c6350c6e5722aaec24d05a2243a090c153024144e60b88e429d97038489c4ec78a9618d431b854f0aa63b2cac18ec6a81f1e243b9953906a2503a75dc08301393abe11d821a9cfb3abc73e83311d75529e51c92e31381358633e8d60a87350e40c781911ba1465639b91952b8151b63c4934ca88f01d40eb544381c21fa2a1cce150346375aa18c159294d50b670c8e2d0cc2388a825d04b19915026a048e60a63f) (ReplayFast.packedGroup 6 0x38946f58e9b1db63b7427d81f98686391a069c0931b6a034c6e281f90672371c06880dd1b5a36f427d841a8673188c19c441b81a637140fc860b012636d402b86250016104c36786bf024612fc6e58db10ef61e1c6e4856f1b660d0e2a7800b0c6603dc0d38c0516ba105c5a04339a61e55c20fcc1f901a637140498db50ef61e1c31a8637083615bc19c846d08960d0c6d680cf24ee36f21a1c049012636d431c863719aa02e405e802700d60d0a20dc77b0d8e1b3c3c487810c6a18dc3b9957108a230ec27791c300f20d0e4878d588673024c6da814d019207820fcc0d31b8a024c6da80c90ef61e1c0fc825baa0615ba0fcc77b0f121e0431a8773237e30ea0b2c82d29d6234c10940d39b6207e400584011b62034c6e38db301ee372c26581a70235034e0498db5001610042178db10ef61e1c3c487731b6603dc069811b098e372c2ba94eb0016104c36786bf098647442d48dc90a8234ea069cdb3034e372a049c0570016034c0668581012637d46d685072aba37346dc81231b8a100433081651b6236cc07b818f04b610e49c3944484b7048c6e281f98aa6372a0b2c09301a616040668dad2aba36e46fa85071b9a048c6e286610086002c3bd87870da21e2431986351b660594019814503f236fc1d88c17073a37040df91fb0ad6372c8fe819504a62dd431e8db683f3024c0698581019a36b4aae8db91bea141c6e681231b8a198400586330c6a54e46db863d1965059606980931b66059c6d740938b02024c1a18ebb0106106c06d80930b02002c31c863322a639e40b2863d1dc20d0caae80430062020c8cd80c90ef61e1c3c4810306fe096c018877b0f0e18d431b82d303f20ce489b81510add106e018843482cb036c31c85810c66454c0498e790686557474481e5008600c4041919b01e63aec0b2888d0836389421ac50d1bfd106e0298055019222520b2c1e500aa07fc14093fc812718e42c0863322a60334005877b0c6a1dcc28380931be6376431e84351bce1d3c0b28ded0b0e24f46f0857106c6374c3ff8ddf0836064c3eb8d2f16ee10cc0978d7a8ae337846f68de7039a1dec3c386331ba215c42a8819903822d722c3c0cd0126059421a8de7001616042838df30c7218cc8a98dd90c7a015c02a80c91bb6198420d85870d1224ac3aa888f267e0a0474b458784b21b1c36887d50eaa4cfc187815d05d60fe4422441b9bda37cc3bd86330c6a1dcc3ff8ddf0fae36620b2c0cd012610d46f3800b0b02141c6f986390c66454c6ec863d0062032431a84770836161c6ed866115e2059220dc4770e9e002c0668093086a379c20085810a0e37cc31c863322a6376431e803100ae032431a8045029601ec1268ddb0cc234b444088d508361274a1285231072237c6f782130bfe10e2440c1e500aa087a3a7c093086a1b1c36784f28b0f011c0b2411b80a6015c08d44358016160428380cd012637cc31c863322a6376431e80c92ae211ac17f8def0092002c31990f1086a23dc6e98ded0b5215046a4443580620fa63bd87870ade059684984528247138417f4093808600c4041919b0b02557428386390c66454c02580c90f120fa404991e301860aec4a4812305fe04a4079800b0d9e1e1c31a8e111c2e3864711942d03ca100491e8c170b66059444b42ff8c6a18dc3f941238b02020c1f480310a0e048a049c3e90062020c2c085070126048e7168e510a1a059c70740938c72160431991530a0e020c0218031233603cc1f484c709c210d40648123032a024a091d55d00161dec36386d10f1218d471a8e331c22391421b81e51102198446f882d076638fc60b889d04260f8c91e40938c72160431991530a0e020c0218031233603cc1f484c709c210d43c487730ef61e1ca75955d00aa032400584130d8e1d3c440882d0b0e084c05f82bb024622e473a84370cc2024a091c4e1008600c4041919b0ef61e1c3198b670bea178c5ae8b710ad6048c28791fd05fe4bea440c1bf05a602fa3a7c00b0c6618d470b942d0c7a16a46c445878106010c018919b039a04a40e24165801600bc319863503ca18f442881651b1110d63c487730ef61e1ca7585812aba012c064800b005e1b4431986351d1a39ec7268e291daa3ba40f28435080218f4330843716ea362446d81bf10a20ecc0b28c488a0f11e42834435831a064c05f82d31d850fa61f4818f033639321f4c083008600c48cd80c907d2030c26384e10b0d046e21a811a8b0f03cc029811900ae2204466816d00163934a3e8e4487d318e42c0863322a6020c02180312336557402a82bb0b0e220c1f4889d1c6a1424719458781e6014c08c43e98b020b4c15d8083013a557431c863322a6015444188c9113a161c1f48e730a123a0a2c3ce810a1239c21f4c39d07d11616a6c8118886b220446684348b0303640b68e36801735aca15800a88eb18cc31c8d1722a63a92005cd6b2632002a1c1c6330c6a25a43a786a6801735ac31986370d7e002c367925480170e0c005816d02fa37da1cbc6330c6a1a0c33f8af087070e0c08a839700160d040b684748a1b01146f243978b0214346b589470d8e1e2431986bf0c721dcc1cb875722a616141a74397801605b4005877b0a1a1dcc3ff8d6b128e394472383970306331471d87331c6e161604e801b1c8516061c1811488eb060c71d43838706))) (q (q (ReplayFast.packedGroup 6 0x3c2484d86fb25f5059631e8121a00a11a4aac40b580763d8401f8ff9270a38ac714812100e6076416c82dd016a059436c41d980763d8409080e52016038c0388073007e3fe49c28e2b1c52079416b95db046619bc0ec41e580763d8409080e301ca402c038803f1ff24e1436681ed04660766336900f0eae0474522412180763d8401f8ff9270a00e47158e29024206ec27084e705ae402c88481ed03b207943368447201e07e408e821d043e27944bb8ab900f61ef44aa8a0b07da4fec0a981c4843f00fc7fc93851c5600ec7b08e29024206ec16b81ed03f20794221866d03b2139c88484e10eae087c80181bd2b623fa47f9829702d23c2210fc03f1ff24e14338803b1ec2022401c83df043e3e34ad88297052a3c240c29000843f00cc8ab934506f108769c2803b1ec238ac01f8ff9024206ec71484e72212452452c411d823a1ccc7fe41f9807e3fe411481e5a70a00fc7fc81211c5600ec7b081bb1c520b5c0f684e72212138480580410466093412891491ffa1d5c80787331606199c58641d980f210f411941bb8186007c00e808901164554a6b844a824300ec7b0803f1ff24e147158e2905b20b4416e8d8505ae3ff436c80c128ba403c09081bb0eae4d8c26d41bba70a102c23e8a8f02ca06ec97790e483830cac9a641bb807600fc020843f29fe2c0c586870f11c90596a2e936324b9048601d8f61007e3fe49c28003009a38ac714872d0e66402c23584e10a46149c24e860b0c42403409082d905ba1b648a784ad0a9640142a0829a8243138407f80c30cde123c04486d8823b1cb401f8ff900763d84168824d2b59046e235811989c2148a07fc0e508d61384a29844a81ef2f0406ac3e51751034e98387ad06890156404880f07ad014e19a8fce801b003486784cd2191003626884cf218d002602a80d30126003470a8009006203249bb81e103b6486403b8075029a50541c18cd90ea2014a02ac00d0012002c20986cf0d7e01540698093001a38540649219001a38b406980931c2a0324005877b0ee6389c98785412ae204843ff8e111a7e57240b88cd281a7024c0068e150012002c20986cf0d7e189c02ace2501a2374425d947e801b003402a862701920d5c00640a98d9e1e1c2d980819a9e03fc22c40578fae241202ac00d0012002c20986cf0f0e1afc25d930302ba1a12029d3691bba034474d400d8012024c3c387890c6618e471780f701a6024c71780f701aa0024029805700aa032400587870f12003400c801b0206027c897849d0152395c0678dd70246398420080811ca6046423c811b1caa079412e811d112a0aec4678d330832143cacc411d8126002406a8e2f01ee00343c387890206032400d912f0152395c0678dd70102394c00c8119023639540f281231cc20a0402980551cb23abc44a889d111a220c11b811d065a505a08cc0930016104c9018118823711e4128915703750206153808082331e1c36785b30c66176c2e48d488153006c717809d010305dc72d400d812638bc0048031019218cc31c805b1bae033c0408e5722a6141c72980a9001a0124ab8846b07d102a631c863322a6002c2098507240638bc02d943900621b1c31a8637008e368c49e802725e2070459083c102c2396c5b382a30c964132006c00b012639842008e6d009601540178e5528120794006885111c2225c21b80a904390356004809300a60154064800b082618cc31c8e2f01ee035408d805b1bae50e40678e5722a6141c729920302ca05743aa830906220aec1268e550232226c28441659c5e50e431981c316f1046e00480c90d9e1e1c00d912f02ba16ccac840d5812638bc07b80090f0e1e24319863901a7398c06880dd1bae395c041805b22a2454c081828101a6024c729955d1caa0794029805501920cb411b88951119034e56f845280b700c431c86371c41002606980d503f20ce420a930f2ae2002474c8e1b01aa3a742a8800b0802032c6ee80931cae03243bd86c70f0e1e243b9805b029a38dc0ec80f7031a06f408d81651d3d016e06a8dfd02de38da004c45303f2034c065809301920024aae93771bad002622984150a0e0ce4987957103f2024c029805700aa0324005834304b2399c72a94091cc210042a8843900b6237c004821e84b3236412c877b0eaa4cfc187815d22fa21221a1c45303f2034c065809301921dec3c48e150686374220ac1f901a6035406580d7012603247318deb1d36114caae877b0f120d0e8f8837e8673034c19c80d70126398c06a92771d350ce60fc80c92432034c06a80cb0126375c72b81230126141caae94091cda39840218e1508ee032400584130ef61e1c31986351cd215d42a98d79156a10548498253281e05448fe41f981a6035406580d70126002c20986cf0d7e18d40fc83430672188cab88e151bae395c7308e690a0e55742a984a92812130c676433981ae024c19c434386721dec3c386231bae048c2ba43398c4a398a0fcc77b0f0e15bc06980d50196002c19c81f9086a13ec72f834289f7002c31a8ded1d3a141caae8e5f1d1612a467644358016104c20dc6cf0d7e130a0fcc60b01a6035406580d70126002c20986cf0d7e12fc7318e251bd63a6c76d955d1ab207e476e43438952150466d41f980ae07e219cc60b01a6035406580d70126015c00584130d9e1afcab884bf1cc6) (ReplayFast.packedGroup 6 0xdca84825914fa2aac2f695b5155d07e60f2811b07ee00e403d8035006e526c0ec81f91582298455f86fb292e19649c487a70cf227b455e821d156a1aac386922f0f1e440c4e4421d8df6525c3d38035006e4e241fb8399296107e601c807b03ca046c1fb801503f217a42fa85ff043a4d8c11892ef0d16426405e825c843b005401a8037046e08743d3865d0d861bec8838a5c843b00d401b95330d56087432c86fb14b908de37894972a661dd410e8a81221e29720fcc031006a00dca4d8a770df6525c32c87750f4e2c3c0fc86ab2a1209648878ad883f31ddc1fb81dd29624bac217855883cb046c1fb803900f60054a3a947703ca08dc0fc80bd0926441c9b182310d160a1684c825d85c209b418841f983b207e42eb8abe83f3005422492ef093a00cca4d825d152a2c2421982850a462c2c0fc84f91faa1514a7290d524561682142c1d91622005401b922f13a61bc432a9401292e168458789f10eee15ec1e2934d07b642da12ec5ff1429096612c85f50be62a5212cc25d158108de14281d9293608dc58885c115b108de0ec85f50bae2b5a10ec0bd002a00d401b844d220e48dc36194970cb21e9c35541e582360fdc01c807b002a526c0f2844d043a096411b8729017a232c17382ed050a17a42fa8ac3158e2b3491b870d17fa2b3a142c5bf155508de12c949b007201ec08d81e5043a08dc555825d8bf229f212cd49b007201ec08d81e5043a200c00a844d2b0208dc53e8ab1156a11fc20b86e704b248bc4e4825d2972246c9368643157a48ac4f6425d84c209948dc8a0084b32ad45588a7d093a00dc29186a7156e13e4a514237a93600e403d811b03ca087424e8031006e17fc5458a89082e08dc54685230d4e19ec86884a71e8508de2ff8a89082e2a2c2f48a85006e08dc2a688410b422a44354867d21a508de48c88411521087600a844d006200dc5608b0915fa105c2df8ad92b022a542198f4103f202544e941f9952a127401b8523161613e486341e587ee00549b1872303ba08c497795a9017a42648e1811d85c209b43a98310823700e403d949b28ee046c0f289bb100608dc3948493132604748788131132e17a43de852d134207e44c68259134a105c10e936304ba19e44be9179063648aca1d892113620e044ab857b0fbd08764d28997002a00dc22689a909d2145c4d686a704390976316811d0fa24d8c118867922f2246c4318313062a0dfc1f5898084b307642eb89b4846f263c2ff915f132d079608d803900f6526c51081e5046e4f5c2ec8a5d0c0a29da11bc2370c0a18045604237952a180c53e421f8fa61eb418d94ba83cb046c878803900f60794090421d8cf6432c2a9900683f300c401b958c83cb180c51241d98f56559a0b9c7ad06360d520b2c26d0e02504a090d49b14ad04763ca87a3136248ac4be411b807201eca4d8a2b14ae17f44c34039a93600e452d4119808e01143c5877d06fd028602380430dae1b2c17540398072028450c85ff145102d605a899b0bfe264205ac6030c0a29fa050c049008e01143e985750f1614cc1bf83f7012f025c2fe86051505025e4c885f9133d00e602481dd008e010c02284eb0e52448c24984891196496436182eb05da0f7c1fb80390fa615d4ae99299012e267c2f189a30a2e351c9c589af136630cc4d34097aba6012402184eb008a17f42f88ac50a2e351c9c58ad115aa30cc56540398072180c2fe8aac8073266c2fa899e800300fc01d93851ff23d8405a800100723c2405081190dea1bec84d80971fee403c08d8ffd050e27444e6811d0c7a402c25990048237038ca8b4119816a4e1408c86f10242046c805803f1ff2028405a81190de2426c7fb80391e1212944e38a6b050e18f47fe8747201d046e01f8ff9014202d408c86f121363fdc01c8f09270a11ac3a687452ab23ff48079005050e18f44e6411980763d849c281192016039408d41198232403c08e81648233046405080391e12000405a803b1ec200fc7fc82510c8a191c8028ff7094a271c1438ffd01c60c2a0b2c0a100723c244e8809514e5046605080391e1200fc7fc93852136025c7fb900f023a2bcc539863d03b2556480240a180723c2405a803f1ff24e1438186f70dfa025c80780a108d60764805811d14e5028605a86fd0dee1c0c01d8f61270a556480280a12016039408c40a1a70a00fc7fc80b50dee1bf404b900f0e0600e4784811d094a29ca01cc001016a00ec7b0803f1ff24e1469984e1201600e438182ab0dee1bf47fb8097201e04740b28af2812f0944237866d0d4d00e601d91511ec1000601d8f6100023c2406f803880030004140817300763d8401f8ff905a23ff405a8003009a01441438ff727fe426c196833f0c7619447ff9005227a22d404a928880730004140803b265e3d82000c173016a00ec7b080011e12037c04182ad03ca0282000c03b1ec200fc7fc82d11ffa0aec000804b009e0be44568867012e00e47c6816f1fd100e69c281d9093a00fc7fc8227046208ac01d8f61007200cc0fc900b01ca138403d85210896113c2c8801f083907e60ec849d094a4d1c80241d988d611a480584a5200905ce80081d91e1205cc7f441d9807e3fe401d8f6105a23ff40ec947f03cb00fc7fc8231293602d4020870313aa199c4e741d9816a00ec7b0803f1ff20a0414282891fee)) (q (ReplayFast.packedGroup 6 0x19c01a806b06261c4c0e48355061e0fa452181d907c627dc91591a11382098c178811c83b30c4c0e4835507d2290c38988030662270413182f1245604760ec8a39002a019c035830f006a27a40fd811d078641d208ec3b5102e0472198c31303920d541f4883d1466290c00a806700d60c3c01a8331055e46844f483b513ee0edc4a187bd0f7647b45128a3d12ea208cad785e30bda261c5158a15025e14ccaa643e994921ed41f48971123e0054033806b03920c3c1aa81d906261c4c01a8a4314721b74341873705e2270419882af234227a44fb83b5076d0fa618987132a6e507c4c383df07c627dcaeb8a25246a257c51543db923e00d401b94970cb61b6c9a141c98392293c41f8d5b14650ede18a9338823b07641408015006200d401b922513d228e437481fb023a3cac83b847d094248ca1c1c1c91076293a1aac1c9149d0cc600a806700d60f4418782ae80a70cc40294343806a00dca66432b802a019c018803500d61c0c138830f05650c4e00a89d886170f8c13386b484bb0efc3ac41c98bb6072212cc6f1006a00dcab241219f623f6c30f8fdc802b0c2c915801482371c1c39b401583920c2c090806900ce00d401b806b00da27a43d1811b1382096451c81d90caa1e9c32d865d0d1a293c52186db147a0f1438387bb002a4f9a12cc9c103f60c4c527825903920c2c0338035006e01b45088417107a20ec519852904ba290a189c9c10c760484034806700d601b41e2924112ca257449090eb294e19e400a936323ca28f212cc1c906160cac41e8a2b0b6e28ca08dc9e903920c2c0908067006600c4009803500da09b49178a4304b228e41898a110e064b3c15983b505da0d0c527880902360574195883d13ee4e7c5158a3302122854293816109fe3e6a1a1c6dd0e0e00c401b924112ca247c39c84f50989096601a803704b10c2e0e4835502420cfc524879100d2019c018803700d601b400a830b29ea257487595412af60d0c33c936316022a2ca8485d714dd0d0e090833f14921ed41858963122e259449083550f220d0c93f94be86ab0484034806700d601b400a830b12ba43ac8f2830b12ba43ac1c1835529de28f21aaca49024201ac034806700da0054185895d21d655041aa86792af6258c48b8a9f15de2a248b391bd15610c2e19f83430dda29243c88813076a43e40b9830a870701ac034806700da00540908a492a82290a1aac035006e4d8c5808aef068b1bc432c4343938248bc521826d02420cfc524806900ce01ac03687070dbe0d14a0983b506850d160e4833f0e06175c5084343802a0d1a19fca4f06730c4c50895d506571bfc0188037091a130a189c06d0bb201a4035806714410c2e8818813077e279a173c03d24a10b662f6957a843b087426142ab8c5a482a14bc1ab03463fca144cf71034e3d6a142d01725ee3fc212ec50320f509663d392ac846f1c0c159421d8912149a0fcc43322e507963db867f23bd0726034806700d601b45104165863650ea08dc3cf02c900e637286ed13950056a4d803900f6072455481e50392046c01c807b03f2005454d85f5152d04763168859113e495a00ac0bd07ee0054a619581089a4d8c118811d213107e608d831703cb072401c807b043a4d6c01c807b002a046c1fb8259025e08dc0fc9171089618d49b1825d03c9096610e81c9007201ec53d85ff152d08760e4803900f6526c55441e5843e51e20e4c11b07ee00e403d80152936079409781c9043a07e414285a504ba112c8b88259152a2ba42f08ad884b3096456185ed15010a1600a83f7025e08dc0fc858f050a46bc18d8398850b0054a4d8231089645c41428a770b7e2b62142c0150462112c8b882850bf2176453242858bb2297211bc7d306f20dd43c58231089615d210ec11b062e07920e4c1e5007201ec08d812f07ee087405e94371aca072210ec1e5023604bc1fb803900f6005401a8037043a1beca4b86590eee56846b691ae843b00e403d811b03ca08740fc85770fa604bc1fb8015293608dc9eb858f0d5a4d8c225857523021e2c10c918707020a141448afd16162a545878b090e121992144c5f915122a2c6908a90850b2b1c56c8acf159a2b4c3cf867b129909769b182310ffa0dd211bc12f07ee08da12cc5e30bf22a1211bcd65038908760fc87d3025e0fdc00a923b0b4a1a4422585750f161fec8c341f98fa604bc2b7950d0f1653020f2c11b007201ec0188037293607940fc821d046e0974a848259050a2a5456c85e72b6a2ba2142c031006e54242f485ff150256d4542425d94ee17a42fa85ff14ce2994acf8a5c846f00e403d811b03ca07e410e83f7002a526c11b8a7714d217d42ff8a6514ba560405e844d26c608c433c86ad21320b84915826104da09dc17689eb138a09744fe4237807201ec08d81e503f2087400a949b046e4bbc22482590d4e0a1414482970bfe2a2c33d8a8c852f2c2c33d8b08851300cc01b8289152a2c242198fd90a8e432a144c031006e17fc540848d09861bfc2ed8a92850b2bfc2ff8a88846f046c1fb803900f6005405e8489220e08c4142421d87ee0054a4d8a611562087411b936304624bbc33c86ad213202f4915826104da09dc17089ed13922804176825da5c60edc4514237802a08dc2449106846f00c401b82591556123426186ff0bb62afa10ecac10062) (ReplayFast.packedGroup 6 0xe5600783948e33003c8884715801e213a376c00f2b551ba600792b68843003c21046e7801e4d12372c00f24c91ad600791d28d4f003c9de431f801e0c7a348c00f15451a3600793f28d17003c4394689801e424a1a5c00f06951a16007887c8cef003c9574671801e447222dc00f08b51996007931a8cc3003c9314659801e43ea32ac00f24c10e4e00783928ca3003c67a464b801e24d2323c00f239d124600784908c8b003c8d14643801e466a311c00f12c116a6007913e8b0f003c89b4027801e009a03dc00f00f5109e09c842685d30ba467d45818e4e1c7c119457d801e11dc8f741fd805a07f2259c7ad096512b638584ac8ae31f445a543a78f7a0e9a2acc6dd16a9154e30592128a9f1c1c44c4547900a569a22cc6d508b100de27c80368a43203c95240d587ce0352289c81b11d1143636586768a13122428943c58f260f120b2c0e502c9141e29a954281971c1c5e1407f819601fa27dc32729e113d63d6886c869f1eb41a743518f5a0d42266c7ad0f61000601e800089971eb492441fd862a07f2190c807064112ce18d930a895b1b8c95e44a18f6e4f8a22cc6c5250905263e88148886f50d48a044358e12554a20ec7930fdd0fd640294de87b71ef494b43cb8f264ed21e2c7b525fd0efe02392aa873f341c0054383870619b461d43838f5a516a1aac355167e17bc63a43558be217b4595435387920f1c5c24345aa6631ea1a1c5310ab64b4447388fc867f0f3487c432b8dfe450a157c043009213ac15742ed82b24cda15fc7a510310abe15f82af05da4fc453c42ed857e174c57642bf9432262c19585ed00c2017c17681df057d0ce61e68652865754cc54e43138aa20802161c049008a14cc44942af855e025c16189a3150e0c4c15f832b009201140cb8337a0121334805432b9346010c0228f61031e3daa189c06100be077a176c043008a18747c2819720150b0e2de8a2e857f0124021906b1ee2133483342bd8c3241aa157caed0b7a2b72145c50f244213ac7db937084b31eb41a941c98f5a449a0b9c4c711d22d242f08b6e82cb1384060411d8272183443040d386ea4b641bc4091817a1ca41f89278811f17fc3028b5880db0544069406b8bfe4c52034c6dd0f7215f49e44039965e2ce43848b2908fe13e4370806d167e200c2ff928f232e2cdc4b888e7123e023c3e180390e462c6403591332a3601a459a408f96722ca437084f90e122cfc8cb8971123e238c23f8b3b108a2d5459a86f90f56538c329808f079e025458a408f96722ca437084f90e122cfc8cb8971123e1cd433c847f251e2cdc9b1806a80db01b441985dd167901b659985cb165901ae58c8b1f04ce201c59c8b290dc211fc3848b3f07fe17fc8cb83e312e23b0449840698dc213e423f87a70e1201a459f88030bfe4a3c8cb8b3712e225b43e1803911c6239c48f88550d7a1b348e3913329c60bb41788931011e2c543ad82b5079e0ed4ae08b3c80d320dc417806796662cf42e68b2c80731c2448f88e709f24a5201bc47f0e12134a01ac0ef0fd100ce371826305e20a32018c09105ee0a2a00ac6f10d363a52009d097241e51ea007c01302ca047452b806b149200543b387b7001e28f41ef912a802b0e04035801302e60ed4524833f00621e640e493291485003e0098173076a003c4fb801513b2099c19f803127a20e7a018c00f13ee004c01b8031214228e2018c013006a00dc0189389147100c64e08031002648ac19f83bf06260cfc00987ad1472292437887911486204c38582f107b62592018c33f002600d401b86db271200e2007c11d14ae004c00a87ad006600d488a83cb244a0c74033800f0f9a0fbc12c89d9143a28ac47783f5018628544c38031015601b2018c01300ce01a43d68033006a44540eb8259002a0f2c91280311e3d09661f780130f9a1eb40198035222a0f2c00a89d913820bc4ad28a4280db00cc0188eef02f23d4a035d22b00270ce45278013142201ac4e0801513b227a4036867906860e0c4538a3880db09645218313002627a419c870b149e28443ce86df00d627041e282f1232901ae00a806700d60964187833906560aba009c345142a0c4c1c1833f09f21b84033806d04b20d1424e852313d200cc01a803710021e740098813057a12a483d83371fa50af60198031006a3bfc19b8f2c802713e4370871508fe019c0368259068a12742918355001e005406189e9002601ac4b2895d11ce247c39c87350cf20afc26a8de9085e549433982bd04663dd215fc4f90dc200cc01a82c3057e0b04a928e871d7a381c73b835d066a3a9a1ddc2f110410d161a2835487070964521434584b2290c19f93e113d200544ec86df07be0eec1f789f6855f0f5c157425993d2047452b806b00d20e0c1cc801500ce004c01a803700da0cfc3ce89d914920d1433c843514721bc412c865d144208cc51e87710eee1edc20e837713ee0f7c41c92df2b1e22f221ac3450cf201ac036863b0d5210d44fb87510e8610dc4e08e6f294d10de0188035247d10d63e48434868b4fac4fb87cd068a28e421ac6e5002a27641dd871907be20b21a2c035006e0d1220ec7cd07de488a20cc52d055510560bc81671e190fa636e895280a7014c85483371f910d5608e8a568663098c0fd83c3052100360068f811f06132c7bf41d98f5a4f0a08ec803002a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9624cdc7331e39265ea3083d69327061c79449518dba1e4c4a893d8932301a45dc43658e0e0d924c7c3ef25e9263636194da930f1b7c36e8cb892c3526c1fd8960930336846d38d9a92fb094c9b28308928f0a7c18441eba90e07ac4a342e98c420ba24aec95d17ea32da4bbc49109d125d639686350d465072456c8ad031e065480748ad9fd6066c8214197852e22b40cb873311b525ae90190e91729140e27f85031899237e4b58b770cfe2dd2142c8df050925ae3418b7c92c31f3406946438206190a4aec6831805065e0cb8f6c92af526c3e689552292506a4aac0df01061e1489048db91b6063c0ca900a92a71cb401c494d833e3d6246dd03f03363f9a142c28511b63d8c0d78fde91af235c7d742cd859a0c224a4cfe1032a3ff20ccc18f0332066c81c43a9901620a41d4878c928f18e43c648d79f4a1ccc7d944498816112231ec02d0c7a118446b4945808e093403d48df91b6237c0ce81991eb125064228829038924d67d78f511f6202bc7c7492b8086037c03d48ad852e22b2493c1c3111a071a01cc0391655246636f87912329087610e8528921f1c8ca6e490589f231a247ec6ab2ac201ea47cc04908d201ea446c80b275220a49d148838ff621323c2d17d0185109e01e8426832f067c0cb900e8dfb18e435f87891e620962304cb9305e22eda2f2c0eb0a51177e37a94b6883f1bf43d3911283bf077c20f8e650c1e39aa20fc6110c3a3b7a0efc1df0c1e177c0ef860b083e178430c8ee4883f203436986c11012107a2f0c1550c11177e30581db025e1de43c1856f0c1649dc2a9c80b0d921b04404884710921fdc3ab425ba4ee1d5a12bc7830ef2051c0aa856e83bf203436986c90c163b7c12b85e90bc6096c0ef812f0a2623e4277425b9dbe203440586d30d92203c44685531872470c2778bc5037a3afa0efcedf04ae17b440687830ef21b4c364860b0aea15bc0ef84ef2ab5077e23681550f0a182c07081df037a03848c385a9235d095e76f880d10161e143bc86d30d92203c12d85df188e17942f08b27185e04bc27484ef04ae10ec1bc837f01c223f212dce4902c2203440588090baa364212bcedf101a202c36986c90c1613bc0de80e11106095c3c1877904b523f60a985a891f303843058ae291ef179469348ed8d7e1b3c25f48e9808200fc82342cf8ea20b3c97946fba25e1beca31439582960e52472c1dd25de427c012936091bf3f9480b81971ed1236e46d81a9032606947ad48db850a06440c78f5e800b0b04002429785120a5c0c781951ec10a2646d82970511236e7b18fdf0362407246cd125243123560de930091a711f426946698cd24412467d46d0a4123363d686350fa24d5a465c26d119318cc37e86d884bb099412e43338f5a5452085c13701ea0ccc08548bd84a60a7c18841ef83de1e32276c6cf0d8e13b245ccb2f167e17d459848b5803604a405f48b18f5a4aa214bc191052d22b67b29011032e3f82453d2b321fe571a451c433128a23e48b9489ba0ca12a47924899a8622c9a44bd0331f3e0cd481045df987e177c623488d910622345b98d770bee361a44ac8951e0605c478d489582ea061c7cf4893808a011c1ba4891a7ea072c0e280e100f5144e3058512830b06140bf8fb0911f146428a807a911b2234a898b64911b17f45ad41799e763f340bc905a9107220c2f885eb0bca35ca441c88316de177c5b148838bd2178c5ac48818bde17ac68f487f9a2a17c42f685e91689154e90b85528a27144c2f185f1168d21f67f481971ed521ce85d90c50c7a41e22a9cec90aa6361a436cba707ce2c72326c7ad063a0f3432648598e364d42428c3b9076d213e24c80268747099c1f183a290430c6c1c8825890271e4c48a89170c821f6c0f98381069d1fbe13189408fd31e8c18a95c48f6301dc95a463fa9ba2c1a303c2310f61153e3868707179914161378606883b03b414f93d48507518c282406b8f6a178c40e40698d061b743c9862d13b6275c20e870900d22f0440187b500d62ed424195890bf225c498a93b71242247c49881430c7e1904aaa811b08be08fc1418501116101ae5d8806917821074a548bad27ae2ecc2bd806a80d320cc034441d80d210744198bc0883b2ebc3f48bb500d21a0c5d8854f176610742df8bac883b1ed431d93cf0a1e0a2c209914d083a13ac2bb94e9037215b23f4c7b500d243c45d88bb30af61074aa28413279e2eb2034c7e900d22eba3f4cbb1176e172c3f48bad176a12242d84069976e01a45d98bb10b961fa45d693d717691fa62db8bb686df18d41b747df8c661e9c3c64585a3da0c82003c6fd1d29001611c887f10d602b400280070b091f260a886088f631c849908443017a0fdc175827904ea1b9c013812929811e7e1f192f88f1f0584953428ba79e453414547818bb631da3bbcb3310662cf239ec24b29a91bb640487170de61b6234ac2290d2a249a1b7c7d10e4253748d4844725ce08bc1288777001e1e0c3308495253613cc23c80e5011201ec884873d24961bec1b7400fa5ce46a4128822f088e1f4439094dd0dda15acaa6812d0296124400784f28eef04bcae186610ae91d9e178940a8eb3028c052801b25d11d4e3f1806c8e9f47acae0474d83a6075403d474792b246748cb47458e1a10cc2ff896a8e8745749df473987820bb2007c00f23f9) (ReplayFast.packedGroup 6 0x486441787ed0fee034c10a89a90386065c03342b1906e20bc3e086cb050b16c404042159bfe35c2029c171203500e615a872d083e0ba40298151280a00e4a3f84ea815f3fd483881a7203d00e640d841f0b36189439682e9056a014c0a885a108f64a342f0895d0ba220a44aa80af105620cc2bb8581050a14340f9821506be541c4568038842b166c15a882912aa05442d0928d12ba20cc266847b0c4a4cd4069880b042a0d3c3c4831f111a249c4568332842b05442d0847b054a1d0c1588639042a39f22e8c5d112ae071a2f0cc41260d103e0a593a880a7014c20f872d05d20b3c15a947f0e4a2762199cb2d167a170459842b197ca2f642f08be880a7014c415841f0b36189439682a5059e0ad4069880b013e007c13980872902232497289c50ce62572029c41f0b3620cc15282b501a61cb42bb912b081e014c8b7949b21c631048bb82b112ba07cc2c0850d050b1ee43db8c8e80a71cb420f859b2256103c41982b501a615dc14289550efe1ecc4138351066625742c0850d00a62f945ec85e197ba108c5ed4285883e166c3968625059e0a1415a4333901620b43b88333280d0a160e3809f0072006c9d782848ba30c6401c9121050912fea4d91768937126c62a956b189d0ccea80833324cd126e24d8caf0bae31ea24dc5cb0ba2321220fc72d106e449467d87f7056a51fc04f801f010e107c38f867309de520220fc7f7056a20dc892809f003e3f1c20f801b28fe48643968cfb2b0613ac24d814b03860ff224dc49b03864ea40e3449b82620ff215ac0d3056a20dc24d81510b424a3425f458199ce332a286c9511972565463e44bf82a2168423d8625260e31044ae89ca89370ad431280d313690ad6892872d26f60ad4a4d830e87fb1cb401c8289115a236c30e8ca6856b034c2cd83fd0fc6202c15a44498c4602021fec0d3224a48644da40d390361cb406986370c6a18cc367877b2b06103c1fe84490c4220dcac3895d12aa269a224c72d01a618d420783fd28561b3c892937b0892054408780110036271a224c72d01a605744418635081e0ff4153878904b205743c387730e5a279c040440f8fee0aa2204cdcd02d239421fec0d30c6a18cc1fe8625106e25740fb43fd8e5a034c0ae877b11064dec31a942b0d9e1e2435f8639270612fc23b859d02960ff2203c60b165a176c3bb43fda936508a199c4731165081e1039506854b01e4152420790560712069c0d31066081c14cd3f12b21081e10380d3106e0b3c419809f010e0a62167c07300de1682103c0d31066081c3d68996855311ec35582a580ea1682103c7cd01a620dc31286210e5a081c381938f26e22694a4a84c5105a122c23989a90852168403a806f07fa496c15286ab269e143416782b2854b20dc31286210e5a11249bf819716762cdc5968b2b08462cba103c0d31066081c3658298840f202c069806d106e20cc396882d236626a41eb820708f61a7c2d0807525ca083c4d0420781a620cc10394c50d5d081e0698207293620dc419872d080e263414cc5b10d5d081e069883307ae202c14c829f135e0a94199820724b2103c24d853b109d0a9640589af0552034c41688330c4a0f5c199820709360a9438a805f07f9101e7bb92f30b410a9606986250c42202c396829f135e126c24c80c7032e00e20f5c47308124202069c59b0fda44940f59219054a1c9c415871f0e4a34cc0e389c926f6166c3f187fb01a50a960f5829d10160ab436c94630b3620bc152848d01010a96892809e832f065c14441eba6f6166c3f687e30ff61fdc892880b0e5a0a9435e86cd0e4e20ac18782b3080e107c0f5878b2666079c2c044078e5a44943938725236220ac36585e108e616740a581c5018a0a144d28952854b44943968407054a33ec4eb91b0854b101c26282a48cb325240cd818f205d0a962cd87e326f620bc3fd9125101601b432c872d126a0a9414a830f25a648b412c878b0b5e16ea49ac98d0b6216ea32cc59b10161f8c417882d05520a7c4d78659092616ea32cd1250b36486440587e300da1fb44d487f710361cb41fe89d124b619644d689348cb3236c01c4425854a45b20f5c33303d5101e9bd859b105e1fb43f187fb0fee4494405872d0f9211cc212859d0296101c840848b26de0c3c41788210cb1101e40589af080e10a462089ce884b11cca808425000e101c4d749eb92aa071c06989c9829627224f4c4151f21279e42683d70fc60ea61d4878929d50ea61d493b30f8119661eb8659232127960c0816d1e212766937809e91af26b446b49d789124c424eacb370cf62cd24e9c1811dfd0f1e1dc83c71839043604c809b02190ad615a806c93a34f2c3998992939f263c1eb49cd99ae34a466b84f919ed0ad635f86d10569272e4e5818103063cf24e5cf29031641724e4c80b02621f349d149c7821a027a4e2c9c5030605f47e749c5a0ba06247d949c18d864afa4dac9c1136a06240c58ef69383060c0be81811df926d679081871f5126c6341867f19f9268e4d1817d02da3e824d1c8d702e2407a224d28d0891264e4d189931f6511b6236844e935f0a6495849ada03605bc79249a982962232057d01f20da3dcc057907087fb20ac40581c307fa030c139926a934f37cc7748e51015e3b82224c80b294219cc2249154934b1c0c26049a382fa060478249a18636)) (q (ReplayFast.packedGroup 6 0x1cb43fd888310de169493a8477050a0ba20f7c0d3040e07bca389376840f1cb445981ef8ff6034a06cd151053a1372069d15f010203649b380d301fa4b0406f81c281a7034c40a8817101203649b381ef0f9645f4207947f12aa12fc2449587236a1c941fe85630aba081a207c1ef01b24d9ca7c428587a245420f7c0d301b24d9c396884b0fee019a095c8270ce612fc3ac40d381b24d9c39680d9146a11dc2f284af26fa141c40a88171012034c02285650abe158c0958285038e020c02d802703de1372142c1bf081e13cc363878c81a7036407580fd01a6070a07ec151260e0f446ca40d38e5a11dc9be84e300861794257880901a6454206cc0fd22be16ec3a988ed01b2054443782850e5a22b42398827901201b23a9c80901b21d4c90c92c100e251c43e2942100d91d4e41380d888e70604a0e40fd850a03640a884c508e650d42d289270f8a03f2142c0d90e5a11dc3a9887b050a0394413d2c103851d4e06c893508ee05442d287c5120a03f60a89307021e03f441346c18fda0544983810f0692008c840841b0ea61b0436984c2926b11dc493c80902a216943e2806d120b50ac20d48ed81c2486246dd429229a14d42ba40d9867a055406c886f8fee425217cc86f05f12366275889b2461235e2de85d30b9e3372459d4f9109522b63e587c51095226e36786c709dd223640a87ed1099213e11186608c131cb430495e12095088697e81ed044120b6a62925b0b61209e1a4806d09ea1b0436a8ca88fc70ff489742b385662634adb47c98dae07c4248450d8a1a176c2e48d0c8f834ee4320459d936216723c2d121283651fc8a884892a8d1dfe6bf877f0bf217d468d477f9a4617fc6b74777a31e464c08d42b3931a0acc36684e88e8718dc31a86cf0d8e561237dd0c12656428a281c15f0d3e140c9d046ada8fe417c8a84437a0e2413c399906a830710dc44d418182da06040c18f168d3f1a7c0b681811e351a7e80e81751e4d19ce404815d0ea6212a207c1c706d2070a06cc62524ee22249b380d9081e3c5c32cc1871f35103e0c181871f221ccc7d0418393363c3206cc0d902ea05c477f40d982e205d477c87331e09033606c80cd1ef105de207817703064072207d05b02da40da10ac659081e08540bb8f8e8cb3103c10a8fa88c87190c80e81711f61190e0b6817d1f3d140e735816d1c9d0c462818310867b0cf43218f0b030e3e3a321c17502e23bda2f0c49504050ba617489930e6617840be89d28bc30ba44c9873311ad019e033805288931b743718b94867705c419d4415882a0bc422445d1803a07b44ad42c19eda0b04813459d9a0a34022c4c47b22e916061ec83d7054e0962286cd0f0b863492057c8ad015d133632c8fec88932e5433d8ba4886f129c2518f22885b0ef41e08b9c882b2f2c33d8bc8881f062410a81712029034e04c80d307f9101e2ea8c8487fb1c0c14e86d886a350e4767433d82fa05b40c08ef48677061c0c48f10800b033c0024333819e103a188c90518a90aa63bf810284ff05447e3842d2532008c3ef833d0221014e13f80531f5d03a615180e8850b11dc294427f82fa05b47cd421582fa060c0b68f94832f0cec9484011832e004431094c504fe0202008c011032e1c944058215032e531413f86ae842b0a1410a42a58b9a16dc6514285a2a21c94277924d092a028a13fc82f1066166a10ac4c5271e12242398437080a13a2103c1c3008602e4069878d04fe1b620cbc011050a18843128837266a0a94167820702a201ec23d82150e5a0c4418c8833021e006c07e80c10b5e065c1994215840e05441428837059e20cc312872d021e4b044a0801b0891081e00882070552454410a4207850a20dc167820702960044098801b225e0852154c285106e0b3c3128011042a44bc00d8350842b0a14419862500220852103c7cd040e0a1441b82cf0552526c06242a9850a20dc16782a50022202c39683fd08f60aa435689690e3e101c37d80a4880f0044142883307fa1a7c20386251369101e4c783d887fb081c0088285106e0b3c39682a5062218943108197080d081e1428625040d0a1614292c1224a0a140a880111b2a449414281510b361f8c1fe81e1021e006c22480c087fb4decae79125050a054403d928d0f92166c3f187f70e5a46c41fe440f826e00121fec80b03c251a40e1863311da0ff2142c415081e166c3f6872d224a46c414289a9097f50ac15a42858022166c417840f097e4494897848f050912fe008859b0fee1f8c20788d9224a1cb49bd831123621314239841f089203040cb86b700ce2ccc30888d688931e140e1441f898a007c2478588882b4dec2cd87ed0fc61fec3e0912b0d8e1c9c46c89eb0b361f04417801111b21b3488083d91369103e00891250b3620bc90c80a5042b08544da408d891e02321a8c1c3081e071a1a7c18313c9062e0bb818b1e150c7e92d85b285d33c7c4f4841502d23be215ac6bf0d9e12ea10ad46107b1019e9e58733134500e618d8350802300e4008859b27e220ccac84011856a00e404d880b106e4dec03387c900221d4c367810c80cf0ad401c88372b9e20bc033872509124b542ce814b04290ac61378714842b1c9440584890e06026406986d904de1122069c7890f0e190a033c2b50e5a20dc9bd84bf05621f8c15a89550e5a00e404d88372362) (ReplayFast.packedGroup 6 0x76216ac2d510760b5403685950b260ed40cb83d906020a7c181801514a627ec4ee924314750c0e181830500f50b5600382cd8b9e3202083cb2307c62c6a036c06d106a041c10bc0071955041e036882f00da20d4083806d000e081c1528c80840f1f14299888d0751041e036882f00da001c41a8c81059a01b400388350b6e327a036c107107601b42038c7a80db041c41d951f093656cc0838207061e10042f882170812173418787c50a6613d4406806d040e076c5f5924505a910262f885cd076a3074639924507b2221c38e8bbe8803173459e430f820e20ec04042d582123ec2169c5c1195d081e0a782068543200c3dd927b23c9094e10f83d2842f1fdc10b421da6e21d5a10bc6f52a21081e083883b07ae087c04041979962060e2e78c86820f001c64085cf195503f600395e3190103c687f879e815f0f9c5d5406798962dfc1f08bd0800f1cb403380070c6a18cc005841301e24fb407e8589056a03a40578e6d03061672057c6330c6a02ba07ec067000e03c42c982d501fa03a4396815d061218cc31a91f327da54e42a587fb020e3a4444d41078016104c31986350c6e112c08389cd15ca480a083c00b08263a8c0178ee11d52371c7318ed1049204fc2548093020d03f60058413056903c600380670e5a03f4078815d105e0b4a078c06701e211dc003877b0f0e1cb45af86890016104ca9c87890d7e21342ca821d0546365412c83dc81fb1cb40338477281a001c078800b082654e436386cf0da21e2435f830f02ba105499f8309128a087407e915104b2085c175400785aa019c39693ed000e0b4c15183d1260e0cf2003c2d50f8a019c9f6880900da001c074833c800f16542c982d5040e019c37f886f032e0a8c14f80070529065e2ca82d510de1bfc3e285931012081c033872d0812462c12982a1117a065c20f805f0802082c33087de8803081c396806705aa165443788090b261bfc204918b05424dc420083d304ee4ffc1f5897c88130a549fe95bf003e50a4a084401928e0c2400382a3052b0a54260430f8e5a212216ad15f01010b4e352947123ce1692166c21f07ad0a5624594b2840f019c396847727025034244820710121bfc14a84e3084a0b3214ac72d00ce11dca06938109120b4c10386ff052a521420a880901e20b54342857d04a6462c42587c511b6130c15195bf09be102216ac0630092448c187429590120b2c1848295079e100444483ff09ba070a165c2cb05aa1b6220ac6a52a8e4bca103c72d00ce11dca0682070e5a019c23b9381281a1224424882908020c2496983d885a71cb403384772702503424485650ac60b4c40486ff025e481420482a300da0cf2204c309059a448a169c2d30e5a019c23b820728190b4e2b1872d00ce11dc9c0940d09120b4c18488490803202c415842485a70b4c89143f383563dba14bd53319bd0a2614b828910fa066c4a641818912496a0a5d1510395041e020885b00ba2344470840126d610e207cc4892b0d034e0838e6b1c6206b472e406788f61b3c877847b01f21cb4426815d1096034c0ed86350c661a8ca388067290a471425f8975014a02be4ae840880cf11ec07c872d109a057442580d303b6182400584130c6a1cb431986a30d8e1b3c03380af25aa169403a815102ae1bf2057d4710c6a1cb431986a3238a12fc4ba80a50301019e31a872d0c661a8c36386cf260e0f4c1f9806725aa16940a584cd015e10542de95de80cf18d439686330d46471403346098c6a1cb431986a311be07da289c6e706f112c681f8193218111ee304851308f6034c07c872d212a52b403a86ab0e3e202c3e5806d28e2076c396888d109a205c19e9463289a0ff489a84b10cb9182607c95bc8a27034c07c86092b7a202c3e5806d03b6019a0b9c1731692144c5a8460988ee03e439685a528e247140a887b10912034c0ed80f90e5a212c426880b0e4a1bfc1fe833c8bcb2014a79455d8be222022a9c6e30ecd023e2fc808e826704cc9cc45298ffa1922283c6350dd911ce38d957686a3197c84642e98dc2538a13fc70b2585047601e811c83df1eac95c412b8f264c9a083c107032a068472041079d8a064c72740f98ff6457c06981db0102041c07c85530f8a01b4396882f02561654437847281f31cb40f7851f21e2034c2c987c5020e165443788890bca14a4038805f01ca16ec404806d102e09fc31c86330caa057479880f912d60d4458a816d1d0907be083872d0b2607bc075937d01fa43c404041ef820e165443785930d81041e2ca886f01a60ba408381ef00cd12de5a4851311ed0ba606981db03de165443782e8881f088c1bd40f781ee03541f08c1e840f521442441ef8e5a164c0f7937d21e2020410386c70b2a21bc396859303de4df497385e5111a28d4a6884af01a6076c3c284f30ac60d444ea81f6840f1cb42c981ef0bca12dc9be84af01d6081c424880b0e4a0ff2103c5070e5a164c0f7937d0bca12dc25780eb01a61f1440483cd105e081c1fe872909be103a283c72d0b2607bc9be90f1146a17942578507096e03ac02a83fd0e52137c2ae872510911576069805527421cb444681db0f8a20bc9e586430c120f3c149840f008a157c38c440f87fe460a1fed4630fc5081e3e2855f223d07be06981db0679034e069923901a607bc10380e126ed081e0f780d302ae))) (q (q (ReplayFast.packedGroup 6 0x8943a684d8844b1c843e194dd0449136626985190a2a1c843e194dd090e01ec09281c309c2458c38a42258e2a1f0c34c822528c9134e390849309d210f42219351016602e43e194dd07261b9c243865100f60494882837b0cda4eb2243c7c30d3217c2242c3f7017a071a1d3c47322d2177a0fecbbf1946333c0b08267100e2f3c6be83e3231a25c44b68cc7192a294465c8cc1124224a4a8d90fd130e0e9c33d919f090e12143c7875f0eee08e40fe8640899319fc3bb4435a9861aba14cc2990863176ca5544098d26184210dc7d104350d1e29682688437243c303420f868a083c41c820f068a086c1a38ccf194619cc6518c9523f231cc9f4861c868f172410d830b8bb631e2135cc5322322eb210dc21b0da109a640383150f4644a210dc66b04364fc42ee8c5084371bf49f888410f7a0f0410d87110bfe09a437583470812320a134c5db189d086e2ee8c4c841f0d14107821b192a331c41b94fb198231cc66584231909086e1a2820f04d2303c41b956d078253ec6478705191e31946498a23144e086a134c345041e09a460c883707f644ac60b8c0b1836108c6064269868a083c12e883729f60f0435585db18fe320c3c8955127be570210dc62f10021b7c3c8867f0f6e570448c896512c624a448f891729a6198c39a94cf0fb208e421885010992050c42e8931113a099c134821a841f083c64a820f0f0102b6219870f0f7e18bc29885f309061a94486890b11ce24a447d84d909a610d44ac85550ab61cbc27e868110be151c2f2886b04d602b2107c20f199e1bf4107c30b041e331a1b2c5250d49083e107830b06ca3072339c5c3186d0d961b2867323f21ef440e896d234e1a12339cc730bfe465c4b888e7198210cc01b86c086172114335820f04ba0d941e086df06161ef435585ff27ce4eec1fb879b0eba1acc63f84330ce5083e10787811929083e1078ccf0dfb176c643420f841e30743de8cc718e61c1c2ff881d12da469c34286d1a7e255a2360d3f118bd1a1663986a51945083e107866b8bb63032107c20f108909762ed8c80841f1b441e087bd0cd617243428c9f0dbe1c1c8c2825d0f361e645d1820f1a9119ae1e083df07c61bf48cb896d10aa1b043cd8799176219ac63e46fd8dfa2eba342c68527e2176c2ee8ce48d0b4d2434246fd84624732107c20f2bb11bb60b88fcc8da30f04355919712da215435986c18bb6570464046b38f361e745ed46ab8bb6318a352c5f30c391a26370933a8d0b0f0436f830b27750e9629881610be60e9430e40f1877203c2155c9170f2e1b743419527055500c60f980308ce71efc8e6959d2755197ea84916908e50b8e171917a8cab1c84a01460987c61822324c3dd21e5125e8a2878722090d2e1e690f28143126424b80a082330fb4a2c8d1902320d2a050c0a1004d18e61f6895e8c6f09c48dc44b3abc631ea1e8c39107a212ca1d2c3150f2e201c1d2461d82c251ba1d1c3e32a760e8a30dc67f127e15343ec4611887a539a245c0a5225e122c25c86f5010e12ea307c31b06fd183698383d7042903c61f180f112850c461e79596830b0c446554179830a05e2304d41f21fe0e8a0c2c1851e4e05ec78145f1845251922e6c6c90b971b4c27745b99e6a3f0c0b790308b6f360c2e38cf88b2b203436186cb091a513226ed015034e3fba057c0af09ba418a2c9c4df202e06cc7ef45139126144a27bc31118de13dc62d457d8afa3eaa2c4c95d196a56e4662457f84aa0dd203bc07700de149a2becf5103523e3a2bcc57909e606947b0426d919609b4a134579835213ca2b2c6c30d961d5a2b0c083283608ac01340af89ba02ba279cf7d2072068c801421d8dea0872207c77d0f16103a271c7c708f506760ce81930d65067681c819d1ed5137626e81991fd206847f244df834e06b47f844dd8326063c80140fba28e03ea266c87f1aee2dcc3008d2a89531a0c265449b9e4205d480a448b81d6413494e935e815f40740d28ff280cf02bc033447b8f5a4d5a238c32506f51046238846b082111de2dc85cb18f111562bc8c770afe324a21cd30d077a2e12212cbdb0b962f5a20ccc4f0832315a15fc2bf10950ea62e785d3189d0ac6406849305620ea2204c79b27cd0d4e1a98b9d07862faa15ec4090579107e03b956284df09bc01344078baa173c64242bd880e0af48374415901a4722204c60d0c22183c83444078c36187486e44019fa242ac19a907884a71cfc12943a98dee46b2187d1510146413404384ee860b4b0435b4303aa0e04bc38f896086032edc5f08cb12a5e304a083c5bd0ba633ca057c10707ca02ba169c56111b10b0e260873f0db10a9600584a90946371a129c7490db1081e152840681fb1c6c279406d8016118422a8ed8802b005436790ef061d00562ca859300da0b4c00a87a5040e094ca9580fc84a70b0c18140fd84a60b4a00ac0fd00da16542c98207002a28dc181401585a6081c41a83050b26165403680fd040e0f641da8301053e0c0c4f1801515ce27ec576924315c10b4e07e800705a620ec65542d381fa31ec07e8c9901fa0b4a16ac043009213aa10bc22f004d081e10b80fd81fa20ec07e82d500da16543e28593010214cc27a82c306060f7207ec2d5040e1e94a9580fc840f0b54040820710910c163e2853309ea0f7216ac2d5105e0b541eb80810a66) (ReplayFast.packedGroup 6 0x31e2107cbdf10a22ed2105cbdf0f7e18bc40383150f2e219443182a11252253c30d40ad815a1ee46528bdf10a2327410d8bb4815b363c5fd8d8d0f7a214410d8bc680ff01641a2883300b20d14056820f068a016403f80ad107a0824105883f1879082e1058c0d107e17fc5068c43198a13c438a801d0dce465c4b788fb122e155c94393c7022e10cc1c08c170fa24f6a105c83f185902b603f8c1f00fe02b4104c5c3181902b603f80ad01974fc460840ad868a016403f883d015a303c2ff919712de23ec48b80cb02a3176460640cb93fe30946118c2708464f1c2ab8715182e0e0408b87d1045e11c2056cc290bb2308203fc059068a20cc02c8345019601fc1048151041e20240c68c75194a325c52a80ad09a6330a0a8c151041620fc648420b819601fc1048151107a0b3c12385ff0f7a202441f9197198a25bc4b6857b11f6469c8b9861d0866134c6c54151841201fc065883d19de054419088090bfe465c4b8896d1252469c30e84d88413032c41e820b0412083a105c07f107e20f40658809053232046628a4718de324438a84d30a5a15eca638cbd0e8a082c2c44299907a01fc06582e907464fc414c43a381964fc440483a30bb2317421184d318b10e8e2438c6518e20e9c63587bd0af607cc17cc68312a10ba64048c6318ee465c4b88929190655442698c7e85331764628407f80fe083c14c82e905320be45ed85c317bd0be603f8299107a0be42e1883f193d0be61dc87bd18c631e41d28c82853301fc065820f107e3244123883d09e20b3c14c85ff107e465c662896f11f64a1c977843318010a661678247107a13c43d183150a5a201c41f9197198a25bc96d92ef1979091e41f8c8080ff01fc123883d053235142e18d72853332ec5fc8d671aa234441dc8298848f01fc065883d0413325c63a84f1190e333421192ef198501fe065807f0412091c174cc770b863222123c83d048e170c2ff8ca1084655044b7891722ce12541e986531ab9091e2ff8c790d4a215c4b9954119050826065807f02a3319c2e18c6280ff13c441e820900fe0f4c21c910d0ca610ac20487b50e0e054463b824718a1054640385ff232e42d475a897112de18ac18a8419291217645c6407f89fa4fc40c6807f18ee31440a88247a952323203fc7b50e020a0438382bb100e17fc8cb897112de238c4738929123e55441d183150a021eac28486e108fe13e48e382e909ae555412380cf05f201fa284c57118b1140620c85590ae232ca27ec4092276443c2958be91906324c65f83150f4617fc274c62f0541082641e820907a6443463185d9189908262748701221a12342788209074e0a9ca4c44e998e231943da8c6304123134635857b2a890c866448161090617e43838c93171e55044b8896d21fa0c8226ccca12aa23274269c1dd25de103446644958ae23272243ca19074e082c38a43a79432531c38a43a397d255442b88be482a328a40a842099432054638a8209298d032e0a880cb107e0d9664085c3193d0b3e41f8c6e82a34fc40a880cb107e2eea0a8c0cb02a2083e41f8cc882a305441dc883f074e1eb45f34151907a1c4c1f18267100e202441f86b1198a1ed4a0f885112da16bc2d891e10eea1df4361847d0d9624bc0a8820f19de53b463782cf0bfe3242167c69f274a2252107c7b510a217645f74151954a2fdc96585391aad032e0658151090e083c5e080cb06c9083e10782cf076a0ee481487ad17d90b3e41e82cf1999083e24a85c3107a1bfc10783b5077240a43d68bde841f0f8c133881f1236253c10787b5258e0e8c428896f279a05c46448bdf2a5a326a24ac83d26b231e424a83b5077240a43d68bda892b05841d1877f2231121e0a88485887a17642e38c78887b55d46274435aaea2ec20a8d3f102a210b663083e98bb2321a0a8c0cb27e20542112c7bd1925054641e822502a22eb42ec8bb0844b0ed41dc82250ca61eb45f18bdb17ae2fa4a548bd882a30fa467785b108fa054437186e117110fa61f1826707d210243da88510d122f5a204cc830bb231721f4cbd918ca1fa463143a7876a0ef4acb8b98859f31d464b8ca5059e058424186a519de24344888585173d0d965da8baf06ca2eca167cc97194a2fb414cc7b9074908961da83bd0ca6565c5c48b8b17362e0c1f48b94841f1dfc88d81611941054613383e32679016614c8c1d041e45241078059068a05440fec627090905461a2820f00b250dc21a4059841e0d140a880590a2e21120a8c225068a083c14c815103aa074c0fe8ce908e6177c8b4869511f105461128059068a083c14c815103fa0b3c32f8ce8859f18a43a182cf074e055e38d95cd28fe172a0a8c84519d2542c16a88450d2a10243908ce90a1201ec92780b908e6110c373862902ae05442c0821483fb016442241019302367a02cc345041e0a6402c850f044a33a202cc345041e0a6411280591082074c0ea82d5020218940fe8ce9091219dc21686a123a90166420810103fa0164314442d8f4e0b54abe912d24fa4d041c94059908216643fb860d188249a41ec842d06120164087925e844b53141074101820208942878ce88203040439087c329ba121c3a6843d0d2e539a080c629044a1c843e194dd0c6a121c32880b3268213bc22186d3092a1b9c3f6878d0386040429e42258e421f0ca6e84d30a2a)) (q (ReplayFast.packedGroup 6 0x7fe186809083c70244314858f060621120bed47302fa05b47cc402d80a64f2c06e82cf048a1274016825f11d21a8c31d842103c610247d18fad03fe23c4a39440982e204ec80c845727f100b6015802d1f450f2620483c921be1184866440988c61022154c6610ce20aa4013441f8fa60eea187c4e1061d106609780908813117423290d28793117c23390d0878f053c1eb43bf825e0eb40e243bb825e4c5c8c343ad825e0fdca4843a79f163f8c0b78f06874b3f8c7b3833320450e8e81a8fcb02de3ce2197d2070f1a011c33081e70ba10ca656f8115260e50bca64418589ee0612190c11502264c1c951430f88d6149a083c1070b6d0c0e04883fb025e1f2c18181c5061e20dc31281d30ade1e2c135430387f644ac8a4812f0f9601cc038950d06061fec8b7430f87f644ac8a4812f023e0c0c5ff87fb27624dda174d0371f9a05bc79d42e38d7e1b3c005835708264aea15cc2b91f7d0afe0a6946a8443107c45f41f980be21a20bcc7b1117d04663df81f881fb1e2c29584330f7e23ec8bf82e2815b173c6274091812216f4048822127e20ea2051c1130a76443a048c0a3068a20cc0488407015902468a4809081e3173c63b4091812216f4048822102321c6c0bc80f10122182c263849301fa0c3c379859b08aa0ba49a582070bd20afa174c80d1dc61b6432383d321720ac6986843917a9083eaef8c9e82f30c3c0ae880905d2046438d80f101220c84244939f23220ac40bc848902ba1c6c8c88809273e1ef42de820f18210ac68ec815d05610c8604888d702320c3c0ae849301fa0ac2187c0f10122182c4234179992605e45ee42e9823202441878c6105d244c2187c5d301210ba68ec8213056105e63da8178857f173c2e98cd0823303c408c8090840f173c2e98cea8233182c42540f18122046407882bf040d08862e78c78840f088441d820684431bd428891d90912203442c847326aa02e431987a70d3a0ca434d862328ce088215fc11901e20ba4048883b040e1444a618497074631dc2ed883b192903c6078830f191216f404840f181e20244174830f02320c8437f84890c160cbc46783d3057d0cbe19785bd193d0cbe1d2957f12e2247c45286ff0f4a173c5c683c317622e341dd80330aa64f1463e40f181220ba408c832f0912551c2f487bd238203c21d2c5bd17bd0c3e9f88119823220eca62830e86ff0f1c5ea83c117d50c3e048860b0b7505e660788511765046604888d705d202441bf832f02320e941e9860b0bd20e8c394958129860c3c23587b110f604540bc437f89260ba4048832f2a8e0dfc1d183a58ba631421d1c7bd0bd203c62e780f118190dfe1389105079e1e2c1d8432f81220c86305884885d3060c04842a18dba1f0207ec043009203f214cc40d08a1030e298852f18ed028e10b834500b2024415080a30c72470406191bb291d04461788bb08187074c0ea8299112a449c088801b0382030c1f681ca85330a642fc85f518c9028e02c821723820fb40519151038d0b3e167817d02da3e4a167d01302e23e9a150c0590c7234c214cd54b18cd024610b805906960d1402c8091042d09ae1bf837917e216a2051c1c5224e0cf2048c091298a20fc41e91c1065e0fb48dd80a305320c2421a83a3059e0ba4190880505422f5c6288c5918ba0f0c298867f04d50cbe37f850f279e524c8b4915121c1024641e8721298a203c41f83ed0646086c3e8920d260a0244197830f086a0e8c16782e906421c4c3e882a118a231742fa923512de547462742cf900a2fb46308b9f1992412c1e182ce87472f7c6528c9f1722314c1e188032bbe02543f78dbb093e12b2197c7210dfe143c6d5914322a24e3a190c5c718b50a861788805012a36ec79982a10bea0f0c5ee42e98b8e2e2214cc27723121ca41df809186120704048822704564e4c14c42cf812a36ec150c095090212b214cc491238509ae178870b0dc61e5c3dc89670e6e24ec49c94a511420cbc0194247804a113210bc05907da257cac841fd911e25da07dc7d129ce51942218216815b0164a3080ac8197147437a84c0815b02b42d39590815b01640568ca314a61ad2056c059015a329452d86b4815b0164065831d068a03ec0fe8247015a0ed41e48b9113861a32123cc8914521ad2056c7110bfe02b412393f1086102b6388884106164fc44af8ba107be02b43cd94aa848f2e442c18ca083fb319c50c86b481f7032c1d680588197016431b8648815b1ef48c2405980b2082460680cb0bb2302202cc07f22920d1402c807f015a170c64380fb068a016403f85c3015903ee1a28059107e0d1402c807f01f602b412381fd04d61bfc9e7949522a243846d5872122d109ae2e38c5083fb091c3da80ad02c20a6464086092b3617d429887b502c2169caa0896d0b8e469c5c485ab077a11f413581fd2385091e0568c770f6a17d4123943719de03c65d880f117b50a161058bba848f171c62740fb868a016403f80ad01f60a141238d40850b0d1441e8058848f05843de85c718ba2e6ca1b83bd0c122ef207dc0ad107a33bc07d94371a821ef45f48851177903ee2e38c5c815b20fca628c9f015a091c3d686ff0912143c9e7949520520a1407d90e0848f091ca629574841726445de40ad815a531464440ad848e531441e8ca50a5a328410580ac85330ef45c64247a98a) (ReplayFast.packedGroup 6 0xc6c82c83750fa2535412c40918de2426a046c24505f622bc1c3408782c22cc2042c7d306f5020613693fe80f31bfca4a4015802a01e404080eb22c2054c42091da8103005403c874b0eaa024407580ed24ee04bc3e9814f08a6107c2b6856f07ee1e2c903824d060e0204042883f03a603a41eb88f9127a13140f382b6810b024409780eb00f21f4c22980150ea249dc07f87ff083e0fdc040814f22be1d2c3aa830326e6211c04383b5083a462c14a81fe810301e493b8091025e1f4c2b7878301fe457c00a874b0e8256fc40c959080f302448af80910fa604bc00a80eb00f2021493981530ade1e2c8d7824f073220ec4208080810b024407580790fa604bc1dd862502aa047c9b9889080f303ac048814f0fa604bc00a81bd00f24e349399325010a2ffc043883b07ad02169c688410c4e2fc4073407981220c0c00a80eb010a0fdc0de814f00f20f4c1eb883b107e541437b87d3025e15b42b7878b240e027c09f820504061784139808d0442159204fc1ed29ed01e60488303002a03ac04281bd029e1f4c097818d010e20fc19086250c4e074c0ea837f057215b4067818b01d2027c03c825101cf354ca86409f8b0e0874357408781021bcc41d81e2810b06f409780e7010a4e349399377264a252c2b688410c4e14d45f88d530895021607383f7037a053c3e9812f010a0f4c1eb829d261220fc2b781f9023e4dcc3c59207013e007404385070465027e2b687d30cca027c92795da810b039c1fb87d3025e055c9b3811f06ae07842b680ff0ade095c3c59207065e00740438085040a08cc12987ff0e2e4de20abc0e707ee06f43e9812f0c4a189c4a5856d01fe1e0c3c587870a6a481c19780e9003a3a841198d5300f2112a075c0910fa6005412180eb06420cf2075c14f07ae0f4c0ae8055053a03ac09783bf038621e40598156848702443e9820d86420852102c66d1d4107fe46b8301195907ae121863c81d71bcc40480ea83c72064a8280fe81d71cfc075828283a315bc07f878b08b5071e3e2832083170e8c17482b90b72062c0e383a502de3bc478384cf0ec1071e7c58fbb1eaa0ccc7df40cf819e03747bd418b827604dc7c5417d8d9e165200ac01522be0242052c29d055a1b6200ac0151bf60294af2413f8ada012433240a5814a20f4ac840d9898a50443568daa814b036400a81d50c4a02441818845029e252c3ba90292b2e0294158811d86763e540ba8efc81ff1dc43ba856e81b3024406c80fe821b1314322810c81ff00540ea81d30c4a189c04883030a96211440a8817083215b421780490fa6053c4a584fb07a61e2c29a826b07be06f41fb813f0876111c3a6823502fa062c63f80ff0432481c9c6864b04aa513c840905f0a160f2421a81c7023a05c461a88c70cfe3f020c5c04903164e342d482550f92420425d957483170dec7e2892d229905f600a8625012215b4024843b0e9a111c0ea87d303a6252c3c5826b07ee06f41ef8535085e0c0c1c0837b081e086415480ff052655d209fc01503aa106404887d303a618944a5878b04d60fdc0de83df0a6a053c2b680490606211440b88150c4e152c09f818b271a2fc432585a907320954a27844b210219d411a850b0792504421a9575038e04740b88c35118e05f43418fc0823b40bc8168f6520563f84068811c838f071c61a88c702fa0f1469841c7ab260b020c5c1d50fa6074c312894b0f1609ac1fb83df0ada10bc1bd821901d242747e280fe82fb35240b08c30827f00540ea841901221f4c0e9862512961e2c13583f707be15b4217830307020dec10c80e9027e03fe63f80ff190d04fe2e18c9d194a03fe2a791ab0f764802074c049087e08a43a640db81b605d40b88efa81b73c3c0c38f9281b320f41e3402d8092244c234840511f2427421484210d1e03a200ac303012200b407f80d9002a036c98380eb224e15b418781c2802b0054893813f01ca0c3c2b6413fa24e070a06cc0ff0606024410a8015005a0cf4075821501fe0c0c048813f00860c3c8a8808328fe0a7415682a7095e0154424884b02ba1f1406c856b110a1e2c330939503e103fe01680910c4205f406d8215224e0c8498781c5038615b43bc87cf22a251fc26d80ff05be4dba0bec02d0c420244181817d224e0c8498781c5038615b43bc87c50f9e039423584e1108a342c26d80ff0a46205c26182df07f905f60168091067a04fca3f850f077d04fea5e809081d30814106405b8bb617246718d4a805b0c0c048802d00b60854424884b10121e943e2832881b70d3c0c5849a80b700b4181809100b6005600a884a80b70af401684b280a7405c0b88faa805b18a4983833d012218a42c79307060600b410a80e905460274422830900aa12fc37f9151091e0b2c0e3402d812218a42c7930703c6202410a8815005a0b3c294916f025e1f4c18683ad09f609540e1835900b61ab40f5878c805b00b40488629260e014c06d81e3042a205c32188090c16063409f81d111162374097814f061a0eb427d81c307a6016ca3f829d093a0b5c0be402d83c6202404886290b1e4c1c0ff8215102a205c016916f0a5204bc1d684fb04aa070c356805b03d626fa016c0910c524c1c3218215101216442c6858f0c1604bc0e1804322a2020ca3f892b0502057414e82a70fa60eb427d84c7259a0b5c016884f0ae9)))) (q (q (q (ReplayFast.packedGroup 6 0x293437084f908fe0adc38f912b2a0e0f7c59e89430156230c46091ed1156239c48f827f1262245c35d82c909aa1cd41798631070a08f2139c195119108863028711015609ca0cfc48f0036065404c8220831f40040c7905a8323140c0cf417f85124b040c8417ba03a40dc0bd817f1f3e3c6c960819d05110bf68de836e85f706f42b942e988c6050c42e424788de081433682468587531416142e3803e102c4e340f581ea0df419a887685bf0cdc7b04173896e05ca16bc61f21650b3e30b8615215d0b2e13182f104fd00365a8800d16f50b1e1ad856e858747d42d742c1858e120c48488a8855b0114929427389ae239cad141198232316207dd4e7009203ea137d2a1055a031a136c6e1094107be0f981ee833f06341368642832b09cc137419183223ec47a881ab1f1d06460ca8f5703223e7a0cac19f032a3d3a135c5fb0bfa34da080d4310202311a089c0af1171043e8708903244102be0578113194903663018c76815f17f42fb8c9680b702bc06c805a8127024c135408f8fe2043c3f8808f0bea17f45a242bf8922110401342b9a18642ec2a28fd0856f1b845df8cc118e63074133867f0fce24dca5a42b587ce2ed2158c72125364f7422387af0a6e1242156c08b02ad0aa610d88e4854b1b843778b98852f463ca0f8bba829f053c63b4295a5c2098c8764293a5820a22141c24505fa0e2a087c08f021d09b618c828884d7325c3008c7484bf17f412dc5f9169d02960ad81611649001e00380a484b3001c15f4255800e122a129c00709c5093e00384148487001c23d4235800e1f92110c0070585087e00383fc843b001c4d74213800e12e2101c0070a4107fe003821e83ef001c7fd41ed800e0d820f1c007273d0786003887883b3001c27a41bd800e15a20d0c00722b1067600393a08337001c9d24199800e4dba0c5c00703b105e6003935e82bf001c884415d800e45920abc0070db10516003878c828304b409f412387823042089c603191103b60768112823f056c0ac8c44810f021c58f41139b0217dc6c8410f9a26180c5a3410786360dea080c15b113103b62fe88c481d74b0408a811300de006c29d910501820a22074c4dd032a066c7f1405b815e016c2c981991fc903660d08592819f033c06c81ad034206d47b140d9819e067480e81a91ee1033e06780d907e6405a06cc195033e3da2067c19d20c502a600383708127180c3028c64801b105c006407d8a1e0362036c0430ac1016e0ca84de805f011c37440198be60d0a00bc7bf26b9002e237838280130f944534007802e001c4448008800f001c017801700121b1c35f825a800f005c00c800901d6002c20986cf0f0e1afc3b9805b10324d9c9b684c30b66001c083405b803202a2017c019005e005e00c800901d61b1c31986bf0c6a4dcc08f86a900da005cae4921b0ead005e00c800905c6006400480a926e618cc0758635023e1aa40ae801700b6383a036c019001202a49b9863301d618d408f86a902ba01b400b817926063b9c770861902ad01b6004800b08261b1c31a82b508364df4345948f22a24c3c873405b80124c0c0c38dcc805f00240f1921880330064004800b0826189c15a40198012189400480eb0c6618d4518815d107e189c98186a3012637340ba8e508013478400495e4802f03ac31a863301d2174c2e7810e801303ac3bd878700b604040048b5f2669002607580cf00920114305800b0c663b1c004851d024603b403e80170bae105c41f8afa802f006400b80eb0c661a44553867d1541002607580cf0092011c022800b08261dec36381ff03da106c23a800903c20e5c2a08e8b0c7d00260368009001600bc7738e2d03163b62080c05b0016104c15a810102823534152414181d618cc31a8a7514e219f453641238092011407580cf1d8e03b403e80470c6a29d4538810f0af63a2a080c043009213b40058413056a03ac0678ee11be6128c4998a5e80b703ac319863500b620fc351858903ed024e0058413056a078409185410201016e02d86210125048e07586350c66167467f8d611a05016e02d80930a3a28c2087c0eb0c6618d4670410189463b6a049c00b0826057a02dc60b01d6002c3bd86cf0f0e18cc31a86a3021e18a42d9805b2ae20bfc091854b0ade143c0a28101111e39b477382350126117c2a081410379016e087877b0f0e15ac36785b301d618d431986a32582397c2018d4300b607da080c0eb0c6618d408081e1073e175c2e08cf0821f03ac31a86330d46043c0f081f683ff011402480eb019e3b1c076807d0c6607b41cb839f15f107b676380eb019e012402286330c6a2aec57a8b051ac201f20abc0eb0016322c0ab829683c703ac6ce415782ae3b820f0c0eb0c6618d467180eb0c6618d46aa41bd801600bc7738df3007621820c5c541084d043e087800a82bf0ad45184157894a3732087c541287d03b6005863314c62a6420b8ab281d703ac8f095e481d703ac36787870b66002c209883d0c4203b2075c00b08261dec3c387890ee653ac41e80eb0c4e03b615a86ae81d720dc109883d0f121dcc3c3877b29d6182c075815f0c524b042b79571042e2d4c72f840281d720dc109883d0f121dcc3c3877b29d6182c00584130d7e190c31486af23ae1fd42868217011d03a66cb8cac81cf0064030810e819f01940318968813f) (ReplayFast.packedGroup 6 0x1e4c3da870703f64b8c1e582f90542246c0a1846321d654fc430402d8bc61b74383806b0d064c544b8891f0c321cd2012c7b504490016677849d00ea01e4002910d004a00540478176804b0014814877100f233bc106400580ee127403a807927e200146778809002a0094043808f0d3e0a740bc93070c5100963e98321067a13ec04d82a7053a05e41098629021a16342c8832503e2088c0244005879e01e403b8cef093a01d439680050fa60054190833d09f6026c04c8fb7012614d419e809d09f61f4c4048815028a00941b481270342014c17080f6804b14d4012813f0aea1644310802d05c500169f8807900ee33bc24e8075000a18a49838087802a023c3214005a7e20f3c03c807719de20f424e80750e5a146c087808f0c861a7c2818191224e0264153809d096a0004a7e8087203a40ec7b58fe9204240bc0668135000a4094945904303fa170c0f54093832a024a03cd3f100ee028c312862719de194c814883d093a01e44018075002a05cc3da81e3011e55044b8896f1242065c10485c318fa030c15542098b862f6a0cbc19718f1078e3ba877101fe15ac093914d03ae026c2624197a896326a0b9cc830b863282051c3cf00ee33bc1da883d093a01e403a80a302e60ed400a82090b861d945964173802a2f7c3da870718222cc40b6c3152a51028e00a8be9194205cc051816c82e72cec1f28c1a82db208c4b690fd0742306a051c26b1699024e04c82a7004e531c989872a80ef1cb424e807527e233bc00a81db002a05cc00a8643015a4c1c08a8b3300ee0af203cc10f00ea028ca9a8d3119de065c41e93d7180e307c59f8c7519862fb46438ccd192e024c40383150af601e2056c5030526190a051c0a32a6a307a051c0a319de2fb2051c075015a34c489d832d002a0ee40b6839b07fe4f5c0518c87021238046668bc1192e1ee41a3416d873603da056c32d002a0ee441e81db19620d5459f8c75039e02b4443913b178102b60b99431203901e6296862f0f7e228a03ac0ad00ea1cb403c884b079e092a03cc0ad00ea20240f18079021e0ffc07b821f02d9092e3d29596843f1f1c1e8416d83b61cb40b680a300a74774029416d83b61f1c3d288090652202419e819d02d9043e677801480f356f403ac48910121c04677807901360264125821f0e420054087880903c60f3c07b8079033a0ffc38084890136087c39082a719de20f43968815051643dc03a81d7022a05b6139817102da15f4043410fa79e43c48b4810e84e73e5c80b424b8ca633bc00a828a815b02b462a824b19de2f5a125c70104960f3c334843c8497092c1dc8c0884973184125883d18b9092e19687070f6a302400a83152a522ca211ecc9f0bfa2ce2100c07f082103de07b921f167d07e6125857e808f011c82a90530c26415a0f2c7d30485074609794c0801f111c007823d0ad9003e223800e833f1b3436280e502bd06660308198806f00dc0cf4195806e06520e1c037057d043601b810c820f00dc0e840e7806e1b9a05ac0370dc9025e01b920880ff00dc330407b806e0e4a032c0370c8d018e01b849080c300dc322405f806e188a013c037004d012601b807a808f0b3c16b90b0808b0114861861f2181011630a90be8087010c00a872d229231cca308045109a182c03f81ff0a19011641b85d518d1010ea7d8043105e20cc00a914918e231a4a4d867f175e33bc5c585531276245c0f28c6280874524636403783f2011c01b881b106609ca01bc037012e28a201bc037008601240fc82b0806f017c52d832f232e25c44738043009201140fc85ff05be00543d6804709d6025c030860b107a01fc08383cd040240a42a880371425018604b806100ca0d1407381c280bf010c02481f909d6025c144806100be018c03289bb016a0abc02381f905120124021883d1366041c100857b1329041e04b9334808f025c1448047042e0c02023c107008e0c1a0e1c1f90092010c02284ff04fe0b7a083c289020e0054180410785e6182c083884281cf041c2d14097809201142b6828900c2018c02f806503860ab44dd82b70b1e039c16a86250c860c3c04b42d583f20b52156c289038657444cf85c31329011e023801483870adc1568625008601140e142b786060adc17f430785120c0618389b883f30c0431381f8865f0bcc52343139e12068c7794289831a018402f8043008a075c144430f80c201948af85a0835f06bc7f442f383f2182c18082f31022018402f8049008a075c312856d042d07e60fc8300860f176c4ca4301808601140e1830085e7294c179830380be01840eb830180860114144898a85ff0184024804500ca16942b642f38086011441f81f903850ade0838014808f011c02287cd07f6183a158c4eb143109fe18990d684e7010c02484eb00c2017c023806300ca28dc50c8a5b2ac220bc41888fd147e292c523867f09fe0d4486c84d11f0d041e02380450f8e0e4408342698e12555a128c6050bf636420fecb6916d61a0c5b3400fa5ce46a412887cf0e4253748b1800f05fa14dc2c881fc847b4b9c8d48251055a049c44782b0825720e441b84f106fe20346658cc717d6294c60e8c85100e0c54a4d8bbf047a124c88290f10e4a16b4295853b192a00441ef87b90af609a40958eb1197209cc1ea423d8d8231cca4d8bbf0e16307413387cd100e)) (q (ReplayFast.packedGroup 6 0x7d417794c522be1be43d586570cba31bc6488679082611fc05587d90fb61d1c25582c905d22274996413f907e32042e193f1193d017e191839b002220fc6648803107a33143da88090f5a33bc1e6864f11620ce419f902917320f7c1f686bd0d861b6c65a8285052e316c06d81110c5a1c4c14a84cb0902162464f87d100be1ae40fb413b827e005409d413f802234c209dc83d107e036c2e18c9f17be326c650958b0c0a319c1459574826f04dc1288d2504be34e209bcb6d04b62e02077c80f06460ec436286cd0dae057c2774061908a0044426400597be1724008800517d620f4030400580222f543b2837f0b8e00145eb4061aa6a211202ac0e1063d004e6308011a8c220cc41b805501b60184077956f1996307464a80131946004430094c518e50046a30883301de307402a80db2ade20dc6658061192a004c6518c85298a004464a857b183a036ca4d8bbf07c2430c6398f8911aa140a009cc850f9a004c2fb8bbf0e4e0fe44778c730846532ca908cc081df526c07740fd983615ec60640ef81fa015406d9461106e176c6068c8317621e4407740fd90720972077c3c10e9e1ce2030c8331072518402a806104ba55ba030c13b2936036c09b8bbf0026328c0ff80fc80270f841338c8502c616fc62f80ef18e60184a458731002504de09d80db22be526c09f86df0bb631e40308c630b8a04da09fcbb50b822ec209dcc1d181a170460893d70bae302209bc0ef189d0156a30860b00b21f348be91e907f64524405812f061a18940ea856d083e03fc02a82fb0376072a021c04318dd021e2bc8087035e3daa09ac46b26a504ae2af81e4822b045406d40eb9bf603aa050c0a10b650456258906a821b09f40134085810a0e341c78048820f005406d40f982b605ea035c06b03a2077413a8279064e1a9a06dc0db1652176459640ef8a1e03e4a4f848912ae12f206dd3f11662170c59640a5864a1f72049cbd3015634e203cc079036606d40d68f58801b045400a81d701de4fbc04c8097001a024c77f81711e2d024e0ba8658801b024c00a81db0c4a075c07080c927de026404b800d273602940838175030e129c06d860b1f3a00a4267803b0286118c48393f911d6091411d824110ce3ee47da950f05024ffa083c093002a4e6c00693ef0132025c0eb80c901c20294267803b03b618940838ef91e023bec12281431dea06ac991898510a5041e00a800d27de026404b80db02e200ac049801527364fbc04c809703ae032407080ef014a133c01d81db0c4a182c09d8f0d1e3209142a1846310c24fe42a6849d021a4d1c78a40a5814a3bac0b88eec814b05d40c38f4e812700549f78099012e045444a407b8fa64c5c1bc40558f160b1a006c01503ae03bc07093ef0132025c1cc800d012641440e380a51012203c36486d3101601541bf84ef011e3ae2006c01503b64fbc44a883d02560c8ca3083af06ba01ec6d2915f298a4fc427885b10b5e0b0c1ee9299093214ec0138505001901ee00a81db112a20f40958323075e0d7c1ae9461101e1f1c9f787fb271a08d409a810707ba01ec92392c526e21aba03dc07b0d5d04d604784eb0caa1034226412b87ae0dfc08e400d8256003408f8c96825731d408fc43116c100362ff86010019046e65084a91935044666483ab0479017e2da805e808b01148308d7520c500365ab800d1685008600d80210fa6050204dc12f27a6005203dc489134a026c03d410f85b65142086cf1309463c5a07ec833025503d609b80f480d70fdc0354069863601a2073c6d5033d03563be80fc819b035443683e3162d030e94e82548147047c05140b585a245aa052c80d0b5e1df40cd40a3814a2db204ec0e10372165a04cc071288d024ea4687c704b1021e279807980f206ac0d38f5e80f33da40d88fe480eb00545ed8825165901ae391823103ba07441758445016e039a034c8cd26c607740e8821b081a4b5a030c3e1090617ec0b1876d0ed21d6c3b1876b293900b60168c8118f220fc2de8c7a805b54d401688332bc900b6643806118f201a40168c7d002a1eac404832325e2014c0358c83171a2cb45d887d10f6a1b8c2fe815b04c60f9c0a291170eee14ac10c867905825194631406b80a6320c5c68b2d176231fc3da86e307ce1322034d441107a31ea030c33918fa00b60168c87288220cc63d405382222e32016cc7900a600b40348b8d00d601844b8957f029d01860298c79005a01a45c6806b0cf631fc3e186790e0e1b7431d862d1012247c23b8c4f0dfe01845d8826307ea318c32a909b00ea0052030c27703820fc4391822d00c2055a035c67b18fe31e42f186dd165a01e44b888ab00d611dc6274079965a4b7403bd2f1176101ae37f87c30cf21c1c40488e7123e01ac1788733176209dc39192930656055c21788d318c501ae37f8707101209a4631848906561954101826104322ec41f382c480d3178c36e806b127624dc48a90eb2396208cabf87b307be01a203ac809079a0c740fb406980d202d463b406b8e0e4f0439b955f189e1bfc5c68c6305e212241018bb080d32e349718bda805b00b464140538dba31e463d883d19061ed43c9868300a6046c49d89150c8201a45ed81fb171901a61e6831d1025014e64187b50dba286c50f8b8d05ea0bc417b806900a62f6c1e6831d22b612a4a9e40538d06) (ReplayFast.packedGroup 6 0x101a07ec00506a503c6002858081bf00141d740d9800a347206ac005136d01860028060819f001458940a1800a0f6204dc005177d02560028bf2810700146b44077800a360203ac0051a1101b60028cc680d700141eb4065a836089c06f8049045644847db8083026201b403182010385017e09685330b6607a4050405b81a6033c0c6819d00b64b044da4059800a211a029c00507b9010e2e4830a80630014ac8402d800a328a009d0411fba05bc7a44005800a5794029801300ca03c2009c05f00260b34029401380d61e9401690290026014c02c818d0062173c606402d80a6004c2e98059002a010c604401380260ea40294013802600b403a94c519de2e2a016c07500d61e94814839b005a014c2f487bd239625bc47d897111560164a62828107a60e443e3831b18c646dc08b93ab06f60f7c1fb821912462eba03ac07500a6004c67785cf171901d6029806b0f4a40a41cd802d0bd21ef48e58971123e25bc02c880905021b8c1e9826905e2173c5d8806907ee094c06a8c7e80d7001402f802d1036212a02fc83b00a6531402f85cf18c5017e0328053005a4fc422a85ed0ba631746278c5105b225bc47d9531023100b6002802d0689010e1a58058805b017c0c18059002a33bc9eb848d298a20bc41885b300861df48be802d0bce03c2016c005061211542cd90a70b9e00b202fc207105e0014a6288310a3e061402c80152a0e07fc38f80430b36115486e85e718ee31446488c9304da323a02cc07501b6073c00281db002653149f880770a3e0614035805f01b6202402c85330f8a090a009d3f100ea004c21240779076017a03ac00527e231ec00285d918a901ae417805f80be00141a28065000a11542cd81db01b6073c8374065800a0d149f8801303fe109202fc005068a036c00994c50bd617bc63281ff17b10166835855d0999014e0028344806709ec08683b280630f34083402d80a63202009c32d002a00141a280db000a076c05685eb0ba616f42e78c79189e4f5c63b40098c0617f464440058026002401680050ca604ea002c0310012004c41e881500b200145cd83110066306a002c059102a00b400480050622170c5c8400580621ed402c8817102a0ed402f8707005a0024009883f00ca005406d80050b8605b460840658f2a1ed45c28b91170e0c542978765076e036c5c180652b1613a45ca8b9700d60aa2032c5f50bf22e3c18b8b8a80b3004c00a80590b8600b202cc0db00ca0a0402f80310e0e00b40048013107e20f46088ca102764bc415a8bb5041e4b1c131805912e1019614080132a9d00c601680090061016637183b5114a247c0f7828c8063004465d402d801200b4606800900260044018403397d232841dc8765020d00c663c8075190d002601985d900ca457c02f80590e0e00cc01880db00260364aa08971114a31dc5ed8009181a01dc63191050eea4bc41888bb12a922e3203bc0db09f211fc110807680cb00cc41e85d91905016600883e90067004401993f118c100ce01880db0066181430193f118a243c46264033a2be00cc9f88c508067017c3838013107a1ef440e93f117ae3174627879712de245c47a805f021214fc8b3852d0af6152433c8413244e4fc462b4031802a004e009834b107a182c02c81ff02e6182c009834b00b207fc0188cef0f6a00cc6068b8d18f20ef40b085c70c12313c5d883f700c900ce30580130696016402f81ff00621c1c677883d0b8630445c88265077a02541ef83f7103e2ed444f89370aa600cc33c95791ab90256305805903fe0194aba4031802200c40ff8d3080cb04bc0e2809b0c4a189c0e981d5071a15b40a588f9098900c6009834b0c160162009c0110062019465293f1002200c464385d90025019600880310b86321a018c0db19de017c0188065012a04444b690fd01fa0ed408d81ff027e30342e18c10827f1d948858b908237303c8858b8e81fb017c032811119de1eb441e86532052112407e41118f6a463caa0952307ca17f46058c0f21e2304207ec7b5063612a46468c5703fe31f42df811a812b00c403280db0f5a20f460d8c9303fe320c65087650b7e0ed48148c5c80cb017c67787ad107e20f41e6864f11620ce419f902907be1af436d820b00ca324c62e81ff190616fc650406586361ed496389710952247c6468b950fa6154c16585888063193406d8cef107a00c404a8c1a8063019406d80310f7a017c3838603103a25b487e896f122e23ec18d8cef0f5a442c5c48b8d20524f1c2ab9167076a0e0408b867f05da2e5ca578b82806301943de805f0e0e036c301881d12de245c47d8971114a33bc3d6832d107a27e44fa8b8718121bfc81483b5181a03f429693c722ce4c5412491f70cf21a1c60a94570062195a032c15101b633bc2ec8064812b0f6c5cd406587b62e3202fc83f00be30640088cc9107a33143da806501b60f9404a8be7062a0ee43cb87a10eca1dbc6378c9f0a56441204ac06501b620fc02f8c19002233246778b99077a0f6c3b28c9103fe327a032c83f00be182c00a805903fe0d9202fc05f002a0c8c41f8095076601941b24095907e0e6c008811101b620f4662805f17ce1e5c66487b5148229141ef83eb25da2eec4b8896f0e26238c45288ab122e54d45cc83c304c604fc62d85c706620a9404a8291051e327c65a81f3047e))) (q (q (ReplayFast.packedGroup 6 0x40ec80e81a1094a187c14d81c90a8a3e7a019c01900160b6c00083730036008c2a5802f293608c41b58013000e005c8908051009e007c019805f007a35b4048814507ca033c56d81632066410c2e08056807b00040208f45207a05bc9608fd680370004003801722420c6401e801b27ca1ada01ec001002e0c6400391212a321ada017c00b04620b6c00b8007008242f4017844f08a201cc9c8402f801608c4003804105b642f484e8ec500020dac16e8019002615dc00b80b52242152c2b381e5037a00bc00f808b1ada1fcc0408120805f42ec003801722423cfc02090bd002615dc0008003009a54640b290c1008a129414d81c905710066024800a8027005c0058007000200641b6836b0026449c017856308da052448e402f80823f5c0208007002e44847a2816f2079004e0008019224e001c00b9121002500663d680170016001c000804106da0dac1b18373005e006448e8231053211b47728242805f1eb476b90db02ba04ac9d740198ac63b940de4017802e02c400582d1057600040dc804b009a01041b18125025e089c118802f20ce413c82b83950b0e04d48379071086e0062017c0010016005c118812f016202dc003802f007a427c8728135138d00f601780010016005c115812905ba010476b903d28fe066407c402f808200bc00080170162002c1b18125044e0b44118812f06e60aec00383950b0e04d414c803d206605a479b403d807a05a47278243002900f6025804d1e923d1c7a58f330e6600663eb88b6802f00040df80071a66006400b80832071005e0008019000e34cc00b8041005f40f40b48f448033001c00081bf037201048339063002f06fc01e8041014e276c50b812f28aa289c89580cd14b2257c3de80191459002e00380010016005c0dc9300802f00fc824803f000e002c69980ef1e5d002e0058015002e00fc000800b037e06e48249025000e538401787ad007e0104845909f2112421c747800102ce27e47de839d210a01a41b391cd069211b49ba908320e6196c8478af7212100be005800129c200fc0df908703724124812816713f23ef41ce908506360d041bb4017800204bc005c03f0016001c8908140801702740004007807e002c00394c501ce409405e808c800f010401f800b2116139c81280e7298a000400b9087000e41240dc802f00ce0f840b189de800f00fc0058065210a010484584e509ce001c812406792f60f8c87189bc800f3a3c0b480071e5d019601f800b002e421c020908b09ce40940738001073a00bc0b59048805f2ea40dc898307ce438c5074017807e002c00081bf204a039ca62808c801700041b68001001602f405980b9002e452401740178e7a04940948016805f039c00580bd016602e4000802f0f5a0494094812f002e033400580bd01ce531402090bd2072091c8b488730cb62b240b08a0880930d8c000402f802a002a00bc229045e03ec024806308f200ba005c0e7298a00041b1837311de019418c800b1342005c1188066802f000418c80bb002e2b6c4f980a5141d005e01e803f0082035460b8a03140a1c34298801681ab0f9481c840102c627ba05dc0d9007e01044c180d5133226744de897f13560c543ce85310f7a1c3449240a582c6225a048c03f008226f433389aa80175314073800b011b27e4516816301b5019ea0d86b701c222d49f2400b800201941b988ef06c60dac0738041207240f4727903309ce1384272800b00ce0b4407b4067a08640fc7279039205e1ccc04680670eae23fc048408d8096013415d8081065a0232032c06500020dcc81c88ef01ce04fa032c0010296158c27084e706c60dcc011812700ca038c08d88ef01ce02940e180bb0e7a3a8407b81218096013485190ab21863cfc83c90c50df60a1c3eb8282814b00040a584e106c60dcc011812700ca23bc1b580e7273a079c0528115008e418c041c1691e7d011e00085670ac618a409681df008e06f40f281c90106048482283350c3e41fa0a5c00106c60dcc011812700ca038c020903d217a42947a2814b003a4e740f380a5017e419c83e80e503260a1c159897882970104000836306e6008c09380651e8a42f481e88ef01ce052c03f80bb01ed052e02080011dae0794893816f1fad051601f8041182e199c50740e7a5e20004073836d028a03846af41458002039c0df941b007e05068248f2f007e03be0b4902481cf000407380e10372572c05f40e781de039c407800109ca139c1828007800e4542073c001008240f4073814120ce059c07c8fd7253e449a0a0c0e1037211648cc40e7808240f40008323076609c407381b920ce03e60b491511e8903be07784e10b3e010401f908b06da0002077d4c5145a03bc879880f01f22622077c00101c206e497880ee827f27e44c483e514b103364fc89db07c62962041c0cd13e501d6218811700ea1764041413b89c24c0209bc6c90daa0b92088c11103fe0012084c60b002a07fc084413181420764029412d95d627841f18a0681c702d407182d1049a046ca28411f803a022c10e821081e30c6c1a68039069a03c2083c1070689018639680608047008c00d812d0a25046e00782fc82330a7c02940e981d2063c81b4005800a04da08bc005023d04460028b608127001404940a3800a028a086c00506fd03b600280ec8213001410b4107800a) (ReplayFast.packedGroup 6 0x5c242400b803a000a003c107006e036c0008003034e06ac0108007013a003a003c015000e014c07e80571eb9002606d800902b63292001c0210006051c96080228007000c000802101b605d40b88313069a3d5c0d18f8c80070084006819d28862252000c021020e000c000862520810006001800d0042041c01480010c4e40fc06880d71ed6067478d4001805e004c0108003003e0004083801b029a0d3401a800b1e3640fc02e88f30c160184856401b803600bc0108003003e0004083860b1f3e009c8ff858b120221d4005814702a63fa48198133048a042c1968897205e046481b400b8006008406d939b03ae40bc0708245047240cc812835d06c6002a013c0031f3e006c009800d00420184013806f028e054c7f490330fae03d48219021006622540c48045054e40da013c0030042008e04c93ef012e225200dc003004600ac014802f004e15ec0108003003e4b049cb801b1fd203cc173402f800604f409c8f9f25823fa2015c003004203240eb814d004500a60018021020e118c313903e804f000c013801b0047150c7cf401b8006003401080db029a4b04a21939b0036002c1228022804f0084001801f0002003406d885d1176150c7cf92c1288637ec005832d0712008e0f6903280270084001801f00020034083860b0faa18943138037208240fc2318013205e037439990430fd61f843fc9033028609148ff854303363e7a00fc02b00523e7c1a68f1a800300ec0008f6a8027000c0108107006e004c9cd814d1f3e22540c482a3206d007601080e10039000e010800300ae000c00cc021013a0012001c01f004e008407081d702aa041c4168011001a067400193ef022600642b6802305b604ec016c1810979009e00f8005801a0084083802327e2010c008831b0f5a036c076800503ca1f4c287807d007a14d40cd82d300c21ea49a788208047041c242843100225314088842c803f041c06d8015003e003c011800700624fc48d28025a98a01d2011c05301fa013c7b3400f802a0c8c978801f0006008404c810701c23b2c98080bf01120ec402980070f8e0dec087800f003b20b408940038006007400a40038042036c0058ecb01c2075c0aa807b06ea510c0838011001a0c6c01c89a1000641640f392f105ba1df4050802302060874031808e8047441402a400d804a393c011880d1016008406d800d04ae02ba006c80f002a1e0c06d939b03ae03840068dd50362384a012c80f002a203440587830ef2008408380db0202056c0ac80a30246009475c8131009217740258c08804b203440780db0012181412b8c2b10e2075c07085cc8047008406d80231d8a393c0d481a51be2027471540238042036c01181ad0356069c70f809d1bc5008e01080db1c8206cc0da8e13013a3752010c10701b600440108485085a53148af8117015900869f88030802f0604023400d83161eb4054836d026d002e03c8086800f008c02c8007007e008c31b800b00860012005c80f29060c8c31b802300a20fac01f800704e20ec400580db015a0734a4688d5001a053444a82a70086036c00b809b005a056c0db88970129005e06d8ca50126056c7b5400b80c2009c06d87b3005e0014056948d27de0134006814706f6002c01280170f7201da005c1470ada0084a8684852bb6002c353402f805e1ed46b1402f8f66018406d8ccd0f7600942e48d8d0642348c5e3802f015618141378f6b02e23d5a003c04100460184013803f00a20fac31b80db2906203c2d880070d9609bc02d817e8083008c01f863729060414020805b801a01bc8af93f10b6201d40be88948083008c01f863701b6457c05693f100e900fe138804100c209c4407803f09090106030804080a309c48cc401580d6016c00a80db00a2043489380e880b70854028c10d00d6014481b800d029a1bb2028c10d002a036c028804f00af051c0064051821a00540288e3d1ece067402b814d0239015e08680511ece038400a81d680a3043400a80db034e00340a3814d1eba38740ce83a6809f06ac0d88fe2809b0554006404b8c4e05341a6939b134a4e3c11b834913810126321889501324fbc04b815301e1004e39693a68017004c00540478196002a022c0c300150106127800a807f0784005403da49e002a01bc841001500ce39d800a805f1c5c00540278dee002a011c011020d007e1f7801d8646037a00dcffd205e068c7bc401986360212009c7030025005e0088ccc8027007c01b400b9902176c0364007831a03aa001c09f03f22682000c001000e002c00b800326024a841b6836b07660064009805b131100663648ec501a6019c4c140138016000400b800700060db4063801d018a01c4119912b06d64a841d9891d243a4c0400985770082006c00c8567217a18a409640198016000400b800700060db4063801d018a01c4119912b243a4c0408a836b25420ecc1b9891d0032004c2bb80b5224223342b582050cde047c02381208037002c0008017000e000c1b680c7003a0314038823322564874980811506d64a841d9891d0032004c2bb80410c3e011483385670cde011c466811e8007006c00985770002002c1b9822b006601fc2b5801905b6008c0138405002e001c06080e52a32049c2a5802f293608c48908003009a4bc402f8115007a02440a283e502c62b6a01ece4f1e36)) (q (ReplayFast.packedGroup 2 0xc40848003001a008408386250022189c000819d01c20274416801d0ada00b42424001800a018401081070c4a036c0008003034e06ac0068007001203fc3e2817103363d32004c1070022000c000800927e20092003c02100ae006400140058006001c002810700220084070800d033a001c083800b03fe) (ReplayFast.packedGroup 0 0x20e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28495 : (runProg 6 (evenMask 217) (s28495,get4 s28495 0) p28495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h77 h78 h91 h96 h106 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28495 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 (R u53 Z3110 53) 57),(R Z7254 u111 111),(R u1 Z8 1)⟩,⟨Z888,Z4386,Z888,Z888⟩,⟨(R u1 Z1663 1),Z5408,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2419,Z6133,Z2419,Z2419⟩⟩,⟨⟨(R u1 Z186 1),Z3427,Z7568,(R u1 Z186 1)⟩,⟨Z1076,Z4522,Z1076,Z1076⟩,⟨(R u53 Z1879 53),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2673,Z6410,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z428 65),Z3726,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,Z4694,Z1212,Z1212⟩,⟨Z2040,Z5695,Z2040,Z2040⟩,⟨(R u117 Z2788 117),Z6743,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4066,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1394,Z5056,Z1394,Z1394⟩,⟨Z2256,Z5816,Z2256,Z2256⟩,⟨(R u121 Z2939 121),Z7010,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3234 u64 64),(R (R Z7317 u77 77) u111 111),(R u65 Z31 65)⟩,⟨(R Z942 u27 27),(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1744,Z5521,Z1744,Z1744⟩,⟨(R u128 Z2497 128),Z6202,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨Z277,Z3528,Z7650,Z277⟩,⟨Z1114,(R Z4568 u106 106),Z1114,Z1114⟩,⟨Z1931,(R (R Z5629 u32 32) u96 96),Z1931,Z1931⟩,⟨Z2707,Z6486,Z2707,Z2707⟩⟩,⟨⟨(R u91 Z522 91),Z3780,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u121 Z1271 121),Z4973,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2078,Z5725,Z2078,Z2078⟩,⟨(R u117 Z2844 117),Z6783,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z715,Z4094,Z715,Z715⟩,⟨Z1470,Z5134,Z1470,Z1470⟩,⟨(R Z2292 u106 106),Z5860,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2955 57),(R Z7066 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u128 Z3307 128),(R (R Z7389 u77 77) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4453 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1802,Z5559,Z1802,Z1802⟩,⟨Z2582,(R Z6260 u77 77),Z2582,Z2582⟩⟩,⟨⟨Z329,Z3593,(R Z7784 u111 111),Z329⟩,⟨Z1135,Z4618,Z1135,Z1135⟩,⟨(R Z1974 u110 110),(R (R Z5645 u32 32) u96 96),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2739 117),(R Z6589 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3832,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1326,Z4993,Z1326,Z1326⟩,⟨(R u46 Z2147 46),(R Z5758 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u128 Z2894 128),Z6856,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z752 u77 77),(R (R Z4138 u32 32) u96 96),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨(R u14 Z1510 14),(R (R Z5246 u32 32) u96 96),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u46 Z2354 46),Z5994,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 Z3026 121),Z7116,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3355,Z7456,(R u68 Z161 68)⟩,⟨Z1023,Z4478,Z1023,Z1023⟩,⟨(R u4 Z1834 4),(R (R Z5597 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2623,Z6322,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z365 68),Z3651,(R Z7840 u111 111),(R u68 Z365 68)⟩,⟨Z1176,Z4652,Z1176,Z1176⟩,⟨Z2010,(R Z5666 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2756 53),Z6666,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u14 Z609 14),Z3875,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u91 Z1374 91),Z5027,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2223,(R Z5782 u106 106),Z2223,Z2223⟩,⟨(R u57 Z2919 57),(R Z6914 u111 111),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4227,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1567,(R (R Z5345 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2403,Z6066,Z2403,Z2403⟩,⟨(R u128 Z3083 128),(R Z7176 u77 77),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 (R u117 Z3136 117) 121),(R Z7275 u111 111),(R u1 Z15 1)⟩,⟨Z897,Z4399,Z897,Z897⟩,⟨(R u65 Z1694 65),(R (R Z5509 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2425,Z6146,Z2425,Z2425⟩⟩,⟨⟨(R u65 Z213 65),Z3465,(R Z7609 u111 111),(R u65 Z213 65)⟩,⟨Z1090,Z4530,Z1090,Z1090⟩,⟨(R u117 Z1900 117),(R (R Z5617 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2690,Z6426,Z2690,Z2690⟩⟩,⟨⟨(R u14 Z459 14),Z3735,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1230 u96 96),Z4706,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2053,Z5707,Z2053,Z2053⟩,⟨(R u53 Z2809 53),(R Z6761 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R (R Z4071 u32 32) u96 96),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R Z1418 u27 27),(R (R Z5115 u32 32) u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2267,Z5823,Z2267,Z2267⟩,⟨(R u121 Z2943 121),(R Z7028 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u128 Z3244 128),(R Z7333 u77 77),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z952 91),(R (R Z4436 u32 32) u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1762 u106 106),(R Z5532 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z6222 u111 111),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨Z291,Z3538,Z7695,Z291⟩,⟨Z1120,(R Z4586 u106 106),Z1120,Z1120⟩,⟨(R u46 Z1942 46),(R (R Z5633 u32 32) u96 96),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2716,Z6510,Z2716,Z2716⟩⟩,⟨⟨(R u91 Z531 91),Z3789,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u121 Z1279 121),(R (R Z4979 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2082,Z5732,Z2082,Z2082⟩,⟨(R u117 Z2848 117),Z6791,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z719,Z4102,Z719,Z719⟩,⟨Z1474,(R (R Z5222 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u46 Z2299 46),Z5867,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z2976 121),Z7072,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u128 (R Z3314 u96 96) 128),(R Z7420 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z4458 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1813,Z5572,Z1813,Z1813⟩,⟨Z2600,(R Z6272 u77 77),Z2600,Z2600⟩⟩,⟨⟨Z334,Z3611,(R Z7800 u111 111),Z334⟩,⟨Z1155,Z4627,Z1155,Z1155⟩,⟨Z1978,(R (R Z5649 u32 32) u96 96),Z1978,Z1978⟩,⟨(R u117 Z2743 117),Z6606,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3839,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1331,Z5005,Z1331,Z1331⟩,⟨Z2160,(R Z5762 u106 106),Z2160,Z2160⟩,⟨(R u128 Z2899 128),(R Z6875 u111 111),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z756 u111 111),Z4154,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u14 Z1520 14),Z5292,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u46 (R u14 Z2358 14) 46),Z6010,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R u121 Z3036 121),Z7126,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3382,Z7474,(R u68 Z165 68)⟩,⟨(R u53 Z1041 53),Z4490,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1848 68),(R (R Z5601 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2647,(R Z6338 u111 111),Z2647,Z2647⟩⟩,⟨⟨(R u68 Z372 68),Z3689,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1180,Z4670,Z1180,Z1180⟩,⟨(R Z2024 u111 111),(R Z5670 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2760 53),(R Z6702 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u14 Z654 14),Z3880,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u91 Z1379 91),Z5032,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2235,(R Z5788 u106 106),Z2235,Z2235⟩,⟨(R u57 Z2926 57),(R Z6923 u77 77),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4262 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z5349 u32 32) u96 96),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2407,Z6077,Z2407,Z2407⟩,⟨Z3088,(R (R Z7185 u77 77) u111 111),Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R Z7295 u77 77),(R u65 Z21 65)⟩,⟨Z911,(R (R Z4422 u32 32) u96 96),Z911,Z911⟩,⟨Z1706,(R (R Z5513 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u46 Z2458 46),(R Z6170 u77 77),(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u14 Z242 14),Z3491,(R Z7630 u111 111),(R u14 Z242 14)⟩,⟨Z1101,Z4542,Z1101,Z1101⟩,⟨(R u117 Z1909 117),(R (R Z5621 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2697,Z6442,Z2697,Z2697⟩⟩,⟨⟨(R Z490 u106 106),Z3741,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1234 u96 96),Z4730,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2059,(R Z5716 u106 106),Z2059,Z2059⟩,⟨(R u53 Z2820 53),(R Z6769 u77 77),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z707,Z4080,Z707,Z707⟩,⟨(R u91 Z1424 91),(R (R Z5119 u32 32) u96 96),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2275,Z5837,Z2275,Z2275⟩,⟨(R u57 Z2947 57),(R Z7056 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u128 Z3292 128),(R Z7343 u77 77),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z961 91),(R (R Z4441 u32 32) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1771,(R Z5545 u106 106),Z1771,Z1771⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6236 u77 77),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z315,Z3550,(R Z7720 u111 111),Z315⟩,⟨Z1124,Z4598,Z1124,Z1124⟩,⟨Z1957,(R (R Z5637 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u53 Z2726 53),Z6549,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z541,Z3806,Z541,Z541⟩,⟨Z1299,(R (R Z4983 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u57 Z2095 57),Z5742,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2875,Z6819,Z2875,Z2875⟩⟩,⟨⟨Z723,Z4110,Z723,Z723⟩,⟨(R Z1498 u77 77),(R (R (R Z5237 u32 32) u96 96) u106 106),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R (R (R Z2345 u77 77) u110 110) u111 111),Z5962,(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R (R Z2345 u77 77) u110 110) u111 111)⟩,⟨(R Z2998 u106 106),(R Z7079 u111 111),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3319,Z7432,(R u4 Z147 4)⟩,⟨(R u68 Z1006 68),(R (R Z4463 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1817,(R (R Z5589 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2605,(R Z6286 u77 77),Z2605,Z2605⟩⟩,⟨⟨(R u4 Z341 4),Z3633,Z7806,(R u4 Z341 4)⟩,⟨Z1161,Z4636,Z1161,Z1161⟩,⟨Z1995,(R Z5653 u106 106),Z1995,Z1995⟩,⟨(R u117 Z2748 117),Z6630,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3859,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1337,Z5011,Z1337,Z1337⟩,⟨Z2198,(R Z5767 u106 106),Z2198,Z2198⟩,⟨(R u128 Z2903 128),Z6886,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R Z783 u32 32),Z4175,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1544,Z5309,Z1544,Z1544⟩,⟨(R u46 Z2362 46),Z6034,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7142 u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3390,(R Z7486 u111 111),(R u68 Z169 68)⟩,⟨(R u117 Z1058 117),Z4496,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),(R (R Z5605 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2659,Z6362,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z379 68),Z3694,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1186,Z4676,Z1186,Z1186⟩,⟨(R Z2028 u111 111),Z5681,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2780 117),Z6721,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z3884,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u91 Z1386 91),Z5036,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2239,Z5794,Z2239,Z2239⟩,⟨(R u121 Z2930 121),(R Z6943 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z859,Z4310,Z859,Z859⟩,⟨Z1593,Z5364,Z1593,Z1593⟩,⟨Z2411,(R Z6092 u111 111),Z2411,Z2411⟩,⟨Z3092,Z7193,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3209 u110 110),(R Z7300 u77 77),(R u65 Z25 65)⟩,⟨Z917,(R (R Z4428 u32 32) u96 96),Z917,Z917⟩,⟨Z1734,(R (R Z5517 u32 32) u96 96),Z1734,Z1734⟩,⟨(R u46 Z2465 46),Z6182,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z264,Z3501,Z7645,Z264⟩,⟨Z1107,(R Z4556 u106 106),Z1107,Z1107⟩,⟨(R u117 Z1917 117),(R (R Z5625 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2701,Z6466,Z2701,Z2701⟩⟩,⟨⟨(R Z514 u27 27),Z3763,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u57 Z1254 57),(R (R Z4924 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2065,Z5721,Z2065,Z2065⟩,⟨(R u117 Z2834 117),(R Z6774 u77 77),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z711,Z4087,Z711,Z711⟩,⟨(R Z1446 u96 96),(R (R Z5123 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2287,Z5854,Z2287,Z2287⟩,⟨(R u57 Z2951 57),(R Z7061 u77 77),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3298 128),(R (R Z7367 u77 77) u111 111),Z88⟩,⟨(R u4 Z976 4),(R (R Z4446 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,Z5551,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6250 u77 77),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z322,Z3585,(R Z7760 u111 111),Z322⟩,⟨Z1128,Z4607,Z1128,Z1128⟩,⟨Z1969,(R (R Z5641 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u53 Z2735 53),(R Z6560 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3827,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1316,(R (R Z4987 u32 32) u96 96),Z1316,Z1316⟩,⟨(R u121 Z2126 121),Z5752,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2883 u64 64),Z6842,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z736,Z4116,Z736,Z736⟩,⟨(R u14 Z1506 14),(R (R Z5241 u32 32) u96 96),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u46 Z2350 46),Z5978,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u57 Z3002 57),Z7095,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3341,Z7442,(R u4 Z155 4)⟩,⟨(R u68 Z1013 68),(R (R Z4467 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),(R (R Z5593 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2609,Z6306,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z351 4),Z3642,Z7821,(R u4 Z351 4)⟩,⟨Z1167,Z4646,Z1167,Z1167⟩,⟨Z2003,Z5661,Z2003,Z2003⟩,⟨(R u117 Z2752 117),Z6646,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u14 Z602 14),Z3866,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u91 Z1368 91),Z5021,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2213,(R Z5776 u106 106),Z2213,Z2213⟩,⟨(R u57 Z2914 57),(R Z6901 u77 77),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4202 u32 32) u96 96),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5341 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z6046,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨(R Z3073 u64 64),Z7156,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3420,(R Z7536 u111 111),(R u68 Z173 68)⟩,⟨(R u117 Z1065 117),Z4512,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1863 68),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,Z6378,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z415 65),Z3718,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u32 32),Z4684,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2033,Z5689,Z2033,Z2033⟩,⟨(R u117 Z2784 117),Z6736,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 Z663 14),Z4051,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u91 Z1390 91),Z5045,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2243,Z5802,Z2243,Z2243⟩,⟨(R u121 Z2935 121),(R Z6979 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z879,(R (R Z4371 u32 32) u96 96),Z879,Z879⟩,⟨(R u91 Z1597 91),(R Z5381 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2415,Z6110,Z2415,Z2415⟩,⟨(R u128 Z3096 128),(R Z7224 u111 111),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u57 (R u53 Z3116 53) 57),(R Z7262 u111 111),(R u1 Z11 1)⟩,⟨Z890,Z4387,Z890,Z890⟩,⟨(R u1 Z1668 1),Z5409,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2420,Z6138,Z2420,Z2420⟩⟩,⟨⟨(R u65 Z202 65),Z3428,(R Z7585 u111 111),(R u65 Z202 65)⟩,⟨Z1077,Z4524,Z1077,Z1077⟩,⟨(R u53 Z1885 53),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2677,Z6414,Z2677,Z2677⟩⟩,⟨⟨(R Z436 u77 77),Z3729,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1221,Z4695,Z1221,Z1221⟩,⟨Z2044,Z5698,Z2044,Z2044⟩,⟨(R u117 Z2789 117),(R Z6745 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z4067,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1409,(R (R Z5060 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2258,Z5819,Z2258,Z2258⟩,⟨(R u121 Z2940 121),(R Z7013 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3235 u64 64),(R Z7322 u77 77),(R u65 Z32 65)⟩,⟨(R u91 Z945 91),(R (R Z4433 u32 32) u96 96),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1750,(R Z5522 u106 106),Z1750,Z1750⟩,⟨Z2498,Z6206,Z2498,Z2498⟩⟩,⟨⟨(R Z279 u78 78),Z3530,(R Z7657 u111 111),(R Z279 u78 78)⟩,⟨Z1116,(R Z4572 u106 106),Z1116,Z1116⟩,⟨(R u46 Z1935 46),(R (R Z5630 u32 32) u96 96),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2713,Z6502,Z2713,Z2713⟩⟩,⟨⟨Z523,Z3784,Z523,Z523⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4975,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2079,Z5729,Z2079,Z2079⟩,⟨(R u117 Z2845 117),Z6785,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z716,Z4096,Z716,Z716⟩,⟨Z1471,(R Z5149 u106 106),Z1471,Z1471⟩,⟨Z2293,Z5861,Z2293,Z2293⟩,⟨(R u57 Z2956 57),Z7068,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u128 Z3311 128),(R (R Z7395 u77 77) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4454 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1803,Z5562,Z1803,Z1803⟩,⟨Z2585,(R Z6262 u77 77),Z2585,Z2585⟩⟩,⟨⟨Z330,Z3594,(R Z7788 u111 111),Z330⟩,⟨Z1137,Z4622,Z1137,Z1137⟩,⟨(R Z1975 u110 110),(R (R Z5646 u32 32) u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2740 117),(R Z6590 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3833,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1328,Z5001,Z1328,Z1328⟩,⟨(R u46 Z2149 46),(R Z5759 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u128 Z2896 128),Z6861,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R (R Z4140 u32 32) u96 96),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨(R u14 Z1517 14),Z5267,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u46 (R u14 Z2355 14) 46),Z5998,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R u121 Z3027 121),Z7118,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3357,(R Z7458 u111 111),(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),Z4480,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1836 4),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2634,Z6326,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z366 68),Z3675,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1177,Z4654,Z1177,Z1177⟩,⟨Z2013,(R Z5667 u106 106),Z2013,Z2013⟩,⟨(R u53 Z2757 53),(R Z6678 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z615,Z3876,Z615,Z615⟩,⟨(R u91 Z1375 91),Z5028,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2224,(R Z5783 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2920 57),(R Z6917 u77 77),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z811,Z4228,Z811,Z811⟩,⟨Z1568,(R (R Z5346 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2404,Z6068,Z2404,Z2404⟩,⟨(R u128 Z3084 128),(R Z7178 u77 77),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 (R u117 Z3142 117) 121),(R Z7280 u111 111),(R u1 Z16 1)⟩,⟨Z899,Z4407,Z899,Z899⟩,⟨(R u65 Z1698 65),(R (R Z5510 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z6150,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z214 65),Z3472,(R Z7615 u111 111),(R u65 Z214 65)⟩,⟨Z1097,Z4534,Z1097,Z1097⟩,⟨(R u117 Z1903 117),(R (R Z5618 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2693,Z6430,Z2693,Z2693⟩⟩,⟨⟨Z464,Z3737,Z464,Z464⟩,⟨Z1231,Z4718,Z1231,Z1231⟩,⟨Z2054,(R Z5708 u106 106),Z2054,Z2054⟩,⟨(R u53 Z2810 53),(R Z6764 u77 77),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R (R Z4072 u32 32) u96 96),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5116 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2268,Z5828,Z2268,Z2268⟩,⟨(R u121 Z2944 121),Z7043,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u128 Z3246 128),(R Z7337 u77 77),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z954 91),(R (R Z4438 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1763 u106 106),Z5534,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2507,(R Z6224 u111 111),Z2507,Z2507⟩⟩,⟨⟨Z301,Z3540,(R Z7702 u111 111),Z301⟩,⟨Z1121,Z4590,Z1121,Z1121⟩,⟨Z1947,(R (R Z5634 u32 32) u96 96),Z1947,Z1947⟩,⟨Z2717,Z6514,Z2717,Z2717⟩⟩,⟨⟨Z532,Z3794,Z532,Z532⟩,⟨(R u121 Z1280 121),(R (R Z4980 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z5737,Z2083,Z2083⟩,⟨Z2857,Z6794,Z2857,Z2857⟩⟩,⟨⟨Z720,Z4103,Z720,Z720⟩,⟨Z1475,Z5231,Z1475,Z1475⟩,⟨Z2321,Z5869,Z2321,Z2321⟩,⟨(R u121 Z2977 121),Z7073,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u128 (R Z3315 u96 96) 128),Z7423,(R u4 Z144 4)⟩,⟨(R u68 Z999 68),(R (R Z4460 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1814,Z5583,Z1814,Z1814⟩,⟨Z2601,(R Z6274 u77 77),Z2601,Z2601⟩⟩,⟨⟨(R u4 Z335 4),Z3613,Z7801,(R u4 Z335 4)⟩,⟨Z1157,Z4628,Z1157,Z1157⟩,⟨Z1982,(R (R Z5650 u32 32) u96 96),Z1982,Z1982⟩,⟨(R u117 Z2744 117),Z6610,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3841,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1334,Z5008,Z1334,Z1334⟩,⟨Z2189,(R Z5764 u106 106),Z2189,Z2189⟩,⟨(R u128 Z2900 128),(R Z6881 u111 111),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),Z4166,(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1531,Z5293,Z1531,Z1531⟩,⟨(R u46 Z2359 46),(R Z6018 u111 111),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u121 Z3037 121),Z7131,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3385,(R Z7476 u111 111),(R u68 Z166 68)⟩,⟨(R u53 Z1043 53),Z4491,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1851 68),(R (R Z5602 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2648,(R Z6340 u111 111),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z373 68),Z3690,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1181,Z4671,Z1181,Z1181⟩,⟨(R Z2025 u111 111),(R Z5671 u106 106),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2761 53),Z6713,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u14 Z655 14),Z3881,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u91 Z1381 91),Z5033,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2236 u111 111),Z5789,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2927 57),(R (R Z6929 u77 77) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4266,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 Z1590 91),(R (R Z5350 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2408,Z6078,Z2408,Z2408⟩,⟨(R u128 Z3089 128),(R Z7186 u77 77),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3180 u64 64),(R Z7296 u77 77),(R u65 Z22 65)⟩,⟨Z913,(R (R Z4424 u32 32) u96 96),Z913,Z913⟩,⟨Z1712,(R (R Z5514 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2459,(R Z6172 u77 77),Z2459,Z2459⟩⟩,⟨⟨(R u14 Z243 14),Z3495,Z7633,(R u14 Z243 14)⟩,⟨Z1102,Z4546,Z1102,Z1102⟩,⟨(R u117 Z1911 117),(R (R Z5622 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2698,Z6450,Z2698,Z2698⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3754,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1235,Z4731,Z1235,Z1235⟩,⟨Z2060,Z5717,Z2060,Z2060⟩,⟨(R u53 Z2821 53),(R Z6771 u77 77),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z708,(R Z4082 u106 106),Z708,Z708⟩,⟨(R u91 Z1429 91),(R (R Z5120 u32 32) u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2276,Z5838,Z2276,Z2276⟩,⟨(R u57 Z2948 57),(R Z7057 u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u128 Z3293 128),(R (R Z7350 u77 77) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨Z966,(R (R Z4442 u32 32) u96 96),Z966,Z966⟩,⟨Z1782,(R Z5547 u106 106),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6238 u77 77),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z316,Z3581,(R Z7724 u111 111),Z316⟩,⟨Z1125,Z4600,Z1125,Z1125⟩,⟨Z1962,(R (R Z5638 u32 32) u96 96),Z1962,Z1962⟩,⟨(R u53 Z2728 53),Z6550,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3809,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1300,(R (R Z4984 u32 32) u96 96),Z1300,Z1300⟩,⟨(R u121 Z2121 121),Z5743,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,(R Z6826 u111 111),Z2878,Z2878⟩⟩,⟨⟨Z724,Z4112,Z724,Z724⟩,⟨(R Z1499 u77 77),(R (R Z5238 u32 32) u96 96),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z5966 u77 77),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z2999,Z7080,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3327,Z7438,(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),(R (R Z4464 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,(R (R Z5590 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2606,Z6294,Z2606,Z2606⟩⟩,⟨⟨(R u4 Z345 4),Z3637,Z7810,(R u4 Z345 4)⟩,⟨Z1163,Z4638,Z1163,Z1163⟩,⟨Z1998,Z5654,Z1998,Z1998⟩,⟨(R u117 Z2749 117),Z6634,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3860,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1338,(R Z5012 u106 106),Z1338,Z1338⟩,⟨Z2207,(R Z5772 u106 106),Z2207,Z2207⟩,⟨Z2904,Z6889,Z2904,Z2904⟩⟩,⟨⟨Z791,Z4186,Z791,Z791⟩,⟨(R (R Z1547 u78 78) u96 96),Z5312,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u46 (R u14 Z2363 14) 46),(R Z6038 u77 77),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7146,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3412,(R Z7498 u111 111),(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),Z4499,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),(R (R Z5606 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2660,Z6366,Z2660,Z2660⟩⟩,⟨⟨Z387,Z3696,Z387,Z387⟩,⟨Z1192,Z4679,Z1192,Z1192⟩,⟨(R Z2029 u111 111),Z5683,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2781 117),(R Z6728 u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u14 Z660 14),Z3885,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u91 Z1387 91),Z5041,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2240 u111 111),Z5795,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2932 121),Z6944,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z864,Z4311,Z864,Z864⟩,⟨Z1594,Z5371,Z1594,Z1594⟩,⟨Z2412,Z6094,Z2412,Z2412⟩,⟨Z3093,(R Z7199 u111 111),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3211,(R Z7301 u77 77),(R u65 Z28 65)⟩,⟨(R Z938 u27 27),(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1735,(R (R Z5518 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u46 Z2467 46),Z6186,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨Z270,Z3503,Z7646,Z270⟩,⟨Z1108,(R Z4558 u106 106),Z1108,Z1108⟩,⟨Z1919,(R (R Z5626 u32 32) u96 96),Z1919,Z1919⟩,⟨Z2703,Z6470,Z2703,Z2703⟩⟩,⟨⟨Z515,Z3775,Z515,Z515⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4933,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2067,Z5722,Z2067,Z2067⟩,⟨(R u117 Z2835 117),(R (R Z6776 u77 77) u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z712,Z4088,Z712,Z712⟩,⟨Z1447,(R (R Z5124 u32 32) u96 96),Z1447,Z1447⟩,⟨(R Z2289 u106 106),Z5855,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2952 57),(R Z7062 u77 77),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u128 Z3301 128),(R (R Z7374 u77 77) u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4448 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1796,Z5552,Z1796,Z1796⟩,⟨Z2560,(R Z6254 u77 77),Z2560,Z2560⟩⟩,⟨⟨Z323,Z3586,(R Z7773 u111 111),Z323⟩,⟨Z1129,Z4608,Z1129,Z1129⟩,⟨(R Z1971 u110 110),(R (R Z5642 u32 32) u96 96),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2736 53),Z6562,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3828,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1319,(R (R Z4988 u32 32) u96 96),Z1319,Z1319⟩,⟨(R u121 Z2128 121),(R Z5753 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2890 128),(R Z6845 u111 111),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z737,Z4118,Z737,Z737⟩,⟨Z1507,(R (R Z5243 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u46 Z2351 46),Z5981,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 Z3010 57),Z7097,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3351,(R Z7450 u111 111),(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),(R (R Z4468 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),(R (R Z5594 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2610,Z6310,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z352 4),Z3644,(R Z7824 u111 111),(R u4 Z352 4)⟩,⟨Z1172,Z4647,Z1172,Z1172⟩,⟨Z2004,(R Z5663 u106 106),Z2004,Z2004⟩,⟨Z2753,Z6654,Z2753,Z2753⟩⟩,⟨⟨(R u14 Z603 14),Z3868,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u91 Z1370 91),Z5022,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2215,(R Z5778 u106 106),Z2215,Z2215⟩,⟨(R u57 Z2916 57),Z6902,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z4203 u32 32) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R Z1551 u78 78),(R (R (R Z5342 u32 32) u96 96) u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u46 (R u14 Z2367 14) 46),Z6050,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R Z3074 u64 64),(R Z7160 u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3422,Z7540,(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),(R Z4514 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2667,(R Z6390 u111 111),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z421 65),Z3719,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u32 32),Z4688,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2034,Z5691,Z2034,Z2034⟩,⟨(R u117 Z2785 117),Z6737,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u14 Z664 14),Z4055,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u91 Z1391 91),Z5046,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2245,Z5804,Z2245,Z2245⟩,⟨(R u121 Z2936 121),Z6995,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z882,(R (R Z4372 u32 32) u96 96),Z882,Z882⟩,⟨(R u91 Z1598 91),Z5394,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2416,Z6114,Z2416,Z2416⟩,⟨(R u128 Z3097 128),Z7228,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u57 (R u53 Z3122 53) 57),(R Z7269 u111 111),(R u1 Z12 1)⟩,⟨Z894,Z4391,Z894,Z894⟩,⟨(R u65 Z1689 65),Z5412,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2421,Z6142,Z2421,Z2421⟩⟩,⟨⟨(R u65 Z207 65),Z3430,(R Z7594 u111 111),(R u65 Z207 65)⟩,⟨Z1087,Z4526,Z1087,Z1087⟩,⟨(R u53 Z1888 53),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2679,Z6418,Z2679,Z2679⟩⟩,⟨⟨Z440,Z3730,Z440,Z440⟩,⟨Z1224,Z4696,Z1224,Z1224⟩,⟨Z2051,Z5699,Z2051,Z2051⟩,⟨(R u53 Z2807 53),Z6746,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4069 u32 32) u96 96),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1410,(R (R Z5075 u32 32) u96 96),Z1410,Z1410⟩,⟨Z2264,Z5821,Z2264,Z2264⟩,⟨(R u121 Z2941 121),(R Z7024 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3237,(R (R Z7329 u77 77) u111 111),(R u65 Z33 65)⟩,⟨Z947,(R (R Z4434 u32 32) u96 96),Z947,Z947⟩,⟨(R Z1760 u106 106),Z5524,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u128 Z2499 128),Z6210,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R Z280 u78 78),Z3531,(R Z7670 u111 111),(R Z280 u78 78)⟩,⟨Z1117,(R Z4576 u106 106),Z1117,Z1117⟩,⟨Z1937,(R (R Z5631 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2714,Z6506,Z2714,Z2714⟩⟩,⟨⟨(R u91 Z525 91),Z3786,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4977,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2080,Z5730,Z2080,Z2080⟩,⟨(R u117 Z2846 117),Z6787,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z717,Z4098,Z717,Z717⟩,⟨Z1472,Z5173,Z1472,Z1472⟩,⟨(R Z2294 u106 106),Z5864,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2973 121),Z7070,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u128 (R Z3312 u96 96) 128),(R Z7408 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4455 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,Z5564,Z1805,Z1805⟩,⟨Z2598,(R Z6266 u77 77),Z2598,Z2598⟩⟩,⟨⟨Z332,Z3595,(R Z7794 u111 111),Z332⟩,⟨Z1151,Z4624,Z1151,Z1151⟩,⟨(R Z1976 u110 110),(R (R Z5647 u32 32) u96 96),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2741 117),(R Z6592 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3835,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1329,Z5003,Z1329,Z1329⟩,⟨Z2151,(R Z5760 u106 106),Z2151,Z2151⟩,⟨Z2897,(R Z6866 u111 111),Z2897,Z2897⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),Z4142,(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1518,Z5277,Z1518,Z1518⟩,⟨(R u46 Z2356 46),Z6002,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u121 Z3028 121),Z7120,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3359,Z7462,(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),Z4482,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1837 4),(R (R Z5599 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2635,Z6328,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z367 68),Z3683,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1178,Z4658,Z1178,Z1178⟩,⟨Z2016,(R Z5668 u106 106),Z2016,Z2016⟩,⟨(R u53 Z2758 53),(R Z6680 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z619,Z3877,Z619,Z619⟩,⟨(R u91 Z1376 91),Z5029,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2225,(R Z5785 u106 106),Z2225,Z2225⟩,⟨(R u57 Z2921 57),(R Z6920 u77 77),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4239,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1569,(R (R Z5347 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2405,Z6070,Z2405,Z2405⟩,⟨(R u128 Z3085 128),(R Z7179 u77 77),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u117 Z3148 117) 121),(R Z7284 u111 111),(R u1 Z18 1)⟩,⟨Z901,Z4408,Z901,Z901⟩,⟨(R u65 Z1700 65),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u46 Z2455 46),(R Z6158 u111 111),(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R Z225 u77 77),Z3488,(R Z7620 u111 111),(R Z225 u77 77)⟩,⟨Z1098,Z4538,Z1098,Z1098⟩,⟨(R u117 Z1905 117),(R (R Z5619 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2694,(R Z6438 u111 111),Z2694,Z2694⟩⟩,⟨⟨Z469,Z3738,Z469,Z469⟩,⟨(R Z1232 u96 96),Z4719,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2056,(R Z5709 u106 106),Z2056,Z2056⟩,⟨(R u53 Z2817 53),(R Z6767 u77 77),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z705,Z4074,Z705,Z705⟩,⟨(R u91 Z1422 91),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2273,Z5829,Z2273,Z2273⟩,⟨(R u121 Z2945 121),(R Z7050 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3263 u111 111),(R Z7338 u77 77),(R u4 (R u1 Z38 1) 4)⟩,⟨Z956,(R (R Z4439 u32 32) u96 96),Z956,Z956⟩,⟨(R Z1764 u106 106),Z5538,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6226,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z302,Z3546,Z7707,Z302⟩,⟨Z1122,Z4592,Z1122,Z1122⟩,⟨Z1951,(R (R Z5635 u32 32) u96 96),Z1951,Z1951⟩,⟨Z2718,(R Z6522 u111 111),Z2718,Z2718⟩⟩,⟨⟨(R u91 Z535 91),Z3801,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1288,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1288,Z1288⟩,⟨(R u57 Z2086 57),Z5738,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2859,Z6800,Z2859,Z2859⟩⟩,⟨⟨Z721,Z4106,Z721,Z721⟩,⟨Z1495,(R (R Z5235 u32 32) u96 96),Z1495,Z1495⟩,⟨(R (R Z2342 u110 110) u111 111),Z5954,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u121 Z2979 121),Z7075,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u128 (R Z3316 u96 96) 128),Z7424,(R u4 Z145 4)⟩,⟨(R u68 Z1002 68),(R (R Z4461 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,(R (R Z5587 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2602,(R (R Z6282 u77 77) u111 111),Z2602,Z2602⟩⟩,⟨⟨(R u4 Z339 4),Z3620,Z7803,(R u4 Z339 4)⟩,⟨Z1158,Z4630,Z1158,Z1158⟩,⟨Z1984,(R (R Z5651 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u117 Z2745 117),(R Z6618 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3854,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1335,Z5009,Z1335,Z1335⟩,⟨Z2194,(R Z5765 u106 106),Z2194,Z2194⟩,⟨Z2901,Z6884,Z2901,Z2901⟩⟩,⟨⟨Z758,Z4167,Z758,Z758⟩,⟨Z1533,Z5303,Z1533,Z1533⟩,⟨(R u46 Z2360 46),Z6022,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7134 u111 111),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3386,Z7477,(R u68 Z167 68)⟩,⟨(R u117 Z1053 117),Z4492,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),(R (R Z5603 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2649,Z6342,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z377 68),Z3691,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1182,Z4672,Z1182,Z1182⟩,⟨Z2026,Z5675,Z2026,Z2026⟩,⟨(R u53 Z2762 53),(R Z6715 u77 77),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z3882,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R u91 Z1384 91),Z5034,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2237 u111 111),Z5790,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2928 57),(R Z6930 u77 77),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4278,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u91 Z1591 91),(R (R Z5351 u32 32) u96 96),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2409,Z6082,Z2409,Z2409⟩,⟨(R u128 Z3090 128),Z7190,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3197 128),(R Z7297 u77 77),(R u65 Z23 65)⟩,⟨Z914,(R (R Z4426 u32 32) u96 96),Z914,Z914⟩,⟨Z1726,(R (R Z5515 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2461,Z6174,Z2461,Z2461⟩⟩,⟨⟨(R u14 Z248 14),Z3498,Z7643,(R u14 Z248 14)⟩,⟨Z1104,Z4550,Z1104,Z1104⟩,⟨(R u117 Z1913 117),(R (R Z5623 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2699,Z6454,Z2699,Z2699⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3756,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u57 Z1242 57),(R (R Z4908 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2061,Z5718,Z2061,Z2061⟩,⟨(R u53 Z2822 53),(R Z6772 u77 77),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z709,(R Z4084 u106 106),Z709,Z709⟩,⟨(R u91 Z1430 91),(R (R Z5121 u32 32) u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2278,Z5839,Z2278,Z2278⟩,⟨(R u57 Z2949 57),(R Z7058 u77 77),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u128 Z3295 128),(R Z7356 u77 77),(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,(R (R Z4443 u32 32) u96 96),Z970,Z970⟩,⟨Z1787,(R Z5548 u106 106),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6242 u77 77),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z317,Z3582,(R Z7745 u111 111),Z317⟩,⟨Z1126,Z4602,Z1126,Z1126⟩,⟨Z1963,(R (R Z5639 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u53 Z2729 53),(R Z6557 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3823,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1302,(R (R Z4985 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u121 Z2123 121),Z5746,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2880 u64 64),Z6829,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z725,Z4114,Z725,Z725⟩,⟨Z1500,(R (R Z5239 u32 32) u96 96),Z1500,Z1500⟩,⟨(R (R Z2347 u77 77) u111 111),Z5970,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨(R u57 Z3000 57),Z7083,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3331,Z7439,(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),(R (R Z4465 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),(R (R Z5591 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2607,Z6298,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z346 4),Z3639,Z7818,(R u4 Z346 4)⟩,⟨Z1164,Z4640,Z1164,Z1164⟩,⟨Z2000,Z5655,Z2000,Z2000⟩,⟨(R u117 Z2750 117),(R Z6642 u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3861,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1339,(R Z5013 u106 106),Z1339,Z1339⟩,⟨Z2210,(R Z5774 u106 106),Z2210,Z2210⟩,⟨(R u128 Z2905 128),Z6891,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z793,Z4187,Z793,Z793⟩,⟨(R Z1548 u96 96),(R (R Z5327 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u46 (R u14 Z2364 14) 46),(R Z6040 u77 77),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨Z3052,Z7152,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3413,Z7502,(R u68 Z171 68)⟩,⟨(R u117 Z1062 117),Z4504,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),(R (R Z5607 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2661,Z6374,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z389 1),Z3710,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1195,Z4680,Z1195,Z1195⟩,⟨Z2030,Z5685,Z2030,Z2030⟩,⟨(R u117 Z2782 117),(R Z6732 u77 77),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z3886,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R u91 Z1388 91),Z5042,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2241 u111 111),Z5798,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2933 121),Z6965,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z869,(R (R Z4369 u32 32) u96 96),Z869,Z869⟩,⟨Z1595,(R Z5373 u106 106),Z1595,Z1595⟩,⟨Z2413,Z6102,Z2413,Z2413⟩,⟨Z3094,Z7200,Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3232 u64 64),(R (R Z7304 u77 77) u111 111),(R u65 Z29 65)⟩,⟨Z940,(R (R (R Z4430 u32 32) u96 96) u106 106),Z940,Z940⟩,⟨Z1736,(R (R Z5519 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u46 Z2469 46),Z6196,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R Z275 u78 78),Z3505,Z7647,(R Z275 u78 78)⟩,⟨Z1110,(R Z4564 u106 106),Z1110,Z1110⟩,⟨Z1924,(R (R Z5627 u32 32) u96 96),Z1924,Z1924⟩,⟨Z2704,Z6474,Z2704,Z2704⟩⟩,⟨⟨(R Z517 u27 27),Z3776,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 Z1268 121),Z4938,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2070,Z5723,Z2070,Z2070⟩,⟨(R u117 Z2836 117),(R Z6777 u77 77),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z713,Z4091,Z713,Z713⟩,⟨Z1450,(R (R Z5125 u32 32) u96 96),Z1450,Z1450⟩,⟨(R Z2290 u106 106),Z5856,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2953 57),(R Z7063 u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u128 Z3302 128),(R (R Z7380 u77 77) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4450 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1797,Z5555,Z1797,Z1797⟩,⟨Z2576,(R Z6256 u77 77),Z2576,Z2576⟩⟩,⟨⟨Z327,Z3589,(R Z7779 u111 111),Z327⟩,⟨Z1130,Z4610,Z1130,Z1130⟩,⟨(R Z1972 u110 110),(R (R Z5643 u32 32) u96 96),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2737 117),Z6577,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3829,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1320,(R (R Z4989 u32 32) u96 96),Z1320,Z1320⟩,⟨(R Z2131 u106 106),(R Z5755 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2891,Z6846,Z2891,Z2891⟩⟩,⟨⟨Z739,Z4119,Z739,Z739⟩,⟨(R u14 Z1508 14),(R (R Z5244 u32 32) u96 96),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u46 (R u14 Z2352 14) 46),Z5982,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u57 Z3011 57),(R Z7104 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3352,Z7451,(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),Z4470,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),(R (R Z5595 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2611,Z6316,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z353 4),Z3647,(R Z7834 u111 111),(R u4 Z353 4)⟩,⟨Z1174,Z4648,Z1174,Z1174⟩,⟨Z2007,(R Z5664 u106 106),Z2007,Z2007⟩,⟨(R u53 Z2754 53),(R Z6662 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 Z605 14),Z3873,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u91 Z1372 91),Z5023,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2217,(R Z5779 u106 106),Z2217,Z2217⟩,⟨(R u57 Z2917 57),Z6907,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z4204 u32 32) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5343 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u46 (R u14 Z2368 14) 46),Z6054,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨(R Z3075 u64 64),(R Z7164 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z175,Z3424,(R Z7549 u111 111),Z175⟩,⟨(R u117 Z1069 117),Z4518,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1871,Z1871⟩,⟨Z2668,Z6394,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z422 65),Z3721,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1208 u32 32),Z4690,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2036,Z5693,Z2036,Z2036⟩,⟨(R u117 Z2786 117),Z6738,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z4058,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u91 Z1392 91),Z5048,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2248,Z5809,Z2248,Z2248⟩,⟨(R u121 Z2937 121),(R Z7006 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z885,Z4374,Z885,Z885⟩,⟨Z1599,Z5404,Z1599,Z1599⟩,⟨Z2417,Z6122,Z2417,Z2417⟩,⟨Z3098,(R Z7235 u111 111),Z3098,Z3098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R u57 (R u53 Z3123 53) 57),Z7270,(R u1 Z13 1)⟩,⟨Z895,Z4395,Z895,Z895⟩,⟨(R u65 Z1692 65),Z5416,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2423,Z6145,Z2423,Z2423⟩⟩,⟨⟨(R u65 Z208 65),Z3462,(R Z7602 u111 111),(R u65 Z208 65)⟩,⟨Z1088,Z4528,Z1088,Z1088⟩,⟨(R u53 Z1891 53),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2683,Z6425,Z2683,Z2683⟩⟩,⟨⟨(R u14 Z452 14),Z3732,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R Z1229 u96 96),Z4700,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2052,Z5702,Z2052,Z2052⟩,⟨(R u53 Z2808 53),Z6754,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z4070 u32 32) u96 96),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5102 u32 32) u96 96),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2266,Z5822,Z2266,Z2266⟩,⟨(R u121 Z2942 121),Z7025,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3242 128),(R Z7330 u77 77),(R u65 Z34 65)⟩,⟨(R u91 Z948 91),(R (R Z4435 u32 32) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1761,Z5529,Z1761,Z1761⟩,⟨(R u128 Z2500 128),Z6214,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z281,Z3534,(R Z7679 u111 111),Z281⟩,⟨Z1119,(R Z4580 u106 106),Z1119,Z1119⟩,⟨(R u46 Z1939 46),(R (R Z5632 u32 32) u96 96),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2715,Z6509,Z2715,Z2715⟩⟩,⟨⟨(R u91 Z529 91),Z3787,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4978,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2081,Z5731,Z2081,Z2081⟩,⟨(R u117 Z2847 117),(R Z6790 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z718,Z4100,Z718,Z718⟩,⟨Z1473,Z5194,Z1473,Z1473⟩,⟨Z2295,Z5866,Z2295,Z2295⟩,⟨(R u121 Z2974 121),Z7071,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u128 (R Z3313 u96 96) 128),Z7416,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4456 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1808,Z5565,Z1808,Z1808⟩,⟨Z2599,(R Z6270 u77 77),Z2599,Z2599⟩⟩,⟨⟨Z333,Z3596,Z7797,Z333⟩,⟨Z1153,Z4626,Z1153,Z1153⟩,⟨Z1977,(R (R Z5648 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2742 117),Z6602,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3837,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1330,Z5004,Z1330,Z1330⟩,⟨(R u46 Z2154 46),(R Z5761 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2898,(R Z6871 u111 111),Z2898,Z2898⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),Z4143,(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨(R u14 Z1519 14),Z5289,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u46 (R u14 Z2357 14) 46),Z6006,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7123,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3373,(R Z7471 u111 111),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),Z4486,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),(R (R Z5600 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2639,Z6330,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z371 68),Z3684,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1179,Z4668,Z1179,Z1179⟩,⟨Z2022,(R Z5669 u106 106),Z2022,Z2022⟩,⟨(R u53 Z2759 53),Z6682,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 Z653 14),Z3879,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u91 Z1377 91),Z5030,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2230,(R Z5787 u106 106),Z2230,Z2230⟩,⟨(R u57 Z2922 57),(R Z6922 u77 77),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4258,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1573,(R (R Z5348 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2406,Z6074,Z2406,Z2406⟩,⟨Z3086,(R Z7182 u77 77),Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 (R u117 Z3149 117) 121),(R Z7290 u111 111),(R u65 Z20 65)⟩,⟨Z908,Z4419,Z908,Z908⟩,⟨(R u65 Z1703 65),(R (R Z5512 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u46 Z2456 46),Z6162,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨Z228,Z3489,(R Z7624 u111 111),Z228⟩,⟨Z1100,Z4539,Z1100,Z1100⟩,⟨(R u117 Z1907 117),(R (R Z5620 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2696,(R Z6440 u111 111),Z2696,Z2696⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3739,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1233 u96 96),Z4726,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2058,(R Z5715 u106 106),Z2058,Z2058⟩,⟨(R u53 Z2818 53),(R Z6768 u77 77),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z706,Z4078,Z706,Z706⟩,⟨(R u91 Z1423 91),(R (R Z5118 u32 32) u96 96),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2274,Z5836,Z2274,Z2274⟩,⟨Z2946,(R Z7053 u77 77),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u128 Z3291 128),(R (R Z7340 u77 77) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z958 91),(R (R Z4440 u32 32) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1765,Z5541,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6234 u77 77),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z303,Z3547,Z7718,Z303⟩,⟨Z1123,Z4594,Z1123,Z1123⟩,⟨Z1954,(R (R Z5636 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u53 Z2725 53),Z6526,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u91 Z538 91),Z3803,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1290,(R (R Z4982 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u57 Z2089 57),Z5740,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2871,(R Z6815 u111 111),Z2871,Z2871⟩⟩,⟨⟨Z722,Z4108,Z722,Z722⟩,⟨(R Z1496 u77 77),(R (R Z5236 u32 32) u96 96),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R (R Z2344 u77 77) u110 110) u111 111),Z5958,(R (R (R Z2344 u77 77) u110 110) u111 111),(R (R (R Z2344 u77 77) u110 110) u111 111)⟩,⟨(R u121 Z2981 121),Z7076,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3317,(R Z7431 u111 111),(R u4 Z146 4)⟩,⟨(R u68 Z1004 68),(R (R Z4462 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1816,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1816,Z1816⟩,⟨Z2604,(R (R Z6284 u77 77) u111 111),Z2604,Z2604⟩⟩,⟨⟨(R u4 Z340 4),Z3632,(R Z7805 u111 111),(R u4 Z340 4)⟩,⟨Z1160,Z4634,Z1160,Z1160⟩,⟨Z1986,(R (R Z5652 u32 32) u96 96),Z1986,Z1986⟩,⟨(R u117 Z2747 117),Z6622,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3858,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1336,Z5010,Z1336,Z1336⟩,⟨Z2196,(R Z5766 u106 106),Z2196,Z2196⟩,⟨(R u128 Z2902 128),(R Z6885 u77 77),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u14 Z762 14),Z4171,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1535,Z5305,Z1535,Z1535⟩,⟨(R u46 (R u14 Z2361 14) 46),Z6030,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R u121 Z3039 121),Z7135,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3388,(R Z7480 u111 111),(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),Z4494,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),(R (R Z5604 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2658,Z6350,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z378 68),Z3692,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1185,Z4674,Z1185,Z1185⟩,⟨(R Z2027 u111 111),Z5680,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2763 53),Z6719,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u14 Z657 14),Z3883,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u91 Z1385 91),Z5035,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2238 u111 111),Z5793,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z2929 57),Z6937,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4283,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u91 Z1592 91),Z5359,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2410,(R Z6090 u111 111),Z2410,Z2410⟩,⟨(R u128 Z3091 128),Z7192,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3199 128),(R Z7298 u77 77),(R u65 Z24 65)⟩,⟨Z915,(R (R Z4427 u32 32) u96 96),Z915,Z915⟩,⟨Z1729,(R (R Z5516 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2463,Z6178,Z2463,Z2463⟩⟩,⟨⟨Z251,Z3500,Z7644,Z251⟩,⟨Z1105,(R Z4554 u106 106),Z1105,Z1105⟩,⟨(R u117 Z1914 117),(R (R Z5624 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2700,Z6456,Z2700,Z2700⟩⟩,⟨⟨Z493,Z3757,Z493,Z493⟩,⟨(R u57 Z1253 57),Z4921,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2064,Z5719,Z2064,Z2064⟩,⟨(R u117 Z2833 117),(R Z6773 u77 77),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z710,Z4086,Z710,Z710⟩,⟨Z1435,(R (R Z5122 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2285,Z5843,Z2285,Z2285⟩,⟨(R u57 Z2950 57),(R Z7059 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u128 Z3296 128),(R (R Z7359 u77 77) u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4444 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,(R Z5549 u106 106),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6246 u77 77),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z321,Z3583,Z7749,Z321⟩,⟨Z1127,Z4606,Z1127,Z1127⟩,⟨Z1966,(R (R Z5640 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u53 Z2732 53),(R Z6558 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3826,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1305,(R (R Z4986 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u121 Z2125 121),Z5751,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2881 u64 64),(R Z6836 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z729,Z4115,Z729,Z729⟩,⟨Z1505,(R (R Z5240 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u46 Z2349 46),Z5974,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 Z3001 57),Z7087,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3337,(R Z7441 u111 111),(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),(R (R Z4466 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),(R (R Z5592 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2608,Z6302,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z347 4),Z3641,(R Z7820 u111 111),(R u4 Z347 4)⟩,⟨Z1165,Z4642,Z1165,Z1165⟩,⟨Z2001,Z5657,Z2001,Z2001⟩,⟨(R u117 Z2751 117),(R Z6644 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3862,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1340,(R Z5020 u106 106),Z1340,Z1340⟩,⟨Z2212,(R Z5775 u106 106),Z2212,Z2212⟩,⟨Z2908,(R Z6898 u111 111),Z2908,Z2908⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4201 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5340 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 Z2365 46),Z6042,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3072,(R Z7155 u111 111),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3417,Z7504,(R u68 Z172 68)⟩,⟨(R u117 Z1064 117),Z4510,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1862 68),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2665,Z6377,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z398 1),Z3716,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1198,Z4683,Z1198,Z1198⟩,⟨Z2032,Z5687,Z2032,Z2032⟩,⟨(R u117 Z2783 117),Z6733,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z3959,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u91 Z1389 91),Z5044,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2242,Z5801,Z2242,Z2242⟩,⟨(R u121 Z2934 121),Z6972,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z873,(R (R Z4370 u32 32) u96 96),Z873,Z873⟩,⟨(R u91 Z1596 91),(R Z5378 u106 106),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2414,(R Z6106 u77 77),Z2414,Z2414⟩,⟨(R u128 Z3095 128),(R Z7212 u111 111),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3233 u64 64),(R Z7305 u77 77),(R u65 Z30 65)⟩,⟨(R Z941 u27 27),(R (R (R Z4431 u32 32) u96 96) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1738,(R (R Z5520 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2472,Z6200,Z2472,Z2472⟩⟩,⟨⟨(R Z276 u78 78),Z3527,(R Z7649 u111 111),(R Z276 u78 78)⟩,⟨Z1113,(R Z4566 u106 106),Z1113,Z1113⟩,⟨(R u46 Z1926 46),(R (R Z5628 u32 32) u96 96),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2706,(R Z6482 u111 111),Z2706,Z2706⟩⟩,⟨⟨(R Z519 u27 27),Z3778,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 Z1270 121),(R (R Z4966 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2077,Z5724,Z2077,Z2077⟩,⟨(R u117 Z2843 117),Z6781,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z714,Z4092,Z714,Z714⟩,⟨Z1469,(R (R Z5126 u32 32) u96 96),Z1469,Z1469⟩,⟨(R Z2291 u106 106),Z5858,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2954 57),(R (R Z7065 u77 77) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u128 Z3304 128),(R (R Z7385 u77 77) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4452 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1799,Z5558,Z1799,Z1799⟩,⟨Z2581,(R Z6258 u77 77),Z2581,Z2581⟩⟩,⟨⟨Z328,Z3591,Z7782,Z328⟩,⟨Z1132,Z4614,Z1132,Z1132⟩,⟨Z1973,(R (R Z5644 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u117 Z2738 117),Z6580,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3830,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1325,(R (R Z4990 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2138,(R Z5756 u106 106),Z2138,Z2138⟩,⟨(R u128 Z2893 128),(R Z6853 u111 111),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z748,Z4120,Z748,Z748⟩,⟨Z1509,(R (R Z5245 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u46 Z2353 46),Z5990,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u57 Z3013 57),Z7108,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3353,Z7455,(R u68 Z160 68)⟩,⟨Z1018,Z4472,Z1018,Z1018⟩,⟨(R u4 Z1833 4),(R (R Z5596 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,Z6318,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z361 68),Z3649,Z7835,(R u68 Z361 68)⟩,⟨Z1175,Z4650,Z1175,Z1175⟩,⟨Z2009,(R Z5665 u106 106),Z2009,Z2009⟩,⟨(R u53 Z2755 53),(R Z6664 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u14 Z607 14),Z3874,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u91 Z1373 91),Z5025,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2219,(R Z5780 u106 106),Z2219,Z2219⟩,⟨(R u57 Z2918 57),Z6908,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z809 u96 96),Z4223,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1553,(R (R Z5344 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2402,Z6058,Z2402,Z2402⟩,⟨Z3076,(R Z7173 u77 77),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3425,(R Z7558 u111 111),(R u1 Z176 1)⟩,⟨Z1070,Z4520,Z1070,Z1070⟩,⟨(R u53 Z1874 53),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2671,Z6402,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z427 65),Z3725,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1209,Z4692,Z1209,Z1209⟩,⟨Z2038,Z5694,Z2038,Z2038⟩,⟨(R u117 Z2787 117),Z6742,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u14 Z666 14),Z4059,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u91 Z1393 91),Z5053,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2254,Z5815,Z2254,Z2254⟩,⟨(R u121 Z2938 121),Z7009,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z887,Z4376,Z887,Z887⟩,⟨(R Z1603 u96 96),Z5405,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2418,Z6130,Z2418,Z2418⟩,⟨Z3102,(R Z7245 u111 111),Z3102,Z3102⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28495 ok28495)
