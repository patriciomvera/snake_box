import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s24053 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135006071070359604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577741) (lf 113261777895476) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125265038) (lf 1704016) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 679987)) (node (node (lf 81000834017446539126980612) (lf 245788) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 138553766936676) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 96767761055776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14020088513050675216444)) (node (node (lf 32437673631771) (lf 1080990361923141660) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570810909) (lf 84671790792716) (lf 68723570810909) (lf 68723570810909)) (node (lf 122060556337312) (lf 127558113624156) (lf 122060556337312) (lf 122060556337312)) (lf 3457357)) (node (node (lf 8412490009117514285188) (lf 138546787336222) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107537483) (lf 8191201123528620867598) (lf 6107537483) (lf 6107537483)) (lf 1941613) (lf 3473791))) (node (node (node (lf 565253) (lf 17046741118) (lf 565253) (lf 565253)) (node (lf 34637904994319) (lf 12482986042) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174948557) (lf 6493974572352735019030) (lf 16174948557) (lf 16174948557)) (lf 16980582645)) (node (node (lf 927837190414786694) (lf 11677319196) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16577454265) (lf 9371873843126332932172) (lf 16577454265) (lf 16577454265)) (node (lf 16711885001) (lf 8560081973902582349860) (lf 16711885001) (lf 16711885001)) (lf 140204243271902)) (node (node (lf 33537319477261) (lf 1080959575597105182) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819325103) (lf 87970325725196) (lf 12819325103) (lf 12819325103)) (lf 1099008066820014244) (lf 3391835)) (node (node (lf 3288670245) (lf 102266124582956) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140365) (lf 87970996813846) (lf 51132727140365) (lf 51132727140365)) (lf 15906676941) (lf 136348368306204))) (node (node (node (lf 1106053) (lf 1035941172919189582) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715651726) (lf 1144016568389943354) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832787653) (lf 107762206408726) (lf 14832787653) (lf 14832787653)) (lf 7986798679)) (node (node (lf 14026940559) (lf 16107044892) (lf 14026940559) (lf 14026940559)) (node (lf 66524279119897) (lf 9371909873022863589454) (lf 66524279119897) (lf 66524279119897)) (node (lf 2072797) (lf 103366441533496) (lf 2072797) (lf 2072797)) (lf 3293455)) (node (node (lf 34636696870935) (lf 13825064990) (lf 34636696870935) (lf 34636696870935)) (node (lf 15369576645) (lf 91268994875406) (lf 15369576645) (lf 15369576645)) (lf 66528037642343) (lf 3391851)) (node (node (lf 8560118009301034123428) (lf 98967723868206) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8117504253868195217548) (lf 103364830920736) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175194343) (lf 136348368306206))) (node (node (node (lf 1006739467) (lf 138547391594586) (lf 1006739467) (lf 1006739467)) (node (lf 1080961229026328744) (lf 138552290541646) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103367511432038939215151174) (lf 8191201130125690634266) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905775456441)) (node (node (lf 10256524826167014998022) (lf 1135020364117164060) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276699) (lf 1117018059967332442) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114587343) (lf 7969930296323065118788) (lf 17114587343) (lf 17114587343)) (lf 3440941)) (node (node (lf 2886000675) (lf 963883575726948382) (lf 2886000675) (lf 2886000675)) (node (lf 7047028805) (lf 8191048001141289992206) (lf 7047028805) (lf 7047028805)) (lf 9150666052578913616040) (lf 3408249)) (node (node (lf 33538393350181) (lf 9371864819434403758126) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858300559) (lf 118759872987196) (lf 114912858300559) (lf 114912858300559)) (lf 132507192074417) (lf 810743599364210734)))) (node (node (node (node (lf 1597573) (lf 14362386518) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 138550545711156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418129) (lf 122060555403356) (lf 62127843418129) (lf 62127843418129)) (lf 2007219)) (node (node (lf 918813498284261508) (lf 6040043548) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11363716799950764785700) (lf 138553901154406) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1777753) (lf 103364830920736) (lf 1777753) (lf 1777753)) (lf 139104597409980)) (node (node (lf 85232590957989897410068490) (lf 1135039055815114780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139100906021037) (lf 104463000387596) (lf 139100906021037) (lf 139100906021037)) (lf 57731139018789) (lf 3457359)) (node (node (lf 56628003266595) (lf 1080990361923141662) (lf 56628003266595) (lf 56628003266595)) (node (lf 13893214411) (lf 7674701296663068655630) (lf 13893214411) (lf 13893214411)) (lf 7584194605) (lf 94566925828124))) (node (node (node (lf 122887) (lf 112159112249420) (lf 122887) (lf 122887)) (node (lf 97318524510351) (lf 138550948364346) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855378520966094717072) (lf 8560009908611962896406) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16980549861)) (node (node (lf 2214731791) (lf 12482723868) (lf 2214731791) (lf 2214731791)) (node (lf 12819259559) (lf 9371909871923351961676) (lf 12819259559) (lf 12819259559)) (node (lf 51133398212635) (lf 122056797306916) (lf 51133398212635) (lf 51133398212635)) (lf 1148553160883421374)) (node (node (lf 85837127663781805736280076) (lf 1080962874132037662) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139650796044462) (lf 96766418878476) (lf 139650796044462) (lf 139650796044462)) (lf 13208400242012188368934) (lf 3318163)) (node (node (lf 7046832169) (lf 11543461932) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947084) (lf 87971265249306) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906480301) (lf 245765))) (node (node (node (lf 1187973) (lf 117656804606038) (lf 1187973) (lf 1187973)) (node (lf 26941189365801) (lf 113263388508236) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443482309) (lf 8560289131788860375062) (lf 16443482309) (lf 16443482309)) (lf 2040055)) (node (node (lf 11879587985) (lf 927853678659469340) (lf 11879587985) (lf 11879587985)) (node (lf 16711622825) (lf 8855464089352839921742) (lf 16711622825) (lf 16711622825)) (node (lf 52232909938767) (lf 7969885255928744820796) (lf 52232909938767) (lf 52232909938767)) (lf 3277079)) (node (node (lf 52231030431771) (lf 15435874334) (lf 52231030431771) (lf 52231030431771)) (node (lf 56630687948871) (lf 127552879132686) (lf 56630687948871) (lf 56630687948871)) (lf 136905372803303) (lf 3285391)) (node (node (lf 3154468899) (lf 9297996778346138517550) (lf 3154468899) (lf 3154468899)) (node (lf 8707854109071898083468) (lf 120957017227296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114718439) (lf 139647037456414))) (node (node (node (lf 10403029131) (lf 1080989263820882020) (lf 10403029131) (lf 10403029131)) (node (lf 1080961228892078224) (lf 136353804124246) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441748119) (lf 8560145018799807512602) (lf 119311441748119) (lf 119311441748119)) (lf 1121531563521933496)) (node (node (lf 2214797335) (lf 1117010363385823260) (lf 2214797335) (lf 2214797335)) (node (lf 855787295844155546) (lf 1144040757645852762) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967087313) (lf 120959433146436) (lf 14967087313) (lf 14967087313)) (lf 3211569)) (node (node (lf 11476967587) (lf 1117005965339246622) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 7010483402019495477262) (lf 13490512069) (lf 13490512069)) (lf 892971) (lf 3219847)) (node (node (lf 90673421238059478307651620) (lf 9371909855430677545006) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131406606508239) (lf 1540156) (lf 131406606508239) (lf 131406606508239)) (lf 132506789224625) (lf 1026916381478387758)))) (node (node (node (node (lf 1335435) (lf 16107044869) (lf 1335435) (lf 1335435)) (node (lf 8707709974640019669132) (lf 9298122882434240004148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448525) (lf 1900648) (lf 14027448525) (lf 14027448525)) (lf 135256306499762)) (node (node (lf 43433863667727) (lf 136347495153692) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 139654083887216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384969) (lf 108862389141536) (lf 14564384969) (lf 14564384969)) (lf 69826438225983)) (node (node (lf 12483518602) (lf 1144052852273938460) (lf 12483518602) (lf 12483518602)) (node (lf 138551150198964) (lf 127552744914956) (lf 138551150198964) (lf 138551150198964)) (lf 130307766132933) (lf 3359063)) (node (node (lf 11745419427) (lf 1135039055815114782) (lf 11745419427) (lf 11745419427)) (node (lf 13893197963) (lf 107761669537806) (lf 13893197963) (lf 13893197963)) (lf 8389501005) (lf 98965106622492))) (node (node (node (lf 1171591) (lf 1117004866700378188) (lf 1171591) (lf 1171591)) (node (lf 131403519221903) (lf 9150503897146556252218) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586579) (lf 8191147084731138834454) (lf 6107586579) (lf 6107586579)) (lf 16443547829)) (node (node (lf 3288473613) (lf 1135009369000722460) (lf 3288473613) (lf 3288473613)) (node (lf 855785096216887446) (lf 9298194953222417596492) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 104576584816600607743361050) (lf 8560118003799113007142) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3514795)) (node (node (lf 52229017165851) (lf 927843783054671902) (lf 52229017165851) (lf 52229017165851)) (node (lf 13624729795) (lf 107761535320076) (lf 13624729795) (lf 13624729795)) (lf 131407143297191) (lf 3457381)) (node (node (lf 12416524455) (lf 138550008840236) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849485) (lf 104463939911706) (lf 121509793849485) (lf 121509793849485)) (lf 7584211023) (lf 113258623778846))) (node (node (node (lf 1253521) (lf 1117010364258517078) (lf 1253521) (lf 1253521)) (node (lf 97318524526761) (lf 136353133035596) (lf 97318524526761) (lf 97318524526761)) (node (lf 134154915823812) (lf 7010483408616565243930) (lf 134154915823812) (lf 134154915823812)) (lf 16577781975)) (node (node (lf 1812127763) (lf 1080976068271767580) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550665770) (lf 1117010363385856086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909873183) (lf 120958896275516) (lf 52232909873183) (lf 52232909873183)) (lf 3244321)) (node (node (lf 52231030431759) (lf 17046683678) (lf 52231030431759) (lf 52231030431759)) (node (lf 8486430125394151096454) (lf 6493929531958414721038) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136905372803301) (lf 3457393)) (node (node (lf 11611234467) (lf 11677679662) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784527) (lf 1343524) (lf 52232238784527) (lf 52232238784527)) (lf 17114718383) (lf 918828890909671468))) (node (node (node (lf 11476787339) (lf 1144039658738401380) (lf 11476787339) (lf 11476787339)) (node (lf 3959840803) (lf 15435874394) (lf 3959840803) (lf 3959840803)) (node (lf 122609976631495) (lf 120956614574106) (lf 122609976631495) (lf 122609976631495)) (lf 1121530463204868280)) (node (node (lf 5973155865) (lf 131948912263196) (lf 5973155865) (lf 5973155865)) (node (lf 33539064504365) (lf 9372063007504822370404) (lf 33539064504365) (lf 33539064504365)) (node (lf 14966988961) (lf 127556637229126) (lf 14966988961) (lf 14966988961)) (lf 3391803)) (node (node (lf 55528894341157) (lf 1035945568885194782) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399365) (lf 87970459942926) (lf 14027399365) (lf 14027399365)) (lf 13355992209000642461738) (lf 3441021)) (node (node (lf 103915728511147) (lf 1144009971320176686) (lf 103915728511147) (lf 103915728511147)) (node (lf 122609439694991) (lf 127556100358206) (lf 122609439694991) (lf 122609439694991)) (lf 1085498367919390896) (lf 12080685108)))) (node (node (node (node (lf 1597603) (lf 16912449541) (lf 1597603) (lf 1597603)) (node (lf 34637904994347) (lf 9298239976024551850036) (lf 34637904994347) (lf 34637904994347)) (node (lf 16174948559) (lf 7010456384819777716246) (lf 16174948559) (lf 16174948559)) (lf 8121131061)) (node (node (lf 113811198713999) (lf 11543085084) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819308723) (lf 7896134317226884448332) (lf 12819308723) (lf 12819308723)) (node (lf 16711885015) (lf 8560289137286418513952) (lf 16711885015) (lf 16711885015)) (lf 14093884496544365527102)) (node (node (lf 51129505521691) (lf 810743593928343582) (lf 51129505521691) (lf 51129505521691)) (node (lf 34638576082975) (lf 7674539165976971395084) (lf 34638576082975) (lf 34638576082975)) (lf 1099008067021611204) (lf 3211609)) (node (node (lf 2751782949) (lf 1144052852273938462) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 120955809267726) (lf 42336231399437) (lf 42336231399437)) (lf 16980517101) (lf 229383))) (node (node (node (lf 335889) (lf 1144026464464650316) (lf 335889) (lf 335889)) (node (lf 131404458745999) (lf 8855401027962940342330) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134467) (lf 8191201127926667378710) (lf 14430134467) (lf 14430134467)) (lf 8121147495)) (node (node (lf 5436219409) (lf 14362001436) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287171734) (lf 9372081008709192351820) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 51133398229021) (lf 104465416306736) (lf 51133398229021) (lf 51133398229021)) (lf 3260681)) (node (node (lf 34636831121423) (lf 1116994970222805022) (lf 34636831121423) (lf 34636831121423)) (node (lf 11953940561512800755716) (lf 122055186694156) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1108016365720617126) (lf 3457383)) (node (node (lf 15637749925) (lf 9371864818334892130348) (lf 15637749925) (lf 15637749925)) (node (lf 121509793800333) (lf 127553684439066) (lf 121509793800333) (lf 121509793800333)) (lf 7449927727) (lf 9060433950))) (node (node (node (lf 1646745) (lf 125353251864666) (lf 1646745) (lf 1646745)) (node (lf 132503030849681) (lf 13825163342) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232775721031) (lf 7010555466210603302938) (lf 52232775721031) (lf 52232775721031)) (lf 66527500640313)) (node (node (lf 12013756563) (lf 963883575726948380) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 9372026971011221946454) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364418591) (lf 120959030493246) (lf 69825364418591) (lf 69825364418591)) (lf 3162407)) (node (node (lf 18144022470681) (lf 1080976068271767582) (lf 18144022470681) (lf 18144022470681)) (node (lf 5436416071) (lf 8191029986742780477454) (lf 5436416071) (lf 5436416071)) (lf 9150666052579048063144) (lf 3424627)) (node (node (lf 11745452171) (lf 136351119769646) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465358) (lf 1441840) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129454063665) (lf 1026915281966759980))) (node (node (node (lf 7453250302387237781643) (lf 1144046255673950320) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 17046683738) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 90170691190816) (lf 122609976533143) (lf 122609976533143)) (lf 1007675)) (node (node (lf 12416458905) (lf 1035953265466703900) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860077) (lf 78074720927756) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564335777) (lf 127557308317776) (lf 14564335777) (lf 14564335777)) (lf 3522875)) (node (node (lf 125905692565667) (lf 1144031961552699422) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 7674593210272011567118) (lf 15638077641) (lf 15638077641)) (lf 1958091) (lf 3359103)) (node (node (lf 103915728511141) (lf 9372080992216517935150) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297862) (lf 122059079008326) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 958547) (lf 1026919680013271092))))) (node (node (node (node (node (lf 1138821) (lf 12483338298) (lf 1138821) (lf 1138821)) (node (lf 103915460010125) (lf 12080332852) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092016033906830) (lf 122060286967896) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13651140118578578735154)) (node (node (lf 112711552835723) (lf 112155286552604) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550824083) (lf 139653278580836) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 7010609512704666730528) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020088513050138345532)) (node (node (lf 50029859676187) (lf 1117019159478976540) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570745373) (lf 90169349013516) (lf 68723570745373) (lf 68723570745373)) (node (lf 122060287901856) (lf 127558247841886) (lf 122060287901856) (lf 122060287901856)) (lf 3359055)) (node (node (lf 8412526037914533249156) (lf 139646433181726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107553867) (lf 103363622961166) (lf 6107553867) (lf 6107553867)) (lf 7584194661) (lf 3506559))) (node (node (node (lf 1155205) (lf 17046683655) (lf 1155205) (lf 1155205)) (node (lf 61027123601455) (lf 126456320278586) (lf 61027123601455) (lf 61027123601455)) (node (lf 14027432081) (lf 6936696430122569564182) (lf 14027432081) (lf 14027432081)) (lf 16712114405)) (node (node (lf 927837190347636870) (lf 1135002771930857500) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12416508055) (lf 8855401037858544992332) (lf 12416508055) (lf 12416508055)) (node (lf 16711885001) (lf 96768029491236) (lf 16711885001) (lf 16711885001)) (lf 140204243271870)) (node (node (lf 51129505521677) (lf 1116988373152940062) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114325179) (lf 6936714439023520940044) (lf 17114325179) (lf 17114325179)) (lf 1892455) (lf 3473755)) (node (node (lf 3825541157) (lf 837764094731173932) (lf 3825541157) (lf 3825541157)) (node (lf 51132458639373) (lf 101165136543766) (lf 51132458639373) (lf 51132458639373)) (lf 15906676909) (lf 138547391594524))) (node (node (node (lf 1187975) (lf 1080977169192976462) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715618958) (lf 8855464078357723643962) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832836805) (lf 114359276273686) (lf 14832836805) (lf 14832836805)) (lf 17114800375)) (node (node (lf 10805715085) (lf 16643981340) (lf 10805715085) (lf 10805715085)) (node (lf 12416622761) (lf 1080977167783510094) (lf 12416622761) (lf 12416622761)) (node (lf 16980353229) (lf 120958627840056) (lf 16980353229) (lf 16980353229)) (lf 3162391)) (node (node (lf 52228882915351) (lf 14362001438) (lf 52228882915351) (lf 52228882915351)) (node (lf 15369609413) (lf 103363622961166) (lf 15369609413) (lf 15369609413)) (lf 66528037642341) (lf 3457387)) (node (node (lf 1400875) (lf 810743596478529582) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 104464342564896) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114734831) (lf 138546786844677))) (node (node (node (lf 1812045835) (lf 139646903238746) (lf 1812045835) (lf 1812045835)) (node (lf 8855234388183685070992) (lf 139651802185806) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215151126) (lf 8560136011600552755226) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905641238713)) (node (node (lf 14429659287) (lf 1144027563506122780) (lf 14429659287) (lf 14429659287)) (node (lf 105015911211163) (lf 1144039658134208602) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699579599) (lf 8560226106682844512324) (lf 140202699579599) (lf 140202699579599)) (lf 3457325)) (node (node (lf 3422871587) (lf 113255738097694) (lf 3422871587) (lf 3422871587)) (node (lf 5973352521) (lf 84671925010446) (lf 5973352521) (lf 5973352521)) (lf 909421) (lf 3424633)) (node (node (lf 26941055082509) (lf 8486430111093989425198) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945543) (lf 120958896275516) (lf 122609573945543) (lf 122609573945543)) (lf 132507191877809) (lf 11678031918)))) (node (node (node (node (lf 1138823) (lf 1089626) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486564) (lf 139650057355316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396576851988690042896) (lf 127558113624156) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2023635)) (node (node (lf 918828891447050372) (lf 125351036698652) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447603) (lf 139653412798566) (lf 103916265447603) (lf 103916265447603)) (node (lf 1549287205854838808) (lf 8191210140623480274976) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 139104597278908)) (node (node (lf 102264984453258) (lf 1144046255204073500) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100905971885) (lf 114358605185036) (lf 139100905971885) (lf 139100905971885)) (lf 13134604257418583777348) (lf 3490127)) (node (node (lf 10846892702916925472774) (lf 1117019159478976542) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758980291) (lf 8117423154432903200782) (lf 13758980291) (lf 13758980291)) (lf 8389501029) (lf 95666437472284))) (node (node (node (lf 188423) (lf 1026932874152804428) (lf 188423) (lf 188423)) (node (lf 105015240155303) (lf 139650460008506) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 87970996813846) (lf 1728595) (lf 1728595)) (lf 2072821)) (node (node (lf 3288473615) (lf 918836583665713180) (lf 3288473615) (lf 3288473615)) (node (lf 12819259543) (lf 1080976068271882316) (lf 12819259543) (lf 12819259543)) (node (lf 104576584825608357357961290) (lf 6789194543922755797030) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162371)) (node (node (lf 18144022454295) (lf 1144013269854748702) (lf 18144022454295) (lf 18144022454295)) (node (lf 13356277955) (lf 8117414146134136815628) (lf 13356277955) (lf 13356277955)) (lf 13208400242012120989734) (lf 3514795)) (node (node (lf 7046897705) (lf 125355869110316) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939107644646129676) (lf 96767358402586) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1957999) (lf 1089566))) (node (node (node (lf 1253509) (lf 1026938371710943318) (lf 1253509) (lf 1253509)) (node (lf 26941189365777) (lf 117661435084876) (lf 26941189365777) (lf 26941189365777)) (node (lf 1098999269854691524) (lf 122055857782806) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 17114783975)) (node (node (lf 14027071633) (lf 963882476215304220) (lf 14027071633) (lf 14027071633)) (node (lf 16711622809) (lf 8855473096552094679118) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451415) (lf 8191246184813662093372) (lf 69825364451415) (lf 69825364451415)) (lf 3195163)) (node (node (lf 34636696838159) (lf 16107044894) (lf 34636696838159) (lf 34636696838159)) (node (lf 118211393167559) (lf 1163278) (lf 118211393167559) (lf 118211393167559)) (lf 132506789404841) (lf 3375473)) (node (node (lf 3959808043) (lf 112161863598126) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 122056528871456) (lf 1695823) (lf 1695823)) (lf 16040911055) (lf 783720902088310828))) (node (node (node (lf 11476770955) (lf 1117018060839911524) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (node (lf 135804653084887) (lf 104463939911706) (lf 135804653084887) (lf 135804653084887)) (lf 1121531563521802424)) (node (node (lf 3825410071) (lf 1135024762163740700) (lf 3825410071) (lf 3825410071)) (node (lf 846779546229620890) (lf 1144046255204073562) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967087265) (lf 122058944790596) (lf 14967087265) (lf 14967087265)) (lf 3309873)) (node (node (lf 12013838499) (lf 1135020364117164062) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 7674566188674247294990) (lf 14027399367) (lf 14027399367)) (lf 909387) (lf 3375485)) (node (node (lf 90673421238059478307651596) (lf 1026916379263713326) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609573945487) (lf 107764890763326) (lf 122609573945487) (lf 122609573945487)) (lf 1085498367919587536) (lf 1080959577006932014)))) (node (node (node (node (lf 1597579) (lf 16107217008) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488437388) (lf 1116991671688183860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178595533) (lf 5903651740395191353366) (lf 132505178595533) (lf 132505178595533)) (lf 2007157)) (node (node (lf 81604190059559036492267526) (lf 138546786844700) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1098981675520925874) (lf 138555109113976) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711885015) (lf 114359947362336) (lf 16711885015) (lf 16711885015)) (lf 14093884496544902529118)) (node (node (lf 102264984453258) (lf 837764092583575582) (lf 102264984453258) (lf 102264984453258)) (node (lf 138551150198956) (lf 1146892) (lf 138551150198956) (lf 138551150198956)) (lf 130307766132901) (lf 3424599)) (node (node (lf 15503515811) (lf 1144046255204073502) (lf 15503515811) (lf 15503515811)) (node (lf 927853687049044106) (lf 108861181181966) (lf 927853687049044106) (lf 927853687049044106)) (lf 8389500973) (lf 102263507337244))) (node (node (node (lf 1237127) (lf 1135019264605519877) (lf 1237127) (lf 1237127)) (node (lf 105015105904783) (lf 9371864826031473524794) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761491) (lf 96767089967126) (lf 1761491) (lf 1761491)) (lf 2007221)) (node (node (lf 5435957261) (lf 1144016568389681180) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974287270054) (lf 9372026965513663807564) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 104576584825607806998102042) (lf 104464745218086) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3383707)) (node (node (lf 18144022421519) (lf 963872580610506782) (lf 18144022421519) (lf 18144022421519)) (node (lf 14161600707) (lf 114358605185036) (lf 14161600707) (lf 14161600707)) (lf 135805189808295) (lf 3359079)) (node (node (lf 15637749927) (lf 139649520484396) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 114359544709146) (lf 114912724033677) (lf 114912724033677)) (lf 7584210991) (lf 117656670355486))) (node (node (node (lf 1384593) (lf 1135024762768031830) (lf 1384593) (lf 1384593)) (node (lf 97318524526737) (lf 138552156323916) (lf 97318524526737) (lf 97318524526737)) (node (lf 134155184259268) (lf 8191075029336124031002) (lf 134155184259268) (lf 134155184259268)) (lf 2023655)) (node (node (lf 10403111059) (lf 1117004865827602460) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 1135024762163773526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451359) (lf 127555966140476) (lf 69825364451359) (lf 69825364451359)) (lf 3522851)) (node (node (lf 86441664369572614550798350) (lf 927853678659469342) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8486466154191170060422) (lf 6936651389728249266190) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136905372803273) (lf 3482023)) (node (node (lf 12550774955) (lf 125356003328046) (lf 12550774955) (lf 12550774955)) (node (lf 52232104501263) (lf 1359910) (lf 52232104501263) (lf 52232104501263)) (lf 16040714415) (lf 927836090164428844))) (node (node (node (lf 13624270987) (lf 1080990363332509798) (lf 13624270987) (lf 13624270987)) (node (lf 3959840787) (lf 16107044954) (lf 3959840787) (lf 3959840787)) (node (lf 122609976631447) (lf 8560289133987883630618) (lf 122609976631447) (lf 122609976631447)) (lf 1024123)) (node (node (lf 10805780631) (lf 136347495645212) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504349) (lf 9298240003512342544486) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832836817) (lf 8560262142076933308496) (lf 14832836817) (lf 14832836817)) (lf 3440955)) (node (node (lf 88253503491431971867082756) (lf 1080981565829988382) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270277) (lf 6125057700878335901710) (lf 14564270277) (lf 14564270277)) (lf 1958125) (lf 3473789)) (node (node (lf 97318390292621) (lf 9298239972726016966702) (lf 97318390292621) (lf 97318390292621)) (node (lf 131406606491847) (lf 1556542) (lf 131406606491847) (lf 131406606491847)) (lf 1085498367650955440) (lf 918833288956182580)))) (node (node (node (node (lf 7158066364012550996100) (lf 16912523388) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 9372062981116543303732) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027448465) (lf 8191048005539336503318) (lf 14027448465) (lf 14027448465)) (lf 8389566565)) (node (node (lf 783705509597364358) (lf 918828887084204060) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12416606359) (lf 927853679464792140) (lf 12416606359) (lf 12416606359)) (node (lf 1777865) (lf 122056528871456) (lf 1777865) (lf 1777865)) (lf 115457101795695841518534718)) (node (node (lf 33537051025421) (lf 11677319198) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823216705583) (lf 8117261023746805940236) (lf 69823216705583) (lf 69823216705583)) (lf 1099008067021611172) (lf 3227993)) (node (node (lf 3288670247) (lf 95669054717996) (lf 3288670247) (lf 3288670247)) (node (lf 51132458688525) (lf 122055320911886) (lf 51132458688525) (lf 51132458688525)) (lf 16175177933) (lf 112159112134684))) (node (node (node (lf 335897) (lf 963883578881130574) (lf 335897) (lf 335897)) (node (lf 7010555477762724118670) (lf 1080966172667232314) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 8191210135125922136086) (lf 14430134419) (lf 14430134419)) (lf 8121147479)) (node (node (lf 9731956877) (lf 737308) (lf 9731956877) (lf 9731956877)) (node (lf 1107989973884518550) (lf 8486466157483194499150) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 68725718605853) (lf 8560280138883256778800) (lf 68725718605853) (lf 68725718605853)) (lf 3293449)) (node (node (lf 52229017165839) (lf 1135009369000722462) (lf 52229017165839) (lf 52229017165839)) (node (lf 13758931139) (lf 82472901722126) (lf 13758931139) (lf 13758931139)) (lf 1908841) (lf 3506535)) (node (node (lf 12416589993) (lf 1080958476085837868) (lf 12416589993) (lf 12416589993)) (node (lf 130305886822541) (lf 1261594) (lf 130305886822541) (lf 130305886822541)) (lf 8523735119) (lf 125351036698629))) (node (node (node (lf 1646761) (lf 126452763508826) (lf 1646761) (lf 1646761)) (node (lf 132503030833321) (lf 126457662455886) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232775720983) (lf 96767358402586) (lf 52232775720983) (lf 52232775720983)) (lf 13872496543863466164312)) (node (node (lf 14161240211) (lf 113255738097692) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559963) (lf 9298276023513268551766) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364353055) (lf 122058542137406) (lf 69825364353055) (lf 69825364353055)) (lf 3227943)) (node (node (lf 1297054836503805968) (lf 1117004865827602462) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047028807) (lf 82472901722126) (lf 7047028807) (lf 7047028807)) (lf 8855486620552901755048) (lf 3473779)) (node (node (lf 12550758563) (lf 138550143057966) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644899552838074382) (lf 103366441533496) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13577312605488510992464) (lf 1035922481221517356))) (node (node (node (lf 1155085) (lf 1135043454465704056) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 126459138850916) (lf 1532083) (lf 1532083)) (node (lf 135804653068439) (lf 91270202834976) (lf 135804653068439) (lf 135804653068439)) (lf 2072701)) (node (node (lf 14563942553) (lf 1117018059967332380) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860061) (lf 5903597691702104670220) (lf 68723570860061) (lf 68723570860061)) (node (lf 122060556402896) (lf 120960775323736) (lf 122060556402896) (lf 122060556402896)) (lf 3547567)) (node (node (lf 125906229436579) (lf 126450683035678) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638143177) (lf 7674638246268285353998) (lf 15638143177) (lf 15638143177)) (lf 1958059) (lf 3383707)) (node (node (lf 97318390243469) (lf 102266661453876) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191291231262545068174) (lf 1622086) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 958515) (lf 1035926879268028468))))) (node (node (node (node (node (lf 1204357) (lf 13691297868) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 131953475846196) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 127557845188696) (lf 1712209) (lf 1712209)) (lf 2023669)) (node (node (lf 112711552868493) (lf 113254932398108) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 131956831289446) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 8191201133424225517600) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 114852565098911132447113276)) (node (node (lf 50031738724379) (lf 1135033558256893980) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399665325) (lf 96766418878476) (lf 103916399665325) (lf 103916399665325)) (lf 120960776274080) (lf 3408207)) (node (node (lf 8412526040113757855876) (lf 1035953265466703902) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6107521091) (lf 7231979438893234110478) (lf 6107521091) (lf 6107521091)) (lf 8389533805) (lf 3539327))) (node (node (node (lf 1351813) (lf 927853682350473292) (lf 1351813) (lf 1351813)) (node (lf 34637770711055) (lf 131953878499386) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948553) (lf 7010483406417541988374) (lf 16174948553) (lf 16174948553)) (lf 2040053)) (node (node (lf 1187857) (lf 12080021532) (lf 1187857) (lf 1187857)) (node (lf 16577405095) (lf 9150548943038434689100) (lf 16577405095) (lf 16577405095)) (node (lf 16711884953) (lf 8560118002699601379364) (lf 16711884953) (lf 16711884953)) (lf 140204243140798)) (node (node (lf 51131384602653) (lf 1135002771930857502) (lf 51131384602653) (lf 51131384602653)) (node (lf 140200551866543) (lf 90169349013516) (lf 140200551866543) (lf 140200551866543)) (lf 57731273252903) (lf 3490139)) (node (node (lf 7046766629) (lf 112161729380396) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947140) (lf 118757322850326) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16980484301) (lf 139646903238684))) (node (node (node (lf 1253511) (lf 1144027563976278094) (lf 1253511) (lf 1253511)) (node (lf 8781505959233624260750) (lf 9298239979323086733370) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443482329) (lf 118757322850326) (lf 16443482329) (lf 16443482329)) (lf 16712130791)) (node (node (lf 11879456909) (lf 16912449564) (lf 11879456909) (lf 11879456909)) (node (lf 12416622745) (lf 1135020364117262414) (lf 12416622745) (lf 12416622745)) (node (lf 16980353229) (lf 122058139484216) (lf 16980353229) (lf 16980353229)) (lf 3211543)) (node (node (lf 34636696870927) (lf 737310) (lf 34636696870927) (lf 34636696870927)) (node (lf 8412634141899923931268) (lf 120955809267726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132506789404901) (lf 3506539)) (node (node (lf 3154485291) (lf 9297969756748374245422) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 114359947362336) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175194319) (lf 139646432690181))) (node (node (node (lf 1812062219) (lf 139647037456474) (lf 1812062219) (lf 1812062219)) (node (lf 1080961229026328720) (lf 14362034262) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038389123694614) (lf 103364428267546) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 136904835801273)) (node (node (lf 14429642899) (lf 117653784674332) (lf 14429642899) (lf 14429642899)) (node (lf 855787295844221098) (lf 1080990361923141722) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 139652943757518) (lf 114362363281476) (lf 139652943757518) (lf 139652943757518)) (lf 3522861)) (node (node (lf 10699336765825203077155) (lf 1035941170838618142) (lf 10699336765825203077155) (lf 10699336765825203077155)) (node (lf 7047094345) (lf 6493974567954688507918) (lf 7047094345) (lf 7047094345)) (lf 1007725) (lf 3449251)) (node (node (lf 33538393350157) (lf 8855364992568851546158) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967751) (lf 122058407919676) (lf 131405666967751) (lf 131405666967751)) (lf 132507057856689) (lf 918829990421299246)))) (node (node (node (node (lf 1204359) (lf 15301910628) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 8486430114392524308532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226540187664) (lf 1802332) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2023603)) (node (node (lf 918828891648401540) (lf 126450682544156) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973740197) (lf 136355548954736) (lf 101716973740197) (lf 101716973740197)) (node (lf 1549304248486395928) (lf 104464342564896) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 1139544861982818492)) (node (node (lf 10403070090) (lf 1135043453861691420) (lf 10403070090) (lf 10403070090)) (node (lf 103916332548268) (lf 120955675049996) (lf 103916332548268) (lf 103916332548268)) (lf 13134604257418583777316) (lf 3244369)) (node (node (lf 11745435815) (lf 1135033558256893982) (lf 11745435815) (lf 11745435815)) (node (lf 13758980235) (lf 8191210130727875624974) (lf 13758980235) (lf 13758980235)) (lf 7315693645) (lf 95666571690012))) (node (node (node (lf 319495) (lf 1035940073407561804) (lf 319495) (lf 319495)) (node (lf 97318524477583) (lf 8412634134196832010298) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 7305658333195195957270) (lf 6107619411) (lf 6107619411)) (lf 16980549813)) (node (node (lf 5435957263) (lf 102260621656092) (lf 5435957263) (lf 5435957263)) (node (lf 12819161239) (lf 1144026463994593356) (lf 12819161239) (lf 12819161239)) (node (lf 104576584825608357357961242) (lf 8560081975002093977638) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195139)) (node (node (lf 18144022454287) (lf 12482723870) (lf 18144022454287) (lf 18144022454287)) (node (lf 13624713411) (lf 103363488743436) (lf 13624713411) (lf 13624713411)) (lf 135805324288199) (lf 3375461)) (node (node (lf 11342766245) (lf 131952938975276) (lf 11342766245) (lf 11342766245)) (node (lf 114912724082829) (lf 101165404979226) (lf 114912724082829) (lf 114912724082829)) (lf 7584211047) (lf 245767))) (node (node (node (lf 1384581) (lf 1035945570965700694) (lf 1384581) (lf 1384581)) (node (lf 62125695688749) (lf 13690945612) (lf 62125695688749) (lf 62125695688749)) (node (lf 120960776290500) (lf 127553416003606) (lf 120960776290500) (lf 120960776290500)) (lf 17114783959)) (node (node (lf 14027202705) (lf 112156226453532) (lf 14027202705) (lf 14027202705)) (node (lf 1116994424494424216) (lf 9298239990318203011150) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 52232909938719) (lf 8191327249606954909756) (lf 52232909938719) (lf 52232909938719)) (lf 3490077)) (node (node (lf 52228882882575) (lf 16643981342) (lf 52228882882575) (lf 52228882882575)) (node (lf 127008023109831) (lf 5682272792713718054926) (lf 127008023109831) (lf 127008023109831)) (lf 136904835915977) (lf 3408241)) (node (node (lf 3154468875) (lf 113261375242286) (lf 3154468875) (lf 3154468875)) (node (lf 52232238784583) (lf 127554087092256) (lf 52232238784583) (lf 52232238784583)) (lf 16040911023) (lf 810742499852582956))) (node (node (node (lf 13624254603) (lf 1135032459349426276) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 139652339056726) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 114359544709146) (lf 122610110881943) (lf 122610110881943)) (lf 9187586568371679461560)) (node (node (lf 5972893719) (lf 1144031961552699420) (lf 5972893719) (lf 5972893719)) (node (lf 855786745484361882) (lf 1144050653250650202) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967054545) (lf 114362497499206) (lf 14967054545) (lf 14967054545)) (lf 3522869)) (node (node (lf 1351717) (lf 1144027563506122782) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 8191075022739054264334) (lf 14564270279) (lf 14564270279)) (lf 909355) (lf 3391869)) (node (node (lf 90673421238057828838834188) (lf 1080959575597465646) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131405666967695) (lf 120959030493246) (lf 131405666967695) (lf 131405666967695)) (lf 1085498367919587504) (lf 1116988374025961518)))) (node (node (node (node (lf 1335443) (lf 16107044871) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1135006070466101300) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 6493947550754970746902) (lf 14027448521) (lf 14027448521)) (lf 8389599349)) (node (node (lf 81605370651179753903570950) (lf 139646432690204) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1098979476296319140) (lf 139654620758136) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14564384921) (lf 118757993938976) (lf 14564384921) (lf 14564384921)) (lf 14093884496544902529086)) (node (node (lf 18143888236557) (lf 11543085086) (lf 18143888236557) (lf 18143888236557)) (node (lf 138551150149804) (lf 82472767504396) (lf 138551150149804) (lf 138551150149804)) (lf 134705812644005) (lf 3473751)) (node (node (lf 15503581351) (lf 1135043453861691422) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 114358739402766) (lf 1679437) (lf 1679437)) (lf 7315497005) (lf 229381))) (node (node (node (lf 1368199) (lf 1135019265209892940) (lf 1368199) (lf 1368199)) (node (lf 105015105872015) (lf 8855364999165921312826) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728707) (lf 7305757412386998288406) (lf 1728707) (lf 1728707)) (lf 2023543)) (node (node (lf 3288604689) (lf 13690830876) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974287270038) (lf 9298276018015710412876) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1810525) (lf 8560118009296671146032) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 34636831121431) (lf 102260621656094) (lf 34636831121431) (lf 34636831121431)) (node (lf 14161633475) (lf 8560280119092047478796) (lf 14161633475) (lf 14161633475)) (lf 1108016365787996358) (lf 3408231)) (node (node (lf 11879653541) (lf 8855355984270085161004) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 120956614574106) (lf 121510062301325) (lf 121510062301325)) (lf 8523735143) (lf 117656804573214))) (node (node (node (lf 1646737) (lf 1144031962022789206) (lf 1646737) (lf 1646737)) (node (lf 132503030849709) (lf 139651667968076) (lf 132503030849709) (lf 132503030849709)) (node (lf 134155184308420) (lf 87971265249306) (lf 134155184308420) (lf 134155184308420)) (lf 2023639)) (node (node (lf 12013723795) (lf 1135019264605519900) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 1144031961552732246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364418639) (lf 108864402407486) (lf 69825364418639) (lf 69825364418639)) (lf 3178789)) (node (node (lf 86441664369572064459407374) (lf 963882476215304222) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8486466157489772093574) (lf 7010438366023221690382) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 136905372803241) (lf 3359091)) (node (node (lf 11611234443) (lf 126455514972206) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465414) (lf 103365904662576) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1974385) (lf 963864887183458348))) (node (node (node (lf 11476885643) (lf 1135033558861054054) (lf 11476885643) (lf 11476885643)) (node (lf 1482931) (lf 16643981402) (lf 1482931) (lf 1482931)) (node (lf 118211661586583) (lf 122056126218266) (lf 118211661586583) (lf 118211661586583)) (lf 1040507)) (node (node (lf 12416393367) (lf 138546787336220) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860085) (lf 9298276032309361573990) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832836769) (lf 120960238452816) (lf 14832836769) (lf 14832836769)) (lf 3473723)) (node (node (lf 88255274378863047984037892) (lf 1117010363385823262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012101) (lf 7305649321597894688782) (lf 15638012101) (lf 15638012101)) (lf 1941707) (lf 3506557)) (node (node (lf 103915460059301) (lf 9298276001523035996206) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609439662223) (lf 114362363281476) (lf 122609439662223) (lf 122609439662223)) (lf 1085497268139327664) (lf 963869285229969460)))) (node (node (node (node (lf 106501) (lf 16912449543) (lf 106501) (lf 106501)) (node (lf 34637904994343) (lf 112162668904506) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595473) (lf 8559982887014198624278) (lf 132505178595473) (lf 132505178595473)) (lf 8389566517)) (node (node (lf 927820697673220230) (lf 1080958476085461020) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12819308711) (lf 8855365009061525962828) (lf 12819308711) (lf 12819308711)) (node (lf 2040025) (lf 127554087092256) (lf 2040025) (lf 2040025)) (lf 140204310257855)) (node (node (lf 51129237069837) (lf 927837185984806942) (lf 51129237069837) (lf 51129237069837)) (node (lf 69823216705567) (lf 84671790792716) (lf 69823216705567) (lf 69823216705567)) (lf 1062977070777794724) (lf 3277145)) (node (node (lf 3825541159) (lf 783720899202629676) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140421) (lf 127552879132686) (lf 51132727140421) (lf 51132727140421)) (lf 16175177901) (lf 8926216220))) (node (node (node (lf 598057) (lf 113258623877198) (lf 598057) (lf 598057)) (node (lf 8781505959783715651750) (lf 1116994970223067194) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832836819) (lf 8560145016600784257046) (lf 14832836819) (lf 14832836819)) (lf 8523800679)) (node (node (lf 10805715087) (lf 15301640220) (lf 10805715087) (lf 10805715087)) (node (lf 1515577) (lf 8855401038958056620110) (lf 1515577) (lf 1515577)) (node (lf 68725718491165) (lf 120958090969136) (lf 68725718491165) (lf 68725718491165)) (lf 3195149)) (node (node (lf 52231030448159) (lf 1144016568389681182) (lf 52231030448159) (lf 52231030448159)) (node (lf 15369543875) (lf 84671925010446) (lf 15369543875) (lf 15369543875)) (lf 62129454243941) (lf 3539303)) (node (node (lf 15637815465) (lf 1116987273641672748) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629901) (lf 96767761055776) (lf 130306960629901) (lf 130306960629901)) (lf 8523735087) (lf 125353251864606))) (node (node (node (lf 7379454317793767374980) (lf 131950321729626) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030833297) (lf 131955220676686) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 7010609509406131847194) (lf 48934106488855) (lf 48934106488855)) (lf 13872496543863466164280)) (node (node (lf 945853788618670227) (lf 1080977167783411740) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103916399648923) (lf 9372081014206750490710) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967038159) (lf 127556100358206) (lf 14967038159) (lf 14967038159)) (lf 3309863)) (node (node (lf 10805772432) (lf 1135019264605519902) (lf 10805772432) (lf 10805772432)) (node (lf 5436416069) (lf 5903651735997144842254) (lf 5436416069) (lf 5436416069)) (lf 9150634525732254580904) (lf 3252619)) (node (node (lf 12550758539) (lf 139649654702126) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300615) (lf 1507384) (lf 114912858300615) (lf 114912858300615)) (lf 13577312605488510992432) (lf 1080958477495304236))) (node (node (node (lf 42334217805837) (lf 1144050653720461432) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466531) (lf 131956697071716) (lf 1466531) (lf 1466531)) (node (lf 135804116066455) (lf 7674638256163890004000) (lf 135804116066455) (lf 135804116066455)) (lf 14020088513050675347548)) (node (node (lf 14564139161) (lf 1135032458745249820) (lf 14564139161) (lf 14564139161)) (node (lf 33538661785629) (lf 7674485122781442850828) (lf 33538661785629) (lf 33538661785629)) (node (lf 999920078052524192) (lf 122060286967896) (lf 999920078052524192) (lf 999920078052524192)) (lf 3293509)) (node (node (lf 125906229502117) (lf 131948912263198) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 8191147080333092323342) (lf 1663051) (lf 1663051)) (lf 1663147) (lf 3408255)) (node (node (lf 103915728511117) (lf 8855274923874838855732) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781587041621250719886) (lf 120960238452816) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 974931) (lf 1080962875541815348))))) (node (node (node (node (node (lf 1335429) (lf 13825515598) (lf 1335429) (lf 1335429)) (node (lf 130304812884109) (lf 136351522422836) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434573) (lf 1769560) (lf 62127843434573) (lf 62127843434573)) (lf 2007251)) (node (node (lf 774698310208405636) (lf 117653515780124) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638579237) (lf 136354877866086) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061472918) (lf 8560136014899087638560) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139104597410012)) (node (node (lf 50031738740763) (lf 1117024657037197340) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100906021045) (lf 103363488743436) (lf 139100906021045) (lf 139100906021045)) (lf 1876069) (lf 3440975)) (node (node (lf 1368103) (lf 1117018059967332382) (lf 1368103) (lf 1368103)) (node (lf 6107521035) (lf 7305766415188206534670) (lf 6107521035) (lf 6107521035)) (lf 7584194637) (lf 8925724700))) (node (node (node (lf 1613957) (lf 963882479369502796) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122169870) (lf 136351925076026) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174948497) (lf 8191075027137100775446) (lf 16174948497) (lf 16174948497)) (lf 16712114357)) (node (node (lf 1140973581) (lf 1080962874132037660) (lf 1140973581) (lf 1140973581)) (node (lf 16577405079) (lf 9298122895628379537484) (lf 16577405079) (lf 16577405079)) (node (lf 52233044189211) (lf 103365099356196) (lf 52233044189211) (lf 52233044189211)) (lf 140203706269886)) (node (node (lf 51131384569869) (lf 12080021534) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325167) (lf 7674638245168773726220) (lf 17114325167) (lf 17114325167)) (lf 13208400242012188368966) (lf 3539291)) (node (node (lf 3825606697) (lf 117659287601196) (lf 3825606697) (lf 3825606697)) (node (lf 100344827885064449117683724) (lf 1228822) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16980484269) (lf 94566925828126))) (node (node (node (lf 1384583) (lf 117656670388310) (lf 1384583) (lf 1384583)) (node (lf 1450033) (lf 9298276008120105762874) (lf 1450033) (lf 1450033)) (node (lf 16443449541) (lf 120956346138646) (lf 16443449541) (lf 16443449541)) (lf 16712130775)) (node (node (lf 14026940557) (lf 17046683676) (lf 14026940557) (lf 14026940557)) (node (lf 16711622837) (lf 1144027563506221134) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 8191210156016643063868) (lf 1826911) (lf 1826911)) (lf 3227927)) (node (node (lf 52228882915343) (lf 15301640222) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 122055320911886) (lf 1630279) (lf 1630279)) (lf 136904835916005) (lf 3539307)) (node (node (lf 3959791659) (lf 102266258800686) (lf 3959791659) (lf 3959791659)) (node (lf 8707854107422429315212) (lf 118757993938976) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175194287) (lf 139646903238686))) (node (node (node (lf 9597722763) (lf 1035953267547095140) (lf 9597722763) (lf 9597722763)) (node (lf 1080961229026295952) (lf 131955757547606) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122610110882003) (lf 8191210137324945391642) (lf 122610110882003) (lf 122610110882003)) (lf 1121531563521933528)) (node (node (lf 963853893275631750) (lf 1080981565829988380) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 855787295844221082) (lf 1117019159478976602) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967087321) (lf 8560262135479863541828) (lf 14967087321) (lf 14967087321)) (lf 3457327)) (node (node (lf 11208532131) (lf 1080977167783411742) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 6936696425724523053070) (lf 7047159881) (lf 7047159881)) (lf 893003) (lf 3187075)) (node (node (lf 33538124849165) (lf 9298086850338686091310) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858267791) (lf 127555966140476) (lf 114912858267791) (lf 114912858267791)) (lf 132507057660081) (lf 95666437832750)))) (node (node (node (node (lf 1204363) (lf 15436128358) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486540) (lf 9298086853637220974644) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716465226405969936) (lf 1818718) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1728691)) (node (node (lf 1171471) (lf 131948911771676) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 138554572243056) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777879) (lf 107762877497376) (lf 1777879) (lf 1777879)) (lf 2089087)) (node (node (lf 12483518610) (lf 1144050653250650140) (lf 12483518610) (lf 12483518610)) (node (lf 1135011022429913260) (lf 122055186694156) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 13134604257418382180388) (lf 3260753)) (node (node (lf 15503532199) (lf 1144040757645852702) (lf 15503532199) (lf 15503532199)) (node (lf 13893198019) (lf 104463134605326) (lf 13893198019) (lf 13893198019)) (lf 7315693613) (lf 98964972404764))) (node (node (node (lf 581639) (lf 1080976069681348684) (lf 581639) (lf 581639)) (node (lf 105015240155279) (lf 8855355991966666555450) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586627) (lf 7010555464011580047382) (lf 6107586627) (lf 6107586627)) (lf 2007269)) (node (node (lf 2214731789) (lf 1080966172666970140) (lf 2214731789) (lf 2214731789)) (node (lf 16577454231) (lf 9371972922318135263308) (lf 16577454231) (lf 16577454231)) (node (lf 104576584825608357357895706) (lf 96768163708966) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3416479)) (node (node (lf 34636831121435) (lf 918836583665713182) (lf 34636831121435) (lf 34636831121435)) (node (lf 14161584323) (lf 7231979437793722482700) (lf 14161584323) (lf 14161584323)) (lf 128108608413863) (lf 3424613)) (node (node (lf 11879653543) (lf 136350985551916) (lf 11879653543) (lf 11879653543)) (node (lf 112713566560397) (lf 103364428267546) (lf 112713566560397) (lf 112713566560397)) (lf 8523751535) (lf 1105950))) (node (node (node (lf 1646725) (lf 1080981567239487574) (lf 1646725) (lf 1646725)) (node (lf 11215841098488869093392) (lf 131955086458956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134155184308434) (lf 6936696432321592819738) (lf 134155184308434) (lf 134155184308434)) (lf 2089207)) (node (node (lf 1204243) (lf 1026932871938015260) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1080981565830021206) (lf 1531963) (lf 1531963)) (node (lf 69825364451407) (lf 118759872987196) (lf 69825364451407) (lf 69825364451407)) (lf 3490079)) (node (node (lf 52231030431767) (lf 16912449566) (lf 52231030431767) (lf 52231030431767)) (node (lf 7896134315035445444742) (lf 5903633721598635327502) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 136904835915945) (lf 3441009)) (node (node (lf 11745468587) (lf 117659421818926) (lf 11745468587) (lf 11745468587)) (node (lf 44535523106831) (lf 1310752) (lf 44535523106831) (lf 44535523106831)) (lf 17114718415) (lf 11543814188))) (node (node (node (lf 10403045515) (lf 1144039658604183652) (lf 10403045515) (lf 10403045515)) (node (lf 3557187619) (lf 15301640282) (lf 3557187619) (lf 3557187619)) (node (lf 119311441649815) (lf 118757591285786) (lf 119311441649815) (lf 119311441649815)) (lf 1121531562716496056)) (node (node (lf 5972959257) (lf 126450683035676) (lf 5972959257) (lf 5972959257)) (node (lf 1548349) (lf 1144052852273938522) (lf 1548349) (lf 1548349)) (node (lf 14967054497) (lf 122059079008326) (lf 14967054497) (lf 14967054497)) (lf 3359035)) (node (node (lf 55528894275619) (lf 117653784674334) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638012103) (lf 8560009904213916385294) (lf 15638012103) (lf 15638012103)) (lf 614443) (lf 3416479)) (node (node (lf 97318390292645) (lf 1116988373153300526) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609439695047) (lf 122058542137406) (lf 122609439695047) (lf 122609439695047)) (lf 8892402629997261095088) (lf 1144009971790233646)))) (node (node (node (node (lf 1597587) (lf 16644087928) (lf 1597587) (lf 1597587)) (node (lf 26941189349415) (lf 9298194940028278063156) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178595529) (lf 6936669408524805292054) (lf 132505178595529) (lf 132505178595529)) (lf 8121131109)) (node (node (lf 81605370723245044590043142) (lf 837764092583575580) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1098981675319574692) (lf 139654889193596) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14564384969) (lf 120957017227296) (lf 14564384969) (lf 14564384969)) (lf 14093884496544902398014)) (node (node (lf 33537319477275) (lf 94564040146974) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564735) (lf 6936669403027247153164) (lf 1564735) (lf 1564735)) (lf 128108474179749) (lf 3490135)) (node (node (lf 8486285992611741450374) (lf 1144050653250650142) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132458688581) (lf 8191345238716696985614) (lf 51132458688581) (lf 51132458688581)) (lf 16175177957) (lf 1089564))) (node (node (node (lf 1630343) (lf 1135019264605519879) (lf 1630343) (lf 1630343)) (node (lf 131403384938639) (lf 963872580879171642) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728659) (lf 7969840199041750106134) (lf 1728659) (lf 1728659)) (lf 8523817079)) (node (node (lf 5436088337) (lf 13825064988) (lf 5436088337) (lf 5436088337)) (node (lf 1107986675349635222) (lf 9372062994310682837068) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 68725718605901) (lf 103365904662576) (lf 68725718605901) (lf 68725718605901)) (lf 3227913)) (node (node (lf 52229017165847) (lf 1080966172666970142) (lf 52229017165847) (lf 52229017165847)) (node (lf 1613893) (lf 120955675049996) (lf 1613893) (lf 1613893)) (lf 1108016365787996326) (lf 3424615)) (node (node (lf 12416524453) (lf 9150503889449974857772) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323533) (lf 122056126218266) (lf 130306155323533) (lf 130306155323533)) (lf 7449927759) (lf 8926216222))) (node (node (node (lf 1384601) (lf 1144031962157006934) (lf 1384601) (lf 1384601)) (node (lf 132503030849705) (lf 117661569302606) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 91269800181786) (lf 1761367) (lf 1761367)) (lf 2039929)) (node (node (lf 14161207443) (lf 1144026463994478620) (lf 14161207443) (lf 14161207443)) (node (lf 94905178115550791936065562) (lf 9298239994716249522262) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232641437727) (lf 114361960628286) (lf 52232641437727) (lf 52232641437727)) (lf 3309861)) (node (node (lf 1318945) (lf 112156226453534) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 7305586271203111387150) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9150666052579048063176) (lf 3391859)) (node (node (lf 12550791339) (lf 131953073193006) (lf 12550791339) (lf 12550791339)) (node (lf 100949364581849158054887438) (lf 120958090969136) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 62129856716849) (lf 94566926204972))) (node (node (node (lf 13624369291) (lf 1135039056419192944) (lf 13624369291) (lf 13624369291)) (node (lf 12550840499) (lf 16912449626) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068487) (lf 127553684439066) (lf 135804653068487) (lf 135804653068487)) (lf 1007707)) (node (node (lf 14563877015) (lf 139646433181724) (lf 14563877015) (lf 14563877015)) (node (lf 33539064438813) (lf 9372081032898448162936) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832771233) (lf 122059750096976) (lf 14832771233) (lf 14832771233)) (lf 3506491)) (node (node (lf 99517413499043) (lf 1135024762163740702) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335817) (lf 8560027918612425900046) (lf 14564335817) (lf 14564335817)) (lf 1941675) (lf 3539325)) (node (node (lf 103915460059277) (lf 9372062977818008420398) (lf 103915460059277) (lf 103915460059277)) (node (lf 131406606491791) (lf 1605700) (lf 131406606491791) (lf 131406606491791)) (lf 974965) (lf 98964972716084)))) (node (node (node (node (lf 303109) (lf 17046683653) (lf 303109) (lf 303109)) (node (lf 26941189316623) (lf 117660227125306) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432137) (lf 84672461881366) (lf 14027432137) (lf 14027432137)) (lf 7852564533)) (node (node (lf 7600842263877932630150) (lf 1135001672419213340) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819308695) (lf 9298086866831360507980) (lf 12819308695) (lf 12819308695)) (node (lf 1777817) (lf 6789194542823244169252) (lf 1777817) (lf 1777817)) (lf 140203773386943)) (node (node (lf 51131384569883) (lf 95663551791134) (lf 51131384569883) (lf 51131384569883)) (node (lf 69823216607263) (lf 7674566187574735667212) (lf 69823216607263) (lf 69823216607263)) (lf 1099005867796758692) (lf 3359067)) (node (node (lf 7046766631) (lf 98967589650476) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 84672461881366) (lf 44535388872717) (lf 44535388872717)) (lf 16980484325) (lf 125353251864604))) (node (node (node (lf 79791760605869320014184452) (lf 1026933973664432206) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781442908838841073806) (lf 1135009369000984634) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352197) (lf 104463671476246) (lf 14564352197) (lf 14564352197)) (lf 8523800663)) (node (node (lf 11879456911) (lf 15435874332) (lf 11879456911) (lf 11879456911)) (node (lf 66524279119913) (lf 9298122896727891165262) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810637) (lf 122057602613296) (lf 1810637) (lf 1810637)) (lf 3244303)) (node (node (lf 17044242358287) (lf 13690830878) (lf 17044242358287) (lf 17044242358287)) (node (lf 13758963909) (lf 87970459942926) (lf 13758963909) (lf 13758963909)) (lf 66527500755045) (lf 3359083)) (node (node (lf 15637881001) (lf 1144008871808548908) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 101165807632416) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449731119) (lf 126452763508766))) (node (node (node (lf 1138699) (lf 136348368306266) (lf 1138699) (lf 1138699)) (node (lf 797232803100295312) (lf 136353267253326) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232641372183) (lf 8117414153830718210074) (lf 52232641372183) (lf 52232641372183)) (lf 13872496543863466033208)) (node (node (lf 1237015) (lf 1117005965339246620) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 1080989262411497562) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114587351) (lf 108864805060676) (lf 17114587351) (lf 17114587351)) (lf 3375405)) (node (node (lf 2617548835) (lf 1144026463994478622) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 7010456380421731205134) (lf 5973286981) (lf 5973286981)) (lf 9150666052579047833768) (lf 3375481)) (node (node (lf 1417261) (lf 918829987535618094) (lf 1417261) (lf 1417261)) (node (lf 122609573945547) (lf 104466221613116) (lf 122609573945547) (lf 122609573945547)) (lf 13577312605488510795824) (lf 1116987274514333740))) (node (node (node (lf 80999653353768227677749252) (lf 1144052852743716988) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466515) (lf 136354743648356) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571270) (lf 8191147090228696973344) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14020088513050675347516)) (node (node (lf 1269787) (lf 1144039658134208540) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 78074720927756) (lf 68723570810925) (lf 68723570810925)) (node (lf 122060556402848) (lf 122060555403356) (lf 122060556402848) (lf 122060556402848)) (lf 3391821)) (node (node (lf 6641602578041397330052) (lf 136347495645214) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302231115) (lf 96766553096206) (lf 5302231115) (lf 5302231115)) (lf 130857723052202) (lf 3441023)) (node (node (lf 130304812916909) (lf 112162266251316) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125297806) (lf 122059750096976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 974899) (lf 1116991672560844852))))))
set_option maxRecDepth 524288 in
private def p24053 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c3bd87390ef238d434d8347098e136c20088069cbb008c01384b5097a0f244024dd39ba61bba72dc6ef0dea1dec3a9872d0ed61d0c28586850ae212d41cb837d078e201272cc6251c85395e1878ca69cab09ec1908e53862a0b92728c023004a09540e7820c9c9f1cbc3b286e096eb189c5ba4e418af617c25bbc60f08a11b9e37386f496eb009413a82c705292dce3128e408a4b2dcc5bb852516e939362e381d706420912725c5c30d4539262e085369c8f171420c85ea9c8b12643334e43893a199a720c49d0c92199a39bc7370eca1c1a71fc27b056538f631185510a3138ee16383149c73124c23f47318ea61cc271bc49d08a138d62da85268d6f1d7435b803e90e31034438803e9c67246c18d892c9c63358415b4e2f8c36162c14a829302da0bbc286867f1c5b1cbc3b287709c5703d402e422b8456065a361c7670d85385607c8e148eaf1dbc3ab86029c5338a44d082f5133d38a617c82ff13f5386670c815a9c4f1b440ad4e258dd61ca43604e2386a6100a710c31b13b5387e01980350575387630f87598eca1d643014e1b884e017238dc75d0e35386638d875d0da12afe70c8abf15a5386626584d515891af63b486bc9c2f03ec70ac0c900b9384e065805c9acb00fc6b2871c90e321c435b4e118e3621c63ae870c8d7300fc35c87490e3a1232437c86f10e20172707c0fd00b91c962498482822318fc265842d095a1c9439586f70f060b542b6869a821f0444007810e957f133c55f4e0d83fa0c4a705c2551c13171c1204e0785aa381c259445585760acc06980f501cd1136226860708a936a62e88da89c0f1be437d87269c0b192c2e486a28e271d9438947418b62101c2b8874107a91c2e395870a99d733ac2848ca89a7719e408284b91a75380e37d86f89bc715cc6f14e018ea61ce26ffc34d0a6937f63bc86ef0d2b19d434a85ff05a137ee69a876a9bf31774123823c8e071dec3814df78c7a16d43494df5832a08fa6f9c0bf013937c61a485269b1f36f46c74def83760b326f6c479057537ae1c483be9bd30dd402e4de79aca00fa6f2c1b90abd1d063a0876f0e09118e21684629b97123c6e54de38c9e1a82192c3250d4d37862cd85ea9bbf16bc6e34ddd8d661a4a6edc5af0d2537662e385f09baf1d0c2b84dd58b861a823b6c64d0d411abe357876c9ae3101c2ef46b3897619dc3bc877d0d661abc3b587211ae2159c3414d7f8cee0e042c88d7e9ba71acc3b5867e9ba3075c2bf4dcf83ae0c942e886a90c1a0bb26e6c343077d371e33b8dbd1b8e363a6e5c43309053726304860f089d371e38f86930d6617dc3b5867c9b8b1dec38f4d8f8cee12bc256856b1b1d1a6633a86989b870d346834dc18b761a626dfc5c30d4d36f633987790efa1acc357876b0e4212bc25685670bf219f26ddc0d3021936e6315844e84cb10d421b801a84c3099402982609b6f0c8c2ac4db5891e1202243c65505751206243860b090136ce2e2857e9b630e441c7801a9b5f19d433e8d791b5b19d431e85b50d2936ae1c48d809b530c943514da7864e1a8a6d2c1b3035a146a39fc6b30e7e15c26d1c6851b4315c43b5877b0e7d1ac635887249b3f127c02e4d9d8b2212dc6cdc4cf0cea366433e876b0d661c7c3bc8d2c9b33133c1c185bb0cea17dc2fc86931a6612aa6cbc76f0e410e2e1c6838b003534ce69987209b2b005c086433580ee0cd406d801a9b270c242d3820a9b2335dc3bf4d8f8bfa1a4a6c6c27b05d9362e31f84d50d251c063a987009b131624203837f00fa0ea26c3c5dd1b0b1db43b7874c9b07342c3a54d818b52355a6bfc77d0d5e1c843bc86b30ed612dc33e85f9095535f633a86949af7075c1204d799ad21de26bbc7650e6d343e68785709aeb0d242954d738ae21c8c3a987429ae319dc25d84ab0bf21a02349c6750d2535be2608d6d8c561a1a6b5c71f1ad31dec3b546e78ea61b9a6b3c0a30142003c02880e69acb1d2435c4d6386560d426b0c025035a059c0c141d984ee0b92043c5c7011a021c2cd806d03b215fa6afc2750569341e3298d0688d70dac1f2842888cf119c23586108a6314c42bf4d5d8c660a4a6accd591ab60d541a983e306560efa6adc36906d60efa6acc3ef1a09355e0e9857e9aab172c1c4857e9aa3073c6a84477806a06c402e447188ee11c43084d5381f205726a8c5cd047d353e01b836f00b9353664e85d91925352e06d810c9a93080c6a14d479a8602242d4820a9a8b030c0ae4d438046021a6a0c41f00b934fe3398d3d095e0b4c38f85fb0d661dac3424d3d8ce61bbc37b86b30d621dac39284ad095e17e42b386849a770b5c30084b09a73074c108820b05d601a406280888de70de402e45698ad2180c16887590eca1bca69bc49d09fd34ae33a831d1a56347434d4d358ef61bba699c6af0ef9345630f858f1a2934c613b82969a5f19543084d2d8cea16ec1c186930bfa12aa695c675063a040417b81c705a934a608382d89a4f09ec3084d2582fa348e1a185209a4318742c982ff0cfd347e13d82e49a3b1df4378c76f0de1346e13682d09a3309ec68bc1d705c934560b8850e9a270dd42af4d118cea1c7c39086b30d5e1dac3be867d0ac61a4a687c76f0e81343633b810705a9342e3bd87789a1318ac3464d078b9a065429c4d0586620d5a2acc64f0d51155e2ab805b0ab1) (q (ReplayFast.packedGroup 6 0x3a7e74c84ae8df30c7437c8e7c9d3b01bc0514e9b897e141274ccd6b0d093a5e31382929d2b18bc28c4e93897e0d0c219848f0c5e112a6e6c4110712168425f8dcc9d2316846e64e8f8b4a1a1a746c06f01393a2e0e387669d1310441c483f89d0f174432186a09d0b17443b64e838ba21a9a740c5910cf939fe2d0862f0686146273dcd6b0d0138560e58e149cbb167c6b74e2f8c2a387e2c884b71b4635ac33e4e1585f61a14703cdfb05a937f606080a09be31c243914dd78b9e1db2262c5a5098a1a1a6d1c42d096e359e1c084aa9ab3173c27086a09a8f19cc0e582fb1b4534ee5b8813516b534b61c184aa9a53162c3424785837a157a389c5cf0d411186383871308c11dee05f80a087f715e41fd476f86560d4a3b4c6731c5d1d9e33c8e068e830dfc3a04765806239ea1c8c00b07211d8e13f8e5c8ebb0e0469d44559c3e1152088c6790221021e01180868ad3008c6a345658aca15a23adc6411be11d5601b8d588ea7133c69647518cf234a2292c6790a4908ae01a822a8e9306ec70a47478cea37f2399c0331acd1cae0348d4a85ab19e416a4175803e05d20b9c01f02e5020600e808080ff007403f40e180560382049c029012502560148094812f00a404b418b805a062a19cc02106711a5e33a86968dff1dbc37f46bb8ef61aea388c77b0e651c3e3bd87108df71d2438746db8eba1b6a363c75d0d8d059637d81648ddb1bec37646e58df61b9238bc72b0e2d1b3e39586ce8d9b1cac36647458ea6375a397c7530ea11ca63b287628dd71d9439746dd8e521baa36cc7290db91b5e39486d680031da400046cb8ed21b2a355c7670d551b4e3b386d88c071d6c30146bb8eaa180a2b8c7470ae11ad63a2857082cb1b4c0b2403f8d7600fa356c6b5007d000635680008df31be437d87850d3539f6269831d020e0b4c300867505aa15bc2ff856d0d361c863be876f0e4212ca6e0c6751b810b4633c82d085b319e416c42d38cf20b4a16bc67905ad19f6339867c8d0b19cc34246838ce61a0a34dc6750d3512be33b84ae896719dc25944ab8cee12aa256c677095912c633b84b09cdb00c4736441d8b3a10726f9c0311be5397e2098e5e9ca7166c729471f8b361c7a705c1cf1c150c962e883249ac700dc6b14d9383a6364a6c5c5bb1b15065e01a819686a700dc1a94357806e0d5a1a8c03706a10d3e01b834e86ab00dc1aa4d05806e34120c0c0250301022e011808a8113008c044409f8062027a051c0310145039e01980e6814300c4050409b8062026a04ec03101390236011808c82ff00940bf4185804a06120c1c02503050d1601383449a4319cc6904e6f806239ba734c6731cd138f62cb8e3c9ca316747284b2583ca078459246ab8d56000273dc09b00e201cc2bf4e79973a04b463b4e77951e276c12689b09ceb0d4c19986109ce710e421d801a9ce3005c00783929cdf03041f08e6d80e60272735c1d7064209021cdc1950735188e31185510ccd07a62c7817103d139a633b867515dd399e32385c50a9237fa732ce65006e120220ec25d083932ce5c7821f1965395e1658e569c47191c31284930cd50e4600983911c453996323848109060ccc1a84e3788661142338c6251c6d19be33786050ce1398e07b80f50cd5398631284410c21397e2e2838907fd397670f801501a6065c15d4e57859201725ffcc0902462c3a5fcc6490aaa0b243344b4797fe2d1c1e78bf89cab002c006810c9ca7171420985f09ba718942508666883b171420e85f0882f17142a984170bd535a63398dd29a37342c3964b2f8c36072c18d8b2e97d712d43a14b2f8b7a1de63398d688e87009c39c46ef8c36162c33fc6730cfd002600486ee850b190c72540098012394440d80271c7a0094142880d0f9e0bfc0b887431cad1b8e3a986e28e8700240eb82851ca2395239cc49d08991c7e011802708420f22004c0090ddf2dd43f846e18b8a106420046818ce61a02292c1cb1a350e6e2a486451c910e5e0f8857e8013009c71e880d0c92206c1428049009a0e5c12f871f00120c3c01287cf05fe05c465340098092013412f858b0c3a0a1413d839b10421f3c17f81710fc6203c2de81c50c7a002418b8e530af617b429d850d0e5a1cbc3bd87650e661b84294821d03d100262c58673001101062e284190be10026407863d0fc616f40268041000e065c024800301361eac004853b0a1a1cb43bd87790dde1a6a004c80f00820024012804f0bda171440383510122149238fc5490b8217b21cdc3231c950e5e1cb839a8ddf134c405439b804a2f421cbc81b0b16192430e86730046009c39c8e4b10421f8c2de871f10060bd40e5826d06360b4437786f50ef61d4c3b587430d0a15c425a837d078e20141cd8397165d1c7e2c586490ce6008c0208007004a013413d81d305da0b9410680ff05de1e5c5f585490bc217a40cb8d571cba0acc1be86850cc61dac308877b08561c7c258880a97d71f8c5f58e5b863e1eaa6fec42d099612b26b4c67f1ad237f2384c7530e112fc6265869297d72fac2848bf097d7009c5f5473996e615244078b730a760c5c40d858b0c3a19cc01180270fc616e439c880305ea072c1368e5b05a11ce63f185b90a760c5c2c586730092008c0018041004a074c191820d0422208404d87ab0bc217a4177863d0f2e397434287730ed6) (ReplayFast.packedGroup 6 0x368c25b8f028beb3aec34945f38bea15cc2f94fef8b3610842f54fed81e6039a7f5cd6b09613fa633e8d6b1a593f5e3258fd68ec319f43b0865a9fcf193c6934fe58a4e196c1a3848908fd3f8e1a3840507f13f86388876a9fbf1dcc39785da869b0d34328847e97e318fc5f84e278d6e389a7eec6491a4d3f6e2d1820e9fb3150c32d4fd786463eb27eac6251fa710cc6974fd18efe1ca432d4d238c5e348a148c63305213f3e2e18f349f9b06d412f46e98c6634ba03fc0b1049e01fc35ec6bd0dd13a9632d8ea50a4d09e613c82969f9716646b74fc98a8a17042f54fc78b861db27e2c73f0dbd180e3a286029f8313847624ef78c1610d43338ecd86ea0d12750c7810e120f526f5c64f1f21349629d8e7e93df194c30849eb8c1e1bf476682ea93bf10446f549c18b5234924cec585133a186c4e0867c93871e043bf87310e52143432e816d1d4126764ce89c305f6271a4e1c5850d06270625d89d0933b16144ce82ef0d0619fc25a84bb097a270a4cec585138212d425d84bd133a19fc4e1c61513d6277c1a1873913dd267625e84bb06060c044e189d3139618c41a185a11dee26724e0c5850d0619f477a83030c2617dc4e0899b0b0a16bc0e981d9062e35f43c0872f1f8214ec2ee824713a63f0e0be85a304153f067e0817d13a53f0601e89d29f7f3df43bf4fbd8a86142a7ddc61d05ea19fa6c1cd830d253ee61a184529dfb168c77e4fb79b06176a7dac0d701aa18427d9c0670176350c0448f8301363e761c485d31f393ec605e815c9e1315cc2bc83c28793156c784856087830f242ba83c09c330ef41d8857e8dfb0a040ed82ea8daf1b5c37e403d8b46146a01dc5770afa0f1201cc03d007600e470c848a9f2b0dd42cd8f949f5f165c2ae44018c6214821fdc3fb08013eb62e486a89e8f015c7a34fab9b4e09827d4c267037606f43374fa78c9e1a927d2c36f06a93e8e302860b089d3e862b9857907893e7e32787129f3b16a478d4f9b8bb2340a6c3c5851b0d3e6632985cd032a14da6f3c5a70c5a1a321d6c3ad076e15fa15cc1a3003e00ac0758de685630ae430682b09f2f10fc22386109f2b14441a24f9381b218427c8c2750c213e3e0b581829f1b14540c14f8b8a2e1582153c2a7053618427c4c06901113e1e03a810c9f0b09fc00d46c78d8e1afa7c1c0670176027234ac6790e8a1bd43c086949f0335f47bfcd1d05a1361e6c3867c9eb336c47ac4de9804e37a27bec7290cb93dee2658ed69ef318cc132845098fb02ac0548c7c812b019404a4f77816e02b45b246c78d8e03827bac6530a713dce05f822f0ec939ce73984829b2318f46d68d911c693dc630784829edf019c04d476f86d21dba7b6c7290efd3dae0fd81809ed30bdc4524f679ece0bc417988989ecf268417e88a89c2b041470a4f65845e02fc12f4f63860222627b0c5930d0534be13d8d2e9ebf074c1744f4584f63d127aec0c301193d6e05e80a09eb3172c2bf4f5780d204327aac06f02193d4e05d808c9ea316f434d4f4f827e2da27a6c27b05693c1e7838a729e9718543404f3384f60c8c7998f349e9309ec19182e69e8f01441334f458642075c1764f4387020eaa7a0c6370d2d3cfe07f82ea9e7b18843334f3b832a0aea79cc5910d053cde06980e68ec71d8c0cb801102193a5e1638e969e6b193c19186a29e6715ec1764f3183963432783c4c109ce2a3c25a84bf1182293c0818591070212bc35887751d56281478f8f0715193c7e31986491e3d3cbe31b8f0e9e5b18cc3084f278e4e1ac470187831e4d37fe2e586511bfd3cae1bd85608c3f05c430f850c9e530c7c34b4f27863a1a6434b856d0bfe0b62791c31f1e453c9617a85249e4716f434c4e9784ea3a5a790c62d0d11369e32785d11b4d1d4618c81cb0ea13c7e163866a9e3b073c1204f1b839e15fa78cc10705ad390e3218e429e2f0e0c2df83da9e2b0b743084f139a6612ba788cdb10afd3c3e33e8f0d9af21a5a785c6430d493c263228538822304140884f078c2a19f2755c61d1d553c1617d8d3d1cf93c0e2c88e989e03187477fcd111b1d3bf60be851a9df709dc1734ef99b7a1a5a692c62f1a493bde0be85209deb0c0430e8680844f02442df82269de735ac6d14ef18afa083a777c383012216fc1ec4a1981860f0a4fec9fd14320bcc52249fd86020bec4fe4eed8b420602775c05506893ba6227844d0c5e0d12773c433089d3b966b584ae86770cec225429384ee0a4a771c2db021d0816102857e9dc305f476fc5a30a413b760e382d49db709dc3084ed98d621e0c34b4ed78c6e18547614ed58efa1abc33e4ed38b16186c33e40a380e2028a768c1d303b13b3e0ed8ecd83ba0992765c06b1a8505de0bb820a9d9312e42574ec78d9a04a2762c64b0b921a82761cd110956159c2b5867d1af21a4a760cd0b095615ac3494e8b8702041c7454ebf8a760d1c29a4ebd8912196a75dcd790cfd3ae6195834e9d6f19fc6fd82d29d6b1724325836d06f614d2759c5c90c9614e429a81b30ac13ac6219844a9d5f04ac61f4ead9b2e12aa755c3010d093aa62cf86290d0d3a9e30b850a9d4b1c443af4ea3992a324422e8c2a9d430af41484d4780de026a3b0c6af0ec11cee1bf8d468e2f06fc2ad470b870610b439a873b1b2e1c2c38b84b307b604fc23246dd8982113a01fc6dd007d))) (q (ReplayFast.packedGroup 6 0x2d9c611814d19090cb6196839296a72e0461c813b16a52e0609b8133170143ae5d08bcb029a2cfa874c1d304ee0c141754ed1860a3b426b8c5b11ae12d4609d8b50a1cf15042ee50e588220ffa871c32305da15ec6db43bb875e0eec2bf50e19e8e430a86fc381096143760358088a1b7074c85050d9a02601a410850d7818a023286ac5730af20efa869c5a513bd434638083aaa0d341a41754bab97562f5a867c6450a6d34661908d189b2b004c6ca50cd80aa01640ae4bed97da2f0c0918b0897572eac08c8bbca19706c40cb50c99ae612c2863c0c720c5431607b80e6a18703240ae4f3b8ca63cea860c07700d20f127e2c07d1f8937ce11e8df3048942fe009809ca17b0a0484982ec8323064411d50bb9ff6157c28c4da58b6e0d24385852a8a37369428d8d130a4105fe2908ffb02fd15c61c085710e8a380c391875c9d5b2fc421684cb1d5a1df285cc069011507462ce85f082ef07440bb41e18e621cbc28681e10bb942de07a80e6a16b14ec2ee50b383ae0762742c4df1d093b961c084b71dca3b4a6a0c4231a8142c62c185430e621cbc7de839d0bb542be26984bb0206363a856d0930df942ae79a857b213d42a632186a29bf317347cc81950a7637e2853c1d31a3d42960e7859d0afd428e26981070d321a5c2b6856b0bfa1d9a0a9c5bd09b602440a9869aa14309ec1755093802200540864e9f870212dc74f42d98cea16f40e5831b0e8a1bd439182d90c0212c27e2c24d038a3f140f54b2380fa0bf4591505f9eda401a372c2ff038a093469081e90dca1dda75dcebb1af9386e2128e1a9f773eec6fd8f249def10fc77b470b89a21c2a73ac0371ce91d062c38740812b04fc04a4f698c6e417a37cc4d30df1384e0198e129e0f131c78342f185e23da27b1c2ff1ec5421e0629092a0a306e482850318372421a7c6c1b91f190a360db828c9f1706e47c5502586ea40c27dec5831f791d6e2db875a9f93165c7e44f6b836a3daa63ec0ad18f93dde05c8f769c6b18f471a422b835e08aa0bac0bb02e9019e0339024a02b02fc80a4fad80522d2a770c64b1f5918c63188ee09d730da475c4d6386d2358a84fc3231a3d3bbe2688eeea13b380c3bb8680a137190c6ea5099899e12ba84bc64f0d454256699869a9bdb341c0ca8dec9c1f06ec7075093836a07ec13446d7837a1582356c36301721ab2284c0c701190ce6317851e82bf0d8428480891a860e540ef83390dae057a1f1c36b07c60d52828c37520a105d60338f830ba6026a02dc05b00aa099a0afc19f0a12057c0ba50918b8a099a847c0c107d63a32846c5c50bde422e2ba83fea113126424050878a2e060a842c59d0bdd420e0629062a10302fc6a3507f818e0ed47c4507d9d66155a105c5730af6082a379c1bd0de501d603b80750afd41ee03b8392a0a7031c82950798032060283bc5c50712166c2bf43a58b220e0425b83a49c2703cc7095075845241ce05f876495ab0dfc1d244c58c421312560c6070c1619aa363c24312f225b426489828487090c56084d115a9090e26b84cd158d025604a80d10d8d08ee121857b047541c62d6873ea0df151c7cc506d89be13844b050698aee1a320a9d06902a541ae05e8e8ca0d31b3c3c150678c120ad2832c0c320c701a46a150618b0a3eea82fc6150be911e623c80e6a0bb1814228505b8c4a3ed281bc34f206e0d4a7c9c0db1f2541662ab8d238b42348a82bc15f031541561b583e7069d414e1d98088a01b031c8064f7987d6030404e421387ce0272104c2090aee084a006c00f001a001400a8f7893df00540cb827f13dd414628b855ca07b03f481e504f86de0d4a826c0c30111412e0618d42a093193427186a8a08f06fc02e50459f6a039a821c2ab055e1842820c36d069d40fe03380bb01111f2615082990c211f1e3e487c700b91a9e2e786a6a07b06fc166456980d215a281dc32d068940e63ab87350a550a361468182a06f172c29b503581b6044a035c06b00da15fa819c46d205140c628b8344a00706b48014095827e0252817c1ff04c140b6260902b8c561a2a814c0f71e6d409e4428889099e2252812c0bb1a85408e01180c300b90f861f083ed0afd1aa62e786a89edf0fec1c483f91f42174c7b750218c2a19fa6ebc4e31bad379e1858de68463165c7234229845208c42bf4f8b86ea3e2a28ac5151ac1407e07b846d01cd407623980d701cd406e1fa834ea033065c008809aa02f10cc249862508a140560388229013d1bce06686f296032c0408b8b06a027082c10880c50111404605d8f6ea01f00940118210a01b0ed4044500b817e08bc13350098016010c04447178baa1c5a53dc05300a20b32483c05900b60b3247cc54114f51e46079815c8f1f14f4543478d8a82150c47c426f8f1e1e4402e41c98f161e3402e418986e20d120b7c8fb120e14f4481403f807e093a0b2c1c9031205bc1378164a00f16bc31b8d7c9dfb18c477e4d659aca122a802c5730aee090223ec5a30a3111d623a847d0c2114ce29785330ccd400e0b3817ea00318ac2624fff818a350a7fec27b0ca60ad27fdc521037214627fcc5a904213ef630b8fbc9433032c50c45e7817a351a2f1c5e70bc615fa79fcf3f09653fde21684b29feb09dc7964ff38ca23cb21dcc4510772113a790c599060e3c82796c4331e593fc632482b49e07) (q (ReplayFast.packedGroup 6 0x371421684cb22ce2fc26bac5b71ae947ce21684cb0c7e3b0a84cc383213147c625e85911d553b6676c84aea3df0c7426d869aa3db18042fc856d0ac635a416851eb8c66009414a45378a72179429b51e98c9e37528f3c5430a7e2a123a8c6790ea1479651181cb13a93c660838f190c0212b28f1c42d020e12ca6fdcdfb0ddd1d462688750a28b45143a590f88ea3041c1c191d10dea1c8c3a886010965478631d83490b6e3a9287cc5b121f116e62dc8526a28b19e48a24fe58c723f928efc2fb118d0efe2be83bea25f02fc116912e9b0f150c2d9824d1b0d417e31b905ea3bb0d1c8edc53f1c69417e82f8fd89d4b14fc7524f818b7a3e0287cc54321f13b066e28ec0a16342c47564f6d8c6e45047b68fd8a3b33c8c4a651d78c7e23a28eac31905a9474e0878f8903a6083a8e8c1cb2225447688e84ac8417167410585f09d6f0bec0808ebb0bfe3ada4c5c53d1315473e2d78698a39b10b47f4470b8c821c2a39dc4bd0e75472e0668428a1eb13346d145ed8ee21ca43b98e010c72184c30486050a5243d432e45e586de06e42b0423d8bca15fa0c6c23d0b3a09540c685ed0be20de42ae51c98b3637428e3c6390b0a15043b04fe18b0a442c7f0867ca38b02f404d51c38b76133c3495095899642543a351a78706469a7dfc6371f7e45028e0ca750a8629ba8dfc49d237b189433551bb8aa217ca8dcc139173146de2e783f8a36b0db41a9466d8c8e19b28d9c0c904d146c60f28b36a35f18bc1a183c11ff635028d6c4210781411e1bc9046a357134c0818c74a3532e6c0998c4aa34f16ec75651a58b5e3ab28d1c63f1bb54686324866ca33f12ec8c4519d8992387a8cdc4cb1c3d466631b86928e4b10cc39251478022451a8cbc3ff071e413a8cacf6d17e101860308092a12307f48415073817e41cc84880a0a32718843434d09861234228c8c3810b2a01f41d4835d1e85463e2cd84210bdd46363808f42a317022c85c81dd05d5378620985c51bc139263588e48a31310b42648d2c9e8712e47a14e8f8b363a3a85ec44d086a0d12217c3810e89000621780009a3b0c7468e41db83b642f2788c4dd22c1390e2cb8f108a5718f429543c38b360f0a30fc58f0c3d0a363128e4282d705ac14649c38c2e270a8c3c0530ac134262d38d0897ff2ffc5e5476d8ae61db28c2c4df0ed944a632591289d1f10842f8462d8c5a3a3a8c0c0592301460e2cf9124a3030144214498d931a15044c84fc789be3f1a6b8c5871ae145fe716867ca2fb0cac1a2447d8c5e11f2254c4a9227545ee2e283fca25b16bc2ed46bd8d7a093a788c5c12259233e2c8858b119d3af63178e7f068614ec75e844a9b3f171478843418c5e114c22783411b3d45e6319844ea2ef113c229917589360d12842c53b210945ce2bc83c6a2e319e42de81cb0e8945be316868aa27719e489d516d820225f28b5cfbd1fb20cdc244844a9fb3185c7ec516986e6114a851cd97095d3c762e98f1c9a3b39f468e90a295a71364569423d839e171c12a823ca2cf15ac2595165890619446b151639ac611428b0c43322bf123c1a6515d820a437e25c90dea2b7135453251598b76133c34d5157839e08fa763cec70ded046e08d8b209fb7074c7ed5155868e12028a9c1c5049a07aa8a8c0911e2d453e0e9825ea29b072c8a64f1b8ba63c6a8a6c2d11bf61a128a5c5850cf945260138023078d451e00a810a9d7f0dfc2ed8ebf07a945160e5873e9f87073c7e151438a82149a8a0c6371bb544fe3a38d3317e144f62d78bf08d6b163c35a513b838e16243a24e4f8b06093430f8e4f03d144663299118a27301a48264f81863e35f2286c31b0b7a072c7c042878a1a0a1c32e473f8b7e0dfc39f51138706444a89bc64f1c953e162bd820e8a33165c28c4f318b76136c3494e078b3a083a295c5b50a5534f670386808a4b0bd42924ccf820e34f46674cd38b061d1204ec0bd0139333e18c8f3084fb09f47c24cc1999e334c32c8cc0a26b142486b85f0a26719343085121a1722c8284ec025052d39263ba8e80992b194c7244c6f882644848954c45992a31140958c6e991316bc2c28eba8a4b42742924b83970604ec6444dd18b8e3742040c061014e0202852c5c7214944c6241848108720d42897c1af04bd446e88d82eca25b15142f7512b8b36104c87743c388260e241e151298b9214d278dc5a71e35449e314859f0a41449601380250a41448e326847e8eef039421d80dc8ddb1bb43bb512180ce0ff288fc0f51bdd44766b58ed2a237074c18a51198b9614d288bc107020223da313c6490c4e0b1c33642e985da0ba413b8314a22b191429a460d8c121834336473b8b2216fc39d51138b7e1d12888c035006e14e2873c5ad21cd443e1c083a8a21b059c0cb510b8b5a150431c8528a213168c28e51078a8218e432e51058b421472871c27b21c5427e0e9909ea207101c56a5101896215bc16a50ff8b6243e287ec1151601044e0348112a1f7016402b8560a1f3101c2ed50f7820a260a87ac187057a0aca64cc5c90c9614da614c5cf21c91d9e08387668e170d24385875a8d5313843544b6f99322dbc0a68c28842315d42be8210a1cb0e2487250f3804a008c10443278ba20c9c2ac50f18202041c47a50ef87120f12876ca7b1aa507ae03e859503d52e0602b805104bd2d9e0dd825e8727) (ReplayFast.packedGroup 6 0x16bc2c285f48d2349743ec44638fa61fcc34888010c5e209c43681710c66077c2318023004a1e8c417c31516451a4641784630fa6202c93287970d22200a417c7f30c6618243e981df104e0c540eb80050006043417547f3a4ca1fcc2318829105e202c25b8f7b101120be413881a9053009c219848f08a11f4e026804f0fe6209c414846310161f3c7288561103649946ce84b71ef63044417853f0a8621cc4278dff0fa520be434883f10961504788886690530094013862f0a42168c3e74827804e13042268489009a013c3148fcb0ac248843f98829101a499431b8617104e213c2658f9910e614fc7e88df6904f49940258049009a013c4134829a4ca012c024804d009e216442e88278f6a3db2412c4cb1e051fce2319265004e1fcc25a84c110be21ec3d0882510a210cc24784510c2647543b58dc5215e1f02412c63f085a132c3878ec30b5e186c546925f10d51fce231926510922144412886b0c52497c3f9887a904b2124428846324ca209443d8fcb151a217c2d783811d5a12e43d0482588c6212442892650c36466c42f47f3951a16bc42f870f870212dc7564463a4ca008c0128027009a013c23188311a4612fc387886a88c749940128027009a013c231875f105618a419c862f24be20d429d855f24b620bc30a85af0fa212d44148f7b1b36209c78888248fa318dc013844d10921224413865b232a20a23afc68f009601240118025004e01340278d23097e11341e0884909da10444258865181d118e9328023004a009c026804f0a0e118c25f870f889a0f0438f884909da10442b086bb19d6340a35dc68f1075118e30b92650c6e4774244848f08c61d7c3b58fd90cbe20bc15e8e511f961f4441a858f0cfa348425a91eb0fe5118e41392650cea342c387882910ae10b423186971bee1aec06f8317105a09ac79d51dd8c2e009c22684b5098220a441a8f7b0b1619f44138d9b0ee610cc4128e0108a23c4426e8605105a477423f48018c6618ac4004fb79e8a09ec6e181950ca61152421cfb722811f4e4218e510fa549966d38820a4c7012c0248025004e0134027853b0a860ce44375261897e1c7a92fc025004e18bc2cb8520a4bb3944434525b8b02162c2c2912510d149662c28682a4af041c92ac6151d3f164474f4c27828e04fc613525396da050c5a751eb804e18cc8f5860f08a53d3e0138d3f8c0a182c229479b8f3a1e8c3cd8107070234fa612cc511e9e3092928cb07178204545d7524f86261ee28c1c27523d542762c585930fb13a9630b8ea49b6b212c265885890af209c2658828907720ec42b486590de135441f4857908e135441e483b9076132c264884490772154267883a9093009c247844c8f6f1ecc26984cd10a918a631491828f6b1ed402e87b710151ee6319827521391ede3da805d0f6e134c3d547b7898e0c9c41047b5898e0c9c01980370f6a21943e384cd1b6a215a3dac0370066131c6da87b509b2134c42447b58f6a132c3dc47b38f8e1edc26587b2a2fb06cc1b7852f0ab50da61b4917ca49b2774925c31d138d49263898ec506a9490e0f98eca9c2302fc9214de9837e37a2205c3630816384424546d981960572360c6d90d81491e9238a9f09762a6a923c4b9097a2b126a2c0fb1a8945fe30d858b22fd49160798f36a473083418a4ac9a4722b22921c22f1a8d49060618d52a47f02f46a9523d81f2430a04ac0eb012948ee0fe8260a47314fc29e8a8c9b0b17746c291faa22f015c0ae50f7a22e43dc44a52378c36467291ad2271521477e51591df152d48ce18189b2a46306cc0cb522f820629e2887c61f0dd61dc46904d6b9ad6443a916c0f321851b9e1c186e6a457190429443c986f60f228bfd17f0a1548a602a80530ab5489e4ee824d136548960da8180a4471954191921e9c9f071472752218866123c36ec62b0db93cf624c8f3ca43f137c352521d932e264c2a0898ea437171c7355219979e048c589521787020e0c5245215886618bc6974b6781922d9a7bfcf7f0ef932a66548cbf03c62ce27bed1fb0a863df43b84ff58caa3fd26c8c53d1b21484e4e8824d1351446e88d82e6a11715cc845521185fe0c0c1374f7b885a3dea907c5910c2a15047ef8e80a41b154c2aa805c87a72e541e98ceca38f18548e344038b9e0e2420151998b764662888c5c90c964442905ce79193948262e2857507be17aa88ac54922291bb618091fa85130c0477a86ed0511481e3108fdca40b10441e049df8b52277a901c64f1ab1054e18f8152a403116422e8c4aa2930224046859d00d53b762be857722911a362d3868c9d8f0bdc03e8ec705ee3b726f6c27b032a3d1479d8ded056647b607a8f369d930e0476446f785f2071c18d85fb8b7a17ea348c6f70d6212ec17b8105070247fc8ae84af0d2247b28ffc1c705ee19dc2ca8570a3ab12dc740510f8b260c0c3425099870646246f883da9eff365c84c4f758c3a387a6d0c12d171935d63b58dc521bd1a6e31f84d90d3534363208d74832717240c98f748dcf134425742278396089c3738d0c9ad3162c6d086ee85af35a416b4d7d839647523bcc591096e443a2fdc7791afa17ec7bf4d7d9afa17dc3bc51fd9c0a065a8fdc5850cfd1bde17c8593038e1bdc3ba84bb020a1a148fcc5fb05ad1ad633c81c70d6947de0dc8180a3eb18ac7e951679a16)))) (q (q (ReplayFast.packedGroup 6 0x21fc30e81e10fde012c024804d009e1d0c25f883910c6101c77787c68e8705c401387431092113443e88550912498c31d865a8f1705c40028879039221fc3f8861d0dda1e923c4c61d22951d7e0b8875f10411e1e00288128ebf0014409830f0a6a1fc40f087e30b0a0c5c7dd832310051aa681b83fc8a6b193c354451d8c863562258c4cd1c5d11e618890f2800b1fc40b880051041002621684b0800b01340258009059a0c3c002925f10190016002804d009e141c2ae84791f9e200a23cc64b0ebd0016002851d1005001632785c3009600143c3880f0a6a0c8c6db827b08f20ad23c3c1e1000e0134291819707351476327851d101a1d7e2c581e10fc63eec314c3171c95147601280270a390e6e32783231c7d0c3e0e4881a8013072440d800903921edc40240098b220e540e4862900123f3c2ce8e29061e426c2638285062e072400180270ce21d0c81a84b509d60e6c3c3879b0f2518a60b8882083cf32dc59481e7194517ee34385a7061915c62c191448a1b09ec15d41c98fba3f2c0e442638c6637aa0e4c62903921e7c0f087e902e201340258049009e21bc0118869200220ac6b784c11e9e169c6ac82630fb220fc214824d00fa101c59341c98c5207840258049009a013c28687ed03923f2c2b0857120021f922b8c1e11f961fac2a187e7004612e46b784c10b4e2cd403e87ca8a1b3f2c2868a8d0b0616cc42f86770f4240046b7902d1062169c17783811f8a1f7a286c7972002013402786291f9615840f080491016201440982670972150c6b784c11976169c12687ce861719dc2b8417182e21f742fd4171902e18dc3af87810e5e0784024804d02e2099c2fd8629100216f40128813101a160c2a185dd049a1f3c18590f31b261fc440182ef0a191d7e3fd88008a3f1cbc0128027224a147c2c090b48d7718cc698417182e23f2c40d450d84da14322fdc17110350c2e0f08049009a0c2c13390f2873300940139104867307840248023004a01342d481d304ce0832137c31b0bf50866177820882e3008c013821904de20a435d844d073205c41e084ed181d05c601386bb089a122410c826f10520e643a181710b5e009441886150fa23db429d833910551aee10c84bf100909be10c86250c5e09bc25f844510624774415426f8c5e18943198613043205c40118025004e1134424848904de47ec17783990d7620c43ff8edd1a423fe43ef46bb8c5e3db43af882a8733008c0138857240a1aea137c1710ee21dac3948d0b04de18dc7ec8db5228109be0b885af10a22fc442f421982e208641cc86132296475425e879c8433202c13783990c5e0e043c4876b1a161dcc39781710b0a16bc33a81e100960124026804f03921e7c3d08cd30a86401c10c85dc8f1305c43b58dc5215e16bc3878d9d073218bc303860504de1dcc7008809091e1ec478884dd08fe0d1c3e087bd23b61efa1ccc1710b5e20a4416426f804e405c3388743085612d4405876b1b8a0e043d984aa82e305c440941ed8c3620920b8d25f106a1fd43fe81e103da1f843e587e902e207843e587e10cf6008c012882f0f1507b63fa883510761ff40f687d90f9a1e24377876b1a1609bc3ea88250fad09be01390170fbe1e9c31b8f8083db20d401381ed0ff234843b58d0b04de18dc31f886b202e212a137cf810f7907b60258049009a013c90881c50b7a1ff433a804b0092013402786ef1ad21dcc39881ed00fa0e6468a826e83db1bbc3b986e30ffa07142de86751ad20e042c881ed02e21fda41ac7f524be20d433d924e906b18cc0128d3105de1ff433a81e1101a1f3c3f181c50b7a35a41c0880a8feb00943fa8633106a0c1469848358fea20d440180270c621ff42c881e1101a2cbc3f1483585de1ee23fac7fd0b2220d440087f51f761fc23fac59d0fea0bbc80781d310051fd641d88010b7a20d42ce87fd0b2219ec33f8ebb0ed618dc31f87f5001221423facd0b0fea205a41dc61b0c3a1fe241ac1e11cb61f8a416c8090e1e202a413c5c1222917ee0e585fa900307843f147fd9026498440247f9a4be1fe23fac7f50c7a1fee7c087aa8feb1eac79184d309b6216c733883c8fe70c6c79247db9bb635e48a547b78b3600223dac3c3100d1a4601280270b421482231c61b1e050e6e5d78bc1004643f20f0c7f310361ed40138463202e078431286910b0a0e6c5ba87b705de346471481cf201e168c40647b797d61a0a3dac1e108c6009c80b858b0f6e0e6e026804b0092013c3da92650ee61dac3978d0b1bee1f6c1cd85af2346473c3ea8317039e37e21cdc4630736204a3edd2650fb6213472891a310e507862318027202e2dd4026804b0092013c3da9265004607843fa8df7109a1fec31f8d8b23461874349884110e60f0c4168e1f10011fd62318b750efa1abc69087f083c3164c2318b75009a012c024804f0f6a49941cd906f1f3214ec3fa87810efa1abc69087fd0ff216bc30d81e10ddd1fd6413910f0ffa468c3fa482790d2468c425480188c649942d785b510ba0e6c42d47f388c61f7626087428d23118c01280270d2238f429085a30fb91f4e32285490ccd1ede2319265004e405c3a18671096a12fc260860b1da62184429883507023ab42d785b510ee21d42a48e588f671a3c0258049009a013c3d987b709b2211a28ec5970a391e2618087888f47) (q (ReplayFast.packedGroup 6 0x31b42ec8c768f970d243e5485b8b5e205a42cc0f11805215e1198e6f0afd215619b842b0895214e2108e9a90a318cc13b830720d1213e16391be909b12ec8f9484b898234da424c6330629211e1918fa6908b19dc8644841897231c241fc5cd03ae0c840ca8f450f6237cc03782448a8b06e40df829484a7026412991568a33151428c483da2d2113a41dc6550ca61dba41cc1bb036e082241ac0c903f23f32418c62f089d1bf617586fd05061ff23a0c3490e8120be1c085af17e242c43c043b18aea15e41d8806b209920b6527824d139520ae26984ac8fab17dc2fe84bb0fa920a689d8722904b0c6c7a8481b870212e42554291836a0a42169c60105a51e2e3c5881b098e193c54488219ade15cc350478b9036131c3278821099a13443c58dd5150e0c9c28e8f0b1576278c5658317064612642c28a231e3e3eec506478b9042134440d84c7064e1e2c6db85cf14b51e2e30a8a2313aa479418c878b117d20864a4881b898e3b123c5c10509761e2a2a5c38123aa12dc7f5418f831e152c64a442f8cee10ba144c61d0511205e1c08eac9027191c24c8622901f05e438a844a901b189424e86430cd5202e063842890130dc421448018b1620043ec48078b3a10740018e46900b1544118474385f61d0a401c5a303a60c14874817d13824362400ce2d003e008430d850e8b6f287417a89fe88c319041a485b709920e0c216846107a9000e001920c8fff000c8d7434180060d023fec0031b3d09f6001827c8ff7000c6a047f98006386a3fbc0031c251fd60018e0e8de7000c37947f180063b3a3f7c00313d51fb60018f588fd7000c739433580060cd23f4c0031cad1f9e0018e168e93000c3a447e5800636c21c5c00307150996001826488ef000c23b47e38006353a3f0c0031a71006e001801a80bb000c02e47bf8b7a1efa3efc4b71175078e59681e3194d1f7616d83108fb3186c69447d780060a0c14081d31b3d1f5673d84ac8fa3369c8fe47cf9a761f360a581391855102e076845d079e102a2acc5930ab1001e13680068f97132484c42278632089a3e3c58321f11f0630b91e08f7f18fc84a47bd8cee47423cfc5c50f3d1ee618f924a8ddb187437647b78b7647ba385c5b70e151ed625c91908f6718547f042138182084a3d8c3211f6d06660cc90568f57193490f44c38986434a030c0a700c11dde13f8776852718cc14947a78c663b6a14bc633052d18a621986288f4b18cc7c647a18c66270a3cfc38918dd1da631987688a4b1874292479d8c0e3bda3cdc58722051e5e001837b037a385a28ac5150a5e39d228ac6330a291e4e3c98c8d193605445b847938f26336c09c8b9a8f2704f409d8b8e87330e641818301133d1e2e17d8d3c8e2b000c1a1843704ca0e2c04183c688cb10b42328f170e121c523c3c2bb0566035c85b475f9a2a29f23a1c1011af91cfe6238b990266325a39bcc47027e2e6238fd1411a363ef2372c43309260782348c5730aea0ff2334c4bd1d0118a601b80330926191c24245ff8c6e3f447984559838e0be48fc867e8a3f378472981bd0b3617141c4912b018a36ac6e8825e87ef0fdc1f8857e8a0f0c4c18a82dd052b18cc14a40f581ea4074153447984ea0f5a200c003208d0f5e32a8f2c87333d8c4524339a0a64034226430f8a120224100806a85ff10cc3238e3885a309dc7f9428b80aa014c2af42798c7616c41a485410a4e1cdc1ea421b8c6e18f457341e18c4a113a0e4c42d099212ec7f441718b621cbc38484071d7d027e0378390809f150488591070cb61774896804d83360d8c07880b91ac9012632386251c89009e2d481d501060832012c63304f1008e001805d1c1e06f43344005800600cc71540038006460c0b88821000a205c00187b9004a141c319804f0516193c01185ff0c7218ec024880f10120c5c3148eb30b9211c42ac4023857a001400187b905de205c18780250c36008c7be8812804705c4410864f00061ee41778023100607843f181cb061e009430d858b004e1a143b58dc51a6a375440587ab098e3c62013c4b5004e0c3a024c0030f720bbc011880303c21f8c0e5830f004a37ec16840278e3e202c25b8804804b008c4018003004e0094318880c804b000c01280270092100440640498f9e01240018b75061e0be4400830f000618cc40688170b2e1854409867f0b66093428f8772809713841a74049861e000c01280270b02100484e402382e22084405830f00062dd440b861503c21f8c31980251a620c143e781c50b261e5c02482ef0ce6008c01384bb0d0a1dcc37181eb100a1a444068d8722261ed440940498646000c3278633004a34c418281e10fc61f3c1268e4b102500165ba80038392206c001880500921f3c0f087e30fe2001429d83990f0e1b944064005800a204c40080030fe207242d9881b100a18742c280490f9e0bfc1268d8480930784024804d000a099c0e4833908f1001e30e82f52299000e3af880710021e1c18784070b0e012402780050ebe0e5421487f1004e19cc30e80030cfa001c1d18bf4800f008c5854003880e161c2df837f0092013c002875f072a10a4025800303c2027c003804d0ee61dac384872f0bbe176c29d821b07ae0d1c39f9129042e065c5bc421b8b0e086c39f404b82e2001443c875f108a1fc43c587730ee21c2439481c902e2) (ReplayFast.packedGroup 6 0x127419e862b1d5213bc2ea84ed0912138424d8b3311163acc83e885d178a316408c885d1826118219ec64f06792dae60885d918012aee0968b8e8f1f250c4a2894f1c5e24fa2e8c8911112220c4438e2f11250cf624d849f09da13bc270849d169e174419e8f8315f630345d9878e867b2c343c7833d18b610fc63e433d95f62aec01885d518d218cc5998b6b1d6605f419e4b6b8c662ccc58685d5185e23e483e8b6b0a220832617c85d18b23bf4609c12b02de31323c7cc0d1112220c25b88928ba312243518e050ae615ec2e88c1318be3e0c3c74c13981a02bc2308bb3a48e2ecc203893e8f1f12242ea8b0d041a23e442e8c5908c204bc096878f0e662e3a230c885185e2224443846111191e3e42e878f182604bc2ec8cd697fb0224103806a978b33d465e85d91a012ece5d98bc483fb07f486b4b4fa03a3ccc5a74bb397662ff2586d219161931f61cf88b498df09846d4831298b70c543d38312963f2c7c62d4bb382322eca586cb0d192d31a6799831098bf0ba41894c599a9a3202298c531088a10f43084c49824a04645d74c3da12639544c5c10d0fca262a60ac52f056d304e6098c69025630f25fac8c5117e1f7c8e388c2871b0e3403c4bbd84ee462a595cbbd11752c5e5fa8b171656045462f4bf5822e049460a4bd792ba12ec4ab4bbd918a230c45b88b917ea22d2582cbbd17ae048c5824c479d720d0c7594c2f910a101c4414c2d917e22ec45b84611171309e16d8312984b093444c4b2784ea35721dfcf9302190db6894836d1d720efa292c8a91142229429288c4805300ac014439783fe0e5a586cbb5022a2c32445c0f71115046e593925102362ea2610c92d05f6253a588c11516212c5e0918119162d30763b78d3e837b06f44374c1582422c6a609c12f026a307229ec9490a7a251a507ca0f05e70bcc1808a28941f283c17d89fa981700d41584c0997861f02601c1f3040215fa5fac4c91c5d222e073864f1f691f06446888b110e22143e0889097d702845e1cbcd17ce04946054b358aea3bc2506c5731f091b5e36b878d941a2f0236bc6d70242049458646d797c6048c583416f8baa05ba1b6ceb5069d05be3c6816e867b168c3178521041a3e5c19e81d504f908161b6835483eb07d410245319f2e0f021a7cc9922520d3c29845398b520f12154c49b093e2cd40fc86d70a7218bc76f82a91f2d2e9613a8294969f098c1884a17969e26ba01ec62f007928563f283fc94230c8c7a64a0f941e285c50a846114212c0e30e91fa91f30dec6f2459f8b3e05fa017c62f217605e4229911104c900a601780288f1f1e3c097812b185d1e3e62c8135182902863c788f914fd01ce05f886f04a2026c050801300e60d4c8db401f803e00745814b9f9236093448a4b79905a2692585c3fb06da2d224c5c06f07fd26164c589870a822612057c0af1615262e2a1898a877f15dc1df478f8a861e3a29cc0530516158432585c90a7218bc5994b6b96663b7c83e4b498b9e0ffc1c7c3fb071e0d4a596cb2d16912cf60158b3c966f02d45bc4b0b984a2c2c5ae814b182502e65bc80b9166d2cd60de8b348347068c0d58ca0869f0cc41a74b3d805e00b46164035806a06bc02e4b2399022dfc0998c32963f32040958c3295fb1f3c5c78c8d026630fa57dcafb167902ce05980b7164121be018886e95f72e7c0f3c12d02562cea057cb0b164604e409a8b4c815302a467c835b19d902a61b2835919e1029e05480a7016602b457d40a7963e029c5b540a9815e02dc0548afc812b079c04a4b9f96e204fc615487d90fa2cf25ccce7507f92df6099813716f92dee5ca813318852de663e8f7716f52dd60da81bb05292d965b28c21029a31fa5abc94d0a86251a195c37506560da42a38350969f09344ec40eb81d62e9a5a0cc6d192604ac6214b3d967a2ea40998b9e966f02ac5b54b358abe444402e402980522d5a599ceb9069e2cc6199845293a726ac12689d2965f31340998b9c965b04ec0998c4880ff088403f4b2981d203bc5d2421d843a08845a0419d833a2ca40d4819b19612ca60ce8cab033e32d20cec19d0356069c6564b27a4a204845804b2580fa3d0a3b3c3810ecd2c8e60c8c5102662d7a585cb0b028a04bc0a08b4e96173094096812b16a9296e08a8b1290fb296c43e812b02622d62573c8a91102041c45d4abb8466028a52dca5b10fa494a52dcb5d1826053462943a38982190c31086870d1615cc2d390a90d4213bc33582c714b50e7e1d1839f166e0e745984a5b86460c321cfc39f074233a21d1cce516660e8c67a43cd968e0f441e68b9283cf2d2c1e78bfa83c7079c59281e2812b2f745a58bbb012a2e9a506cc97024e2c824ffc6330ca63e424f5c4ff09f6278e07c80cb0801272e21684cd0959073e0e789c38b4615fa3efc7df11691bde2c986f6892310cc2488450927b250c4a884cb1289244e28b90792049225e05e901b07ea42fa43fcfb51fd921f60968c2690f718fc26c8d2a90f3041449b4877a1ee24f243ac11918111ce6260873890e704545e1448d86c61232437c0bf00b921b65878bb7023a3022435c033006a0ac22ebc7230e021b8c1d481eb0bae44ea434c5b30b6216b44f1486782422f2a432c41b082a0172431d02709a6136c46d48618996133c46c47258c8e1c9242fc9131346040c44b485d98b6))) (q (ReplayFast.packedGroup 6 0xf4762802f0e261f040fc8029018a00f401785cf16ca02d61878500805f12740fc802916ca00f476284890baa00bc34f80b50a020ecc84880c520c6011c4c28c08816b00bc5b2849d007a1754762869f09120f4a017c03d00522d945914023894a3a1c06282670376008a014cb6503f21274017802909e600f476285d5016a3e0c0ba80bb20221a9c1198e191f123d4c1548443080502d601e8ec50baa2bec2ec80690d3e0a2c044402983f200f45b580290e2623e4014803d0b9e2dac1bb81f916ca1a747628fb3072100a65b58377007a07e424e8b650d3a00bc76285d5040a3e0c2148029165e1a7c1d9832521d62d3c606879306b606a4010887d1dc643ac05a80e9024a389a3e0c7c111f30ecc69f47c1983a3dba017c1f9007a3b1401787c11f6613cc58547c183f200bc2798f83007a3b1410284b5093a128e24484c1079a2592201c8f90aae111476f402f807a3b145b58377005e3074924402f807a07e45b2869d1d8a2dac1bb802f0b9e3ecc201839187220222017cb6b06ee00f40fc849d16ca1a7476284890baa10a434f83b3076e0f4c087906303a6303401782db1a7e1a92017d06300d217540928569005e1f021e9cec502322cca1e6c3cd07a62d1a011c6431d0e128c01180351117182415b4821941e30b2101c3130622080c14a4125824a2f3a3c6c1790a411a76063850083f300f40fc869d218a193c06a86a111163e5c222878c8d3b07e425f869d03f200f476285d510420dcc353841100e520860fc85d5093a00f4762869f1cfe2cb42448785185205bc19287c08d3b07e425f8489007a12740fc85d51d8a1a7c59688210a021044202869c965b03ec86181f90baa127401e8ec50d3e13e40574821815e13cc3c2d21918190c965968b6e83f300f42ea8b65064a07e4327871316fa20820fcc03d1f3e07e2039cb0b045e098402d8f4700e507e601e832503f20dce19e8e830ef507e601e8ec5093a0c942ea849b0f0a2e442218b6509122cdc08781f908fa3eaa0fcc1f906e52e461928b6516f700f4591c5d51043140424d91ca864b2d9424e803d1d8a12245bd84f3064a40a4327882102322fd2192c325007a3e7a192c5d516f613cc1bb840516ca00f4244842901823b145c883250d3b3b1461643258d3a2c145918b9f064a043a591cec5021e34245914b9182320dca5bec44511152dee5b5803d1d8a12742ea80af06f6157c2ab8443088a378c7fd496592d625a48e3896496d700f42808b65893a13e407d803d1d8a17540ae90c3051602ba52dcbcf14b62eea5a8c5fb0c560c422fdc5fb06212cee2c2858711a92cde01e8846965f2cbc5b2412182422c4a597cb7d16a230c234ecbff21d6118609d8137167503a60748ba686b70d841ad8cde877f231445288a1000e22a21b9c87d08c10db620388b68457307c09b8c7480471294251802282bf0bdc17d89b0807b0dcc01e84e11f0500f62ea803d093a057c1b9822b0d3e192c7ab837b002e3e4c317804b172108ae24e815f007a0dcc2ea80691f12014c1458f2b0c9618bc1df415f89ce057c276803d06e601a47ff80ae82bf2dac27684e1007a0dcc24e85a906da01a408680d92126021427684ef1cfe01a481980af166e42447b5822b0d3a3e5c0af80a1165e2f0c4404b6b807a0dcc2768f89018a02ba59bcafd130a3042223c36920760ff21b9c03d06e6138459b437396d6127401e85d509c213b42738d951f420f04820837316f61a7c83e84470a222eca5bdc4e1007a365482084ed16d6139c087849d09de40cc5eb8b7b0d3a2e725bdd12909122bf44c28b7b0f812f5e73f8b6a9767192c03a83be973b0b842984b9186f641f25b5cb6b021e00f25b5c323007a139c27784e1093a40cc2448e05166e2dac75485d50aae2bf4230898516f748646804b6b89122bf45914b379b4e3a72591c4610ba230322eccc59165e2c8c2ec8b36824b04945f44b4f972204cc62042818502006a59bcb7b1925057e64e8c79191e057c63d4b339cfe1f0234fc37b0abe06e482c403d893a00f427384ef09c2175424d8b37203e222c00b862f208241f48948f8302321a7c5994b379f062bec599c88102332f3c6068119177500f601e84ed09ce138427783c11d720dcc2ea849d0686311c83e8b0d02de3042595c5d917392c5e2d481f70afd2c462d4820e90df313461985d918851e3e2ec8cdc8f1b15cc8b940b9966e02e2023c1fb2211008e011804704cd1cde310868a8d3f05bc90545d197ae12f45eb84b91301080639b8c70807b139c24e803d205613841008b2a867b08bc3bd4201893613bc270803d0baa12742e8833d21ae421c10081f32026003c862849d09c213bc24f849b0ba200f419e90d720120314100803521ba1a7c3fa82b08ba31754276803d098e0d3c2e8901f1116005c317904120f91746815833d1f062bec3c7894c869f316442e811917890cf658b878c8553316442e812b16822c7c2ec8c4c84a3045c5f341ff83e231546158141191907e65e780a116222eea0f8c1f118d604d460f41f1825e3aba01ec4e7007902be5b58bd8807b0cf401e8d6f0baa369c817403d8936127c270833d169e00f480a877b045e21bc1288c5e807b175424e833d09de07f424d84c709c2174458680af0d3a31bc0fc81ff03e20aa45e7803d069e2cca2e8cb0d0ba12cce0b78e78867b) (q (ReplayFast.packedGroup 6 0x26de7b08f4b1e7226da407c625093a12fc6918343101d31261808a0294373d2c77a8a128aeb18942ba46df8c2a175e50d861d15ed07ae0e381eb0dbe371469a875c8b1316240e38bfd09720e0403e85d6849b09344e74c47820a0e0425c82d88d2b072c18d86949887182c22844bd897612f45264c138c2a18ec25d826d18263bd2620c649237d30ee6868c35844a3c5a0bccd231d7a05e438a4c33985e29d2618c631136530be8cc8d791e9530b66ad835498531ac43ba8f4a88b7332c664845b18692b8e69991408ea712ec3a9499d8efa1abc4ce447d866e26fc571853b08f9304e3b88673085a1d6238ac5a90e290a1e39486190b06150c1438e1c86630cc483d467f82e21c8a169c2d32201180608284bb05ae159c257456f8b42304a16bc67f0ed6371408284bb095e12b42b7860105ad308e1c18d732311307e30e8e9e867710d419d4c1d8b7a3772609c3430c5e05fa604d0cb0575187e2a1861e82e3161c0b84bfd885a45725fac5850c2a16bc8fd85f50ee61dc470087290a8238d422c865a97d718547814bb983ae453a5d8cbb9022e2f32128cc6304a2321a587c5c7161309540e8468d8972205a184c3090d1921ce5d888731611219e5f28867161d2f9e13d8ff08aeb09947ee43bd8aea15e42f541a3a00a37620d0d20922f506760d1819d194a068465a430f861e32e2055c0ab17fa0232055c3bd01552cc68da876f16612f5e627814318452f2e435827c978f2ca45e34bc98c4a3f740d4c27b179106760d4819c97931fc41764bc3a17a36e25ccc0a114fa479c5464b59836e0ac2410c94f1286251449f8f75124d05065cc8b8d02822d620b4c169244901964108c9a80c7018c0328afe973305145c64b958b8a15245cc438f871e2e54846438f8b8a0ffc8468549071d2e365c68c67027e30ea5e0c44d06e23ba25dbc5492461222e324888b0cd52e8e07680f117452ed666891b11979084e109801320a92ece5d9812f1b412ece633813916c12ea633186610c212e762bb857b0bdd2dc662a8b71028a323209accdb026a312a19cc06906712e561b783fa8f431dfc39487810e62150c3d0860f22d52e462a187a08f1b168c3c6487b8b5e21ea197ceeb1f1106261978188875b031c2848ecb07592df61b48e430edd2dee3128dd30c16112a092c12518192dbe302906693fb16142c4889e839f174c0e748a793fa229c48482f5115d2dae0638f8896d301548c34b65832a0ac25a9c6331f211976710865d1275272630a8f2e8cbb0c7c4e4423f8aee08fa30bc6170cb92d3e1c084b92349267e2d7913e85e33d9c178899e85fb16447b442f9873223144d882fd1411057e17c815f13420c0c51442f99152226417c88c4966f181c30586669667271c4ed82fb11412cbe30686490c4e38c2596c62506751c861c1872122b12cae2ce8db2882715d42bc85f084b3171420982591ca52c8e033808b0a1201b41ff4b17867a37f42f84a1194222f2a585cb4b043e2f4a508cbb7022a2c3a23bc27b08ee0ad2507c5c303a1263607e8dee88ef03f453d890708ee14324b2c37b06ee17ca43ac59b10e9096683a83fc84af095c12c805c84bb096c12e805c9227276c41f8df7151123e618e8a2890eb3c242f847539b321a043b58dc51a161d4a003c591000d21860e5830a8edb1db434342299cda08a2410c12f19b51f062c28dde8f731824159478f828e2da210ec21d19651e1e0a7815116b51c4e3898787028205145ad478796c6052c60f4713971e30fc09f8c6a8d4f11e4188469f931a265234ecb2b172906760d281ab033a358464f4461a1d611848d445d981a63d5a13ec27d0569138e271915e8b9f183c3c344d58c723a921c9cb53072512962689150894719046d24443864237b2201c4e118510f4e3278a108347069c0d143b78cca40f21d9c1b912250e463238f3c831b171c0c64373863a3ada1adc5ad241d0c9667f8c97026231c2187c78f19ad0aa678a810e849f49343dc8319145502ae03582a8812f088405580971c4a093a154cb171a85099e67b8f9b197d08ae3178fb883f307e443088db09aa23920fcc8ed11ee13244714175a07e277c03340e9918e035645d84cb117102ee05d80d51792045c5da40d59892047c5d440bb978231245f140b5979621d45db4073a1061b5a023cd830bbd00be0178c551856050c64d403d8182351a017c22b025604c46254029873e0f344644025908e043a011c02516fa008a012c03d1b4e3b1401780250e26173c60e8e88804b00f401181f900e640a407b80e70052035400785d5005e3b14244923b20023ffc0f981fb05d600942808405008d01ce014802303f2031407b815c808f20845f44029804603dc01981f9007a3b1424485d5005e00a434f8b6b080a0ddc27c80c707660edc02e8d3f1d2a104435280e7001e0a7c15681c11a922fac616402f83f217545b583772406202a014c02301ee190c82d80e6804700bc25f802f005200f476285d500461a9c2798072804707e401480c51f122d9401e837310fa00a4017802309e600f41b98ec5040a12d42514023807a00a42ea802303f100be0fc8029018a00f476280b5005e1f04389402f8baa127401e8ec5016a1a7c01781f900522d941b98b6b076621f419280c51d8a418c02380a0816b07e401480c516ca00f45bd85cf016900be0fc8029018a) (ReplayFast.packedGroup 6 0x2c7e0878b1f148243dc63647db92fe1f6c4c14b1f955a101c5634ad3932e257c71789789507256c4aa89530c2a4732495c4e1098e2ecc2038e2f20d921de0818876910f040c4bc402180421f4240dc7751da62a144eb906f14f9205e645894a82230c7408847d18a063c1c4a547cf92b247c4494471b9b3617f446446d18d1a24fa35cc979130626644af8ef30b0a3aac92c8ed314160c0c6188a828d3325445368a7921ea2952256c48d11da133447b448d89a6136447243f591ea235440b88ea82b722244418893110e225426585fc8043189471b881b0a0619c43058667237e03d421b86570a06131c29d877b0256424c087802101da06fc215815b0fa2231a095cbcf177604ac5d341ff9b5222820adc4c7096a1a3c2d784e502b603fc7aa87cf0d321df46cb84ad1175056e5a08afb03fe31146048fb307ea0a74805848d01662cf458f871b0d721b440cd815b18f51dee59d88891106224c4438da30bfa1c8c44a872f0a3a43fc44242298ef602fc11447d186461f44196486b9306257c637892a903719c443584370c1610ac31284b5237e140c3338cad01ea131c29d8c8b15a626644c0895d0a3a161c40d896b0e461cbc87f4ad38b0a49643b9876b0e5e37145694c8b9916043c7ab8f5509220b6c57e4ad395a6147465e8d2d1036254a65ec95721fe258a569c9831036257a435c86b0a0525be2698ad290d719c430586251c6e46fc333886b12dd32b617781210e56045a4b7c5af086e12d478f8af912de2f246458f571eaa12443ee8afc9917296c81f8afa979326044bb868d12b925be2c284c70b5e10dc64592590ed6342c34c91a3062e2f2407f8f551b8e2bf44b74c8b85de048439587ee97c316b48a14ba1996e231a5aec275207e21f414f839384062c9a128d03f16ba0e4c5f08251053e19645d04c5385f62892628c0af182f045c0fe8a5a849b09344d34bd797ae04c409b8c169767256c203896896db18dc8eb4b5da07e32b41c9478f8c6e18fc4ba413b82761e3c0a4813d02a22d723c7c13b1766314c0a28b6c8277322c09d878f18a104ee098813b16bd322e5d98c8a977b43a45de4cbb94b632e481f904315f532e652d8bf3207e04e265bc881063a22a2616c96b080e2572596c94f0602249a18dc31b115121ae33180f4800b00147114139862e04e213ec86b04f905d6208817486cb123c1b2458985ee1622407c5a9101d1a562de8694834306841fd47ff9a0a30b20a0c0ff02810dde25f87fe86e30ddc1b847d7886a2cb22e7c59d0fad0cb630585ce83df01b4196416983de05a22fec4b71afe376c2fb83810bfa39242554cb585e622fa232c4c908c914561b78514881702b420547ff8b421ffa039c07301752b7e29f8ade8577447c15d4cb398422202658c8bb117e220445c870b116d32be18f8880876b0ed40639009080107ae17b81ea995b034c0894cab83f63f32651c0c519464522653c0c7076a4522652c10f1f0e0762621ca7114b22994539827914e9301613a8d5f180a0ac261bc5c3160d2e767e48b068a5b45ec296904f17393056081810114410fc6209917a87d70fc42e283eb20ea17c223dc47b08e61e9a11ec5e10479304e036917a98132d041b18c44980b194c886829496e3099422740b9817217040e8413996e204e40978b62973f2e7c4a54bf798120ad203bc07702192d161588ffd032d1f5625a84c71e0e24a44be89910faa264a1e9cf3707a51f3609187cd17d92cfe1108123968a048c59f400b8022002c00781d50ff92f6e0828944978f07dc035832c975f041449c411797d2045c5e74b078be63ebc2f84801960e04745d747c38be217cc2e0855c8a5b2e74296917a8f771eec40087c287872f1c49c425987860e243b78258979b18146214a1784ca285a5e3c10512fd2efe5468973132224a449b8c1312f90016392804905fe0dbc0024bb1979a03bc6024bada02e0cac17f4af986222be25d0cbad17b500860108bf684fb195413e4b7f981a2fa4093c1271625047e5f48c0d023e2eea594c1d31d952be61798be889232fa4090c121179d0dc6219836b06e211fc3028490822f045c5dd4a17868618bc2284225843a32e4657822516fd02e605c88758aee39023f5c5c5211617c205cc5f30b3a21d4828820c812b02e404a8c00875f14bc918432d875e0cb2091c12315f103b659480ec83ef07dc103857e8b4b285c5464367982a468201bc481006e1faa0bac3c121aa05d487243618c0a181c241435f8b4e169485c40ed978e03b45d0435d86ba0d7c679836119c10d96219905d1b950d761b1835d06ca339a1afc35f06ce338a500ca011416133c50142f19ece0bc25d6cbad022e2efa179c2f3186d09465d88250987310cc8b1912293f70d8c6b242f185e227ea22ecccd08ba30e2651c0c5248638621ddc3bb089932862e4864b02e11f6e31b86150fb5327e9098a72993b16cc43047d58faa3c0264ccf5d023130de4fd82fb1411117e22c845f186d319e6338a9686af0ccc1ab4c9594b2101c5264c8f98fe321e26784cb14ad320650b8fbd13a531fe8ad8a58905b20b44da4c79961a0b6c5f64b238b8a019c72f8b22803300641a94c6f9aea47c2634c31504c248d465b4c678602282a631c61d140d2b8e57184ae98b718548a54c3b869230ea221c65308853166210859b0789313612a85c71d1d))))) (q (q (q (ReplayFast.packedGroup 6 0x3a7c3098e368e872454181894e8dfb16740e986fc8a9725e44cc89971306257c216861510ee152a39ecadd099a2bba38cc9791332260c216886a8d671df435786b314351aee08184588d3325dc26589808c0324f42c7c4d30aeb13645324523991e1b1a21ad233152d10c64db876b1b8a342c6c7821b0d2505fe849898a80eb424c2cb862f02fe01d421841dd80da000425a8503098e13942e281dd03a22c24291810f0aea10d465991df0b1e10be2178a768b1f0bec50f8a211ef6289a21ac4c7096a163c2f6894f086a25122f6c5ed1331163e194824f17be07f443945758c5e18c476f831103f6046a291c4e50b8a074412d859d03a6355c1f58521182e131c8498077001a034c0c190d91dc62bf441045218b3a002c317878d04ca11420eec1dd021e12361898116886b1e3c21a86151ef634443008932886b261c4ad846312e9077621a81dd062a045a0eec00100da10d42468503001a07744a7800d0a4110be081867e83bb10bc26384b50a421e3c52d8bbd01160bbc0ee8c5f136e0c5c78645218a42296a217ca97098e17b42178521a07e023402880e715f510be2638a950c2a12d408d82ef14f210bc2918aaf0b1e26e2246c50309ca165c3178443888605fc18a90ac888718bc2cb8521001a05ec3fe87f108a110d685c8435062a124221ac0010a0613948498d95086a1714036800d1eaa28542468575129e00347aa80ff09ca171426384b5152e110c6bd867f14ed110e0068d950d76110c1a980590d311aee5c0869981ce322a33fc4590d621e0c4ed831f0f7e3ca431b8ada8aeb123465282ef01fe131c25a85750bda26dc3b58dc51b1e25122f6cad3130512368498ee3091a17cc8fb86ba891b424c912848c8aeb09dc84985750be647dc14a91ed191515d67aa82770c66424c912848d15fa03d414a452389aa1dac6e2869889ab1a143ec861515e1123677186ba88b312bc3a38381154d10d62e285971f9208c4317817f07d6413c0068a1480db405c0364431801a043219ac6250fa6424c6ca86710c1610dc19a8e591eaa413c8bd406d8002140c31284e50862043c78f83110c9239648df85530596201c338811b0c1e40fc045806d172910c6000850309ca171431287d31e3e19247ee8e59237e10d421b855305960d4c4038315215a1fbc2ba806f142910be78188871d3d10263c5835da38e116435c416591ae3dec465412d8c2a452c3b887290ee61cbc2c291c70f660d6c8739107005a066c20489fa822b2a3448584d31ef6367476b8d7f11ce23742158df709ba0d3448040218b2225f45468615096a18dc33487730ee21dac70087291a163cc45618f07004213645678433069a2b942da83731476195490a8adf1fc900864be86371f0227b44e48df7063a2b9441f8a3a80031f440108001118a22ec08a88c3110222d425a861522961dcc700812d02ca10cc89183470d721e2c30a914b07021dac6e284af01fe041c87188a882cb18548a5876b1b8a43d445c412d896a131c27084df0259045625a8503098e05940ad8114839b23cc30a914b0ed6342c44485af0c6e45048038f81091a0c5c18e88a1086622b441f92151a5e23bc0b785ec82b718548a587710e521dcc7008883167622540ad85af1b3617f42198885098e0d345e4888c825b18548a5876b1b8a1dcc38483811c5e12bc09688d882cb12d426381150c2a452c3b9876b0e123714685914111ae0e0471784af11da1374471812d8b62101c649812d07b1045646985fd121d0006010811514ee04544a788330e86040c08a84b5103220745298381106e10bc22b84330c9a448c1a384510c6618bc5048a81064e276c0008a890f160d342e484af0cfe2982000c5b30a860e042c386770a4618e45f084d50aae1cd439e835d1762365c68781650916437c0e6871908620002217c587020629ac4e58723064e276c2d9892b151217246db8a29039610ba495c5b30e5e38042c385412456439c10b842e906f0e0425a84c709c212bc5308723080e1c247778da713b520ce3a18103022a12d428184c70ef3294c54b838115c51d0e5498115822a1de44a28a75106612d430a914b0ee61cbc7008585149a1d0c2199123068e1ae471b8a710c5e0d348e090ff14b11d0e25a861522961dac69a864f064e27443a18a2121c60c8c13d84551dc2061c3d98a70906712d430a914b0ee6131c27084df14b2293464a837f1942310a3bcc4b50a06131c53a861522961dac68586eda28229e208ac4b5022a1bb235cc63917c1045630a914b0ed6342c6e287730e02161428184c722821ae427084df0ef22a0c1c0892b022a12ba3bcc10313961b9c257838115311ae6263882b12be1ae41c084dd095e25b42038115992604543bc482b898e040c4e586e7095e0e0455084dd15511bb625a8503098e25340818a5107023b9425786b10eea49643768303140e29fc31889ae8bf325741c085af0ca20d3423f896b185a0d1c2678ea12331013e22b85af09a618dc8a087810efe1df4700872f0e52365c41586e7095e17e42b38381153e20dc419834d009e2ac24facaf7156a134c1c084af0d623c9c3c18a471bee3c8c57a883f13e9267e269899f22822a9c3be838121452f262a086551fc90d9606983649767182471b404d809a176a4fdc0f113f52d3e26987c09683256c4cb8b4f12e92cf64cc85af1791) (q (ReplayFast.packedGroup 6 0x25f2218c7430bda27fc2578c110d3e10c42d785b5131112be2a28d12885f2cf438c86b31bb5003600685028727180453c84cd14d90846319827501ea0e4a006c211021e00340008441089210bc2578b0f065232e2257c15f0626046c045808d21ae004c02a80530be63b345ce85c70652093c5ef44478b8a40fc89a8ca316fa1a42217c32b0fa613943b785c5100a10bc2ce8417882e0fac223442f82be0c4c2e7811b011e304c0454211801a000422084490422121469784490882131c25a8a97095e2c3c21744af89ca349c2578cbb098e0cdc6ca8ecd1c8e160453b86bb0e461c044d88b2514a512be26385970462145c1f5842f1e8a393468c82a50a0d12161d58000886b1bec2064211800211242208d2f00021124220800d096a3f7465d84e51b2a084417784350b3a002c0e98e47204a404a21ad0b9024108466ca909301fe10d427285c5098e0cdc24284af0b3a10740e98e4707d615fc3fe9149204a034c1088ee315f912162fb86370c7e1212257c56b0ada12bc534456b949a29d44d485910c2a26dc2fa807d0ee615ac86844af9ef6272c52889af0e46164403e918c886b29e454a85d705de319c21a90a70f920a4a242caa51d3e2b42006c00d000212d4242861314a629dc54b8a2909a60e0479384ae890b121428145b992de1cf2242c5b91e0e131c25a80ff07562a4c3bc8a76865713743238e23009203d419584848cd32bac2668ad880430084555400d8002003408785b98882112465d400d8002140c00683ab149a3c1c2c284c7096a16e43b58d0b0dda29d22dcceab1da63ce433483030c2a26f4570880314250eae22484411fb9003678384c7020612d43e08a550b0a0cdc25a83810bfa12bc39186b10e021dd41d591f100f601f450589b3060a1242000c5b9118a16e445a85b9001a000435a8503098e3f1c46188bb1c5e22e235ac50309c23f1c312828d0fa614ec6584613820643c451f45cf823640fc5a145b9801a00042e18fcf0b1b043c08b8c1703a20c4a290cc1517b624b226ac5b50a7e3f92231c8bb1b3a22da18dc8cd09a6220a0bfc88109a622ea006c00d0a0501b646188bb1ef622e2006c06d000212d40bf800d09ba0c6c4624443a1e23dfc3db431b898e0c6c19a839983da32dc4e4859111690cd644a91df121e235c47b925711650c6e46381ed06362c3c4508caf13924854467431b866a0c6c61788b6801b01b446284b5000201b40bf84c7001a0e6465b88c3139216440b24399a3be243c46b88f717d623b20b2c16511990cd62c98591113507b646988f31b3a237a03ac8db11b238bc464400d896a0004036817f098e13942e288c703da0bbc8568075119e0c6c2ce81d30b9e07443fe87e1036a00340c1431b85de0e6400682771186272418b8ca505cd01d62e2862f0a4201d43f7845083db139426381290b2e18bc290844283bb234c4798da311d105fe80b817f0c4a1f4c71e84c703ba244446a88f511fa241447588b1085a0e042c685b509561c8c35891710d6a228c587889e83bb05fc31287d31c7a131c4678129117a057c8ef861b161e3c7c65a88a10c7a0c6c787417fa02e231471e84c709ca04a41778f1f066a1bf41cc4129825222ec45c88b503da22f2094c8d711ee23fc23188ec80db04a40ee806d19663fd4596406d83ba04a4036800102fe0bbc25a8a9714ee2a4c529863709a6040c1c084af0d621e0c79489db1db20c5c47c8bb31a2d05fe21984b505f613542dc817f0ada28820bfc4b50d9a0c040bf84791402184c501417f85de17140bf86fd08f20be2366c6370c2a131c26e861314b229343e88f308b73319c37491de89ab0c0417d8a271fea281a094c12903ba01b400085b909a917be1a3865508fd16e62198e69096a253c49f894d128a1d4c2c88f39070218544a087730ee2171426e834d1c021ca40bf89490b6a36bc3a28317038616e4496826f23fe195448d89151fca095484245b997660bb226ac12912a10dce2cb85ee825304a4000806d03ba135425a837314ee2a4c52984d3020634741c08637095e28a476c86b1063e1e0c489437386e62934528856d89a6184a1b9c4330b223ce43b58dc51a1642bc53a86370c2a3e0479889d114b2174c1a6817f14e216d41b98f45144104a653c806d02522a5c081836594c6295454a84d124a904a625a800100da077426a81290b8a05fc54b8433069a17142ce8a55152a2a2c79c86150caa18e43b987710ed6372c23f8e010e52371469a80e3068e0d2c12e85ef0a763f942dc856d13ba1d747a28a2a825304a454b417f86ca05fa094c9b70ed6371453c81030dce298c53c89b70eea1b342e28b23020629544d9865500fa372c09480e502fe38dc4248b008e8f040c74f8a5489ab12d426384dd09aa1d1c40c8b0f14ee1e2e0818a930c6e1e2c37386b10f063ca44ed481994ee040c53086e70e4e1ac470187831cfa2a4c31b8f291452276c68c847906291d1e3a38c3314b11d1e309875314bd184e31b86151a2242ba26ac613152e135453c85d7985220aa26ac4c715da2adc41581030b221ac474f87750bae18c426a4613952e184c30a87470b221a143b58dc5105629e2403c2fd185e256c4bf89231272164462342fd92a60bf44b447d19af219a23c5cac5153e279c08183811e263ca23a3caad137235ac4154613898e2bb457b8ab70206) (ReplayFast.packedGroup 6 0x2a5c32a82111b9611fc071836b009e00343fc818f06a2004c806818d129d013e2198419009e253a0bfc095005a05fc087800109d212d454b82d1157e31d2168ca97082a106420d828505f906362698a1082ff040c082893a805b05fc04a800109d2101425a82d7005a0cd4219800d129e12d4269878b0b8e329c168921508f20c8468c818d06290b4621982d10ca211fc4338a110662429418a400d809e26444ca896b0bf2133c006433585fa109c19a8977234e25aa19acabf020619fc0eb8f4506423654746907b0bc63822016c001005a109c2128284805b025400084e91faa189401686491fba46fc333843705920b2c1bc80e700ba030423042d782fe025400084e9080a12d420c82d705fa10cc788800d09a6253a006c00d05fa294c0278991132a1a7c2c38842809f040c4fa804f151d0bf6016810313ea267c54742d78002082e20a841b050905fe54b8095897e000425a8095021e0b5c17e8335129a3dec0bf894308323c44105893e866b043c17e8c210c4a3c7c3248311237e199c16583b524a10bf627491aa85af043c43b91df04220b5c17e854a85af477c52a82d705fb1a9c63242118c4a3c7c3248311237e199c16581c1876a046a04ac00109d212d404a81c1042204a417e42118c4a3f543248fdd237e199c21b82c90596100407387f901821184108894a85fb24fc6ce8940838302540e0895102060bf423c8c6706c90cbe0868ee3063701bc3c942fd85ae29520e0c095000213a47ea86c7181d025600084e9080a12d420a841908360704142812905fa10cc1a6921508f22cb404a87730e5e252c2c2898522590bf6094894b16823dec4a1420b8f5225344a5812d12910706000841b0832105427484b5050a0bf422b84330caa0d3490a84791b9611fc105855718ce1b7c07183e707ba0f94432879306420a7c156874718d22e0c0fa839703810bf652a895105af29b42588a94850b1fa462042118b0a16bc6cd89530e1e2582105c95f0f8a265c4c9812d131d000625f80008343369c3218f351e660c8c13d85c92126115486581a0840f0d2425241a1a46219ba01bc0e5006d05fe6108753128104a608184d30ada05fc0948dbd23b2276441f8a2682ff040c269856d1b7a37dc543412982063c12067c2fb05ad029e0818b4e801b16bc2da8af28003033c00084410892029c00681290257231445c88bb1102133445a8e2f118504a6067880d0002112428180f502521104006812b0f920a12095c10f051a14ec4608503098e04ac3bd4129800211242208fe7019d04862c2859111a1033e00680010882033c090812902fe231c462819f896a230c65b8615033e23342c889c91b5e218c1a688ee833f185465b819f10c60c6c269834d0b2236bc446419f8c6e2b9c77c417f896a131c26e817f073223d448688b111c2224c31b844282ff131c19a89108253048400684b5118e01b603688c48243033c00084490882003409481210e4a231c65b817f20862fba090c4dd024104a600688c50a0600040068449019e1104263819f0c923c7c5fc866b1cb2188c30883111f1e0b2c1ba812902be0974105419f918e3c7c45d819f115616dc68e8882833f131c2fe88c0819f00042248441001a12d40d084851a5e033a0adc0ed09a6056a076c0ed111d033e067819f07ea16f4103419f819e2db406a819f0efa1a5c6578206819f03a406742079e8a22820eecd9b0e3623720d0c0ff00021124220800d096a0eac69780e9019e06843be8df71a4e194c45f41a1819e365c0cf845911e9067e3578d9703ba059430a8e80822b067c0d088f111a2045444741a181da2d3c0e6419f921223d4449804f1219056e0e688f081db2224449815b1121033e476891111ae23dc717890e816715dc2bd85ea814f137c32691331b960aac77090491871003600680010882029c1318af8814f000422484411fce003204ad2590f9d00360068502805b2cf44c8400d801a000401680a7012a033c0768b0f098e12d46108329016616345f985ab0b8a201c32e40ed814e0004006802d012a033c2ce80ed02431104224832b09c903b62e28805082d033e07684c7096a11046008a5b022e0bbc05980cf14b609d44ff821101ba12bc6288816819f081c17784c7024213740678bc70d6616ac34982fd0c6e1d4c4bf41218f1e2efc59e85af1bba1f6a076cf1f15f10256053802d000243a4220844914b6305c81f827b1a4e446c41d90430f920252067cc2d1321029e01680a7091902ce4af89991306265c30a88771d3d029e053802d000211042248d2f09ca111c52d40a7805a1234016800d182e2f647a28b9e805b003400084410892043c01680b31a5e16742ea81d3212613941e585c5083a2cac1f587fd22920fbc05380cf01a610d460040b3821e112422080b31a5e365408780ff098e17b43c780ed065e200c41040ed898e12d42488121060a10bc3ea40b38756043a016c10f00021124220800d096a10c469785d50e8642e46ca909309ca0f2c600849101660b7c154883b076617cc11881a1182202a489787bb1eaa10345e980d30e1a00b40cf80ed0d6d0ece85c8c01016612441e585d507663e5428387fd01ea033c21ac0ed174e2fec0708359086a1b22218c743217203fc2638fdd09220b7418a82a90c6a10c47f984af18221a7c4db876b1b8a342c90e8d8f1bb6))) (q (ReplayFast.packedGroup 6 0x1140438b730aa6108462c841301920a12022c34d00870114021815c810f021c1a6c49d10a507ce24e800180021412043cb730aa6030c142849d097e021c0f98e8f0b86394c21084fb0c521392043c0c3189a021a0f9c49d0c922dcc31285e10cd62d9c60181f307620eea19ac335118903160628caa866b0bd44524331892619b2197d0f714810c7624c802285fb001427f404b89be012a16bce6320890b4627584e700410946215826281cf190407341fd8b0e43fa0dfd2070f3a1ce20cfc6150c6e32220cec6371722401a0c6c00509f90616323862508661842073c3490cf210b41c187572072180c3828c350ac902a62a0870a8117087c0c586c100c1007e0df819f13250036128862b09821a2c00683070d0e169c8008e5d1f96126c24f849d091e039c3c284f909de430c0ae808b00a6029453d80bd16d20e7c0c28fad033a0d141b48bdd003e005c1e680a91fda300405780eb10e1039e2d3835f1931022e128862b09821a2c00683070d0e169c8008e5d1f96127c24e848f0f0a13bc861815d00a602f45b481852116022c2918023155625642688a9c8117099c65489b4801b094424784c10c561a1c2d3868b200239747e5849f093a043c00685091f6607f4045808d1eba003c5b480e7069e2bec4ac897d097203b4638400d84a2123c08784c10c561a1c2d390011cba3f2c24f849d05a20b5c58684f909de430c0ae80bd16d2422c0c6831d001906360118267031a2c7a006caa315562564076800c85af0bf416b89b5004626e217ec9bb004626fa168c251098218ac34385a7200239747e5849d09120b444d282d705fa26ea16bc10f097231c4082885e85a30944087862b09821a2c17790011cba3f2c24e8489063a293449f868f02060b5c1688a2e85af1a3c68e82d6863b01f458942fd922e268c4de89ab063a417a16bc92f145a28cc51884d31ed90b4668e8c7109722aca128c4c10c561a1c2d385730d1640047e5848f04a2008c47888e711a2227417782d11e6a22ba168c42d038e193c35186a1111e0c5c263876684a339747e5849d091e122446380e91182230c7b688bc84872db4476863b121d029e25d80a684733484716861e842318e45fa420b8c2a1d82003c20b000a001c2738c0e800f139c7d38317108e369c32784e71baa008c33d84b5021e127c25f8445087a41141318311114e2f5c003420b800a139c101cc0f03f30e4c49e41ed8ca60ada0eec523181d0736273800480cb019463a4013802600ba0cfc19f0cd1001e4948921126e001c4ac41bf833e06fc4b941c1899a135c56141bf89b2132c4be419f89a61364567413799b6323409b8c3e831f1274002406d80da090a0c6cc870d8d045e20c811682ff2c3c0b2d0a51cde382a0adcd511cc904ae3bb801a81eb03d433541218b0e16544d6411789c2140a002c4c10009045602981b523a503b608188788157040c5d74005800a000427491e9022a00840008005096a13a405584e9097e3e9c18b8da7096a04ac23c852481573c2c74383171e3e23144608585077d01d622d845f08b9008603a8005000213a4010811723d212fc05584e91d8a211c6d380ed130226444ae892512763084434858710c103b66fe813b10fa2a4c14f82ab14b6202c5ae820306f20bcc12840ab89d20092010c0750002001408b8115097e13a48f4810f09d2101425a8da71bfa0484610894d02b6202c1b580210866448a010c6151d8a00847d38f4b062e1dac0768dc5233e02aa0adc10f14b504868c0887d14b6031c044880b001e0dc4073402192aa25d40108972822f01d40008005022a043c78f8311097e13a484d9181051a07044064115800213a4423800481db258c4ab89350e76247a055c953126224742c88e1480eb480c002402186b625c2006c4cd18e90016002800d14ed004e6a38460800b01d4000802108421064213800d000a01d400080210832109427484330caa372c23f80e30ff2063c1a880131b2a403452d400589d212d400288cd11ee236c47988890b2218dc30a8ed51e6101d60008021001a10642748a7918fe303a036c4d909b6295a016cdfd0472215a010c4bf004201d4006800109d201b40764021822a01d4006800109d210cc03680210caa11fc1b584291016030452d84911dc61e4c4a24021886613a420d8f110042101425a81210caa00b423f811708d60f740558a5a824325fc4ab835b12f5045603a800d000213a420284b5155a2bac08a8aed00db001420d806c822b164430a835b1d022ba43b98f110e021cbc5638d8915aa1f1c23e90fe81db12d447881cd11ed01d603a800d128901d603a800d000213a42ba8c0e805b41fc01680d3065e1242016c10f08c2351c190802c812b00f42304075801a29e2016cc0f005a2e9a027c0c11d1900b60a78bf2801b0034462800d000213a425a804f084e109420c8421005a10cc002807503da067c43186150c6e12d477f80ff1e8a485445088cf195e3c3a03ac8e3181e134444a402d918e00b414281ec809f12fc027800d000213a425a8121118e01d40ee806d02b501d627484b5083600140ad84b5193610cc090811501da230c09789c8800b012471181bf000901b65d68048809f003400084b5097e231c027820b00d9013e09081f903b900b60fc81651b3a01d2006c4bf005a025400084e9080a12d4087817f0866) (q (ReplayFast.packedGroup 6 0x1ee03d88c704f2118c462407b80f60a342c388b70a7643fc0b8807b063a09e42d8836d03ce137c0be41e78e961c0c3a68d970e9e35dc29d86250c860dfc475875b120a151c2a6854f02fa131c1ea83d9068e023c44088f505ae124c75181e71fed05c603d831d116e05c40bec6250c8620341468431000a3a1c7628f0b1eb613dc14f83cd0e4a0eba0b8c07b063a22dc1b68587051a14ec87f874d1b2e1bfc263862506fe073445d84b7074a2154255407b82fa09e4486807b098e22dc1b681711142137c47482170e0a365c10c4217898e0dfc2d883d5068e0d24683890282e305c426f88e882e319cc263837f0b62161c0b889030e820d241ea87070e0635dc3a58d0d042e177a0b8c4c70c9617240b887230433368c479417d82fa369c450417d80f6131c45b817d0c2a220404883b30e0a1abc8ea88ba82fb09e4462407b86da22dc13c807b072a231446187df06b501ee03d8fd7117d01ee4548327117e08541bf85871dc20c5c1848247077e23144618fbb0c2a15c445288bd0c623bf40be83370a7643fc3a686ff0d5e0e9c8fd807b04310c260e5867906fe16c42c38d711a1e1d3213cd02d0c5613040ffc2ef085222dc1bf836d11860c2425881ff1d8a1db445f8279117107fe45d82ef0612230c1bf84df0d0e3aa444088b90b4e22f413c842d1132150c45f864b1c0a0c5c0ff83071d1622a20ffc2ef114a17ec72781fe89630db445b842905de0c2445d84c709921db445c4309918e0c2426788ba8613230c463863706fe161c8cc80470f020c24397912d0a7615047cc88be86130efc45083090d2a22a2214cd6f098210a4258849d09f512c625884c2885312c42ea8395093a130c42580cb085220241bc8b7a89871b9427244b18b4e17547d58da7077e2f62164c4f305910c9e19388a088ff00142824133962a2bfc0998b2088fb22dc1a488be821710cc08542c989ee00120f4d0ad030506fe2e681d7064206546f941a1899a478a05ac47d07d63f2c6848f45016a2e7c1cb40b5816a3d147e58d09037e068464f41a9a40e3aa439c84c50f3906867a2862b0352342491a84d302ae47d442881a114ce23044eb8a05135a18fc081831f0f7e3ca40a984b90f0212c452e41a19e8a18ac0d48d09246a47d412690011cba06845bc89d3105e16920dfcfcb1a123d141cb41a1a00206fa05ac62b03523f2c6848f4504c247d442882c9016a2eac45082ef1182226445288b9118e16bc18f81c50d361e0437181e91d5222f205ac62b03523d148fa88511a12327c91a84d30342299c46089d7140a26b431f80b502060c7c79487bf08fe1e0425c84b18e6220b42618dcd066e1d7a0d0cf451a12327c31581a9246a134c8fa85af077e093405a810308fe00340d0868d22ce1cb45bc84c31b9a0cdc64042c99e8a3f2c6848b9f1a123f2c7a28261175622020d4c323035106860d082c8850710dc1418610835306a47f344af9702430a08ac1d321b242b408a81828943040c76443738aa20dca24ac44f0f3a1132249c49d237e0e5427584f101f20fd41cf879d03c1123629f85411485121e08184bb1395121632a84d4890731e4091c12302a22ffa240c583117911fe91084e482273e4c08942538ba6094a23ec00d0db911d626e847e88d706ac78d445f849e38cc4a8445d835a2d6222dc65516a5116664f8396818315ec2bb80c10ec9115624f805c81b318cc3d04031806203620e6c03103990b2601882c886eb00c41ba42fd80620bf2000c031000105e60188178831b00c40c642d180620b42095c0310255001e0188006804300c40104005806200120c7c031031d112601889e2888f00c450b444380622dc221ac031101d06a601881a884af00c412b425d80620972218c03113d510be0188864883700c438a441780621e5a001c03100050dde0188376868300c41a0440d80621ff2203c0310ff5100601887f487eb00c481143f380621bca1f7c0310fe10fae01887ee87cf00c43f6438b80621fa2132c0310fcd09660188748835700c43f2418b80620e2a0b0c03104c9006e018801a80bb00c402e40f1965200ea043c08704b1010e30a85850cfa1dc439487730e5e38042d685410f66471c31c90e7220e010c0d585db01e20df435687450da6085c0b0818a808716b42a08be11fc6176a019cfdf204100c63d78043006200cc72a8afa87cb2c3436b82db0f990f3e0a58c1a808f16bc023436999fa4804677428199ae0f3c66a410b9f463b9c226847f0c5e0da206cc0d90502042a1eecc8d18d604c466d43cb84c248d45ec42fb91862a4c17d8a26877f309445043bb8c2e0af43b443b58b4a0e5a195c2f3065623121d8c5bd0d350cae179832b07610ece2d8837f080e0f621d8c2f311490ebe1028fa50ccd039e0e580e6839b13ac0e6436189020d8421991651d610b26324866b0a0a13fc16482cb10ca13921d5ca7514f21c7c53741ab834e06ac2ee4399991a2aec635439784c22f621bac625094220f42268b371bd22b021b8c475090d0dae1f98eb886cb218c81388f709a2238a1afcfb3023500661b783af0a5e00621a7c0cb1aa50d362198bc086570bd4454400b8b3a002a17fc0e30caa1254241429b8d42148a142c29b090507ce4098499008a1894219901706d20cac17f40878b360e242e28e5300d6300c7ff4045808a108426281f3097e) (ReplayFast.packedGroup 6 0x59c223402991ce2b3c25d8ad6802700a424e8012807b126429140298052027c7ed820900260b1c01e40298052063204fc029031a0a4c02ac2091fb600f602981e88053004c014866f069e00a4009803d0c1a0614009802904123f6c02a86271ac101560098029007a074c02a841504123f6c506860d05d6433c04f8dbb165d01560e98029002600f430682eb1c0e2c447ed820923023cdc597403d8052004c84f81d31c0e28347ed8209107205ac1728317000a00f414e82cb219e10bc36b8176807b05ac0e982e5053e1c92014c0131fb608240dc837903a6381c2ad864505fa112433590ad0f49004e009829304123f6c6b081d3007a381c506802903723e2c2f283c9179900a67ed81d31c0e00f43298028807b004c0e98e07141a3f6c10482931ac214dc2ab802997323042009c1d31fb608240b582e51c0e283400982a103a605ac172829d0a6d004e84f81d31c0e3f6c104816b05d60b9441c8b35141a155c150801301f2346416685e70c6600a414f90cd1aa6032c1ff91311cea148c1e6836904ce2af2014c1d316222cd45068fdb09f20ffc86684f51b2a2dfc1a283510051004e7ed81d3041205ac17282eb053e0a8459a8a0d1a321244440846100263a7401e805514f60fe431984791ce905d613a8296823f27dc4f889e113d238bc4fc40b18b721a644cc40818162088435e8080806f11346a2811f03fe113427c848f093a13bc0f58d3f006e043c92282db08ed047e2268d3f091e047c27784f9046a05d46074235a2722dfa0ffc44d09de34fc0ff810f09f2123c0f58d45006f0f04606803710d907fe22680fb02ba030c5bf8305181a113427c848f09de07ac69f8c0f02ea3d7401bc39f1496174401b84cd09ae2ab46ac8a9a82eb05d486a829a83d700342264037949613642658956800700dc02281f3000610644028d53019202f42f9838f0cc6073424a4003806e03e40f5800316e507ae01b80c9017a07ac27b85f303e615247d281cd213607fc29181cd168d07fe0f581cd213607cc2918037019207ac27b85f30cc607cc33082d70a923e9452b81cd06d107ae01b804503d6109c06491bb0be6198c24a41eb806e03e400181ea806f00dc23f41eb966e07820b6c49d096a01140b68fa30c4505b63128494810b1f7c4624037884e10941c54001893a000200ac00f002a195401b401b893a12fc0f084370c4a0cec00d810d0dca1394208844d067e07ac042849d097e11341a184c502da057c1898269209602ea0f5c4bf082213148568e3b010b0e2429c80850715075611a901882db127425f844d113212fc262815f118a164c189849d066e22f4377861b0ee61cc468a850f114a05b46e4829682ef231c46088bd117e22e423e8d90826704cc0f28bd882c318fc2168ec10ed61a0c2b185671d59020e2d4863302ee020c0ea8442810716a40bb820f010605848bc40878b36021a0f3ca7523322962082c59d0082283c272407d80fa169c6b6407d872a01f40ab810500fa055c3c24105a172046203ec395020a01f40f39121023104160f584b9135102d6082902b016a2d420f5cc9703cf0e54088cea9219a00345e1410583ce07fc31986870b3245bc17783070c5a379c5278a73144a26b425c81eb23fe04146d38a910b6a16ec5428a5d1b86289453381111295079e23c81e71d5218cc316916f060e07fc08786870b320bbc290836d127e28745268a4b099a0dbc52a83731f82138428e8557173231ca1b9d217149206842d8882886df16bc31f86f886db07fc8b783070a42079c319862d001a043c6f386870ae60db403e8b1b06de12e4510436f83fe45bc183852103ce043c420894514ca0dbc43d8a7886df07fc8b783070a420034319862d021e079c03e8de70d0e15cc1b6836f06e63e8c350437389e22c321b7c4fb1632138464a436d875a0234061850483cf07fc31986870b3245bc17783070c5a379c4d289a11352079c48a8479134e2ff43938e031cfa369c4d941ff86da45bc1778307110222a445d8d1d03fd0db631986870b3223020ffd16f0c5a18cc45a88c7240607fa130c26102e22f621b3c6330f922c9a1b0c361167e2c120dfc7b1037d09361268a66833701541ba408b8336022a1b0cc790dad0d6e2908ae6866712ec2b642ff88660bfa13fc27f002a034c5fb432d8afa14b2193c64506cd0a1e3758286863b0dcc5ce430b899230ea184c67718450bde20b83f309f50bc63048b7685b3181c307860b086621fc15a42d588a238dc19642798c0a1ee2134c80117c502ae1e180ab020228f210bc4df042d0946247836084970fb442b80c107c103b6076916d14750926219913280a7014c88b422d891e0bf2111cf8705c908660798fb0839f07ec13041b38a2647da0c1c1670366065c307818320060dbc28a833306a210ec0d581ce842f19346e541c796ea09a20bec22d210105665c681218242051c0a18b5482432d7c0a68c18820b05c408284b902420e040ac82f7133605f416c923482fb05c40ac82f7135a266c090817c82b305c40f391ff02b216cc2d785890b6216b44ee824d139a275421984e282b305c40f391ff038e01f41c081210972041440a881113ae092412585bf04460b5476386f512961c040ac83a90f6a21c20f3c121135a32744cd417d839616cc1c084b9020a0b3c185884504a20bc20b8c3bf1181)))) (q (q (ReplayFast.packedGroup 6 0x250c00489510b5e2fc43be8d97009a2504068d19f11010136004895100fa253c4a280a503f217f449f89431b9a251c30d804b909a2202004c04d0e9600244a6807d129e1614146851d101a14ec4a085b103fa176c49f8405097e11fc02584fa814b00244a68647086601343b5807d129e161406780a50d05033e03e8098809b01f40268099928a03844a7404d9a163714004894d128a01344a1913d2312254428e8940809b00244a6862500fa253c2c28945086601344a08d9b12a220341538216809b00244a6864708661c44685862500fa253c2c289450cee1474788847512a225241a3834b1b5a14ac71a8317030e14ec29e83311b9a24fc7e9838108be41c41c585d303860264122400980fa03ac3b580d11a6a37143b887290ee61cbc700894f0c2a16144a287ad0f520024496888119660d6c25d80cf05a6131c18b8ee1129218e42a085ad0a52439c88391c706ba0132004c07d01d61dc44a78657128a220425d8009097e0424493811d12863a4c4a38b57089a0cdc8bf411d8c2a16144a28677085a072431d8941050e37344a34109801201f44a78945110203ac3b580d10ee21ca432b86150b0a18cc13b82491286072431d89411b9a251c5ab83ba801301f44a78945110212ec075876b01a237143b986e3127e0e0404581090c6609dc1248943001203fc6e790e9123624543a19152821301f44a780eb0ed6034449f808b128a220425d87a90212115c0968ec5129104264a2894f127e12dc07587731c02250c204882081d7253c30a8585128a19f4070c4bb110103464a88637128a342c38891412386131c0fc894108663c444a485ef0d7101f603e9001127d01f644084c100f902964408b2d0f4e32ca00dc0f90035007e07c8f1f003d025e2a88b728127000c337408b898e137c4a28e2f1285012e0e684ef089a0cdc0408fa3033639643728003009614ec4a289431296253c44084bb011624fc1a1917f128d022e2638da30bfa1c8c4a8870109c21e6c4a04081839a13bc44080590096020467d808b129d02060e684ef11020164025894f0102022e25d8944810322040e684c701f203ec02c8081089a0cdc025894f0116024c1a189470b161f643b987311d4e1964661409380b203ec025894f0c2a03e4440808b089a014402b893f0b221a143b9876b0e62371404983410856359c4a24093866e03e44a38ea70cb22f72045c2ef18420a4c5964081929a3e8c8df40618c663b9a01fcf65201608bc2ce9072807700742609001022100760ae90cd00a60fd400d90c317ba01845ec80bd1f5a032c05281a7162600740458b4b0102073427a8cfd007633dc42c8363062a1f740ef803f19b502060d38b7f062a1f740ef8bf3010230341d08c00811702f4263803b0fba2d2c263803b062a032c60081df17b20f445f981a7011500ee01d8be88117054404b403f844200fa030cbd9019602f40528c0117ba01845dd8b4b028e303c0e68c0d00c704745894061834e2cb43d48be906220b3c13d8f452236018415680eb174e2eec7d680d100c6038436286c30d961ab40848c0709ea13bc60684a7181d018603086bf0db62eec589811d16962f4c585808b033224644928163051101860498b63163a315c10f80608127018c5a58b0b012502d6090814f02a205245a640758caa3dc415a403d9bea0ca2012d0cd004a0734277803d009740047548bc2807b009426f81cd219a014c1fa801b007a0f4c087403d9e6605da012c02502ba032c27d84c1003e430c0ae80cb219a014c01e801f2186057406590cd00a63b1461b855f00362a34423804a80ab3b146eb8b4880970c441798cc0807b3b1461b855f015d009600690cd00a60fd427a802521c605da01dc2f900260bca00fc649237e006e86190cd00a6057416683f5019605ac02a801b003e13d401d8649219a369c7858f330d42480c1d18ec5053e15cc2bd831105e639941aa820f00e900ee5ec803b15f2192427a80bd0196080c0ad803b181e1ddc0b590cd072200f4730804b0169056e3078284816b18843248611016a0dc410e83fb02b6093c5f9415b92a22474267891e816b0e443108649054642248be85330306449a025c621047606540c882a31cca48a4235859e807b188405e90cd053e0a74194803d0d120c34129815a807b15cc11f403b9faa080a00fc01b00aa057406580bd219a014c1fa82cd218621b401d817721c621b40b584fb076e1264057801e80770e8c8c984fb211600f200dc0552186014c1668649219a0fd472c801b0c4a073405a84ef006e078424a85170a2205dc1f583ef2471006e02982cd0c92396431284ef039a0154861815d019605ac05e90cd07ea00ec1bb87d7071a48a4221801b0096064a0bbc31105e609a202ad0c300a60b340ae80cb219a0fd402a810f1b2a424c0bb81cd006e073416f8649035218941418e59062a01dc8188539041a168c1a2417780a60b3402a849d02ba032c0bb810f05ba192473084fa82ef014c166815d0196015486180bd006e13d408782db1e160b7432487390c4a061416a8e59062a05dc00c83fb03b905de78e81dc80ab043c8618053059a43341fa805502ee130439b407580ea09345ea417785f22fa20b5c003076e17ca04fc1d32142074c0099139214e030c0ae80fb24821e44170809f056e181430583b8813f0a4c2b480691ac2) (q (ReplayFast.packedGroup 6 0x82148c00d0c250a260068c66850f003417c4285801a2cca141c00d114d097e00689fc84af00342e84253801a309a127c00d223509360069246849700341744249801a39da122c00d1cd109060068a80847f00341894235801a26c2118c00d14a508be00689da844300344e2421f801a243210ec00d11e9085e00688ea841f0034462420b801a2352104c00d1525080e0068a8883ff003448841fd801a29820fdc00d132107de00689f883df003453541eb801a2b5a0f4c00d1599079e00689f28393003455c41c5801a2a3a0e1c00d148906f60068af2827b003418841318846107c1c541138176044c36b406587ba019409e814918a904be09d8fb3023604bc0de8efb1f4e2e841ee412f825e04c409e8149189d04c6641813118b906f609d8fb3023606ee006833505f23d7c454412f998e31840978c848353123c0024195853e2c9a0afc00d02bd049e32684df1f8e46147428dd71d8a15cc2bd848f0866488c131800d06224334870807d2262083c0618790815b36f47914069801a2a5a030c4bb14f100c66fe8f5b0a09007600684dd05a2065400481a9037613c4277801d006217645bf4031803a06ec6068be920d612e40938d952126115c0349065018600c46038c01174e2d2c6a98ba306c6102c0568bdd09162fec38e84710df60ae42078bd10f4a07ec057401d801a043c0dd806108f603cc00e40619dc6018400d843316de113a0ddc12517d23b8c3c28f830bb22bf2092c2ef024906d60068a768353003453b84791892003426384dd05a2065408786e50352079c3be86af0dde485453741a989be29e20cac009001a0b44606819509ba018c7c1819997762e9c09f8b4a832b003416881950231018e0318bba832b0034079846d08e645e400e41938bb20462094c4bb025106461fd846f08c101f6006807c830b3ed4862402d849600b20c1c00d062905de7ec865b1a4a22f2088c83f117d0036260900102223aa4800800d0c56113c226818908fd05ae20c8e47232e1b820b4c50109f6104c1de80fb05ed01ee03d88b482c734cc250415b8976040c74c89ca82b30f8c23f414186320d240488b86827349145fb4135a19a014c2af407d82be01f2096c12d026a326a096c14f027a30aa090c48f0045047653a8a270ea2297a08bc70b0a7639fc24640338b0a00ca084cf3700ae1d8a07cc14102b20f3c5b040eb84ee0a52062d1ed0a0d02fe0f781f680d7412c7ae80111dda01aa059c46908b5025e49b80911469022e64d8f5d1671021e4ee80870116273c26589d0811736b44ea80871e22273426789d0810f36b44ea91cf1e821a5c6e089d713b218fc4e68e67139d0206040847f04ee020404385f30a8a259443a81d9052e123c8558367087a140408284e50b8a0c7404540879f9e021a045d0ad0301021e13b82971aba022c17390e905d6021c0eb80c502360a7c57d8880811709dc14b8d5d01163c84040863301d63b440ec90b304be02cc0b480bf0a2e0fbc1538453039a025a075c08108fe09dc6ae80eb0c66384423380fd053e3c8424b825d012d03ae13b8d5d010218cc07587c901f210f428040f989ca171406d860b1c220b8c14e80771b2a126c11e86a881d711fc040c293084e109404040cf8832139204bc461012d02660e68dd4812f02945f4408b83760a42043c1b51ec9020616182c500b9015678881f8809b231c65b80f921862f64463804d195e2282026c247118e01343198317057a42cc183828f1102354c41f80bd058e015490d88c1118a22dc11d90050a36028446184db0c2a3efa03ec31317d1015607c85d32186354c05e8d7a809b2e8402681d7062e03e48618d5321da20fc06180cb017a05ac4608241200a15e42e9807b116e22d450c83c51ac607341e6404d914232bc463404b84760894450404986be2bea01fc1390731002644080cf007e012c004894b128a013431280491286469c4a087d31292021c2da86d0809301343238433019e012c004894b1c4601243118ba90a76251c178833722fe48844a7404d807e1a3c0258009129625144a68637009a131c26781f912823f2c20c80551e22253c0c68947129218542cb8dcd0b6a24fc8ea87731c02391c020853b2186149c0799154809b00fc4a680cf0012252c4a2807d12863dec026407d807e253431b80cf128a01f44a786151dfe03fc1ad894f110200fc4a284791e8a2cb460e891a80ab00244a58fcb129e033c01f89450c363b4c8f987730ee2250c7008729086607cc26e8f11129a12144a4403f92a200244a5803f009b3f2c4a7403f809a131c01f89410012252c4a28fc71286015449f8e2f246e253404b894680ab00244a585c30096214c74780812185013601f89410012252c4a2909b129a18547e389431d8a13248ce8949127e0d242cd84bf0ffe33ba01fc04b0012252c28e8117083213847e08dbf219a014c02a803f186d012e004894b128a122424d8fcb091e127424f894f1286253431d86150096254404c804d127e022c2c8919d1d8a082c4a089490a7608c429f8946809700244a58fcb129e12744a68615091e250c025894481c309740e840a58e862202026c0091296170c4a28e8f1fde097412b81bd122a246c2018593038a25042df830880130024006894f128a03844a78009128a123c24e8943004625347bd89508013251403e894f014a) (ReplayFast.packedGroup 6 0x2b60568a9082af02b40478a90820729cc0e2810309762302081c8c10206041e0048a73099a02b4548810714cd040e0e28303060200245398103015a055c5488a05135a193c40187a714fa10ac88e415798a60712056c0ad14e6071400488c106662a3408184bb09a642bc6de86b11bee206a056c00914e6230408181c50976134c05641378122054c09b8b96818f348c0bd8e7f03720d0c2d0822b089a10dc1bd818b1d220f1c0638454829707343c2412181a6036c1588b6f13dd001e00380b0820344a488c84e481db1954280812108fd0326602845d174902ae081810101da0a4419780ab146e084451140a59c22004a045c61d1ed217d431e883f120500fe57e9033007d017666d8b9b0296312a026c14902a22d8a01bc4f501f6013401b90cd00a60fd42478b7f01b100de026803709de48f404f404d893a00dc27a80fb00a60b34182804d1a8a043c031404d891e036201bc17300fa00dc0db80fb059a0a3c68c8b67215613bc27a84f902ae0574061848f17b22fa45bf80a5113205c425681e502d231640454037891e05cc01b8299054213d427c8d5321da01f40ba80c305b614c47cb806318f900de01b80c90936100201bc0370586066201bc02509de13e401b85f300ba056429184ef181d00de0b980fb059a09d427784f509f2013491f815d006e10fc7cb89ff10760a9414583fb079a089411d80af13c9013601284ef110201342568cda82e70b1c0cc416184fa2d941a94159819202f43f54141895e020209cc9070082106412c898d08fd04de0ab8006800717a400185550aa61544022849d00022b040648bb9047a40ec33840038cca000a096cd191f3a060a093c12d026d005632a8c3d0876034c00a87a708ed045e08b823e824311b423b41178f4e060a084c235134a26a477289aa81cf17cc0d985f081b322e407388a9041e231c06c88a102121bdc44c410981ce115c07488bb01b22284454820f01ce231c31f88250efa1bc43f988a50d5e365c3c087310efe077c2de81cb0f2a1e6433c842d1b4622d44e088bd0b16186c76987450f7a1d6425a8387070a22dc13982710d56277c36a83370a16143c0d2817281b3039c463863f041e115c45488bb01d20424460913d0b0a17f43be88b50d5e41844528117138222f43778ed305de12d406c811d9d2e230a08bc0e7021222ec46388c1227a1df435786f10f0216bc22b80e9041e22a40af889902c212a42ac410981ce22ec46388a90212057c08b410981ce22ec46388a90212045e68e88808213083c07388bb04aa115c07488a905de0a9c7e188bd0c36387c62688b481cf369c07388c10b86220445488a1021e22ec1ad8025240622dc3a880910b022c5c5b140e7841e220445485851b4e228490180e6820f049c26f822c810712fc090808281cf22dc3a888ba81bf18bc1a1878d0836112a068c8c3012f276400482090b0a025c0478a95014e29d204bc209052a289c1378a9524060472047c3230049016e79b8118806b077c014c5d5076900966d39137004a00a44be8029004a38143d58535006a0b1456789ed15ca0d2404890971f4e023c7ad84f10272016a047c08f040a0562047cb9319221ccc74e81f0806b00a40128535158500a60128e050f5614d401a864f0d4a073404b80d1005207a404788dc805300a40de808f120103460f3808f114100a606880291819034604886410692128c232818701be143204bc64f0d4a073401281fb1102023e25d8c0c806b009470287ab0a6a050401a89211312259c4b989370b7e0e0c26480e7069224a404787050e6a0f6c1ea830b080a0a041ab8262811f365c06840358a6a1eac70280250282025c56589e5157a28d40e08319020e068466d8c6b011e07348a38cd9096e2a7408b8cdd2462089401a810915f9045e29d8e7f051a2b2204bc02513ae14d43d58e05004a05042df80910342288c51c80970e1612dc29d8a1d022e0a3454641a18632041c5c78e9d18d505060fd81e903d6079c0de81c30706081c6f881a080b715cc51d897d13da2b0c02d831901220dac3aa8b8b17122e141ce8aaa812f271c5118097146a1f2c51c405b94762b3c4be89ed15860504572403581921eac3278fa71c9613bc7a3805b006a411412c8c0a81cf0bd430e826d01cd0426084810f1f4e073408482470a6a3d1c80e8263050604f405d888111ba22844788227115d04263278e4b03b63d1c3278e050f5609ec7998f3717ed009600487ab004614d40188025007e2bf408787ab23da193c7028109073500d6319860900b63ea401a8def056500963d580230272193c29a8031021e1c4c43f80f30c6604f401281bb17d104e63278e050f56076c13d81391e650b160e68fa6806300c47ad8004857b325c8dc8cd8812b025401742b997d204948328b7e84af031474e82ec8333060c1438be882f312fc0bc40e583e611fc06784fe803f007c8de400f802e003c0728bca827f31d4625813f1735042e1fd908b07ce46d2044cc0d00c604640618089001e40fc0858fed0332095a085c01d091e042a031c06318190ab6124839681fb127439581e0818b075c051405d86f603f402e400d801a0312058c00d016100060068000810b0034042411f801a047a014c00d0051029600680a4854f003419a42a3801a0caa14ec00d05a10a6e0068e0c852b003417d4021801a))) (q (q (ReplayFast.packedGroup 6 0x240e982fd00420b24021801521263654230819101a6042a021c2fd0042003c004802f055e06a4222818480430bf40078321000e00242808411012a008404283248043123c8144007801e0c84004800708220b24010809503261e12010c2cd01120b6c04f4007801e0c84004827b0026001c876803b059a0144079809f1dc6008409a828f0ca6172c8b085a3056e1d9400c83fa8043099c42e814310dd001e007808f00120bf42808c0f000e06447d98a5b002b0b6c7d980a4801f010c00a821504f6074c176800900be003c32a8f1109ba09fc18d810c801f017c0078021053a01dc03fc00915fa3ecc3c240778086005410a800f04f6074c17680d31e6e176403b8f5506c20844139402180be003c13d81d305da01fc814802109fd01fe02f806d824e002202fc015042a003c00990ed00a600ec079807e8087004c047800f002a0024021805f00da0c7c5f7800f011e0b3a03fc1db1689017e004827b042a095c02f801d0f25017e32a90ed0076038c15a4043811e01a4021808f00c2003a021c013011e09ec0e982ed0012298c0ba80ff1a3e0bbc340876b1b8a1b9c53c4015808600541178043002a003c004812913a1005600781d31a3e0bbc0048013107e017c0ba8129002a086c0bf87a30067136c52c40158ba601fc004800f00be04a40098175107e074c68f82ef04f60bb410d817f0f46163c00a8a7114ea1014019407f8012003c02f8129002605d441f81d31a3e0bbc263821b0f4601fc0f5405f907e003c047805f036a00241678f9d0115017e41f800f0012017c7ce81b50117134c101823102c637da02fc1b5107e0024269817f03fa080c10480a90a8207bc68192150365010e047805f13ba01a441f808f001e29e4122827b03a60bb407f8d1f05de0024009817509761a043b58dc50dce121c5318823103e2a545458a6d0ba6010c0b2801480bf074c68f800f003a023c16784c714f209ec17680ff05de0024009805f01163e7403481750b0a3a7c0ad8a4a811707dc4fb89e902e6055a02fc1d3001e007404782cf098e01fc11281eb023d009e2d785850115003e074805f039a023c13d81d305da347c009802721da13bc27890cd00a603b42d490c1021a003c090812d09c903b66ca803f85b23ba2013c1cd00120af401f847f004e13942088084804f002457e80d3021a00fc23f81cd1b2a1954071847305522f042038027035e0492013c04b035a009a074c05f039a09ec0e982ed011e004c0378f7901d2139483580ec81d3017c13d81d305da3d5406d80d300de3de40e68d9500260fdc2d485a301d213bc8668ee881d3141423b91751a7d01fe13d81d305da3d540e69093038208ac1fb820c80bf09ec0e982ed1b2a023c009822921da433402f806f0bce3ec410c816101f609f407483691171017e1148053002643b413d81d305da424c04781df04f248b4922804b034e17640698365021a017c03f41a7a2c23c740cb407f97b2331466d8b9b1672069c03f427980120ad432a80e900b908a6004879304f6074c176800900de04340698126841b15e40e08fb30026074c738822905860834818823c8457074c139822b04ad049630282bb04f1004e1828013024a076691e8292824b0c140098053219a200c04f84f1024a0704162412580a643340db82a2802704940ec81cd00250766092830503a643a40ec8e11001206740e68460833b0a7c149401383a60c140ec80131a324044004819508c104961828d1901022fa404781d303b20c5c13b880301a2049424088c7033a22f212ec49b093e097205bceef02a6129405b83591c4d00ce2d6854100650a8e05781868247048c5f6413d827a0a8a169c0f30075051666d814517350b4607d803a85470a8c5f442cf803a13920a0c1f301b102b60a080ac827304e40564003800602b20e7c5d5039d02ae2ea80aa81cb039405640e781ce02b204cc09901590ab62ea82ac859b175487042cb8baa116209ac5d5026905ae0b580ac858b1f0c056416982d202b20b6c16d0159020604080ac8127024c05640cf819e02b2070c0e10159041608280ac838f17540e342c3a35a02b2130c5d504c10ace2ea83ca808b011405641f383e602b2153c3f101590a962ea918082ff05fc056416582ca02b2150cb0f01590a6661b80ac8017002c0564295865a02b2148cb0701590a3e2ea90fa851b1fac056428b90ea02b205cc0b90159068e0d180ac85072edc0564281882602b2139cb2b0159097612e80ac83a3074405642718baa46ca137c805015909b628c80ac84b7147c0564259a39202b212ad1490159092641380ac847b463c056423b881a02b211acfc7015908b63cf80ac845742940564227a13602b2112d077015908862ea8f8a842317547a342078baa3ea2102ce47015907ee2ea824883e310740564041808202b20f5ce0b015907a66ea80ac83cf17542af41e58b8e02b20e5c5c5015907162e180ac8387170405641c18b3a02b20dec597015906ee12a80ac8373108405641b78baa15820d9c5d50aad069620c80ac8343109c056419b84b602b20c5c5eb0159061e2f980ac82eb185463141738c3218541104087845e267404341718646056613d824e82af16140ad4107899e1c8202cc0590335003e32a800e82070c7c1d840ad918202b40ab8103001229cc0e284bb020e28946678da713ad) (ReplayFast.packedGroup 6 0x19415e82e100d1019602a82bc806b13b427881cd006a011e01680e4806b043c013908f09da13c40e68bd9019a002410383210579009e5ec8027021e03340b684ed006a0c8410340358012423c27684f115fa192431280f4804f01c40128061021e001c004908f09e2101426380ff212636540328afd17b2034c0668f8700ee009c1778d1e804f22940038899004e243c47b81ff183e08e446b856f11fd009e003825f008e18dc10f8027006901de13a81c680e3043c00382e11b2a01945ec80cd00d3071c00a406589da073401681b9069a033a030c4ed067213c40a5405d827a0b8c16d802d059e089402e8287000e0704137811480bb04f416d8be880b706ec04982831115015600a807d04a60202026c05d0f0e2e3c0a68c3e802b005409e4043800e043c0e68f9d011100f600e802f821e004a016c235038a023c327802d1b4e026401784f1007a490427880d9021e00f491e8105047e057c134403d827a09d45d28d5d047e20d40e8402f81b2043c017813d0c6613b45868113047e0a6c0e8402f8a0a06840dc82551619004e5dd8009181e050c009802f04322e9a01ccfd5027900be5dd8009181e051c5a5400f808600e4007801300a643340048bbb181e050c0a3803d00aa430c36c804d09f600bc0598b5a807b010c0048bbb181e050c0a38013007a430c02ac0f316b500f60218bbb0012303c0a48147171e004c866805300720b24026828b0086003c02a81c3007a09dc021800f0c6600245dd8c0f0286051c009865316b63cb443f4055802643340298039059201340c3828b0502010c007863300122eec6078143028e0a442ae81e506522d6c079829f002e410c07583f5087205ec03c812a809b3b1414c404380122eec0098219181e050c5d340399776010c607400f9776303c02180091776303c0a38013007208640074043844e07cc0174039827a001c0c18287168500be00484ad0b1e48ba016c64f03d100ae00480b10b1e0182010c0a118ed003e09e827b1e8a05c4007801300a602f491f8f5b013601c41758183000e192415b805503a9003e00781590279003e0098009001e48fc05e815d01f601d4158802504ea2c9c5d280c91abe059c7a282370c1608fc06e81f50356148a009c2fd0012004c09d887d004204f424e8014804303dc31980b3055e411200ac0070331004e0098015027a18cc01080051dcd00862478012802b002401780130042126400380148043008416484fe802b02cc13d846f0306005417540218026123c0c6401380560084009813d1f660024016812f02360aac175823303a6028c1439203095a2f92016c13d0306001c0c785008043004c09e8213002a363401082eb005a15cc737813d030600ce16480071386360424e844d03120782010c27b0279004e01084ff00423ecc58680d904ee18cc01581851e8a194c1578b3100260bb2015c02f00110086004802f000a18cc0048185055e019200bcfed01ae098c3198017248a03cc00486d90432433401090e913fe410c12583530af615f41fe852309ca051463a402181e6057406182191fda035c92280d9005600842758062805718cc82140218012303c0268bf2802715ec2be8013014500562bd857d018a075c009c0c107f1003e05a80f8800f001c0078321062e023c0048013002a03fc16d8021005600e426980328073004c047800f0642001c00a831701fe00841678c0e80570a245f44021801222841b288c7114a230c791877f0e521e043848021116e18dc79187830d9e02440aa802b02a603bc791877d1b2e1e0438488bb0f2a0e0c05b8ff70071008630c86370cbe22dc45d87950f320b0415f80b6802b001c0078321062e023c004827b0026074c17582ef008622940108fb3067a3d6c6fe847f002a122405c81870a76231c45b805b043e23cc6ce88d280b718642ff4021811e010c463808f0086002400783211142004c003827b03a60bac1b282ef114a016c2728f230efa1abc010821f0dde485447d40219e461df4357877f0e5218dc010405b9736024445b4043800e003c190808f0012004c167804300b600ec079813f05fe148a02dc08f000e0b3c607808f000e148c0d4811880873ecc7ad8a5a804322dc461820f0c3230bc377808502f222f200ac0d10042231a005c2cd013d001e0078321011e004c0e98007098e13740e6800b002a16a420889df21de0fdc6aa804300d22f1468081cf00b6348c0b740698442348c0d9405b80120b34108805b0e7d010e021809713be0cdc6e683ab097601a438f82408087104400488a51142090c4638f230efe1ca44618043091211fc166805f826a02ba021c61902ed005618b8015010a017c2d7804280bf29e425d84b90391010e25e8042802b002400a807700be021a03bca7914da2a540348e2f14a9017e2d98f230efa1abc02181752295010e0f781b50d1a08c200ac8a51142231c791877d0d5e1e2410b821d10b6082a005c007039a00240e981c10016072c11281a507ee010c86684ef01c207c407990dd002a08040318084808707040d2804104ba11fa00ac00f00260b6c6a588310229001e009827b001e0c8400381d304e606940e581c1008207c40b4818b0272066c7b983fb04ba1f8c00280f305fe05ac00c81ec800f003c1908317011e001c4638015059a027c06882ef0043067c1074015801e)) (q (ReplayFast.packedGroup 6 0xb4c1438bd5056e065c005800d0491002e31283268013001c0c78001000e1924002800900de019c08680db022e1b5a004c00b000e0004087800901fa0f92005c00100161404819847e8017000408780050012009c863800a8003001c0028013039a000427884ed1e3e060c05d400d800a00240fd9227014e484a000c00d0002001a006c013039a001c00284ef1e3e060c09e803b050e09ec028826905d603c40464007802e001c009800d09e2014c0e68005001e018c7ae904b018600446a98ba500d6060486a85170545003e13a923d095e35747a2823e801b001c017400b89061b5a003c00b000e424c087808f04f6003416d8321001e0b2400a85e7002e06743198005095e0a3427a90cd00a60d9c14b860b03021104136913103b9005e0028198802b0034005800500a9003e087800d000a0b6c15c400d8016001c849810f001200340078053219a005400b81a520d6013200bc4fb01f6099401b8fb103462d1200ad0cd00a60b4c3fb803509f5003e00280090a020694863804f02450036003810f04f6001400682fd001e00d406981830445003e003806d001b043c164800b000e002402990cd001a0134037809d247e47140df85d3056205f4148400d84f60b4c1eb92448017001c087808f000a00240078015064220fc006805304e204d40058bd90592099c187814f02a221bc10c869c801b002417e8035024d002e087808f000e003c190800900a6433400584f901961fdc6a98c0f00ea0e4a005c10f011e001c007883f026a014c0028271002a13ec0068267006600d4128802a800f043c0478007001e0c84087808f000e003c00a82cf00c20034005400f800a002401482ad05660ccc165400d80a6001413887b100bd002e0e6806108fe00d403f4007821e023c1678d95039a0184002825b000e00340c182df0c66002c1fb8f55037a036c8bb400b800a0074849810f011e0b3c03081cd000e003416f800b0396096c6ca807f00a64334277800f05220a9c0c386530a5e1432007d0cd247a00fa006c27b000a3464172828b095e01ca003c005021e023c030801d039a0b3c00381cb04b6424c26380ff05b60c8402e80ad0082039c0de81e30211002e79b80d3001a015c11d81bd0301001e0e58d9500ce42e484185d91cd60894116823d05c60a5400c850c800b003c022800f000e043c68c800500a6433400b809f001642b40ec923d04ca0b4c02d4017803e0016007810f093a0014312800f000e3f7439586d6801f001c0108f49002e00e4142813d0026002401681cd24060094011835b006206545b1800f040202441668083049900e60038be88043001c86d80170652117c1ad8c6a802f005c0038f45027a004c74b8042802f369c1678012800f00e4003810f002e00e40038013005a00bc27882a1004100be00981cd0231005e01c8007005e07340238119008e00e4003802f039a04f48668053002e079c0db8631007a480c2e480bf00c500f601c8007005e0b3c02180218652117c5f940178072001c01784f1007a04f400b90cd008e002402480211f32040419488970e2501260048da7059a305442e40218072001c09e8efd008e00f4177800901560082023c039008b001c0874039808a00e400fc4ef0c92007a01cc0450072004c01782db248a0c1400d8be6808b011424e82fc808b011413d8305008e093c0308000808f01140e682db02310116324884f027900e601c8305007900d60599028801f000c02480088007083c01a805901b2003c003816d008a070402380650082000c1024047864205fa007c0590096035406c868f006a01a40eb80470efa365c45d8d7f117222d42168259044a0df427284b301fe003a034c059006a22840348045117622e4004804b02061df46cb90f511690196025800911420c7c02c80d50d1e00d42728065001e18fc07f8e9d0f7e04dc46d40698096002418f88990b26016406a80d90d1e00d45b688c3139222ec45c84b5010a10b403484e5116e003c07f810680d300d412d406580b2012c4728a4b1b3a236202cc8bb00b200d40f980071132012c00484d3008e1df43578d2108f2229202cc04b006a04f40a08633118618dc30a800906b6134c77f848f096a3b9a025c035005a231a01ac20f00ca036404788c700d2002426c91a30efa1abc03884b5010a00d403280d905de346413080070c923a5c21a91bf1cb2012c02c8716806b2c0c3778035114901c626c91a30efa1abc2c287890d06316c45282ef023901a645c806580ca3f54032800704c222ec004806909a616bc032820f0b0a34641778f69118501a6032808f118d019623c813c809722e431f813d050e074c00a85af0cea0bbc04788a503f222ec349849d0bfa10b43bf877d116a365c2d480df1aaa22f445b8e1d070609ac79f404780123c8c6fb8111114100d606388bc8047137c011802c80672f140c3402789da13c40e68035008e009c01a84ed158207340f04027806a04c4030810f211e009c03281d3048e012c03482a507d20f7c019404b96d606c441c8ee3009501a6217807a80cb00d42768f1f033100d60308027021e001c01a808f010a104400a90c70012091c84784f109ca226423d813315fa3b8c5f44035821e001c8638009004e091c030908f09e2073415e8ee3176a2262013d08f09e207340138009021e00d40038bd9019a) (ReplayFast.packedGroup 1 0xc00080050012001c324800b0306094c08b82c705b1002e0009093000a002402980070c92043c047827b1a323a5c25782d10036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24053 : (runProg 6 (evenMask 217) (s24053,get4 s24053 0) p24053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h10 h32 h64 h74 h78 h79 h91 h96 h106 h109 h112 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R (R (R (R Z6165 u10 10) u64 64) u74 74) u128 128)
  have u113 := (R (R (R (R Z6166 u10 10) u64 64) u74 74) u128 128)
  have u125 := (R (R (R (R Z6168 u10 10) u64 64) u74 74) u128 128)
  have good : Claims4 f s24053 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4306,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1118,(R (R Z5341 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2028,(R (R (R (R Z7162 u10 10) u64 64) u74 74) u128 128),Z2028,Z2028⟩,(R u57 Z2928 57)⟩,⟨⟨Z251,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z251,Z251⟩,⟨(R u121 Z1279 121),(R (R Z5641 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,(R (R Z7433 u64 64) u128 128),Z2237,Z2237⟩,(R Z3181 u64 64)⟩,⟨⟨Z602,(R Z4894 u78 78),Z602,Z602⟩,⟨Z1519,(R (R Z6732 u10 10) u74 74),Z1519,Z1519⟩,⟨(R (R u112 Z2504 112) u128 128),(R (R Z7851 u64 64) u128 128),(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,Z3675⟩,⟨⟨Z913,(R (R Z5034 u79 79) u109 109),Z913,Z913⟩,⟨(R u53 Z1879 53),Z6998,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2753,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4466 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1137,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1137,Z1137⟩,⟨(R u112 Z2070 112),Z7190,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z332 u79 79),(R (R (R Z4771 u32 32) u78 78) u96 96),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u91 Z1374 91),Z5662,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2282 106),Z7510,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z666,(R Z4933 u79 79),Z666,Z666⟩,⟨(R u91 Z1590 91),(R (R Z6792 u64 64) u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2611 u113 113),Z3735⟩,⟨⟨(R u4 Z982 4),(R (R Z5102 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1939,(R (R Z7038 u10 10) u74 74),Z1939,Z1939⟩,(R u117 Z2785 117),(R Z4038 u78 78)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4534,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1179,(R Z5565 u109 109),Z1179,Z1179⟩,⟨(R u106 Z2167 106),(R (R Z7271 u64 64) u128 128),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1410,Z5724,Z1410,Z1410⟩,⟨(R u112 (R u106 Z2386 106) 112),(R (R Z7696 u64 64) u128 128),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3388⟩,⟨⟨Z717,(R (R (R Z4980 u32 32) u79 79) u96 96),Z717,Z717⟩,⟨(R u106 Z1752 106),(R (R Z6888 u10 10) u74 74),(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2671,Z3803⟩,⟨⟨Z1018,(R (R Z5195 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1972,(R (R Z7072 u10 10) u74 74),Z1972,Z1972⟩,(R u117 Z2833 117),(R Z4110 u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4642 u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1230 u96 96),(R (R Z5606 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2210,Z7359,Z2210,Z2210⟩,Z3087⟩,⟨⟨(R Z514 u27 27),(R Z4857 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1485,(R Z5825 u109 109),Z1485,Z1485⟩,⟨(R u112 Z2435 112),Z7803,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3530⟩,⟨⟨(R u1 Z823 1),(R Z5003 u79 79),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1834 4),Z6929,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2718,Z3859⟩,⟨⟨Z1087,Z5257,Z1087,Z1087⟩,⟨Z2007,(R (R Z7132 u10 10) u74 74),Z2007,Z2007⟩,Z2892,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4434 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1123,(R (R Z5350 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2046,(R (R Z7167 u10 10) u74 74),Z2046,Z2046⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4743 u78 78) u79 79) u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1313 u10 10),(R (R Z5645 u32 32) u96 96),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2242,(R (R Z7452 u64 64) u128 128),Z2242,Z2242⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z625,(R Z4899 u78 78),Z625,Z625⟩,⟨Z1535,(R (R Z6739 u10 10) u74 74),Z1535,Z1535⟩,Z2576,Z3684⟩,⟨⟨Z930,(R Z5047 u79 79),Z930,Z930⟩,⟨(R u117 Z1900 117),Z7003,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2757 53),(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4482 u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1158,(R (R Z5519 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2079,Z7200,Z2079,Z2079⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1378 91),Z5679,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2304,(R (R Z7565 u64 64) u128 128),Z2304,Z2304⟩,(R Z3263 u125 125)⟩,⟨⟨Z676,(R Z4948 u79 79),Z676,Z676⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z6828 u64 64) u128 128),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R Z2635 u49 49),Z3756⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1948,(R (R Z7053 u10 10) u74 74),Z1948,Z1948⟩,(R u117 Z2789 117),(R (R (R Z4069 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4592 u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1183,(R (R Z5587 u32 32) u96 96),Z1183,Z1183⟩,⟨(R u106 Z2179 106),Z7290,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u68 Z377 68),(R Z4838 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1429 91),Z5739,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2412,Z7749,Z2412,Z2412⟩,Z3427⟩,⟨⟨Z721,(R (R (R Z4986 u32 32) u79 79) u96 96),Z721,Z721⟩,⟨Z1782,(R (R Z6899 u10 10) u74 74),Z1782,Z1782⟩,Z2697,Z3823⟩,⟨⟨(R u53 Z1036 53),Z5233,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1976,(R (R Z7078 u10 10) u74 74),Z1976,Z1976⟩,(R u117 Z2843 117),(R Z4120 u79 79)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4678,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1234 u96 96),(R (R Z5622 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2219,Z7368,Z2219,Z2219⟩,(R Z3100 u128 128)⟩,⟨⟨(R u4 Z551 4),(R Z4873 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1497 u125 125),(R Z5831 u109 109),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u112 Z2482 112),(R (R Z7814 u64 64) u128 128),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3546⟩,⟨⟨(R u65 Z843 65),(R Z5009 u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),Z6937,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2725 53),Z3868⟩,⟨⟨Z1098,Z5284,Z1098,Z1098⟩,⟨Z2011,(R (R (R (R Z7136 u10 10) u64 64) u74 74) u128 128),Z2011,Z2011⟩,Z2904,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4453 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1127,Z5388,Z1127,Z1127⟩,⟨(R u112 Z2058 112),(R (R (R (R Z7172 u10 10) u64 64) u74 74) u128 128),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R u121 (R Z2945 u113 113) 121) u125 125)⟩,⟨⟨Z301,(R (R Z4748 u78 78) u79 79),Z301,Z301⟩,⟨Z1336,(R (R Z5649 u32 32) u96 96),Z1336,Z1336⟩,⟨(R u106 Z2270 106),(R (R Z7473 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3231⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4903 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z6746 u10 10) u74 74),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2598,Z3716⟩,⟨⟨(R u91 Z954 91),(R Z5052 u79 79),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1913 117),(R (R Z7015 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2761 53),(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4502,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1165,Z5529,Z1165,Z1165⟩,⟨(R u57 Z2102 57),Z7235,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z346 4),(R Z4824 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1388 91),Z5700,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2320,Z7586,Z2320,Z2320⟩,Z3337⟩,⟨⟨Z709,(R Z4968 u79 79),Z709,Z709⟩,⟨(R u65 Z1698 65),(R (R Z6862 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2658,Z3780⟩,⟨⟨(R u68 Z1004 68),(R (R Z5125 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1959,(R (R Z7059 u10 10) u74 74),Z1959,Z1959⟩,(R u53 Z2809 53),(R Z4078 u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4610,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1209,(R (R Z5595 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u106 (R Z2186 u74 74) 106),Z7298,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z398 1),(R Z4845 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1469,(R Z5793 u109 109),Z1469,Z1469⟩,⟨Z2416,(R (R Z7765 u64 64) u128 128),Z2416,Z2416⟩,Z3471⟩,⟨⟨Z725,(R (R (R Z4990 u32 32) u79 79) u96 96),Z725,Z725⟩,⟨Z1814,Z6905,Z1814,Z1814⟩,Z2703,Z3829⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1986,(R (R (R (R Z7094 u10 10) u64 64) u74 74) u128 128),Z1986,Z1986⟩,(R u117 Z2847 117),Z4142⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4692,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1253 57),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2226,(R (R Z7394 u64 64) u128 128),Z2226,Z2226⟩,(R Z3104 u128 128)⟩,⟨⟨(R u4 Z566 4),(R (R Z4879 u78 78) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1505,Z5861,Z1505,Z1505⟩,⟨(R u112 Z2489 112),(R (R Z7832 u64 64) u128 128),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3591⟩,⟨⟨Z882,(R Z5024 u79 79),Z882,Z882⟩,⟨(R u68 Z1857 68),(R (R Z6945 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 (R Z2736 u49 49) 53),Z3876⟩,⟨⟨Z1104,(R Z5291 u109 109),Z1104,Z1104⟩,⟨Z2018,(R (R Z7143 u10 10) u74 74),Z2018,Z2018⟩,(R Z2909 u128 128),(R (R Z4262 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4461 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1131,Z5413,Z1131,Z1131⟩,⟨(R u112 Z2064 112),Z7179,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u57 Z2950 57)⟩,⟨⟨Z317,(R (R (R Z4755 u32 32) u78 78) u96 96),Z317,Z317⟩,⟨(R u91 Z1368 91),Z5654,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u112 Z2274 112),Z7486,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3235 u64 64)⟩,⟨⟨Z656,(R Z4921 u79 79),Z656,Z656⟩,⟨Z1567,Z6773,Z1567,Z1567⟩,(R Z2607 u113 113),Z3726⟩,⟨⟨(R u4 Z973 4),(R Z5056 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1931,(R (R Z7033 u64 64) u128 128),Z1931,Z1931⟩,(R u117 Z2781 117),(R (R (R Z3999 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4510,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1175,Z5555,Z1175,Z1175⟩,⟨(R u121 Z2123 121),Z7254,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1392 91),Z5707,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2357,(R (R Z7659 u64 64) u128 128),Z2357,Z2357⟩,Z3355⟩,⟨⟨Z713,(R Z4976 u79 79),Z713,Z713⟩,⟨(R Z1738 u42 42),(R (R Z6882 u64 64) u128 128),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R Z2665 u113 113),Z3789⟩,⟨⟨(R u68 Z1012 68),Z5137,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1968,(R (R Z7066 u10 10) u74 74),Z1968,Z1968⟩,(R u53 Z2819 53),(R (R Z4092 u79 79) u109 109)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4626 u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1218,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1218,Z1218⟩,⟨Z2194,Z7334,Z2194,Z2194⟩,Z3072⟩,⟨⟨(R u65 Z430 65),(R Z4850 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1473,Z5813,Z1473,Z1473⟩,⟨Z2420,(R (R Z7793 u64 64) u128 128),Z2420,Z2420⟩,Z3498⟩,⟨⟨Z759,(R Z4998 u79 79),Z759,Z759⟩,⟨(R u4 Z1825 4),Z6914,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2714,Z3837⟩,⟨⟨(R u117 Z1065 117),(R (R Z5244 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2001,(R (R (R (R Z7117 u10 10) u64 64) u74 74) u128 128),Z2001,Z2001⟩,Z2878,Z4166⟩⟩,⟨⟨⟨Z225,Z4718,Z225,Z225⟩,⟨(R u121 Z1271 121),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,(R (R Z7410 u64 64) u128 128),Z2233,Z2233⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z589 68),(R Z4889 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1509,(R (R Z6713 u10 10) u74 74),Z1509,Z1509⟩,⟨(R u112 Z2498 112),(R (R Z7842 u64 64) u128 128),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3596⟩,⟨⟨Z897,(R Z5028 u79 79),Z897,Z897⟩,⟨(R u68 Z1863 68),Z6965,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2744 117),Z3880⟩,⟨⟨Z1113,Z5312,Z1113,Z1113⟩,⟨Z2024,(R (R Z7155 u10 10) u74 74),Z2024,Z2024⟩,(R u57 Z2917 57),Z4290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4370 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1119,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1119,Z1119⟩,⟨Z2029,(R (R Z7164 u10 10) u74 74),Z2029,Z2029⟩,(R u57 (R Z2929 u49 49) 57)⟩,⟨⟨Z264,(R (R Z4739 u78 78) u79 79),Z264,Z264⟩,⟨(R u121 Z1280 121),(R (R Z5642 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,Z7444,Z2238,Z2238⟩,(R Z3182 u64 64)⟩,⟨⟨Z603,(R Z4895 u78 78),Z603,Z603⟩,⟨Z1520,(R (R Z6734 u10 10) u74 74),Z1520,Z1520⟩,⟨(R (R u112 Z2505 112) u128 128),(R (R Z7852 u64 64) u128 128),(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,Z3680⟩,⟨⟨Z914,(R (R Z5035 u79 79) u109 109),Z914,Z914⟩,⟨(R u53 Z1885 53),(R (R Z7000 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2754 53),Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4467 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1138,(R (R Z5516 u32 32) u96 96),Z1138,Z1138⟩,⟨(R u112 Z2071 112),Z7192,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z333 u79 79),(R Z4782 u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u91 Z1375 91),Z5676,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 Z2285 112),(R (R Z7511 u64 64) u128 128),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z667,(R Z4934 u79 79),Z667,Z667⟩,⟨(R u91 Z1592 91),Z6796,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2613,Z3738⟩,⟨⟨(R u4 Z984 4),(R Z5107 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1942,(R (R Z7042 u10 10) u74 74),Z1942,Z1942⟩,(R u117 Z2786 117),(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4538,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1180,Z5573,Z1180,Z1180⟩,⟨(R u106 Z2173 106),(R (R Z7282 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1422 91),(R Z5728 u109 109),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2388 112),(R (R Z7729 u64 64) u128 128),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3422⟩,⟨⟨Z718,(R (R (R Z4982 u32 32) u79 79) u96 96),Z718,Z718⟩,⟨(R u106 Z1755 106),(R (R Z6891 u10 10) u74 74),(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2677,Z3806⟩,⟨⟨Z1023,(R Z5200 u109 109),Z1023,Z1023⟩,⟨Z1973,(R (R Z7073 u10 10) u74 74),Z1973,Z1973⟩,(R u117 Z2834 117),(R Z4113 u79 79)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4646 u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1231,(R (R Z5607 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2212,Z7360,Z2212,Z2212⟩,Z3093⟩,⟨⟨(R u91 Z529 91),(R Z4858 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1487,(R Z5827 u109 109),Z1487,Z1487⟩,⟨Z2444,Z7806,Z2444,Z2444⟩,Z3531⟩,⟨⟨(R u1 Z825 1),(R (R Z5004 u79 79) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1836 4),(R (R Z6931 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2721 53),Z3860⟩,⟨⟨Z1088,Z5263,Z1088,Z1088⟩,⟨Z2008,(R (R Z7133 u10 10) u74 74),Z2008,Z2008⟩,Z2895,(R (R Z4202 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1124,(R (R Z5351 u32 32) u96 96),Z1124,Z1124⟩,⟨(R Z2052 u48 48),(R (R Z7168 u10 10) u74 74),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z279 u78 78),(R (R Z4745 u78 78) u79 79),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1315,(R (R Z5646 u32 32) u96 96),Z1315,Z1315⟩,⟨(R (R Z2264 u42 42) u48 48),Z7458,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4900 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1544,(R (R Z6742 u10 10) u74 74),Z1544,Z1544⟩,(R Z2581 u49 49),Z3686⟩,⟨⟨(R Z938 u27 27),(R Z5048 u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1903 117),Z7005,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2758 53),(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4490,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1160,(R (R Z5520 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2083,(R (R Z7201 u64 64) u128 128),Z2083,Z2083⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u4 Z340 4),(R Z4814 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1379 91),(R Z5683 u109 109),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2316,Z7567,Z2316,Z2316⟩,Z3317⟩,⟨⟨Z706,(R Z4951 u79 79),Z706,Z706⟩,⟨(R u65 Z1689 65),Z6844,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2639 u49 49),Z3763⟩,⟨⟨(R u4 Z990 4),(R (R Z5121 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1949,(R (R Z7056 u10 10) u74 74),Z1949,Z1949⟩,Z2806,(R (R (R Z4070 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4598,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1185,(R (R Z5589 u32 32) u96 96),Z1185,Z1185⟩,⟨(R u106 Z2183 106),(R (R Z7291 u64 64) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z378 68),(R Z4840 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1430 91),Z5743,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2413,Z7751,Z2413,Z2413⟩,Z3443⟩,⟨⟨Z722,(R (R (R Z4987 u32 32) u79 79) u96 96),Z722,Z722⟩,⟨Z1796,(R (R (R (R Z6900 u10 10) u64 64) u74 74) u128 128),Z1796,Z1796⟩,Z2699,Z3826⟩,⟨⟨(R u53 Z1038 53),(R (R Z5235 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1977,(R (R Z7079 u10 10) u74 74),Z1977,Z1977⟩,(R u117 Z2844 117),Z4122⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4682,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1235,(R (R Z5623 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2221,(R (R Z7369 u64 64) u128 128),Z2221,Z2221⟩,(R Z3101 u128 128)⟩,⟨⟨(R u4 Z554 4),(R Z4874 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1498 u125 125),(R Z5834 u109 109),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u112 Z2484 112),(R (R Z7816 u64 64) u128 128),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3550⟩,⟨⟨(R u65 Z845 65),(R Z5010 u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),Z6940,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2728 53),Z3873⟩,⟨⟨Z1100,(R Z5286 u109 109),Z1100,Z1100⟩,⟨Z2012,(R (R Z7137 u10 10) u74 74),Z2012,Z2012⟩,(R Z2906 u128 128),Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4454 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,(R Z5394 u109 109),Z1128,Z1128⟩,⟨Z2059,Z7173,Z2059,Z2059⟩,Z2946⟩,⟨⟨Z302,(R (R Z4749 u78 78) u79 79),Z302,Z302⟩,⟨(R Z1337 u74 74),(R (R Z5650 u32 32) u96 96),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u106 Z2271 106),(R (R Z7478 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4907 u79 79),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R (R Z6747 u10 10) u64 64) u74 74) u128 128),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2599,Z3719⟩,⟨⟨(R u91 Z958 91),(R Z5053 u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1919 u109 109),(R (R Z7021 u64 64) u128 128),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u53 Z2762 53),(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4505,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1169,Z5531,Z1169,Z1169⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z7237 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u4 Z347 4),(R Z4825 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1389 91),Z5704,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2321,(R (R Z7604 u64 64) u128 128),Z2321,Z2321⟩,Z3341⟩,⟨⟨Z710,(R Z4970 u79 79),Z710,Z710⟩,⟨(R u65 Z1700 65),(R (R Z6873 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2659,Z3784⟩,⟨⟨(R u68 Z1006 68),(R (R Z5126 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,(R (R Z7062 u10 10) u74 74),Z1963,Z1963⟩,(R u53 Z2810 53),(R Z4086 u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4614,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1211,(R (R Z5596 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u106 (R Z2187 u74 74) 106),Z7304,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z424 65),(R Z4846 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1470,(R Z5794 u109 109),Z1470,Z1470⟩,⟨Z2417,(R (R Z7768 u64 64) u128 128),Z2417,Z2417⟩,Z3486⟩,⟨⟨Z729,(R Z4991 u79 79),Z729,Z729⟩,⟨Z1815,Z6907,Z1815,Z1815⟩,Z2709,Z3830⟩,⟨⟨(R u117 Z1058 117),(R (R Z5241 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1995,(R (R (R (R Z7106 u10 10) u64 64) u74 74) u128 128),Z1995,Z1995⟩,(R u117 Z2848 117),Z4146⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4694,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2228,Z7395,Z2228,Z2228⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z577 68),(R (R Z4880 u78 78) u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1506,Z5864,Z1506,Z1506⟩,⟨(R u112 Z2491 112),Z7835,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3593⟩,⟨⟨Z885,(R Z5025 u79 79),Z885,Z885⟩,⟨(R u68 Z1859 68),Z6946,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2737 117),Z3877⟩,⟨⟨Z1105,Z5308,Z1105,Z1105⟩,⟨Z2020,(R (R (R (R Z7144 u10 10) u64 64) u74 74) u128 128),Z2020,Z2020⟩,(R Z2910 u128 128),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4462 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1132,Z5416,Z1132,Z1132⟩,⟨(R u112 Z2065 112),Z7185,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z328 u79 79),(R Z4756 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u91 Z1370 91),(R Z5655 u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R (R Z7487 u64 64) u128 128),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3237⟩,⟨⟨Z660,(R (R (R Z4924 u32 32) u79 79) u96 96),Z660,Z660⟩,⟨Z1568,Z6775,Z1568,Z1568⟩,(R Z2608 u113 113),Z3727⟩,⟨⟨(R u4 Z976 4),(R (R Z5060 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1933,(R (R Z7035 u64 64) u128 128),Z1933,Z1933⟩,(R u117 Z2782 117),(R Z4002 u78 78)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4518,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1176,(R Z5562 u109 109),Z1176,Z1176⟩,⟨(R u121 Z2125 121),Z7262,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z361 68),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1393 91),Z5720,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2358,Z7683,Z2358,Z2358⟩,Z3357⟩,⟨⟨Z714,(R Z4977 u79 79),Z714,Z714⟩,⟨(R u106 Z1743 106),(R (R Z6884 u10 10) u74 74),(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z2666,Z3791⟩,⟨⟨(R u68 Z1013 68),(R Z5168 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1969,(R (R (R (R Z7067 u10 10) u64 64) u74 74) u128 128),Z1969,Z1969⟩,(R u53 Z2820 53),(R Z4097 u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4630 u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1221,(R (R Z5603 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2196,(R (R Z7342 u64 64) u128 128),Z2196,Z2196⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z4851 u78 78) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1476,Z5814,Z1476,Z1476⟩,⟨Z2421,(R (R Z7795 u64 64) u128 128),Z2421,Z2421⟩,Z3501⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4999 u79 79),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u4 Z1828 4),(R (R Z6916 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2715,Z3839⟩,⟨⟨(R u117 Z1067 117),(R (R Z5245 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2003,(R (R Z7118 u10 10) u74 74),Z2003,Z2003⟩,(R Z2880 u64 64),Z4170⟩⟩,⟨⟨⟨Z228,Z4722,Z228,Z228⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5638 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2234,(R (R Z7422 u64 64) u128 128),Z2234,Z2234⟩,Z3158⟩,⟨⟨(R u68 Z590 68),(R Z4891 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1510,Z6716,Z1510,Z1510⟩,⟨(R (R u112 Z2501 112) u128 128),(R (R Z7845 u64 64) u128 128),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3620⟩,⟨⟨Z899,(R (R Z5031 u79 79) u109 109),Z899,Z899⟩,⟨(R u68 Z1864 68),Z6976,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2745 117),Z3881⟩,⟨⟨Z1114,(R (R Z5327 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2025,(R (R (R (R Z7157 u10 10) u64 64) u74 74) u128 128),Z2025,Z2025⟩,(R u57 Z2918 57),Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4422 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1120,(R (R Z5348 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2030,(R (R Z7165 u10 10) u74 74),Z2030,Z2030⟩,(R u121 Z2930 121)⟩,⟨⟨Z270,(R (R Z4740 u78 78) u79 79),Z270,Z270⟩,⟨Z1288,(R (R Z5643 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2239,Z7450,Z2239,Z2239⟩,Z3183⟩,⟨⟨Z609,(R Z4896 u78 78),Z609,Z609⟩,⟨Z1531,(R (R Z6736 u10 10) u74 74),Z1531,Z1531⟩,(R (R u112 Z2506 112) u128 128),Z3682⟩,⟨⟨Z916,(R Z5042 u79 79),Z916,Z916⟩,⟨(R u53 Z1888 53),Z7001,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2755 53),Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4470,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1146,(R (R Z5517 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u112 Z2073 112),Z7193,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z334,(R (R (R Z4786 u32 32) u78 78) u96 96),Z334,Z334⟩,⟨(R u91 Z1376 91),Z5677,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u112 Z2287 112),Z7520,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z668,(R Z4935 u79 79),Z668,Z668⟩,⟨Z1594,(R (R Z6805 u64 64) u128 128),Z1594,Z1594⟩,Z2623,Z3739⟩,⟨⟨(R u4 Z986 4),(R (R Z5115 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1945,(R (R Z7048 u10 10) u74 74),Z1945,Z1945⟩,(R u117 Z2787 117),(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4550,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1181,Z5582,Z1181,Z1181⟩,⟨(R u106 Z2174 106),(R (R Z7286 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1423 91),(R Z5730 u109 109),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u106 Z2391 106),(R (R Z7731 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3424⟩,⟨⟨Z719,(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),Z719,Z719⟩,⟨Z1761,(R (R Z6897 u10 10) u74 74),Z1761,Z1761⟩,Z2693,Z3808⟩,⟨⟨(R u53 Z1027 53),Z5206,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1974,(R (R Z7076 u10 10) u74 74),Z1974,Z1974⟩,(R u117 Z2835 117),(R Z4117 u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4648 u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1232 u96 96),(R (R (R Z5617 u32 32) u96 96) u109 109),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2215,(R (R Z7361 u64 64) u128 128),Z2215,Z2215⟩,Z3098⟩,⟨⟨(R u91 Z535 91),(R (R Z4868 u78 78) u109 109),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1495 u125 125),(R Z5828 u109 109),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z7807 u64 64) u128 128),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3534⟩,⟨⟨(R Z833 u49 49),(R Z5007 u79 79),(R Z833 u49 49),(R Z833 u49 49)⟩,⟨(R u4 Z1837 4),Z6934,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2723 53),Z3861⟩,⟨⟨Z1090,Z5264,Z1090,Z1090⟩,⟨Z2009,(R (R Z7134 u10 10) u74 74),Z2009,Z2009⟩,Z2898,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4446 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1125,Z5368,Z1125,Z1125⟩,⟨(R Z2055 u48 48),(R (R (R (R Z7169 u10 10) u64 64) u74 74) u128 128),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z280 u78 78),(R (R Z4746 u78 78) u79 79),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1316,(R (R Z5647 u32 32) u96 96),Z1316,Z1316⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R Z7460 u64 64) u128 128),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R Z3209 u125 125)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4901 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z6744 u10 10) u74 74),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R Z2582 u49 49),Z3691⟩,⟨⟨(R u91 Z948 91),(R Z5049 u79 79),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1907 117),Z7006,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2759 53),(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4494,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1161,Z5526,Z1161,Z1161⟩,⟨(R u57 Z2095 57),Z7220,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z341 4),(R (R Z4818 u78 78) u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1384 91),(R Z5686 u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2318,Z7576,Z2318,Z2318⟩,Z3319⟩,⟨⟨Z707,(R (R (R Z4966 u32 32) u79 79) u96 96),Z707,Z707⟩,⟨(R u65 Z1692 65),(R (R Z6847 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2647,Z3775⟩,⟨⟨(R u68 Z999 68),(R (R Z5123 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1954,(R (R Z7057 u10 10) u74 74),Z1954,Z1954⟩,(R u53 Z2807 53),(R (R (R Z4071 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4602,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1186,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1186,Z1186⟩,⟨(R u106 (R Z2184 u74 74) 106),(R (R Z7292 u64 64) u128 128),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z379 68),(R (R Z4841 u78 78) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1446 u96 96),Z5748,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2414,Z7760,Z2414,Z2414⟩,Z3456⟩,⟨⟨Z723,(R (R (R Z4988 u32 32) u79 79) u96 96),Z723,Z723⟩,⟨Z1808,Z6901,Z1808,Z1808⟩,Z2700,Z3827⟩,⟨⟨(R u53 Z1039 53),(R (R Z5236 u32 32) u96 96),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1982,(R (R Z7080 u10 10) u74 74),Z1982,Z1982⟩,(R u117 Z2845 117),Z4126⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4686,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),(R (R Z5624 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,(R (R Z7387 u64 64) u128 128),Z2222,Z2222⟩,Z3102⟩,⟨⟨(R u4 Z555 4),(R Z4875 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1499 u125 125),(R Z5836 u109 109),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u112 Z2485 112),(R (R Z7822 u64 64) u128 128),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3570⟩,⟨⟨Z864,(R Z5011 u79 79),Z864,Z864⟩,⟨(R u68 Z1853 68),Z6943,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2729 53),Z3874⟩,⟨⟨Z1101,(R Z5288 u109 109),Z1101,Z1101⟩,⟨Z2013,(R (R Z7141 u10 10) u74 74),Z2013,Z2013⟩,(R Z2907 u128 128),Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4455 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R Z5395 u109 109),Z1129,Z1129⟩,⟨(R u112 Z2061 112),Z7176,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 Z2947 57)⟩,⟨⟨Z303,(R (R Z4750 u78 78) u79 79),Z303,Z303⟩,⟨(R Z1338 u74 74),(R (R Z5651 u32 32) u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u106 Z2272 106),(R (R Z7482 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R Z3233 u64 64)⟩,⟨⟨Z654,(R (R (R Z4908 u32 32) u79 79) u96 96),Z654,Z654⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z6763 u64 64) u128 128),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2601,Z3721⟩,⟨⟨(R u91 Z961 91),(R Z5054 u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1924,(R (R Z7026 u64 64) u128 128),Z1924,Z1924⟩,(R u53 Z2763 53),(R (R (R Z3997 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4506,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1172,Z5538,Z1172,Z1172⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7250,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z2999⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1390 91),Z5705,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2348,Z7641,Z2348,Z2348⟩,Z3351⟩,⟨⟨Z711,(R (R Z4971 u79 79) u109 109),Z711,Z711⟩,⟨(R u65 Z1703 65),Z6879,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2660 u113 113),Z3786⟩,⟨⟨(R u68 Z1008 68),Z5134,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1965,(R (R Z7064 u10 10) u74 74),Z1965,Z1965⟩,(R u53 Z2817 53),(R Z4088 u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4618,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1212,(R (R Z5597 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u106 (R Z2188 u74 74) 106),(R (R Z7306 u64 64) u128 128),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z427 65),(R Z4847 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1471,(R Z5795 u109 109),Z1471,Z1471⟩,⟨Z2418,(R (R Z7781 u64 64) u128 128),Z2418,Z2418⟩,Z3488⟩,⟨⟨Z731,(R Z4993 u79 79),Z731,Z731⟩,⟨Z1816,Z6908,Z1816,Z1816⟩,Z2710,Z3833⟩,⟨⟨(R u117 Z1059 117),(R (R Z5242 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1998,(R (R Z7108 u10 10) u74 74),Z1998,Z1998⟩,Z2859,Z4154⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4702,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2230,(R (R Z7396 u64 64) u128 128),Z2230,Z2230⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z580 68),(R (R Z4881 u78 78) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1507,Z5866,Z1507,Z1507⟩,⟨(R u112 Z2493 112),(R (R Z7839 u64 64) u128 128),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3594⟩,⟨⟨Z887,(R Z5026 u79 79),Z887,Z887⟩,⟨(R u68 Z1860 68),Z6952,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2740 117),Z3878⟩,⟨⟨Z1107,Z5310,Z1107,Z1107⟩,⟨Z2021,(R (R Z7146 u10 10) u74 74),Z2021,Z2021⟩,(R Z2911 u128 128),Z4278⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4463 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1134,(R (R Z5509 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2066,Z7186,Z2066,Z2066⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z329 u79 79),(R Z4764 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u91 Z1372 91),Z5659,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R (R Z7488 u64 64) u128 128),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,Z3256⟩,⟨⟨Z661,(R Z4926 u79 79),Z661,Z661⟩,⟨Z1569,(R (R Z6778 u64 64) u128 128),Z1569,Z1569⟩,(R Z2609 u113 113),Z3729⟩,⟨⟨(R u4 Z978 4),(R Z5065 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1935,(R (R Z7036 u64 64) u128 128),Z1935,Z1935⟩,(R u117 Z2783 117),(R (R Z4018 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4522 u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1177,(R Z5563 u109 109),Z1177,Z1177⟩,⟨(R u106 Z2163 106),Z7263,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1394,Z5721,Z1394,Z1394⟩,⟨Z2368,(R (R Z7684 u64 64) u128 128),Z2368,Z2368⟩,Z3373⟩,⟨⟨Z715,(R Z4978 u79 79),Z715,Z715⟩,⟨(R u106 Z1746 106),(R (R Z6885 u10 10) u74 74),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2667,Z3792⟩,⟨⟨(R u68 Z1015 68),(R Z5169 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1970,(R (R Z7070 u10 10) u74 74),Z1970,Z1970⟩,(R u53 Z2821 53),(R Z4098 u79 79)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4634 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1224,(R (R Z5604 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2198,Z7353,Z2198,Z2198⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z436 u74 74),(R Z4855 u78 78),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1479,Z5816,Z1479,Z1479⟩,⟨(R u112 Z2432 112),(R (R Z7796 u64 64) u128 128),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3505⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z5000 u79 79),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1831 4),Z6917,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2716,Z3854⟩,⟨⟨(R u117 Z1069 117),(R (R Z5246 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2004,(R (R (R (R Z7127 u10 10) u64 64) u74 74) u128 128),Z2004,Z2004⟩,(R Z2881 u64 64),Z4174⟩⟩,⟨⟨⟨Z248,Z4726,Z248,Z248⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5639 u32 32) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2235,Z7428,Z2235,Z2235⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z592 68),(R Z4892 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1517,Z6725,Z1517,Z1517⟩,⟨(R u112 Z2502 112),(R (R Z7847 u64 64) u128 128),(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3639⟩,⟨⟨Z908,(R (R Z5032 u79 79) u109 109),Z908,Z908⟩,⟨Z1871,Z6979,Z1871,Z1871⟩,(R u117 Z2751 117),Z3882⟩,⟨⟨Z1116,Z5336,Z1116,Z1116⟩,⟨Z2026,(R (R Z7159 u10 10) u74 74),Z2026,Z2026⟩,(R u57 Z2921 57),Z4298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4426 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1122,(R (R Z5349 u32 32) u96 96),Z1122,Z1122⟩,⟨Z2033,(R (R (R (R Z7166 u10 10) u64 64) u74 74) u128 128),Z2033,Z2033⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z275 u78 78),(R (R Z4742 u78 78) u79 79),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1290,(R (R Z5644 u32 32) u96 96),Z1290,Z1290⟩,⟨Z2240,Z7451,Z2240,Z2240⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z615,(R Z4898 u78 78),Z615,Z615⟩,⟨Z1533,(R (R Z6738 u10 10) u74 74),Z1533,Z1533⟩,Z2560,Z3683⟩,⟨⟨Z917,(R Z5044 u79 79),Z917,Z917⟩,⟨(R u53 Z1891 53),Z7002,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2756 53),(R (R Z3974 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4478,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1153,(R (R Z5518 u32 32) u96 96),Z1153,Z1153⟩,⟨(R u112 Z2076 112),Z7199,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z335 4),(R Z4795 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1377 91),Z5678,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2299,(R (R Z7530 u64 64) u128 128),Z2299,Z2299⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z672,(R (R (R Z4939 u32 32) u79 79) u96 96),Z672,Z672⟩,⟨(R u91 Z1597 91),Z6823,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2634 u49 49),Z3741⟩,⟨⟨(R u4 Z987 4),(R (R Z5118 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1947,(R (R (R (R Z7052 u10 10) u64 64) u74 74) u128 128),Z1947,Z1947⟩,(R u117 Z2788 117),(R Z4050 u79 79)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4590 u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1182,Z5584,Z1182,Z1182⟩,⟨(R u106 Z2176 106),(R (R Z7289 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1424 91),(R Z5731 u109 109),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z7738,Z2401,Z2401⟩,Z3425⟩,⟨⟨Z720,(R (R (R Z4985 u32 32) u79 79) u96 96),Z720,Z720⟩,⟨Z1765,(R (R Z6898 u10 10) u74 74),Z1765,Z1765⟩,Z2694,Z3809⟩,⟨⟨(R u53 Z1032 53),(R (R Z5222 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1975,(R (R Z7077 u10 10) u74 74),Z1975,Z1975⟩,(R u117 Z2836 117),(R Z4118 u79 79)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4674,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1233 u96 96),(R (R Z5621 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2216,Z7367,Z2216,Z2216⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z541 u79 79),(R Z4872 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1496 u125 125),(R Z5829 u109 109),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u112 Z2481 112),Z7810,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3540⟩,⟨⟨(R u65 Z840 65),(R Z5008 u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),Z6936,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2724 53),Z3866⟩,⟨⟨Z1093,Z5266,Z1093,Z1093⟩,⟨Z2010,(R (R Z7135 u10 10) u74 74),Z2010,Z2010⟩,Z2901,(R Z4222 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4450 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1126,Z5371,Z1126,Z1126⟩,⟨(R Z2056 u48 48),(R (R (R (R Z7171 u10 10) u64 64) u74 74) u128 128),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 Z2944 121)⟩,⟨⟨Z281,(R (R Z4747 u78 78) u79 79),Z281,Z281⟩,⟨Z1325,(R (R Z5648 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u112 (R u106 Z2269 106) 112),(R (R Z7467 u64 64) u128 128),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,Z3211⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4902 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R Z1548 u96 96),(R (R Z6745 u10 10) u74 74),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R Z2585 u49 49),Z3692⟩,⟨⟨(R u91 Z952 91),(R Z5050 u79 79),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1909 117),(R (R Z7008 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2760 53),(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4498,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1163,Z5528,Z1163,Z1163⟩,⟨(R u57 Z2100 57),Z7229,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u4 Z345 4),(R Z4822 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1386 91),Z5697,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2319,(R (R Z7577 u64 64) u128 128),Z2319,Z2319⟩,Z3331⟩,⟨⟨Z708,(R Z4967 u79 79),Z708,Z708⟩,⟨(R u65 Z1694 65),Z6848,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2649,Z3778⟩,⟨⟨(R u68 Z1002 68),(R (R Z5124 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1957,(R (R Z7058 u10 10) u74 74),Z1957,Z1957⟩,(R u53 Z2808 53),(R (R (R Z4072 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4606,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1203 u32 32),(R (R Z5594 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 (R Z2185 u74 74) 106),Z7297,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z387,(R Z4843 u78 78),Z387,Z387⟩,⟨Z1447,(R Z5792 u109 109),Z1447,Z1447⟩,⟨Z2415,(R (R Z7762 u64 64) u128 128),Z2415,Z2415⟩,Z3465⟩,⟨⟨Z724,(R (R (R Z4989 u32 32) u79 79) u96 96),Z724,Z724⟩,⟨Z1813,Z6902,Z1813,Z1813⟩,Z2701,Z3828⟩,⟨⟨(R u117 Z1053 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1984,(R (R (R (R Z7081 u10 10) u64 64) u74 74) u128 128),Z1984,Z1984⟩,(R u117 Z2846 117),(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4690,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1244 57),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2224,(R (R Z7391 u64 64) u128 128),Z2224,Z2224⟩,(R Z3103 u128 128)⟩,⟨⟨(R u4 Z564 4),(R (R Z4878 u78 78) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1500,(R Z5837 u109 109),Z1500,Z1500⟩,⟨(R u112 Z2487 112),(R (R Z7831 u64 64) u128 128),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3589⟩,⟨⟨Z873,(R (R Z5021 u79 79) u109 109),Z873,Z873⟩,⟨(R u68 Z1854 68),Z6944,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2735 53),Z3875⟩,⟨⟨Z1103,(R Z5289 u109 109),Z1103,Z1103⟩,⟨Z2014,(R (R Z7142 u10 10) u74 74),Z2014,Z2014⟩,Z2908,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4458 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1130,Z5410,Z1130,Z1130⟩,⟨Z2062,Z7178,Z2062,Z2062⟩,(R u57 Z2948 57)⟩,⟨⟨Z306,(R Z4754 u78 78),Z306,Z306⟩,⟨(R Z1339 u74 74),(R (R Z5652 u32 32) u96 96),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u112 Z2273 112),(R (R Z7485 u64 64) u128 128),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3234 u64 64)⟩,⟨⟨Z655,(R (R Z4913 u79 79) u109 109),Z655,Z655⟩,⟨Z1553,Z6769,Z1553,Z1553⟩,Z2602,Z3722⟩,⟨⟨Z966,(R Z5055 u79 79),Z966,Z966⟩,⟨Z1929,Z7031,Z1929,Z1929⟩,(R u117 Z2780 117),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4507,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1174,(R Z5551 u109 109),Z1174,Z1174⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7252,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1391 91),Z5706,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2356,(R (R Z7651 u64 64) u128 128),Z2356,Z2356⟩,Z3353⟩,⟨⟨Z712,(R Z4975 u79 79),Z712,Z712⟩,⟨Z1712,(R (R Z6880 u64 64) u128 128),Z1712,Z1712⟩,(R Z2661 u113 113),Z3787⟩,⟨⟨(R u68 Z1010 68),Z5135,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1966,(R (R Z7065 u10 10) u74 74),Z1966,Z1966⟩,(R u53 Z2818 53),(R (R Z4090 u79 79) u109 109)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4620,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1215,(R (R Z5599 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2189,(R (R Z7331 u64 64) u128 128),Z2189,Z2189⟩,Z3052⟩,⟨⟨(R u65 Z428 65),(R Z4848 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1472,Z5812,Z1472,Z1472⟩,⟨Z2419,(R (R Z7786 u64 64) u128 128),Z2419,Z2419⟩,Z3495⟩,⟨⟨Z758,(R (R Z4994 u79 79) u109 109),Z758,Z758⟩,⟨Z1817,Z6910,Z1817,Z1817⟩,Z2713,Z3835⟩,⟨⟨(R u117 Z1064 117),(R (R Z5243 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2000,(R (R Z7114 u10 10) u74 74),Z2000,Z2000⟩,Z2869,(R Z4158 u109 109)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4714,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2232,(R (R Z7397 u64 64) u128 128),Z2232,Z2232⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z4882 u78 78) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1508,Z5872,Z1508,Z1508⟩,⟨(R u112 Z2495 112),(R (R Z7841 u64 64) u128 128),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3595⟩,⟨⟨Z895,(R Z5027 u79 79),Z895,Z895⟩,⟨(R u68 Z1862 68),Z6957,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2741 117),Z3879⟩,⟨⟨Z1110,Z5311,Z1110,Z1110⟩,⟨Z2023,(R (R (R (R Z7151 u10 10) u64 64) u74 74) u128 128),Z2023,Z2023⟩,(R u57 Z2914 57),(R Z4282 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4465 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1135,(R (R Z5512 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u112 Z2067 112),(R (R Z7187 u64 64) u128 128),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u57 Z2955 57)⟩,⟨⟨Z330,(R Z4766 u78 78),Z330,Z330⟩,⟨(R u91 Z1373 91),Z5661,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z7501,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,Z3257⟩,⟨⟨Z662,(R (R Z4929 u79 79) u109 109),Z662,Z662⟩,⟨Z1573,Z6787,Z1573,Z1573⟩,(R Z2610 u113 113),Z3733⟩,⟨⟨(R u4 Z980 4),(R (R Z5075 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,(R (R Z7037 u10 10) u74 74),Z1937,Z1937⟩,(R u117 Z2784 117),(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4530,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1178,(R Z5564 u109 109),Z1178,Z1178⟩,⟨(R u106 Z2164 106),(R (R Z7264 u64 64) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1409,Z5723,Z1409,Z1409⟩,⟨(R u112 (R u106 Z2385 106) 112),(R (R Z7686 u64 64) u128 128),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3385⟩,⟨⟨Z716,(R (R (R Z4979 u32 32) u79 79) u96 96),Z716,Z716⟩,⟨(R u106 Z1749 106),(R (R Z6886 u10 10) u74 74),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2668,Z3801⟩,⟨⟨(R u68 Z1016 68),(R Z5171 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1971,(R (R Z7071 u10 10) u74 74),Z1971,Z1971⟩,(R u53 Z2822 53),(R Z4102 u79 79)⟩⟩,⟨⟨⟨Z175,(R Z4638 u109 109),Z175,Z175⟩,⟨(R Z1229 u96 96),(R (R Z5605 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2207,Z7358,Z2207,Z2207⟩,(R Z3075 u64 64)⟩,⟨⟨Z493,(R Z4856 u78 78),Z493,Z493⟩,⟨Z1481,(R Z5824 u109 109),Z1481,Z1481⟩,⟨(R u112 Z2433 112),(R (R Z7802 u64 64) u128 128),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3527⟩,⟨⟨(R u1 Z814 1),(R Z5001 u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),Z6923,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2717,Z3858⟩,⟨⟨Z1076,(R Z5250 u109 109),Z1076,Z1076⟩,⟨Z2005,(R (R Z7128 u10 10) u74 74),Z2005,Z2005⟩,(R Z2883 u64 64),Z4178⟩⟩,⟨⟨⟨Z249,Z4730,Z249,Z249⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5640 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2236,Z7431,Z2236,Z2236⟩,(R Z3180 u64 64)⟩,⟨⟨Z599,(R Z4893 u78 78),Z599,Z599⟩,⟨Z1518,(R (R Z6730 u64 64) u128 128),Z1518,Z1518⟩,⟨(R (R u112 Z2503 112) u128 128),(R (R Z7850 u64 64) u128 128),(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3672⟩,⟨⟨Z911,(R (R Z5033 u79 79) u109 109),Z911,Z911⟩,⟨(R u53 Z1874 53),(R (R Z6981 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3883⟩,⟨⟨Z1117,(R (R Z5340 u32 32) u96 96),Z1117,Z1117⟩,⟨Z2027,(R (R Z7160 u10 10) u74 74),Z2027,Z2027⟩,(R u57 Z2922 57),Z4302⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24053 ok24053)
