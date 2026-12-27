import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s19543 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 119858445107246) (lf 155659) (lf 155659)) (node (lf 91277957943850287122169894) (lf 6936651388628737638412) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14698496154) (lf 3350935)) (node (node (lf 81000833945388945089052676) (lf 1135007169977679926) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1116994424628641944) (lf 6789095454835348815892) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 108203214782563847118798886) (lf 3416479)) (node (node (lf 10805780629) (lf 139651802185806) (lf 10805780629) (lf 10805780629)) (node (lf 56630687948871) (lf 846761397710192666) (lf 56630687948871) (lf 56630687948871)) (lf 16040911023) (lf 963882479369502796)) (node (node (lf 11476983971) (lf 9371909873022863589454) (lf 11476983971) (lf 11476983971)) (node (lf 130855776895174) (lf 855787289602146364) (lf 130855776895174) (lf 130855776895174)) (lf 17114710206) (lf 963883575726948380))) (node (node (node (lf 1597603) (lf 9371972905825460846638) (lf 1597603) (lf 1597603)) (node (lf 1369121227708629008) (lf 6936723446222775697420) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 53332555702301) (lf 3473749)) (node (node (lf 3288473615) (lf 125356808634426) (lf 3288473615) (lf 3288473615)) (node (lf 103366643761306) (lf 8117306064141126238228) (lf 103366643761306) (lf 103366643761306)) (lf 15638241481) (lf 113258757996572)) (node (node (lf 18143888236565) (lf 123159932829786) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490512069) (lf 8117396142730743578656) (lf 13490512069) (lf 13490512069)) (lf 679987) (lf 1008923973201428566)) (node (node (lf 127005875364007) (lf 1144037459110920276) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933972254741) (lf 972885277557784644) (lf 48933972254741) (lf 48933972254741)) (lf 3178761) (lf 1135030259721961500))) (node (node (node (lf 1368199) (lf 119858847760436) (lf 1368199) (lf 1368199)) (node (lf 11363464596172608782372) (lf 7969876222341210996748) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 53332690034767) (lf 3318163)) (node (node (lf 1812111379) (lf 1144016568389894202) (lf 1812111379) (lf 1812111379)) (node (lf 138551150198964) (lf 882786897133862932) (lf 138551150198964) (lf 138551150198964)) (lf 1958125) (lf 963869285229969460)) (node (node (lf 33537050976269) (lf 138553901154406) (lf 33537050976269) (lf 33537050976269)) (node (lf 13893198019) (lf 7010555471708161441828) (lf 13893198019) (lf 13893198019)) (lf 7986798679) (lf 139646432804892)) (node (node (lf 11879653541) (lf 9298167939321234718810) (lf 11879653541) (lf 11879653541)) (lf 14497276054) (lf 3326231) (lf 12482723884))) (node (node (node (lf 1646761) (lf 9371954894725486215220) (lf 1646761) (lf 1646761)) (node (lf 104465954168982) (lf 792711605111881742) (lf 104465954168982) (lf 104465954168982)) (lf 6510288977) (lf 3506539)) (node (node (lf 118207768879251) (lf 117661435084876) (lf 118207768879251) (lf 118207768879251)) (node (lf 140200551833775) (lf 8117414151631694954518) (lf 140200551833775) (lf 140200551833775)) (lf 1941709) (lf 14362386518)) (node (node (lf 12819062927) (lf 9298122895628379537484) (lf 12819062927) (lf 12819062927)) (node (lf 130306960629901) (lf 846773492338098224) (lf 130306960629901) (lf 130306960629901)) (lf 136904768684216) (lf 14362001436)) (node (node (lf 837765199679471754) (lf 972881979761164350) (lf 837765199679471754) (lf 837765199679471754)) (lf 136904298930329) (lf 3359023) (lf 1135024762163740716)))) (node (node (node (node (lf 1138821) (lf 136351119769646) (lf 1138821) (lf 1138821)) (node (lf 97318524477583) (lf 7010456379322219577356) (lf 97318524477583) (lf 97318524477583)) (lf 68725987057755) (lf 3457357)) (node (node (lf 112159850864772) (lf 9298140897932261146678) (lf 112159850864772) (lf 112159850864772)) (node (lf 34638576115755) (lf 8117261028144852451348) (lf 34638576115755) (lf 34638576115755)) (lf 130857454854310) (lf 3359103)) (node (node (lf 14563942553) (lf 15301640276) (lf 14563942553) (lf 14563942553)) (node (lf 127008023044291) (lf 7305766421785276301338) (lf 127008023044291) (lf 127008023044291)) (lf 16040927409) (lf 963883578881130574)) (node (node (lf 1026919682161262724) (lf 9371972923417646891086) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1071970524325265550) (lf 7969885255928744820796) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8523849849) (lf 1144027563506122780))) (node (node (node (lf 303109) (lf 9372062977818008420398) (lf 303109) (lf 303109)) (node (lf 3691421747) (lf 7231952416195958210572) (lf 3691421747) (lf 3691421747)) (lf 68725718556701) (lf 3408215)) (node (node (lf 5435957261) (lf 139650460008506) (lf 5435957261) (lf 5435957261)) (node (lf 33539064504349) (lf 7010591491709087449108) (lf 33539064504349) (lf 33539064504349)) (lf 9150634525732254580904) (lf 126452897726492)) (node (node (lf 15944730714125) (lf 138553095848026) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638012101) (lf 846764696245076000) (lf 15638012101) (lf 15638012101)) (lf 2039989) (lf 1135024762768031830)) (node (node (lf 8486322024707362447494) (lf 1144050653250650196) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12544200349672429617172) (lf 990899676470018116) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3293449) (lf 819750793317302316))) (node (node (node (lf 1187975) (lf 136351522422836) (lf 1187975) (lf 1187975)) (node (lf 12685090997) (lf 972854491634925580) (lf 12685090997) (lf 12685090997)) (lf 69825498701903) (lf 3391845)) (node (node (lf 1220629) (lf 9298122885732774887482) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 972858889681436692) (lf 1564735) (lf 1564735)) (lf 1958059) (lf 12214902838)) (node (node (lf 85837127663781805736280084) (lf 139654889193596) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14698504331) (lf 846766896207855652) (lf 14698504331) (lf 14698504331)) (lf 8121147497) (lf 12080021532)) (node (node (lf 15637881001) (lf 9371981942711529554020) (lf 15637881001) (lf 15637881001)) (lf 1777753) (lf 3178785) (lf 13825065004))) (node (node (node (lf 1812062219) (lf 9297996782744185028662) (lf 1812062219) (lf 1812062219)) (node (lf 1515577) (lf 846754800640425998) (lf 1515577) (lf 1515577)) (lf 15101296856) (lf 3359091)) (node (node (lf 14429642899) (lf 126457528238156) (lf 14429642899) (lf 14429642899)) (node (lf 13624713411) (lf 6936696432321592819738) (lf 13624713411) (lf 13624713411)) (lf 8523735143) (lf 15033475168)) (node (node (lf 104464343318670) (lf 9298140910026889052236) (lf 104464343318670) (lf 104464343318670)) (node (lf 1062970472097464460) (lf 7231970454783723536440) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1007675) (lf 15435874332)) (node (node (lf 90671650296583557193433100) (lf 6936615359831718608908) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1117015867454455960) (lf 3309873) (lf 9150395804158429397038)))) (node (node (node (node (lf 1138823) (lf 9371864819434403758126) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715651750) (lf 6936696424625011425292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 51133398294557) (lf 3211601)) (node (node (lf 9961593089371192508422) (lf 9372062982216054931510) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 94905178115550791936065562) (lf 6789122476433113088020) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 66527500738601) (lf 3473791)) (node (node (lf 32437539397643) (lf 17046683732) (lf 32437539397643) (lf 32437539397643)) (node (lf 8486466154191170060422) (lf 6789140497428692369440) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15973843120) (lf 1035941172919189582)) (node (node (lf 88858040197222780681601030) (lf 1117010363385823316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 101553310987325458780586000) (lf 8117540273311982485564) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162371) (lf 138546787287068))) (node (node (node (lf 1351813) (lf 7600896326860307644468) (lf 1351813) (lf 1351813)) (node (lf 3959873587) (lf 7231970430594467725324) (lf 3959873587) (lf 3959873587)) (lf 139103053766861) (lf 3359067)) (node (node (lf 9731956877) (lf 9371864826031473524794) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860061) (lf 7231970434992514236436) (lf 68723570860061) (lf 68723570860061)) (lf 892971) (lf 1089580)) (node (node (lf 51129237069837) (lf 136354475212896) (lf 51129237069837) (lf 51129237069837)) (node (lf 6107537483) (lf 882793493264105504) (lf 6107537483) (lf 6107537483)) (lf 138555109966004) (lf 1144039658604183652)) (node (node (lf 3825541159) (lf 8486511197877514797142) (lf 3825541159) (lf 3825541159)) (node (lf 48934106488855) (lf 1044956066809102428) (lf 48934106488855) (lf 48934106488855)) (lf 3244303) (lf 12080021548))) (node (node (node (lf 1253509) (lf 8412634130898297126964) (lf 1253509) (lf 1253509)) (node (lf 34638441930803) (lf 7305577264003856629774) (lf 34638441930803) (lf 34638441930803)) (lf 69825364418639) (lf 3359079)) (node (node (lf 83418980732527781374738436) (lf 9371927876426256826426) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823216672815) (lf 6789122477532624715798) (lf 69823216672815) (lf 69823216672815)) (lf 8389501029) (lf 927843783054671879)) (node (node (lf 10805797015) (lf 963882476215369804) (lf 10805797015) (lf 10805797015)) (node (lf 44535388872717) (lf 990882084283973668) (lf 44535388872717) (lf 44535388872717)) (lf 8121032793) (lf 1026920777309929500)) (node (node (lf 3154468899) (lf 990873288526495764) (lf 3154468899) (lf 3154468899)) (lf 66526963769429) (lf 3195173) (lf 15033172012))) (node (node (node (lf 13624254603) (lf 117659958689846) (lf 13624254603) (lf 13624254603)) (node (lf 11511308765289750265880) (lf 882783597659455502) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 827491) (lf 3506547)) (node (node (lf 2214797335) (lf 13825114190) (lf 2214797335) (lf 2214797335)) (node (lf 55531042086981) (lf 6936723453919357091866) (lf 55531042086981) (lf 55531042086981)) (lf 8523735087) (lf 16643981319)) (node (node (lf 10625756950164750401552) (lf 9371981929517390020684) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 52232238784583) (lf 7969876246530466807864) (lf 52232238784583) (lf 52232238784583)) (lf 16980353213) (lf 927853678659469340)) (node (node (lf 90673421238059478307602444) (lf 6493920523659648335884) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 104576584825608357357895706) (lf 3506485) (lf 9297978763947629002798)))) (node (node (node (node (lf 1335435) (lf 9150548926545760272430) (lf 1335435) (lf 1335435)) (node (lf 8781505959233624260750) (lf 8117288045344570212364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 53332555767885) (lf 3342673)) (node (node (lf 13892968591) (lf 12482936890) (lf 13892968591) (lf 13892968591)) (node (lf 105015911211163) (lf 8117288049742616723476) (lf 105015911211163) (lf 105015911211163)) (lf 15638257833) (lf 98964972404764)) (node (node (lf 12550627467) (lf 126458199326806) (lf 12550627467) (lf 12550627467)) (node (lf 5436416069) (lf 792721500716531744) (lf 5436416069) (lf 5436416069)) (lf 974931) (lf 117656670355540)) (node (node (lf 127005875314855) (lf 1026940568519524436) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107603027) (lf 8117450202418946539582) (lf 6107603027) (lf 6107603027)) (lf 3449251) (lf 1144031961552699420))) (node (node (node (lf 319495) (lf 112162266251316) (lf 319495) (lf 319495)) (node (lf 33538930286629) (lf 846753702068322316) (lf 33538930286629) (lf 33538930286629)) (lf 1135030266232520908) (lf 3490139)) (node (node (lf 11879456909) (lf 9150512904345811009594) (lf 11879456909) (lf 11879456909)) (node (lf 68723570745373) (lf 846758100114833428) (lf 68723570745373) (lf 68723570745373)) (lf 811083) (lf 139646903238700)) (node (node (lf 51129505521685) (lf 136354743648356) (lf 51129505521685) (lf 51129505521685)) (node (lf 13893214411) (lf 972865486751203360) (lf 13893214411) (lf 13893214411)) (lf 8121147447) (lf 100059182366748)) (node (node (lf 11342766245) (lf 9298194958719975735382) (lf 11342766245) (lf 11342766245)) (lf 103367511405016791359471638) (lf 3211543) (lf 837769590141796396))) (node (node (node (lf 1384593) (lf 1144013269855010868) (lf 1384593) (lf 1384593)) (node (lf 34638307680295) (lf 6493974567954688507918) (lf 34638307680295) (lf 34638307680295)) (lf 1843297) (lf 3309929)) (node (node (lf 98966248267908) (lf 9372062984415078187066) (lf 98966248267908) (lf 98966248267908)) (node (lf 12819325103) (lf 7010609507207108591638) (lf 12819325103) (lf 12819325103)) (lf 8389500973) (lf 13825531982)) (node (node (lf 12819112087) (lf 1135019264605585484) (lf 12819112087) (lf 12819112087)) (node (lf 100344827939109294114947084) (lf 846767994779959334) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13872496543862660726840) (lf 1144016568389681180)) (node (node (lf 12550791339) (lf 990893081346408504) (lf 12550791339) (lf 12550791339)) (lf 123709622509721) (lf 3375405) (lf 17046683692))) (node (node (node (lf 13624369291) (lf 138550679928886) (lf 13624369291) (lf 13624369291)) (node (lf 136901614297241) (lf 5903633724897170210836) (lf 136901614297241) (lf 136901614297241)) (lf 13134568226422340206660) (lf 3187075)) (node (node (lf 3825475609) (lf 125358150811726) (lf 3825475609) (lf 3825475609)) (node (lf 1026932878448541828) (lf 7231952423892539605018) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1958095) (lf 16912539772)) (node (node (lf 123156108083344) (lf 1144027563506171982) (lf 123156108083344) (lf 123156108083344)) (node (lf 52232104501263) (lf 990893079400251448) (lf 52232104501263) (lf 52232104501263)) (lf 8523735135) (lf 1117004865827602460)) (node (node (lf 34637904994319) (lf 7231790286609372577804) (lf 34637904994319) (lf 34637904994319)) (lf 14765744330) (lf 3440955) (lf 112161863598126))))) (node (node (node (node (node (lf 286731) (lf 123156980039726) (lf 286731) (lf 286731)) (node (lf 91277957943849737030778894) (lf 5903651734897633214476) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1810525) (lf 3547567)) (node (node (lf 79174300680324) (lf 1144014369366638646) (lf 79174300680324) (lf 79174300680324)) (node (lf 1116994424494424216) (lf 6936669407425293664276) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 108203214782563297027211302) (lf 3441021)) (node (node (lf 12416393365) (lf 14362001492) (lf 12416393365) (lf 12416393365)) (node (lf 127007486189767) (lf 7969840201240773361690) (lf 127007486189767) (lf 127007486189767)) (lf 17114718415) (lf 981896877879017548)) (node (node (lf 55528894341157) (lf 9298140911126400680014) (lf 55528894341157) (lf 55528894341157)) (node (lf 1071970524325265550) (lf 7969876248729490063420) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2089150) (lf 981897974504865820))) (node (node (node (lf 7158066364012550996100) (lf 9298194936729743179822) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702697) (lf 6936768482219049484300) (lf 11879702697) (lf 11879702697)) (lf 68725987057693) (lf 3490133)) (node (node (lf 5435957263) (lf 126456320278586) (lf 5435957263) (lf 5435957263)) (node (lf 104466155389082) (lf 6936723450620822208532) (lf 104466155389082) (lf 104466155389082)) (lf 15638241449) (lf 9060384796)) (node (node (lf 18143888236557) (lf 125358956118106) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564270279) (lf 828750298675085344) (lf 14564270279) (lf 14564270279)) (lf 13651140118577370775602) (lf 1026938371710943318)) (node (node (lf 6715398561535624495238) (lf 1144039658134208596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12544200349672429731908) (lf 107758448410692) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3211529) (lf 1144039658134208540))) (node (node (node (lf 1630343) (lf 123157382692916) (lf 1630343) (lf 1630343)) (node (lf 11363464596172608782356) (lf 8117450174931155845132) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 69825498701915) (lf 3342687)) (node (node (lf 10134659219) (lf 8043744288718243676218) (lf 10134659219) (lf 10134659219)) (node (lf 16912982202) (lf 7969885233938512265236) (lf 16912982202) (lf 16912982202)) (lf 1941707) (lf 1026919680013271092)) (node (node (lf 51129237020685) (lf 139653412798566) (lf 51129237020685) (lf 51129237020685)) (node (lf 14698537163) (lf 7231952429390097743908) (lf 14698537163) (lf 14698537163)) (lf 7986798647) (lf 11677319196)) (node (node (lf 15637749925) (lf 9298276025712291807322) (lf 15637749925) (lf 15637749925)) (lf 118761685827734) (lf 3375389) (lf 102260219002924))) (node (node (node (lf 7379454317793767374980) (lf 9298185932829023305780) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101167352037526) (lf 6936804512115580141582) (lf 101167352037526) (lf 101167352037526)) (lf 6510288929) (lf 3539307)) (node (node (lf 12282175639) (lf 119860458373196) (lf 12282175639) (lf 12282175639)) (node (lf 17114325175) (lf 846759199626461206) (lf 17114325175) (lf 17114325175)) (lf 15906676941) (lf 14362001415)) (node (node (lf 12819030159) (lf 9371909871923351961676) (lf 12819030159) (lf 12819030159)) (node (lf 1062970472097464516) (lf 8117414165925346115632) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1024123) (lf 14630469660)) (node (node (lf 24741897609229) (lf 104460249186366) (lf 24741897609229) (lf 24741897609229)) (lf 1117015867454570696) (lf 3408175) (lf 1117012562409111596)))) (node (node (node (node (lf 1204357) (lf 138550143057966) (lf 1204357) (lf 1204357)) (node (lf 105015240155279) (lf 693631314737446924) (lf 105015240155279) (lf 105015240155279)) (lf 53332555816989) (lf 3490125)) (node (node (lf 1171471) (lf 9371927874227233570870) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550665770) (lf 693635712783958036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 130857387475110) (lf 3383707)) (node (node (lf 14564139161) (lf 15435874388) (lf 14564139161) (lf 14564139161)) (node (lf 127008023109831) (lf 8117423161029972967450) (lf 127008023109831) (lf 127008023109831)) (lf 15973843176) (lf 981897977390645326)) (node (node (lf 1026919682362613892) (lf 9371981930616901648462) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535523156041) (lf 891816086621175868) (lf 44535523156041) (lf 44535523156041)) (lf 8523849825) (lf 119852807913500))) (node (node (node (lf 565253) (lf 9372080992216517935150) (lf 565253) (lf 565253)) (node (lf 3959857203) (lf 8117396131735627300876) (lf 3959857203) (lf 3959857203)) (lf 68725718491165) (lf 3424599)) (node (node (lf 3288604689) (lf 7600977394952135344186) (lf 3288604689) (lf 3288604689)) (node (lf 68723570860085) (lf 8117396136133673811988) (lf 68723570860085) (lf 68723570860085)) (lf 909421) (lf 139646903238684)) (node (node (lf 33537051025429) (lf 139652607492186) (lf 33537051025429) (lf 33537051025429)) (node (lf 15638143177) (lf 8117414157129253093408) (lf 15638143177) (lf 15638143177)) (lf 2072805) (lf 1144031962022789206)) (node (node (lf 8486322024707295297670) (lf 1144052852273938516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761367) (lf 972886377472131142) (lf 1761367) (lf 1761367)) (lf 3195149) (lf 837765192095219756))) (node (node (node (lf 1253511) (lf 138550545711156) (lf 1253511) (lf 1253511)) (node (lf 12416622741) (lf 990868890144440332) (lf 12416622741) (lf 12416622741)) (lf 52232909938767) (lf 3424613)) (node (node (lf 29139004497941) (lf 9371909862027747311674) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576148527) (lf 990873288190951444) (lf 34638576148527) (lf 34638576148527)) (lf 1663147) (lf 12214255623)) (node (node (lf 85837127663781805736280076) (lf 8043708269816829296716) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8043708269824413548682) (lf 7231979450987862016036) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121147481) (lf 1144013269854748700)) (node (node (lf 1400875) (lf 9372081023002843512934) (lf 1400875) (lf 1400875)) (lf 53332287348821) (lf 3244321) (lf 688172))) (node (node (node (lf 9597722763) (lf 112162400469046) (lf 9597722763) (lf 9597722763)) (node (lf 31339772813353) (lf 8117414147233648443406) (lf 31339772813353) (lf 31339772813353)) (lf 15101296800) (lf 3391859)) (node (node (lf 14429905047) (lf 136353133035596) (lf 14429905047) (lf 14429905047)) (node (lf 13624729795) (lf 7010483408616565243930) (lf 13624729795) (lf 13624729795)) (lf 7449927759) (lf 15301910628)) (node (node (lf 104464343285902) (lf 9298167931624653324364) (lf 104464343285902) (lf 104464343285902)) (node (lf 8707854107422429315212) (lf 846777890384609336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2072701) (lf 16643981340)) (node (node (lf 90673421238059478307651620) (lf 639588118269378572) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1794139) (lf 3375413) (lf 9371756733043346669614)))) (node (node (node (node (lf 1204359) (lf 9150512897748741242926) (lf 1204359) (lf 1204359)) (node (lf 8781442908838841073806) (lf 7010483400919983849484) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 68725718605901) (lf 3244369)) (node (node (lf 11745239183) (lf 9372080996614564446262) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124557991190806554) (lf 6936696429023057936404) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 13282196222757233557544) (lf 3506559)) (node (node (lf 50031738724379) (lf 119861129461846) (lf 50031738724379) (lf 50031738724379)) (node (lf 8486466157489772093574) (lf 6936714450018637217824) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 15973810352) (lf 1117005966212005966)) (node (node (lf 127004935774371) (lf 1135024762163740756) (lf 127004935774371) (lf 127004935774371)) (node (lf 12396644407632502259728) (lf 972880879913992252) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3195139) (lf 139646433132572))) (node (node (node (lf 1613957) (lf 837768492375031860) (lf 1613957) (lf 1613957)) (node (lf 3959840803) (lf 846753701128798220) (lf 3959840803) (lf 3959840803)) (lf 139103322218701) (lf 3391835)) (node (node (lf 10805715087) (lf 927843783457488954) (lf 10805715087) (lf 10805715087)) (node (lf 33538661785629) (lf 846758099175309332) (lf 33538661785629) (lf 33538661785629)) (lf 909411) (lf 113258623778860)) (node (node (lf 51131384569883) (lf 138553498501216) (lf 51131384569883) (lf 51131384569883)) (node (lf 6107553867) (lf 882793494203629600) (lf 6107553867) (lf 6107553867)) (lf 8523817079) (lf 1144040758115811430)) (node (node (lf 7046766631) (lf 9371954913417183887446) (lf 7046766631) (lf 7046766631)) (lf 52232641372183) (lf 3260687) (lf 98961684070444))) (node (node (node (lf 1384581) (lf 9371864822732938641460) (lf 1384581) (lf 1384581)) (node (lf 34638441930791) (lf 666610816484802574) (lf 34638441930791) (lf 34638441930791)) (lf 12913153249393756520526) (lf 3408231)) (node (node (lf 810731505810817156) (lf 9150611983537613340730) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911309487) (lf 6936696430122569564182) (lf 105015911309487) (lf 105015911309487)) (lf 7315693645) (lf 963872583764852794)) (node (node (lf 10805797007) (lf 981896874993287244) (lf 10805797007) (lf 10805797007)) (node (lf 51132727140365) (lf 6936804525309719674918) (lf 51132727140365) (lf 51132727140365)) (lf 8121032761) (lf 1135007169977434140)) (node (node (lf 3959808043) (lf 846777891659677752) (lf 3959808043) (lf 3959808043)) (lf 103972048137830297584074776) (lf 3227941) (lf 15301640236))) (node (node (node (lf 10403045515) (lf 119858981978166) (lf 10403045515) (lf 10403045515)) (node (lf 101717107974297) (lf 7969876223440722624526) (lf 101717107974297) (lf 101717107974297)) (lf 843875) (lf 3252619)) (node (node (lf 3825410071) (lf 117661569302606) (lf 3825410071) (lf 3825410071)) (node (lf 918844288368394372) (lf 6936768489915630878746) (lf 918844288368394372) (lf 918844288368394372)) (lf 7449731119) (lf 16912449541)) (node (node (lf 1297089471455625232) (lf 963883575726997582) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 44535523106831) (lf 8117450199120411656248) (lf 44535523106831) (lf 44535523106831)) (lf 139104060407996) (lf 112155823800348)) (node (node (lf 1433647) (lf 6789068428839538032652) (lf 1433647) (lf 1433647)) (lf 104576584816600607743361050) (lf 3309881) (lf 102266258800686)))) (node (node (node (node (lf 1597579) (lf 9298122879135705120814) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 720652912501719052) (lf 1450033) (lf 1450033)) (lf 68725987057749) (lf 3375445)) (node (node (lf 7600842263877932630150) (lf 117660227125306) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 104466222637226) (lf 720657310548230164) (lf 104466222637226) (lf 104466222637226)) (lf 136904835915977) (lf 98965106622492)) (node (node (lf 14698111115) (lf 136353804124246) (lf 14698111115) (lf 14698111115)) (node (lf 7047028805) (lf 6936804522011184791584) (lf 7047028805) (lf 7047028805)) (lf 974899) (lf 123154228576340)) (node (node (lf 100617059360931) (lf 1135026961187029076) (lf 100617059360931) (lf 100617059360931)) (node (lf 5704933443) (lf 8560280146579838173246) (lf 5704933443) (lf 5704933443)) (lf 3482023) (lf 1008926169741606940))) (node (node (node (lf 581639) (lf 113261777895476) (lf 581639) (lf 581639)) (node (lf 33538930286613) (lf 8560136003903971360780) (lf 33538930286613) (lf 33538930286613)) (lf 138553297944780) (lf 3539291)) (node (node (lf 11879587985) (lf 9298086856935755857978) (lf 11879587985) (lf 11879587985)) (node (lf 139100906021045) (lf 8560136008302017871892) (lf 139100906021045) (lf 139100906021045)) (lf 811051) (lf 11678031918)) (node (node (lf 33537319477261) (lf 138553766936676) (lf 33537319477261) (lf 33537319477261)) (node (lf 13758980291) (lf 990879885260718112) (lf 13758980291) (lf 13758980291)) (lf 8523800679) (lf 102258474057756)) (node (node (lf 11879653543) (lf 9371981935014948159574) (lf 11879653543) (lf 11879653543)) (lf 103367511432038389123694614) (lf 3227927) (lf 12214255660))) (node (node (node (lf 1646737) (lf 9298122882434240004148) (lf 1646737) (lf 1646737)) (node (lf 34638307680279) (lf 7231844330904412749838) (lf 34638307680279) (lf 34638307680279)) (lf 6510338137) (lf 3359083)) (node (node (lf 1237015) (lf 9372080998813587701818) (lf 1237015) (lf 1237015)) (node (lf 140200551866543) (lf 7305757412386998288406) (lf 140200551866543) (lf 140200551866543)) (lf 7315497005) (lf 1089620)) (node (node (lf 12819112079) (lf 1144026463994544204) (lf 12819112079) (lf 12819112079)) (node (lf 100344827939107644646129676) (lf 8117414160427787976742) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16712016089) (lf 13690830876)) (node (node (lf 11745452171) (lf 101161714303032) (lf 11745452171) (lf 11745452171)) (lf 136903762043081) (lf 3440941) (lf 1026932871938015276))) (node (node (node (lf 1155085) (lf 139650191573046) (lf 1155085) (lf 1155085)) (node (lf 833265998702641304) (lf 6789077440436839301140) (lf 833265998702641304) (lf 833265998702641304)) (lf 13134568226422340206628) (lf 3219847)) (node (node (lf 5973155865) (lf 126457662455886) (lf 5973155865) (lf 5973155865)) (node (lf 1026932878649892996) (lf 8117396139432208695322) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1958063) (lf 17046741118)) (node (node (lf 2617548835) (lf 8043744299713359953998) (lf 2617548835) (lf 2617548835)) (node (lf 100949364644900102929465414) (lf 7231979464182001549372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523604031) (lf 1135019264605519900)) (node (node (lf 25841409253391) (lf 8117234002149041668108) (lf 25841409253391) (lf 25841409253391)) (lf 14765744282) (lf 3473723) (lf 113261375242286))))) (node (node (node (node (node (lf 286739) (lf 125356003328046) (lf 286739) (lf 286739)) (node (lf 97318524510351) (lf 6789095450437302304780) (lf 97318524510351) (lf 97318524510351)) (lf 53332555817045) (lf 3375437)) (node (node (lf 918813498284261508) (lf 9150548930943806783542) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1531963) (lf 7010456383720266088468) (lf 1531963) (lf 1531963)) (lf 128108608413863) (lf 3473789)) (node (node (lf 14563877013) (lf 14630469716) (lf 14563877013) (lf 14563877013)) (node (lf 118211393151171) (lf 8117414153830718210074) (lf 118211393151171) (lf 118211393151171)) (lf 17114718383) (lf 1144026464464650316)) (node (node (lf 88253503491431971867082756) (lf 9371927887421373104206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130855776895118) (lf 8117450201319434911804) (lf 130855776895118) (lf 130855776895118)) (lf 17114710206) (lf 1026933971449659420))) (node (node (node (lf 106501) (lf 9371981913024715604014) (lf 106501) (lf 106501)) (node (lf 11879702673) (lf 6936804511016068513804) (lf 11879702673) (lf 11879702673)) (lf 68725718556749) (lf 3539285)) (node (node (lf 2214731789) (lf 136351925076026) (lf 2214731789) (lf 2214731789)) (node (lf 1548349) (lf 6936768486617095995412) (lf 1548349) (lf 1548349)) (lf 16712016073) (lf 117656804573212)) (node (node (lf 33537319477275) (lf 126458467762266) (lf 33537319477275) (lf 33537319477275)) (node (lf 15638012103) (lf 7010609512704666730528) (lf 15638012103) (lf 15638012103)) (lf 2072825) (lf 1035945570965700694)) (node (node (lf 8486285992611741450374) (lf 1144040757645852756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12544200349672429731860) (lf 972885277960503364) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3227913) (lf 1135033558256893980))) (node (node (node (lf 79791760605869320014184452) (lf 125356405981236) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11363464594523139899412) (lf 882782499087351820) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 53332690001999) (lf 3514795)) (node (node (lf 10403094675) (lf 8412679170193105797178) (lf 10403094675) (lf 10403094675)) (node (lf 138551150198964) (lf 891794096388620308) (lf 138551150198964) (lf 138551150198964)) (lf 1941675) (lf 1144013270325116980)) (node (node (lf 51131384569877) (lf 138555109113976) (lf 51131384569877) (lf 51131384569877)) (node (lf 13893197963) (lf 7010609514903689986084) (lf 13893197963) (lf 13893197963)) (lf 7986667575) (lf 1144009971319816220)) (node (node (lf 12416589993) (lf 9372081016405773746266) (lf 12416589993) (lf 12416589993)) (lf 118761685827734) (lf 3490077) (lf 1116994970222805036))) (node (node (node (lf 1006739467) (lf 102266795671606) (lf 1006739467) (lf 1006739467)) (node (lf 855785096552431766) (lf 7010609502809062080526) (lf 855785096552431766) (lf 855785096552431766)) (lf 6510223393) (lf 3285391)) (node (node (lf 14429659287) (lf 123158993305676) (lf 14429659287) (lf 14429659287)) (node (lf 1144019321196298414) (lf 882787996645490710) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 16980484301) (lf 14362402902)) (node (node (lf 87971266216078) (lf 8265123241897275113548) (lf 87971266216078) (lf 87971266216078)) (node (lf 990904631520952460) (lf 846773493277622320) (lf 990904631520952460) (lf 990904631520952460)) (lf 1040507) (lf 15033171996)) (node (node (lf 26941055082509) (lf 990910671921840216) (lf 26941055082509) (lf 26941055082509)) (lf 1117015867454570648) (lf 3457327) (lf 1144052852273938476)))) (node (node (node (node (lf 1335429) (lf 139649654702126) (lf 1335429) (lf 1335429)) (node (lf 105015105904807) (lf 6493974566855176880140) (lf 105015105904807) (lf 105015105904807)) (lf 51133398294605) (lf 3457359)) (node (node (lf 43433863553039) (lf 9371972910223507357750) (lf 43433863553039) (lf 43433863553039)) (node (lf 94905178124558541550665754) (lf 6051252713483388846100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1908841) (lf 3408255)) (node (node (lf 1269787) (lf 16643981396) (lf 1269787) (lf 1269787)) (node (lf 7896134315035445444742) (lf 855768597904474138) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 130857723297968) (lf 1008919575154917454)) (node (node (lf 1368103) (lf 9372062995410194464846) (lf 1368103) (lf 1368103)) (node (lf 53331750412365) (lf 990895278289190972) (lf 53331750412365) (lf 53331750412365)) (lf 8523817057) (lf 123151745450012))) (node (node (node (lf 1155205) (lf 100067638165556) (lf 1155205) (lf 1155205)) (node (lf 3557187619) (lf 828739303558807564) (lf 3557187619) (lf 3557187619)) (lf 123709890977997) (lf 3473751)) (node (node (lf 5436088337) (lf 7896125300132025040954) (lf 5436088337) (lf 5436088337)) (node (lf 33539064438813) (lf 828743701605318676) (lf 33539064438813) (lf 33539064438813)) (lf 893027) (lf 139647037456412)) (node (node (lf 51129237069845) (lf 125359358771296) (lf 51129237069845) (lf 51129237069845)) (node (lf 1663051) (lf 846764697184600096) (lf 1663051) (lf 1663051)) (lf 2072757) (lf 1144034161046044762)) (node (node (lf 2751782949) (lf 9298140915524447191126) (lf 2751782949) (lf 2751782949)) (node (lf 52232775721031) (lf 118753564754000) (lf 52232775721031) (lf 52232775721031)) (lf 3244301) (lf 11677319212))) (node (node (node (lf 1646727) (lf 139650057355316) (lf 1646727) (lf 1646727)) (node (lf 846777897163456660) (lf 6936642382528994508814) (lf 846777897163456660) (lf 846777897163456660)) (lf 69825364451415) (lf 3457381)) (node (node (lf 46731190542357) (lf 8412697184591615311930) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823216705591) (lf 6936669408524805292054) (lf 69823216705591) (lf 69823216705591)) (lf 130857723052202) (lf 12483338298)) (node (node (lf 85837127663780156267462668) (lf 9150512914241415659596) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1679437) (lf 8117423166527531106340) (lf 1679437) (lf 1679437)) (lf 8121147449) (lf 12214255644)) (node (node (lf 3154485291) (lf 9372081032898448162936) (lf 3154485291) (lf 3154485291)) (lf 66526426882133) (lf 3277089) (lf 14362001452))) (node (node (node (lf 10403029131) (lf 113261912113206) (lf 10403029131) (lf 10403029131)) (node (lf 31339772813337) (lf 846754801579950094) (lf 31339772813337) (lf 31339772813337)) (lf 15101264032) (lf 3424627)) (node (node (lf 7896026202252887867526) (lf 138552156323916) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 111063963566275) (lf 8117288053041151606810) (lf 111063963566275) (lf 111063963566275)) (lf 7449927727) (lf 15436128358)) (node (node (lf 104463940632718) (lf 9371972922318135263308) (lf 104463940632718) (lf 104463940632718)) (node (lf 1062970472097415308) (lf 8117414170323392626744) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8389500989) (lf 16912449564)) (node (node (lf 90673421238059478307651596) (lf 5682263784414951669772) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 104576584825608357357961290) (lf 3424565) (lf 100067235512366)))) (node (node (node (node (lf 1597575) (lf 9298086850338686091310) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715651726) (lf 7231844329804901122060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 51133398229021) (lf 3260753)) (node (node (lf 13892722831) (lf 112162668904506) (lf 13892722831) (lf 13892722831)) (node (lf 105016045559963) (lf 7010483405318030360596) (lf 105016045559963) (lf 105016045559963)) (lf 15638257893) (lf 3539327)) (node (node (lf 12550627475) (lf 123159664394326) (lf 12550627475) (lf 12550627475)) (node (lf 1646665) (lf 6936723457217891975200) (lf 1646665) (lf 1646665)) (lf 15839592624) (lf 1135020364721520718)) (node (node (lf 100617059377319) (lf 1144031961552699476) (lf 100617059377319) (lf 100617059377319)) (node (lf 12396644407632368042000) (lf 990895278423507004) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3260675) (lf 981902372551442460))) (node (node (node (lf 122887) (lf 7896044232040197341236) (lf 122887) (lf 122887)) (node (lf 1482805) (lf 7969840193544191967244) (lf 1482805) (lf 1482805)) (lf 123160135155916) (lf 3440987)) (node (node (lf 11879456911) (lf 8043708259921224646714) (lf 11879456911) (lf 11879456911)) (node (lf 68723570810925) (lf 7969840197942238478356) (lf 68723570810925) (lf 68723570810925)) (lf 909387) (lf 117656670355500)) (node (node (lf 18143888187405) (lf 139653010145376) (lf 18143888187405) (lf 18143888187405)) (node (lf 6107521091) (lf 972865486348484640) (lf 6107521091) (lf 6107521091)) (lf 8121147495) (lf 1144050653720461432)) (node (node (lf 3825606697) (lf 9150611998930776129622) (lf 3825606697) (lf 3825606697)) (lf 103367511432038939215151174) (lf 3195157) (lf 981883680853491756))) (node (node (node (lf 1646725) (lf 7896134304032744914996) (lf 1646725) (lf 1646725)) (node (lf 34638441930775) (lf 6936651389728249266190) (lf 34638441930775) (lf 34638441930775)) (lf 12913288357932669026382) (lf 3424615)) (node (node (lf 83572884127876) (lf 9371972912422530613306) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819325111) (lf 6936723451720333836310) (lf 12819325111) (lf 12819325111)) (lf 7315693613) (lf 13691297868)) (node (node (lf 12819112091) (lf 1008918473160163404) (lf 12819112091) (lf 12819112091)) (node (lf 51132458639373) (lf 828753597209968678) (lf 51132458639373) (lf 51132458639373)) (lf 8120901689) (lf 1144014369366392860)) (node (node (lf 3154468875) (lf 855785090914435128) (lf 3154468875) (lf 3154468875)) (lf 123709622509769) (lf 3227943) (lf 16643981356))) (node (node (node (lf 11476787339) (lf 123157516910646) (lf 11476787339) (lf 11476787339)) (node (lf 136901614297269) (lf 882783598598979598) (lf 136901614297269) (lf 136901614297269)) (lf 1876069) (lf 3424633)) (node (node (lf 2214797333) (lf 119860592590926) (lf 2214797333) (lf 2214797333)) (node (lf 8412634141899923931268) (lf 6936804518712649908250) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1958119) (lf 16912523388)) (node (node (lf 15100813465) (lf 981897974504915022) (lf 15100813465) (lf 15100813465)) (node (lf 52232238784527) (lf 882806688343162936) (lf 52232238784527) (lf 52232238784527)) (lf 2089087) (lf 981896874993221660)) (node (node (lf 34637904994343) (lf 6936642381429482881036) (lf 34637904994343) (lf 34637904994343)) (lf 104576584825607806998102042) (lf 3359035) (lf 7600896323561772761134)))) (node (node (node (node (lf 1335443) (lf 9371909855430677545006) (lf 1335443) (lf 1335443)) (node (lf 26941189365801) (lf 8560009903114404757516) (lf 26941189365801) (lf 26941189365801)) (lf 53332555767837) (lf 3391829)) (node (node (lf 1140973581) (lf 119859250413626) (lf 1140973581) (lf 1140973581)) (node (lf 104466222637210) (lf 8560009907512451268628) (lf 104466222637210) (lf 104466222637210)) (lf 136904835915945) (lf 1089564)) (node (node (lf 14698373275) (lf 138552827412566) (lf 14698373275) (lf 14698373275)) (node (lf 5973352521) (lf 7010591498306157215776) (lf 5973352521) (lf 5973352521)) (lf 811091) (lf 139646903238740)) (node (node (lf 127005338427555) (lf 1144034160575987796) (lf 127005338427555) (lf 127005338427555)) (node (lf 5704933395) (lf 891820483728162884) (lf 5704933395) (lf 5704933395)) (lf 3514795) (lf 1135026961187029020))) (node (node (node (lf 1171591) (lf 12080283700) (lf 1171591) (lf 1171591)) (node (lf 31339638464533) (lf 8117423153333391573004) (lf 31339638464533) (lf 31339638464533)) (lf 138553499295948) (lf 3162463)) (node (node (lf 792721505079378060) (lf 9371873833230728282170) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12685099188) (lf 8117423157731438084116) (lf 12685099188) (lf 12685099188)) (lf 614443) (lf 12080685108)) (node (node (lf 51129505521677) (lf 139653278580836) (lf 51129505521677) (lf 51129505521677)) (node (lf 14698520779) (lf 6936723459416915230756) (lf 14698520779) (lf 14698520779)) (lf 8523800663) (lf 360476)) (node (node (lf 12416524455) (lf 9298276023513268551766) (lf 12416524455) (lf 12416524455)) (lf 119311441649815) (lf 3277079) (lf 1135007169977434156))) (node (node (node (lf 1384601) (lf 9371909858729212428340) (lf 1384601) (lf 1384601)) (node (lf 34638307581975) (lf 720654011073822734) (lf 34638307581975) (lf 34638307581975)) (lf 6510338129) (lf 3391851)) (node (node (lf 10256632912558071889926) (lf 113263388508236) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 17114325179) (lf 846759198686937110) (lf 17114325179) (lf 17114325179)) (lf 1941733) (lf 688135)) (node (node (lf 10403111055) (lf 8043744298613848326220) (lf 10403111055) (lf 10403111055)) (node (lf 121509793849485) (lf 846767995719483430) (lf 121509793849485) (lf 121509793849485)) (lf 16711884985) (lf 13825064988)) (node (node (lf 12550758563) (lf 972880880249536572) (lf 12550758563) (lf 12550758563)) (lf 136903762043033) (lf 3457325) (lf 119852807913516))) (node (node (node (lf 42334217805837) (lf 9371864823832450269238) (lf 42334217805837) (lf 42334217805837)) (node (lf 1116994424628740264) (lf 6936651393026784149524) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 13134568224772871192612) (lf 3375485)) (node (node (lf 10268893333) (lf 136353267253326) (lf 10268893333) (lf 10268893333)) (node (lf 1630279) (lf 828747000140202010) (lf 1630279) (lf 1630279)) (lf 17114718439) (lf 17046757502)) (node (node (lf 3422855203) (lf 9150548944137946316878) (lf 3422855203) (lf 3422855203)) (node (lf 100949364644899552838074382) (lf 855787288662622268) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 115457101795695841518534718) (lf 1144026463994478620)) (node (node (lf 34637770743823) (lf 666609716973174796) (lf 34637770743823) (lf 34637770743823)) (lf 120960977551514) (lf 3506491) (lf 11677630510))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 126455514972206) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015240155303) (lf 6936669403027247153164) (lf 105015240155303) (lf 105015240155303)) (lf 53332555817037) (lf 3440973)) (node (node (lf 112159649513604) (lf 9298122883533751631926) (lf 112159649513604) (lf 112159649513604)) (node (lf 34638710399027) (lf 7231817312605183361044) (lf 34638710399027) (lf 34638710399027)) (lf 130857454854342) (lf 3506557)) (node (node (lf 12416458905) (lf 15033172052) (lf 12416458905) (lf 12416458905)) (node (lf 127007486173379) (lf 846761398649716762) (lf 127007486173379) (lf 127007486173379)) (lf 16040714415) (lf 113258623828046)) (node (node (lf 1026913085091496068) (lf 9150611994532729618510) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130855776862350) (lf 882808887366418492) (lf 130855776862350) (lf 130855776862350)) (lf 17114710206) (lf 1135020364117164060))) (node (node (node (lf 172037) (lf 9298276001523035996206) (lf 172037) (lf 172037)) (node (lf 97318457376912) (lf 7010591487311040937996) (lf 97318457376912) (lf 97318457376912)) (lf 51132995575837) (lf 3359063)) (node (node (lf 3288473613) (lf 138550948364346) (lf 3288473613) (lf 3288473613)) (node (lf 33539064504365) (lf 6936804515414115024916) (lf 33539064504365) (lf 33539064504365)) (lf 16712016041) (lf 125353251864604)) (node (node (lf 51129505521691) (lf 136354072559706) (lf 51129505521691) (lf 51129505521691)) (node (lf 14564270277) (lf 7231970441589584003104) (lf 14564270277) (lf 14564270277)) (lf 2040037) (lf 1117010364258517078)) (node (node (lf 8486322021408760414342) (lf 1135043453861691476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12544200348022960848916) (lf 8560262135479863541828) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3260681) (lf 1144052852273938460))) (node (node (node (lf 1106053) (lf 126455917625396) (lf 1106053) (lf 1106053)) (node (lf 11363464596172608667668) (lf 76972122832908) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 69825498701911) (lf 3375461)) (node (node (lf 10403111059) (lf 9150548933142830039098) (lf 10403111059) (lf 10403111059)) (node (lf 16912982196) (lf 81370169344020) (lf 16912982196) (lf 16912982196)) (lf 1958091) (lf 12214255621)) (node (node (lf 51131384569869) (lf 139654620758136) (lf 51131384569869) (lf 51131384569869)) (node (lf 14698504387) (lf 7305757420083579682852) (lf 14698504387) (lf 14698504387)) (lf 2039929) (lf 819754091852234780)) (node (node (lf 15637815465) (lf 9371981940512506298464) (lf 15637815465) (lf 15637815465)) (lf 14430027926) (lf 3522845) (lf 1144016568389681196))) (node (node (node (lf 1812045835) (lf 9150422830154240180278) (lf 1812045835) (lf 1812045835)) (node (lf 104465886920854) (lf 7305757407988951777294) (lf 104465886920854) (lf 104465886920854)) (lf 123709890961569) (lf 3482023)) (node (node (lf 12282159251) (lf 125358016593996) (lf 12282159251) (lf 12282159251)) (node (lf 13356277955) (lf 6789122479731647971354) (lf 13356277955) (lf 13356277955)) (lf 1957999) (lf 14630821978)) (node (node (lf 104464343318678) (lf 9150566957436944203852) (lf 104464343318678) (lf 104464343318678)) (node (lf 1062962225558880396) (lf 7010609525898806263864) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1007707) (lf 15301640220)) (node (node (lf 33538124849165) (lf 5903597691702104670220) (lf 33538124849165) (lf 33538124849165)) (lf 1117012018962432152) (lf 3178801) (lf 98967723868206)))) (node (node (node (node (lf 1597573) (lf 9298077843139431333934) (lf 1597573) (lf 1597573)) (node (lf 7010555477762724118670) (lf 6789122472035066576908) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 68725718605909) (lf 3178833)) (node (node (lf 9961448974183116652550) (lf 9371981917422762115126) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 94905178124558541550600218) (lf 6493974571253223391252) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 66527500755045) (lf 3441023)) (node (node (lf 32437539397651) (lf 16912449620) (lf 32437539397651) (lf 32437539397651)) (node (lf 8486430125394151096454) (lf 990876586725834778) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 130857723297968) (lf 1026933973664432206)) (node (node (lf 56628540203047) (lf 981902372551442516) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523155985) (lf 103360401899580) (lf 44535523155985) (lf 44535523155985)) (lf 8389599329) (lf 136347495596060))) (node (node (node (lf 1220741) (lf 102266661453876) (lf 1220741) (lf 1220741)) (node (lf 3557187603) (lf 7010609501709550452748) (lf 3557187603) (lf 3557187603)) (lf 139103322218715) (lf 3277145)) (node (node (lf 5436219409) (lf 9150503897146556252218) (lf 5436219409) (lf 5436219409)) (node (lf 68723570860077) (lf 7010609506107596963860) (lf 68723570860077) (lf 68723570860077)) (lf 893003) (lf 98964972404780)) (node (node (lf 33537051025421) (lf 126458870415456) (lf 33537051025421) (lf 33537051025421)) (node (lf 5302231115) (lf 8560136014899087638560) (lf 5302231115) (lf 5302231115)) (lf 1876149) (lf 1144037459580928096)) (node (node (lf 3288670247) (lf 9371927891819419615318) (lf 3288670247) (lf 3288670247)) (node (lf 52232775720983) (lf 120952588042320) (lf 52232775720983) (lf 52232775720983)) (lf 3162383) (lf 1144009971319816236))) (node (node (node (lf 1187973) (lf 8043699249423435006004) (lf 1187973) (lf 1187973)) (node (lf 1499191) (lf 7231790287708884205582) (lf 1499191) (lf 1499191)) (lf 69825364451407) (lf 3506533)) (node (node (lf 46732801187861) (lf 9150566947541339553850) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216705583) (lf 7010456384819777716246) (lf 69823216705583) (lf 69823216705583)) (lf 1941613) (lf 927843783054671877)) (node (node (lf 85837127663781805736230924) (lf 9298086866831360507980) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 51132727140421) (lf 8117450188125295378468) (lf 51132727140421) (lf 51132727140421)) (lf 66528440164409) (lf 100061195714588)) (node (node (lf 3959791659) (lf 76972458491916) (lf 3959791659) (lf 3959791659)) (lf 66526963769431) (lf 3326241) (lf 14630469676))) (node (node (node (lf 11476770955) (lf 12214501430) (lf 11476770955) (lf 11476770955)) (node (lf 66524279136309) (lf 7305793436785970806798) (lf 66524279136309) (lf 66524279136309)) (lf 123709823844512) (lf 3473779)) (node (node (lf 1677910037) (lf 139651667968076) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 720660609083113498) (lf 1613893) (lf 1613893)) (lf 8523735119) (lf 16644087928)) (node (node (lf 1318945) (lf 9298194953222417596492) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 846777891324133432) (lf 1695823) (lf 1695823)) (lf 14020088513050138345532) (lf 17046683676)) (node (node (lf 90673421238057828838834188) (lf 5903624713299868942348) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 104576584825608357357961242) (lf 3473717) (lf 9150404811357684154414)))) (node (node (node (node (lf 1204363) (lf 1144009971320127534) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715618958) (lf 720652911562194956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 68725718605853) (lf 3293521)) (node (node (lf 13892706443) (lf 113262180548666) (lf 13892706443) (lf 13892706443)) (node (lf 103916399583387) (lf 7231844334202947633172) (lf 103916399583387) (lf 103916399583387)) (lf 16712016103) (lf 8925839388)) (node (node (lf 14698111123) (lf 125358687682646) (lf 14698111123) (lf 14698111123)) (node (lf 5436416071) (lf 6936768493214165762080) (lf 5436416071) (lf 5436416071)) (lf 974947) (lf 1144027563976278094)) (node (node (lf 127005338443943) (lf 1008926169741606996) (lf 127005338443943) (lf 127005338443943)) (node (lf 5839167571) (lf 7305793463174249873470) (lf 5839167571) (lf 5839167571)) (lf 3416479) (lf 1135024762163740700))) (node (node (node (lf 188423) (lf 9371783757939645825076) (lf 188423) (lf 188423)) (node (lf 29140480991253) (lf 8117414146134136815628) (lf 29140480991253) (lf 29140480991253)) (lf 138553499295962) (lf 3473755)) (node (node (lf 10805715085) (lf 8412643141396086767674) (lf 10805715085) (lf 10805715085)) (node (lf 68723570810909) (lf 8117414150532183326740) (lf 68723570810909) (lf 68723570810909)) (lf 909355) (lf 125353251864620)) (node (node (lf 33537319477269) (lf 126459138850916) (lf 33537319477269) (lf 33537319477269)) (node (lf 6107521035) (lf 87967239110688) (lf 6107521035) (lf 6107521035)) (lf 8121147479) (lf 1144052852743716988)) (node (node (lf 7046897705) (lf 9298185951520720978006) (lf 7046897705) (lf 7046897705)) (lf 103367511432038939215151126) (lf 3277077) (lf 1144013269854748716))) (node (node (node (lf 1253521) (lf 9371873829932193398836) (lf 1253521) (lf 1253521)) (node (lf 31339772698647) (lf 6936669404126758780942) (lf 31339772698647) (lf 31339772698647)) (lf 12913288357932668993614) (lf 3457383)) (node (node (lf 98966046916740) (lf 9298276008120105762874) (lf 98966046916740) (lf 98966046916740)) (node (lf 140200551866551) (lf 6936804516513626652694) (lf 140200551866551) (lf 140200551866551)) (lf 8389501005) (lf 13825515598)) (node (node (lf 10805764239) (lf 1117004865827668044) (lf 10805764239) (lf 10805764239)) (node (lf 100344827939109294114947140) (lf 7010609516003201613862) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 66527500640313) (lf 12482723868)) (node (node (lf 11745452195) (lf 990893079735795768) (lf 11745452195) (lf 11745452195)) (lf 136904298930391) (lf 3260711) (lf 16912449580))) (node (node (node (lf 11476885643) (lf 136351656640566) (lf 11476885643) (lf 11476885643)) (node (lf 136901614297257) (lf 972855591146553358) (lf 136901614297257) (lf 136901614297257)) (lf 57731139018789) (lf 3449251)) (node (node (lf 3825410069) (lf 123159127523406) (lf 3825410069) (lf 3825410069)) (node (lf 1026930679425286276) (lf 7010591495007622332442) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2089199) (lf 16912449543)) (node (node (lf 15100813457) (lf 1135020364117213262) (lf 15100813457) (lf 15100813457)) (node (lf 43435743043599) (lf 972878680890736696) (lf 43435743043599) (lf 43435743043599)) (lf 8523800639) (lf 1026932871938015260)) (node (node (lf 26941189316623) (lf 7010429357724455305228) (lf 26941189316623) (lf 26941189316623)) (lf 121510733373595) (lf 3391803) (lf 9150422825756193669166)))) (node (node (node (node (lf 1597587) (lf 9298140893534214635566) (lf 1597587) (lf 1597587)) (node (lf 1369121227842846736) (lf 6936714439023520940044) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 68725987057741) (lf 3424597)) (node (node (lf 2214731791) (lf 123157785346106) (lf 2214731791) (lf 2214731791)) (node (lf 855787295844155546) (lf 6936714443421567451156) (lf 855787295844155546) (lf 855787295844155546)) (lf 16712016101) (lf 1105948)) (node (node (lf 981886983751221386) (lf 139652339056726) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 7047094345) (lf 7231952427191074488352) (lf 7047094345) (lf 7047094345)) (lf 811059) (lf 981902375437156438)) (node (node (lf 127005875298467) (lf 1135030259721961556) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107619411) (lf 891820484667686980) (lf 6107619411) (lf 6107619411)) (lf 3383707) (lf 1144034160575987740))) (node (node (node (lf 1237127) (lf 117659824472116) (lf 1237127) (lf 1237127)) (node (lf 33538661720085) (lf 7305793435686459179020) (lf 33538661720085) (lf 33538661720085)) (lf 53332690034775) (lf 3277151)) (node (node (lf 1543675923) (lf 963872580610719802) (lf 1543675923) (lf 1543675923)) (node (lf 138551150198964) (lf 8117450179329202356244) (lf 138551150198964) (lf 138551150198964)) (lf 109412288176133264657432618) (lf 927840488210939956)) (node (node (lf 51131384602653) (lf 136354877866086) (lf 51131384602653) (lf 51131384602653)) (node (lf 13758980235) (lf 7010510435711887654948) (lf 13758980235) (lf 13758980235)) (lf 8523800631) (lf 112155286667292)) (node (node (lf 15637749927) (lf 9372062999808240975958) (lf 15637749927) (lf 15637749927)) (lf 14497276102) (lf 3293463) (lf 1144014369366392876))) (node (node (node (lf 1646745) (lf 8412697181293080428596) (lf 1646745) (lf 1646745)) (node (lf 104465954168998) (lf 7010501416418004992014) (lf 104465954168998) (lf 104465954168998)) (lf 6510338081) (lf 3457387)) (node (node (lf 10256777044238889312262) (lf 13690896460) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819292335) (lf 7969840199041750106134) (lf 12819292335) (lf 12819292335)) (lf 2072813) (lf 1106004)) (node (node (lf 12819062935) (lf 9150548943038434689100) (lf 12819062935) (lf 12819062935)) (node (lf 121509793800333) (lf 7010609521500759752752) (lf 121509793800333) (lf 121509793800333)) (lf 136904835801273) (lf 688156)) (node (node (lf 12550758539) (lf 103360737558588) (lf 12550758539) (lf 12550758539)) (lf 136904298930377) (lf 3522861) (lf 139646433132588))) (node (node (node (lf 80999653353768227677749252) (lf 9371873831031705026614) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1116994424628740248) (lf 5903651739295679725588) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 108203214782563847118798918) (lf 3391869)) (node (node (lf 14563877015) (lf 138552290541646) (lf 14563877015) (lf 14563877015)) (node (lf 47834057990211) (lf 7010609509406131847194) (lf 47834057990211) (lf 47834057990211)) (lf 16040911055) (lf 927853682350473292)) (node (node (lf 11208532131) (lf 9298122896727891165262) (lf 11208532131) (lf 11208532131)) (node (lf 113813078204559) (lf 8117423179721670639676) (lf 113813078204559) (lf 113813078204559)) (lf 2089198) (lf 113255335444508)) (node (node (lf 34637770711055) (lf 8559955859918876213260) (lf 34637770711055) (lf 34637770711055)) (lf 120960977551514) (lf 3522875) (lf 117659421818926))))))
set_option maxRecDepth 524288 in
private def p19543 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b343bd8959082225a263ac3e108d931b627c8c6386720e1213bc27700c52ef64a0830112392b165628139027a27f2562cacb026a292a529cac714a60dcc5624b3d807e010413346cd8d9a109c20a899a8d9b1e44206879c8beb13e462342db8d12191a15fc47309da150c0c78480801b011c00684fb0dea158c293802f005a00c411a86eb0d62134415a818305b60afc3668a9f143e08ac0e78b3d0d1617d414881290d392cf623886470bb211ec0f5848d0436143216dc00d167a0b6c37d4b3d846a1bd435882b50a4e1bac0c18b3d058e00c45a2857b16912cf616c800c8bbb199c2ee46ed805a00cc1b641f586662eda006c00d008f14a435e400d8dea149c023800d00a607d40d18a5f0dd62ef436486bb0dda063c0238053001a068c59e4bbd856a1ac259ec23500622cf4358438789f20e1a5a0c1d317792cf60c182c71679297e24b864c83eb149c59f81f50dd61bd426885630d761b3416782ab03a608ac14585f50d1619f42b78c6d0d3907d60fa8527009e014c1138c710dd6014c023800d034a013c11382350d62060c52f82c904ce054416383e4967f309c37d45db892e319a0fac5270dd61bd411a804f00a6089c63881f5057e00bc01680310d620ad40c18b13143e2a7c09a869c83eb013c029822709a211c411a85850df61ac415a81830d761bb427881cd0a76297c1648c6309921434246847b0c8e192c34586770ca2176c24081f503d5297e35d8053008e00340d2804f001200c416a8b41167e07dc52f809b18e713e42884c71892e13d4286458585ae1612637c39f089a0fba306c6670c1931b60168033080610ac1b686d498d731a4508812915d131a60908135140d319e27a850a98cb15a40e982cb0515318e163829a98c3192c33b85da98bf13242884be397c6148a2f0c68b0bc131760278053044d193627a84888c33199c326461589d211fa2e7c43b08d517360b986150cca17322d2c6730b4a01120b8c61902e218042e746138726184c02245a3808a168c0c24c5b8c9619dc3414207840e069262cc3e100c5172e2e58172989b041c626466b8d0219ac2914c5598aa16ea2dac67b0b692556204895492cb265c212896492ab104c207895492d724d4490844d1229106620c8c5912d610344cf4c59880a101c4ac4419938225a420c899a98af2524167880a8cdb19dc33685228b5f19e42d74c558ce6172a4bfcc5512fe26b262ac44d08a2260a629c8a7059a21e2604c2cb112518462a083b5181211fa2d5c6110cf616aa628c0eb04c5313e0848c4d8176018a625c2cd059e1fc2624c49f0a15311e252850a988b24f42c5892c8ba3186c1d245a38ba2168a309c5a50ce6184a2e9c6730ba518e629e844d073e0fbc31c86450bfa1a4c14784b70af925fe227897e9887073c157828e988313ec10a4c3f851e0fd461ec5ff0c0618ea2c0c4fd0b0118ae33b862a97d315a4089841517d130ee30185fe8caf199c32b4c398616121a61bcbd50cf930d61cf843f07d9302e2398c0a979b0c0423f44218842136c03e8bcc986707141414c3180fa0bc41ad45a78b4e01122f9c6410be530be24284a8985b038c0314c2b89c2142a614c4fb0a21197e32f84be984f13dc2bf467f885e0fe22cbc5970cfd30960ec84cc984702641c242db85b614142c346318d1618c2610c30b1765307e27c850a8b0b13dc2c243e585aa0a721f1c3e300be0f9260ec095044d306e0e3822698330b742c24c1785ba160a60ac11d0801304e0758266868b0d141a080228cb70c2c1c0448388e6120a170c2e10b01167e2cf865b097d30462b784bf0cfa1a2c32d459d8b3a18e2319c6810c65303e19f833b00452f4e5e986328cab195434746098cce1822606c433178d17de1cc840d07d9166e075826086ef11cc2fb85fb0b2e166c2f186530cbe080c2418377097d195633b865484ff09fc25f4c0b8602120a604c6570cce18b2603c4bf0c6e199c32f4c0585aa0a6a5e5cbcb0af9300e1cb83b4980303ac1e34bff87da0d64318868b0c092ff6233816a97f718c4345867c8bcb199c2f245a78cca169a5fcc2e7061d2fde05d817897e301040dd82070345020e27d80890106138403881db09990a66017852901b10836242832517e1061e0bf818683c3010c1758339061906061068299030207825fac4ff067213325f8c04117e12fce02081bd00c5034e06280d297e3069c010831097df010c192806297db00b404145d18cf617425f5c5630bea17f42cf859d0cfa18e41f884af0add2fa6148852107e516660c182b30b312f9e2b2853d072e2f965f2856f0cfa167c2fa8669051612ec2914be5895a12c4291828b17c719b433b85f897c3030c06b4599884e0bc403e847108fa192c2cc85db0c0e2efc25e835a97bf073c5eec60b097e16743304bdb872e0f2c1da4bd98a0e0e225ebc1170236008a5eac68b0be92f4e2cb868c97a303ac0b64bcf813205b25e6c38d065e0d625bdcb7b145e0d445be4bbf89b62efa5e5cbc3051d2eee23884d517752f2607583c08417059c105816487ff0cf41ff4bc789ca15ca5e2c34307f12f0e3468bc18d0217da5dfc07d03dd2ef6115828a9777060c23e460f8b5e19e43074bb98686100232ec4bf0d1a09fe340865c84fb09fc02e827c976f159c1cc840f07d92ed617383210a4e0bda344c68b0d112ece28081a10915) (ReplayFast.packedGroup 6 0x352607f83bd01d9351e07f83bd1a8b0c8c1f34c2f837e30ba6a1c2e705ed35061a183849a7f288412e8a009a7b077414d4ca1891632842434d3b820a034a69cc0b906cd34de01f803d02d934d666582a09a670cf421683fc9997132c2004c19817625a25f4c4970a1514565f484131995144e28a84c10a25199e23986668a07140c60c4d3186160efa697c19f04c5305660a811d09960a8a696c06d053d34ae19e84009a5304745dc4d2786860e02633c49518cd34960ba83d908d9348e2a883a29a4319643304d1f82ee11b268ec60b0c9d346e0e1818a9a330ca417d4d17845216a268ac1cf051505fe0bf81a286db09d41304365894e003403140e181c20f021b0c36d09860d921aec36106ba13320b8c0ad02e20e42689c4c509960da2002c0dd000a00e2688c1c70ac1343e26084c706d1343605b89689a1714040d084889a13195c330463f818a03522d9c5b30c7d341e03680849a0b16242c689329a07163c4a44d0191fa23dc2c6890099ff02641724b19889a2f2a52cc2310cdd1906050809f1631185e05680a314b1180632086168b8318042e045958642165267ec2ad0e9133ee67d82a705521cf267dc7c105661d5a67cc2b70e7933de019802d06cd33d617e83ba99e7041406c4cf18796033c1cb83a499df02dc04445b58b6a16e2676c0b1011133ae278857c99d317b41214ce1819e090a66fc2b9190d0b5e16b8cdf19c111f6269847c99cf0cc41ad4ce588e219d2671c1a104cd338616b858699bf13241514c3989fe30e266ec18308f5336e114866c8a0b12f414942e18a0a0b8266cc3eb086d335e1cc83ee88fb0bc423e4cd5866613cc1be4cd3868a1332668c3390cb5332625c83ec8c531364664461d8c3a18a2667c1130c710ede1e683b6999b0f341d14ccb89ae3222664c2b50add150e23985430cd919d62798674998f077c14f4cc58b5219f2661c4bb19313306118828c997f161c264829a993b0e5c64e4cbd80ae0fa265dc1cf051d32e628384cc996f0e5c1d14cb580de2fb25f2c33d17c932ce216846a996317140a544fd89fa15fa657c61903210ed61cb83a30c42186c30c860303220ed424682fd090d32b628084869957033c15b83a70ade188c3434ca985ce0c32653c6090c4132961cf83cd0bd1328e1958486994306fc0d14c9f856e15ba64ec3cd0769326e0ec82189933167429145e985e217a25a0c32f1681325e0e2827a992b085410b81d7034d324e1da862b0c693246257856e991f076414d4c8d891e1a0626986808bd310342f48478991710cc2354c8997f615ba643c4d90add31be233856098d30ce41c04c4d8a821a4434786570c5618541da848d0792158223fc407066211fa621c5050afd30fe0c883a30c46193a608c1d3182130d61a1867e98230ac42b78c37051d2ffe306863697d30e7c209833107d92f9621683f8979b131c2bf4b418ac6074c1588c1093730e64345c33307d917a61d182218c3e18d2022c0450bd20882340c2f1032119ee268856e8cf3074c14946778a0615fa33ac1cd0cb1165617383108b2316442ca4479866211e21bbc4f306ed196e27f865a8ce715a461f46718ace2ffa337c56317c9184623986108cd30cc45f446398ad218e2041c02d0105199e2a08bcc890311cc24046658aca26e2331c13718d1197e2b48b408c2b11cc30a42078082081a328c1c5189919262b28c6e8bef15a4621447f8ace30d223cc5670bed0a3e2b4828e832311c423c418588e611fa014c029030901fe012807e8103009404040df806e037a06ec03701b9023e01a808e812300d4048403980720642068c02701a11876340861c8c8b1a0432445a98d1616a2313c68b0ca1180e3458626800f199400345d78cca175a2d9c6650b65175633985d48b7719cc2dd45df8c06177a2e3c6030b8d188e32286228c17191430545c58c8a171232cc6670cbd192e33b86748bdb19dc2f6461f8cee187a321c6770c95180630086428c83190432c45e98c8217a22c9c67b0b25164633c85908c7b19e431e45238ce2148a330c66f0a4516a63348522897f198c25f45a18cc212fa022c5a9008916562d08044800f165400345938b26001a5e5c2cf09e2159408981d3179517fe2ff86030d2a15f2145c56905150a4e2b48292851b15a414642918ad20a422b7c5630add15f62b2857c87e3159c1f843f58ace0fd21f6c56707d90fbe2b383ee87e7159c1f9447b88e211ea23ec47108f9166626d8598990b138463946ed89c21bb25fcc0b917d9061e0218bf8830306e40c3407780ee0602106c1bf0419034e01780d2990701b45f641a38082068a0d2c0410349069e02081a6835701040d5431180860c42187c043061d0c36021830c8627010c18941a9808206a2640c43107fd021e0168086810b00b404240d7805e035a06ac02f01a9026e01e809a97c300bc5f040ed807e03b2044c02d0111036601780d8831700c40c541898062062217ac03305e90bce01982f285f300cc17c42f780660bda17dc03305f531e62b18c78976b00cc5da45918b22001a240c4e9090131fe0d08a5e98fb13540c181ea98f70b546094c798ace15944e24c7789f2125c61c4bb180860f124dcc4ed0a7615f213cc53b0a7a26e213bc27904ed2d465d88b5108ee2ea262cc4f109d2208a4b4c10902f12566191832705d91dee1ef8c588d9b)) (q (ReplayFast.packedGroup 6 0x2f1a716c11d1b1938ae22789b89c530cf408e843107f9387e2b48bc11c3d18e608984110c712f4e5e9868a80e705ac0b380730135309627d8c249c4f356c0b24e258376089a711c473066637a2710c1130ce50b8e17185829b630b7408e8db09c3f3814335450f892a143a6e1c4e11b85387619c8366940705045014e1792d2042402d83e89a2f14e468b4405880a385a70dc32705f538665ee82169c2f11044dc45e9873217a270ac22913ad372e1cb8dca876f0e5c1db4e13884a10a43be4e11892a342a707c663010d373e33e86311b5e0e64341861f0d0a18246e78de69b8b08c46e24e0d85aa3052705c11d1a65382627f84869c0f158c1cb8dcc9c0b12ec28f828a9b8b0e5c6e24e039a862e62700c0db031a099a6ffc40f19ad36662078d989bfb103c214879e9bf70bc410b4df9823a36425a0c44b1371174e19786588b5b135c2798b4080cf174c2d680669b8b15143374a59822616422ebc0410086122a01cc0390bae16f22d5c53914b116461cc8dc4872316ac1c841d5897a07541ad80250b2100ae013802b074d37362398dcc9bef0d0c1fe4df58c4617c26f9c343184537c616f8ce28127024c05e419189aa0642003c0070b7930b60b48167012630b268ecd1d1bcd37be1d186230a4537b623984eb0cb137ae0898b27187a0a3a6f4c4eb0b3d379e2068ce69bcb04341484ccd872e33326f1c507068613326f0c06d023d377e0d0825e964f044c6d74ab1964e04d45584ddd8a0e0e026edcb631b4628da6b9cd731b5d37660908afa9baf17e46eac3f3097219b26e9cafb1aae2aaa6e8c399022637246d74dcf82520e9a6e6c5410cd9372e1e683a49b9315a431a863b0cda30ec25d82929b5f10346d74dc7873210446e2c33307e50ede29b83b69b870ce41b44cdb8a72336a6e0c07d09b607b26dfc05d00ae089a6decab7146e04d45954dbb89b619626dcc1c5044d36de0a08143165536d60958ae69b670ccc1fa4db1854613242c34daf873236b24ffc137027627fa6d6c33107e5021633180849b5704dc09d89f29b5316a43234da78672308a6d2c08b02d5368e05c80889b4313046cfc4c706c50ba617482f89b3b0c9c17b4d9b85a6323a6a2c2d9191d28ae5558afb025228aa184c0430612008a651c3e71a8a328a4eccc8306d1275e4ec89d70b5136661cc83f29b2f00fc01e816a9b2b0f9c07f810b04c9364e2b383990cd5120e32b84829b230b5415149918a6614f44c84d8f89c213e419c8c6d070201ac6a183669847141c6114d8d83b20b641514d8b86721384636806b06d119a619884bf0cb230ec31b86689b1301b40434d87812a0e1a6c2c11d1a69360e10d85129b030d1c1fc4d7f86160f1a6bcc4f907092efe269847103060734159859f0bb22efa696c48f057d34565d98d0b064a0c3233fc573098619fa037c08700de34b267ec22b054e3452633c5fb0bf218642f6847b0aa609021b2c4a506c919c6198867089c7138c6334cf9846235e24aac2a719f9199e15a8cf8816302c44aa464184ea097a30bc4eb0ccd185626e8c668bcf10a466f45b5814619022d7c0af0c2d120629d8480843f14ec30a42078376081a0dcc0a1043e16bc2f3406b80d616d20bfc1b902fd35f6080863e80eb02d403a4d438642350a6adc0b11ab532a61908ca8830f0c840c34181806206026bdc507013208626bcc1cf059a0a2a6bbc135154d35d622783f09ae730f41484d7197a615f26b7c06100b613ec1134cb789f2143c5d5c4c307091e761eb83c48f3702e464143898992132c1c4478b88121e6c3c5841b0f3929de27c833909c213321abc4d70662104c1ab49c1884a32da10bc32f06ad083e10b84c9041d1e46292852d109118be154828c816f02dc64144098c5e101420584090f21265e3cd8997085227024cfca77175a0dcc5d547a197da0d823c6c4f5090d0346180848f0c2102fe05f80d08c5f18bc3d0840f0f1918be20b8411133d0f4e2d3862f07a507861c385950b7e078427f838485e70bcc2df82e9070135b604c83869ad70c343668310810301940404d6980ba01640bc4081813a02026b3c32300c5183e08587728727183c1c94c5598aa05ca6b2c32905ed358e19283109ac3042c2af832b07cd17ce05b8bec8b7f0b9c19082f281fb17cc2df40d181de034407e4d5f89860e226aec065013a02424f6c49f09ba14324b2c3230619255616c8d5a8eeb070c5f7477383920a0a062c0c50209002e005801300c50026004801100c51b3627f84888cc701bc03884cc80ff009c03f45b581622fb22d2c02d016e018a20cc5a50831107e26e8c1e883310644b2841b083e254a2d2c9550831092e366824b0b4a10a421287748b4b092c3c5842b12a5092e20b840f08261dca0f8c021060e06920f4c1e9096207c2082c10501a903462da80d0840b02ac2d2407580ea081404d41038496040a322c66313da04944fa45b78c8a194a2d1c0ef01fb02fc06e407f8b4e16dc068406780ce01fa061c0fd018603520bdc17b0b45356e035809a9ab3040406c4d57818a035a422c83d108a0bc441c45af8b5e023a022c0ab0089355604a83849aa712f41f94d5184420e9261fc4d305e230fa6a7c4a700c51a6e21f839f07dd1a6634c869b00c5172e027805102f1040e08180d88b4b16942e54d4d839209ea617c325185d352e26084c50429) (ReplayFast.packedGroup 6 0x243c15685810bf217b42c4824313c231f4425854b8a5e24ea29ac4e106560c9c6cf8c2a850b21442278bd2848732bc16685390462090c2c682850a6a1d92142cc0d09be15cc217852d050a20f4154875e850b14b41428cfb0e9220e46e88840848714b42c68243002e241a121c4df04861f2c65784df0ae610bc12184030ad21ec43e7854b0e79090e65785730a5616341188cf90486210c3a4883d181a10bc3da42438bf217b41378c6704861d9c06789088f6b33e43da85f88cff10bc33f4d9385fa087a34acc3b0d2a17f42ce839f089a15f425a83f49aa724a4089876c9a47137c6394d198226332620a8dac995f332414282c28cc319842a88cae999314b46644ce982263752664c28505793306228891298cf060c26a8c66996313e4615485f88222962428c4ef089e15f23dac5390bda278416682310ad2214433683990f6a217c63e884e90a311c425d885f1bd6214264ac4ef08a215f24f0c23113c1275e27889d697c732c42fe49d789de20522a6c3c908d911d62778e3485bb11c41788dee848f091c43a8017802e2f8c16e854d0a72091c2a389350aca325449083990a5a210c13e826f045211d415287650822033c12185eb1a2e275c2388473086a24b4271892e88eb153449a84df0a5a210c64a8921073215942958573125a100c2388d1719b6191c30d86351a4638ac472847511ed32562a68be3192a15c47184c958a9a14b442187650a5624b45e38c9511c932fe719857e88eb11d46c74c958b321f425f1cc27113e005c123893505ca30dc5f182a50eca325449083991bc932567258e5111ca1f4463ec581039e39342fd4be3986e15a429c876509be31f42b98e510a5a100c4908be3108531f63b288e50a5624b417884df09f6346429a87d11c1e01f45184c379a0a24d20a5c4111b92375c0a54af783a618f24f0c26f13ab033c15482428b6f34b42db8c8c8c7b0a2c316cc370add05ce27a81728b93033c565458599d21a0a1f4c3e9078516061568cf88aaf10445f1450f8d1e15f2241c6830cfa19b43188cc888f7120c316445388520ac46e2420f841e06fc64a417389ba143a0a5c1131aa60a4a00bc24710ea052c0b980170b0624d41688e2d1005005e2a3847b0eca14b442180cf048e21d4137827d155235646ab80d701b22c7457b801700ae048c5f68a2682e711ec123887512420e640b989350a5a210c137822908a61d9420880cf0aae17ac12182b30fa1155e2b386311a2e12e42bd83ec88a711ec29689210eca0e642b3824710ea14e42a3884304fa09bc11480cf13aa2aa42d48d591aae17ac58e8af7024a090a0b9c9210732159c0a5847b048e21d465f8581054a0aec4978765108611cc1378229019e345c2f582428297227c12388750b0624d416682310ad211ec29c854702960f8c48a8397079a278433685f918fa1d920a5c47b09be155c490889f048e21d42c18935059a0eac6c987650a6a3944472858506de0d0c5dc84f908a6043431e8cc1099a17242fd85fd039617742e287d1084e01f46e0814d029602ac06681728b0b11ec2ab89211ca2239444f8583126a091c3b28de50a3a36a447b85850bf61f4471ac569039e36ee1978dba8b0b1d9429a85849bcb091c43a82310ad214e463e85f90cda11c47254c7d8a6a31f26c9c583126a155c4908da9113e091c43a82cd08f614e42be87650a6a364a6d4c4f109d213bc401892f11ee0264185834317b114d615485349b271a345e08c7d848e161643a8cf90fa1155e2c189350aae113448a844f11ee11ec44f8399048e21d411885690a7216144978cd1187223942468495125a11c46d486808b0b0b3429a85690462150c2fc8cfd0fa1155e23d889f0b060e641238875126a0b3411885390a8e155c1f18915079a38f408987648aaf0e642b484df0aae23dc4f18d930cda1a3431a857d08f213a44728cd1125d155e1cc84ef0afa1a343198e1f1c560a9420185728a6b14b442141a9837e06a223dc9330b06162449a42478a9a1f446f2876508220e642968843019e0acc29a8e41125a13540c1859911ca091c7158c7c848f18dc31a86190c3e17b423d83a50aae091a29ac5350b09196e26a85a08a6b394c6f283990ace1d944218113019e10441548be31c6a14d429b8dc707e624bc48a88f7065a196a63ecd8f11ed31866308c7c9bcb39244908de5113e15343b287d11ca6210c2cc8e2911c9394e296854c9ca30cf421883f89c9f14b415e4e4d8c3217743408dc1091a360a6f2c7d1039e1d94156854d0a5a210c067822b0b32060c12288e50bd632045ea8de48b0b24d42c2889e8ba314dc2e84e4b8a5624b2724ce41125917461cb83cd0b521742723c63507d939161d2822107d9390e04c8507042b308c26582149a470bc469186809c8314ac2a64e3f89be15ca71ec56913c2372433683f50bf214122a6c54d126537d6279832f0b3d17de15785f7190d15362c48c271269152e1cc822b17c6033c2a5854d074a37d41214be38732033c1158113055238d41f984bd09722f8c1484e3b813205aa240c48f090137a62398de89c730a746ab8ab69c6f366c69e81a49c6b08ac31a863b0b3a187c2f68c3b074a090c148854f0976148a719c4c7080138c608e83fa8bef30dc2fb4bcd979a0fe2717c07d1c1e28d25e8c2df17a132962268ca49a3334642854bc78862))) (q (q (ReplayFast.packedGroup 6 0x1f4521437f89960dfc10c43bb9c020eea672c529124d338620784170f1d32e60fa840f1911296e1ba8a5a993312a428943a787320bc420683a698930d0c5dc815d1af111ee06d818d08f60eea5fac2f117510a1e2b286350b3a19b434386930ade0a1c2be4bd98a5214b44a245ad885616b23bcc42508521de25e3c529128d2b16212868118b615ba4e9cd8f0875194e294852f0ca624e23edc2d31b3609246ef467199c6351c5d946538ca614bc6138589127919ae27087da8cc311346b886488ca714b42a545ef921e1d7c20b89048bd7375c214840f0ec5178624f851283c7078c1ad45d98bba07ba2eac3230621171626e8c488a73105429c45bb8686377229cc4db00fa19c2276c41703210ffe20280cf0732354210ac1d71bc50656114866a821303ac04c82df02d608541ff8195078204240318323070d0ffe16f8c12842b026428380bb0429007600c801d023d06b604c834317ae0c145ec417b835a05ea002c5bb0baa001215fc10101a5053634082f11a39020e04189491222053415f83ff109a13b45e388ee89db1dbc295893d0b321f621ffc0831bdd0afe04189490a5a0afc3b78911125610440a68547049e09f4330884d07fe2db215fc9110ede020c4a482bf019e14b442642bf8106252415f852d0ede21341ffc2b30fb10afe488892b0732159c0a680831292151c12782bf0c360ffc296827d109a274c68b43ff810625242968660857f24441cc876f0822020c4a483a5074e0f4449a843309da23ba0a6c9110ede020c4a48e1d11520a9415d8661109a08a467085eb029a24ac20883990ae20afa0a6c2a512223874454808312920aec426876f0cc208a467085f10b8a17bc30480cf0fb20ffc477842700fa05340868bb91202108449a84ad885e0fea1ffc083129210c41ff8083129210c44888e1d11520aec426876f0cc2033c127854704fa04346e9841d17ca24d224ac56708fe0e7c64c408381061dba15fc5390a8e093c13e86611c2a21320f6c1d91971020e256808311de135c21587d9057215bc34286190c1217740f6852f127a1a0448841ed958a123403e81ed08ee0d6c25e8d831b8107b603e8d8303d106461cf844b0d15020e70e88a91c7a1f6415c84d909c2020c26484e709f213ec27a8901101a250c0e6818f032207b4289848d057e194c2cb85e7122107b603d81cd04361e6c0f682a30bb20b242f082008323343c672842d0ade24ac690867c81071f6415c84d909c230ac2888191044a0bbc196833d010624ac672856f0cfa18c44888d99021a3632177c4e1184906460e3848d0fb20ae426c84e10ac6203411380b919ca15bc34286190cae2fd415f84cb128634e424a82ef032224f2672c403082e0da419e892a97eb12342708657057e250c5fa8495099a240449e832d19c9388e02f8178895b38f42568429122112b670e88a9109a0adc11486610a7212b471188ee895b12b4705892a895b08a448882b70ac633841cc85eb0bda16a434184ad193d388e26b8e230add38f62c789349c471a0c2f68ce1122138764f082431221339e20a8ce69c27112c28a4db789c21442690c5671c45337609a8db6992b14f464a4cc389c238725dbc4d519b92dce5f78063164f00f41c34a5989c214324f0cc27002e38f4158824314b2384c47784d70ade1a1434185ed13c221343ec81cf1c9a2b16297893c8adb01cc05a816a82972b1459d8a9b0286286a00bcc2714b2090c71e814b002e0f4420e894911de14b442680cf13c217c431183a909db0bc4295893c8297090c71e814b14b215b44a48427085e14ac6c082f90a5a13b4178893c8b570ab43ec456d94b2090c47744ed8a8e093c330827d16e5052e0a58243184e24aa0a5cbb7046214e41218a59164e0e642b484fd1886160c16485ab029615b43ad87690e860cc42764b278ede23bc1588b26976f309c5db4b27873215a40898b27198635ca5dbca59048614e41188569125625244778399081a14ac257893c8b570e6420785aa89db11cc27681d31a411986137884c895f11c416e82f109a61982241c399081e120c2b784ad095e19b431a8bb69bd712346154a59984e29646f54e4186d20d84687833b1aca30aa6f5cdeb048625241218e51125537ae2b48deb0a72155c71ec2430edd37ae6138deb048621326f5cdeb184e2962719c6350c7619b461d84bb052129662c7824704861dbc52c8e1997ca24aa52cc243085214e4118814b059620346d3890114b237de2ce87d90d0e179a6f7c52d129137ae613852d048625220e1c1c304993796208842711c5375e49484110ed9375621f811319ad00ee01d8037077137461cc8397135d37266e48429084a1d6a6e4c8ed084e1db265ec05b19790d266c48087069210026ddc32f1c3136b63368da988e224f26cfcc3b052133e613787e698cb08c4632428b83a60a2a669c8f5088623da173c2e705e90fd65e0863307e932be21e8df698fb13bc6dd477789ae13443bb462f89f2334a282c1130c5d0fd628283f48ba7135c2e94c6788e2134c3da49d9821a2ee23dac56909e2074c32c414b8226052a121c2430b121ed449482cd0a7208c43b68d53121e052e2b4839902951ed6121858d0b1224cc63381770f6a138419e842d13b234ca29ac53507cd319e121858d0b1224cc65987b497a70b940b447b58b12090c476876d0fae) (ReplayFast.packedGroup 6 0xbc4269834d04b215bc34286830c12187c1ad80c91382061212cc403065e194c17884d3069a09641ad86070c3e27040c28ba1148233b4539837517490966084876f0806194c17884d3069a14bc0a0812f02760ea431086091bf6080c6a182f905f6007c02f80d515860dc456442038406040c58f8d7d15f1080e54b8a8715820dd40a98a4e8193109432984d103c6032432186830ade0bc4084855104060ea2064c65305e204240f18681091a154c2a883a901922dc412482031705032632982f102120964233876f0192050409a8269156109661fc82178986131c285420382821dba0c2c1090a5e350c17482f905f625641df878d137505ee08484fd11dd05365588a30821305340f1852d02120d0c5dc811d0b12341437a88a70486312427c8d7910f202540b0815307020984133846d04e60c8c5f9410983c614b4682814d053604240f185330ca614b45f28dc902f616242bc894111fe23b42478c8d09a60bc4323864f0c4e182c0c28371042d05ee08481e30a5a05ec2c488ff08a224720bdc52d021205345f2829b1b9215940f1865308e216242bc857b0eda1f6c47f84d3065e05ec4538e2d10161f5c0e68bdd186105ee197829b0ca60bc4269852d0dee1bcc084856503c611c42948235048621e45e48bc704b2202c3da81d30c42167c13f8dbb0752191c30285e306ea0e2c1c780cd08fa30c40bd8202874f0b3c1688864850f090c444414d83c616240a6426984922c7a12cc2df0ce105360f18259029a090c296826910f2078c14d8109089e0e64329852d178e03ac47f82db1afe23b44a0840d091e30fa134c109074e09620a6c14d050e09662968928829b0a1c12c81090a5a113c226814d04d20ed440a880e876b0424226844f0a5a0ed46d388fe876b253c4b0896f01320c2c1c34269850e0424227852d11fe0ed414d840d029a0a1c1cc86530a5a09a44a043b5850e04241d3c44d0a5a24720a6c259050e078c14d8109089a194c296848f074e206c4bf8da712c21f843cb84d300fa05321d3c109089e0a6c1cc852d11fe0ed420683a6876b14b416d88ec874f194c0f1848f0536323461f86470792189c6c983be84d330e4698848d079230fa12dc43b146d09660f182590b120e9c14d810903c6194c296857b0dea24a4227844d11fe247416d8d2511da0bc4206825b10f216dc4a08d310616343c61c425b8a5e14b416a80eb13a6380c1e3425983c6162429688a68213078c2c48108814f07bc05381ea84a317341ca41098a5a243c12c85eb021214b432981e3121e094448e83cd072e096449484e105b623fc27780d1128213d4285848d0a661594238828513720b2431a862b0c9619b41db855901b6096c134826110f10b6e2978d8e84b314b40f1825902110946296810903c6094412ccbe51a090946296890f0df21bd408481e30a661594329847112520e6416d88790486229c1da88ff07da35146c68249021a04542f58591050a18dc31a86570cda094412c848116aa25040ce8c0f05dd0fb647f887912520e642998bd90bd60a121dac5331b4e33445ec880b128231642be86551a590e9e2968d0503c50b6e29681e31a0a04242978d8f0a5a078c5e480eb078e0bf41ec8323121e24a41cc86f50a6623fc2f5833309de03ac14283ed059218dc2cd8c130c1a2fcc1be81771b4904260f186530a5a0e9c14388ed121e21e408489290bd232941e48bc9123904262968287121e194c47682f109a60e9c0f185330a5e042447f84ef05b624741e6839701a2250427a8dc907690b6e48788ed05e221e41d58bc901d630046a18ae51b9216345d4824708ce2ccc5d180ad01e2315406f41098a5a0a1c1d38bdf0f7a229c43c890f11da1be437a81e30ca62f142018c7d123a03ac0848d7f10162504167866505b6323263ec52d050e243c32988ed05e2134c0f18533079a0e5c61f848f09f20ed44a04bdf850e14b41d3887911da2f7c5dc8e0d1b121db445382c300fa0ab451c4bdf8ca614b414388ed09a60e9c43c890f0aca11c447f84ef065e38343b68dc9114e2f7c61847bd9c1a1ef25e3c3c917910e9e0f18589074e078c329852d050e2f1c476895712512f1e14381e3048614b4453828703c614cc32984710a5a38b408e8bb913ae2f642be86910aca23b440587d7178e23fa5ecc2d110152f1e0e68c7c92af11e42f486370aa21864340482389aa19d240ac8151036334441147f589ea30aa3f7c4ef09e21fd23edcbe511d91e3e1a18d788aef0cbc63343a78a5a243a14dc52d121e0a1e2c481e397b2078c2c58c27178d07d62f383a70d09078e2948c27128e14a43c781e3126207d429785291b1e23f20fac65317b213442b184710a520a1c48687d517ca249c199844f10a232e40fa853f0a760abc31b8877127e229433a87db10110a1e5ec852917ca339467082c90aee113c19984ef0ca62f64268856308e214a448683991c5632e431b8287054a196445281cb0535078e294890d03c61a1468e47798fde0b343fb41e38ef2255c29486190ca611f4178860917b213443ea81e3074e1daa0f1c4bd03c5339e05c8d06874f0ae4726422185e213446738dcf0ade04bc0a08daf04420e9a4abc52911d51de65ec85290ef11e3e690868c8ef31de43c7842b12ad3486294890d0b2e34765ec85290ed6179c3ea4d0f87aa361c24c8b729487)) (q (ReplayFast.packedGroup 6 0x1cb422280670e5d14be01680331986111c228870b00ce1c32247c705089a11443818df30dfd0c36170830d0e010dfe5db82a718c10c36395802d0066330c31687090e3e11240338720858b1b64031837f091e37cc29582e1058a1cac39485270b121c9a162c00f061a345417086ab0e2e1ccc180852b0e6e1ae4293852f07ce1cd436283cd056a38b41628b888d5714ac22887150a4e1624389448f85c2123c316872d0e3e1144385462d8c5a113422587168c5b1acc395448f9c2202640078311070d0dfe36c8063001e0dfc1888d6d0d560b8436c806306fe18b4247871f0d67113c38446ab85c21b64031837f0c5a159400783110b76123c38487230e4a0cbc17884d30d6a1aac6f48647191a2eec39385290d811aae0e581cf1bf21b4a247c2e10db2018c1bf862d05be114438782f10e22003c18880330d661aac1d686bf07ce1c4c254848f174d1afe01880330a521afc0c1857b16951aae17880330af62e5a316c00f062200b4019872b0e661cc4178862d0e5a16ec38b8301147e1ae403e86aa8c5b112c6b6871686ff0b7c00785011766068468a837f18450a36115842509ae0aac316828c8db30b8436c86fc8dcb010401e84cb098e086236cc3910b0e1b6422886e48723010c593408181020dcc1c842e786420b9a37cc1151b191bde5e280eb179202645fe46f385b636da204c43d1a5610da1bcc37917460dcc5cf437986f20dd45ce417b82f610244cb46df9096162442440bf874202fa1fac53f04620fd201cc03901b903061d9899280ff030403f41b9809605e2032c06503711b6e49181830f9d1a5649c858d125918f611881cf0c79069e0df81a68cf301a40dc4017802e26aa02fc05f00c209ea338c8831c3a26a2041c083128d05f6454817d129119be45482cb10f50a0e2688ac4834b06fc0d2424184560aac1204247848e24c20eec2d503ba31ec2cd81bd01d600a41414247848e2682332c58d0cb5198e3318c371261198e33189450b16251a331cd051a05196e12389068c9f077c08c8d908bdf0cc419988dc85070a0c08583c08bd702ec6dc417b82f610243c5841d13350ffe2f585ee83bb14940ee4149819e0ffc231814883bb077416a80eb0c9d077616a859b01d60f9460281dd0aba0f0a329c2c718090c26163829c833f00840cf830e83bb045408c860518f60b542cd81bd052e07741848e36898313045d5464f86da0b1a321c5890ddd189e2c682470e35181e20e83fe8c0b0b5463d859b037a014430280290505181629286db0d3a0b54075836d0d7a033c35882b3182a1b9c20882c71c720b54075836d182a0b1c21d8c05098a132c67b45858b0a15ba2ffc4a51a9d17a63e0807d0ead178e2608d5e8b9b13e4021803d06720e0a2e4cc23183916de19183808b3f125c243459180621dd22c7c42f1c61161e01f8043078d15e61788a428aa71b6c36f80628a93010c6b3450596fe28f40a08abc896b0ab403e8be3096913f620084c70b0d13de1158504896b0ab465d44af859a3712248c0cf157d1206199819117fe0df223ec135145d0fd6226839f0d2a0fd4149868d096e15f2209c67d0c623322206c39f1b65099e2a0826687e30cbc633869087df14ec2be43ed873219b21dac51d0a2e147c33743a98c322eda1d1c2af09b21a1c20b856e86b711c42b481cf0cb50d5e23884d3065e168216dc66317f10a6e5138aa9026a2c7213fc6310d120fc41f784b50a3215f2133c4eb181509661998d74849310ac26b8c9e8443148428c82cf0bfe19e2101c4110b91020e041887a81a313ac06841e7914e278443c41e389ee30aa0bdc4230f1500a661380290535042627a8ca0819311c4411406789c20cf421683628053078c01482470b1e080a014c2030052032408482db02f6019c0f3887b120237dc0848b4110be371c48f88a9021a03ac16a83e5049209820f3c1091c3200a20bdcbe51bf9019e084876e805305ec08488ef019200a4084865300ce109443d891f1c1a2f1c4958399187d05ee084817b115205f6158876e82f7194c268802902122b1447740c98212020c0f140678052194c340864f0c460bc408481e30a5a0f341cb89c104b230fa014c27f040604240f18653046a0324133817b12220bc41cc841309a2158c24885490aa212bc1d186210c36187c30c86090c621a0c23e822106ae379c6d7856f02fa02a40f380670051099e24789428193194c0f1848f0212250c133829b0192042449540c984fe05ec27a848d06b603241fc84c30a150d6e1ad810912010d6e246864d068635e417dc2090a2506160e681f48193078c2a88553040603240c2429b8212244213fc48d0fea194c0f1848f0212250a134c5371939099e10181091c7a078a00bc8db002e224a104c0b50412389212cc4270f4d080e296810912910326201834d03c614bc1e48e1b0192154c10140c98ca6078c24682f1069a042429680c90f4e144c3f28da300fa28c4124855314510326197865305e2134c2b786850d06182430f80c906b5080e233865303c6123c24682f1069a042429682030f4e272c28984f50a16130c20087e51b46031403e8a15026e27e2101c4670ca6100c19782f109a6042412c860706b637ec3b78141025e04ec10142598ca60bc41a681090c3e0ea4064876f026e28545988b3319da296a0c2c65303c6123c2468403065e) (q (ReplayFast.packedGroup 6 0x17f4292876b09be00a42928849121a14ac49c8573054a033c27b88a50faa060c2cc824511d6146c13884b282930a4c2928149096f163448644b390a223f215dc4590aea198a149c1490b16243a13fc4430d260fbc4a0414988b20fac21b8149021a110c349858d0be21164292852b00521dac08988a51b1a12ca0f9cd8d05a5052622c83eb086e1a4c0f983eb0886100c14984e904fe116421a858d0be20aec0a4866109c612ca0a4c2bb054a110c34983ef029223ec169ccb1190a071c11380b518d909fe1f58459086a076453b82d3054a110c20183ef08b2336415d88fb0293110c13f85c307de211c0a4876885a70fac22c843505a6138425b42d383b20e64201858d08b20fac2ba82d3086a0a1453b8d0085a714fc29e891b10ee06841698c1289d3162c45386930b1a22941f78661114512de2808be883e7110c349858d03e619a4292852d0a5617c422c84b390121a5442487d50ed613c40678183056615f428d824483e70a4c2c684b70b160e6420181f3050a14fc2598d9b09d221e2259c58b0cd6235c63f886883e71a4c14984430b1a12dc2018cd70c6a18ac1f581f30a7e15f425985228cd7149445245238a7e0e642b286690a4a14b42918229109119a622c8cd883e7162c22c81f3086e13a66cd852510ed07ce0f9853d17b60bf45d9886483e707cc27488d7119231dc45d44e989d214943fb44e98a4a231c45c8c2110cd12de349844307de162c33443ef89d20fba149c5fd0cd612dc27884e9052608ac118858b0b1a19b4334c669128119b62c6866d128a21e463f880a8cdb16343c8466b88861a4c2fe845907d615f428d85330526073c21b85250fa919a6292893e8ccf13d426f84cc8c9b066424c864c8cc3137c2ed4655838e06ec3264383867234e405a859507050bb619d82ec8c2305d40bb80628bff13a418084510c21107e24f841e8b970b442e5400d801a17fa2a4c00d0a9106b600681ac8ca300345b9462f801a18ba323c00d17ad190e0068c2c84ef003413b463d801a1dea316c00d0ca10d1600683448c4f00346074619801a2fca302c00d17dd008e006802280c7003403145d389e216ca2e5c18f0b950d2e3bc82d1059e219a03cc0790695172e13386551929120e0ba8c748303158c241417f830205fa140c4d90501014e11580528903112c24044d389a637ea2d9c53d0cc1155e20e8cf086ff073c1bf422189e208822a9c3391aa9015619180548a63137433544b1805214c20eac4b103a912462708e4088af10446ea44058ac6174a1f6c22b13a90fa62b38556877b10a4655431b801a0cac0e38c4e83df07bc15c82b70f610a9e25e84bb0ace0e641f68e46809b14940258043007e01341f44271996232140e384e10672370c05c8c25044d060627d85c50301090627085da83df199c3a441eb8132141c16c8c9a81fb34cc67640a784e203f406f407f854e073c115818309aa1a14341867d0c3217742f68bd5177607ac05381ef04820914148831b036a04a407b807e86f3006c00f811e812315ec04885b308ad0dae1758d62840f0984103826280ab0ef46a4801f0621014e1558af680a30e7c1f9404f872e123a019c37914e229d41b88a6e801b003459f402d8ace19a2007c4f91a4d003600686f50aca003c028804f005a00cc02980550a561aec37584f108e21ac40e684d50b961b541b58cc30922154c37386d70dd20ccc60384048b9714ac37586b109aa003c35d81cd18ba11c42b28051009e014c02a8d230aa61b5c6fa86470d021234289459f859e074c7104579882238aa248c4330dd910c61788490847f08fc11e8a24884b033c6e5406781921a42006c00d00cd061627a859e801b15ac00785890d761bbc006852709c21bac358869d030a1b52170c40f09ae322423c403185e21094018404787320a12007c0470a4a003a023c067001e1bd4293800d0d621bac27086d5084a0bc4018804685030b34157863c806318a462d8bba805f136c618400f85c2190c35886f5001e1b541b586e708621bbc2bc818305c20144027802f0062014c02a85530d3a033c208828115410dae272802d00660daa2bcc0290d7910c629586ea86d70cf4218836a850310cc313400f8dea14ac37586ef0d62019c007802905e2014c02882810d7a00c40198183168609bc364400f80ce014c028804f00aa003c2bc86ef0a561bac4ab86e68af3172c2bc84270d39172e170842f0b9515e6014852b00a2013c016803300a6015430286af0d8615e434c4605805e00c4019860505e22d3c55f8183019e1a5a302c02f005a1adc353807d019e27ea2e5c6270ddd14be2268514891f11c4336430d962208fc58d42e198861bea0bcc9f51526048c541406780a2013c02980550aa5003e17086d900c6019c38e86d900c6003c0bc8df30dc211343734179801e026416f86d900c6002400580eb17a205ac29786f702f1003e36c8063001e0b7c2e580eb04c22f24600830f1a160c3424745cb8b96019c36c80630e0e114438c45cb80ce1b6403182e10e39123e014877280cf1b640318067091e0b7c609800f01d60684162452f8c0a047a247c6d900c6019c30282df0012002c04c8bd1091e1bdc08f448f80ce1b64031809905be03ac2e5816a861b342c0d0855f04c90b1618783c680cf1b64031802d00660b84162830d091e330c316852f0e2e) (ReplayFast.packedGroup 6 0x118623086d3196d118627c8385196e125c186445b88c2116c59b46b98d72247c22289008da70c941c346c984563312362c49b060632b2334c021040d0d3e1a7813715950f463348792855f0abc15a8832875313641d440398ad200e21e5c3cb12060f4448d46c399f625543d846c1855220ea35fc22b009f237c02788e687970f3c1e5890c857324cc3b282b90fa11af60f7876d0fae0acc42546bb8d7619e43e082b9114d1aee3ab873d055e1db235cc449088e23ca0a0c14108461074487414182821db21facc5307ea21e235bc82b1812236a038c06b010e01c41c246b5810622744398243124d048e0918a9b143604a457741238d6a2a2c09189fc8d6b04d40908a0a8d6713d4286c6b319310b9e0858c3282e70b9c0b98186841f13ec107850c8d670cac28946b190da09bc41d4017802e2732357c3991c891aae111822500c51a9e26184c70a211a76292869580520b1a0fcc55f098631ca032c1f900c919be21485e70cf61f4a335cbc302fd19a63a0874b0efa00c43d143a989a21f4a0cec19d0e8901fe342807f0751196e11581808c87000c337866882db01ac641816c8c1f196c4984081862e0202017c427005d06b60d68bb88abf13e46aa41d58abe183a0e8c4f918d1031e0e881d481530b7c321408181520202011c16b1b2e031c0114645926a23dc2278920864f16fc1e342f3864e0bca108c09308fa0842123c9310cca091a207c64519a6240219dc52b064e0cec70d4355881e1a54214841712e90d4e1b8837514a10d3e5968b3b028a2a6a0fbc1f7175e292c1a88ba886970d2c1a788d9059622421a7c34b105109fe1a7827f0f0611443ca434f8f321e7c225878883ef07dc522834f148d07de1a98355174504fe34e81f7027e2a640928a88827f04fc0998a7e83ef1a74335813703ed1a7634e8a93027e2ada34ec66b1656048458245238d3a148c577812d1535148e291813915151a765878acb02422cea2f1c3390bc60d8a34cc79b0279062e014818a883704b420d46979886389a34ac40f12ee10444c1440f8efe1e1c20787828d031db43a4874300a61d5a336c66d024604844f94679855a0ac43eb41a78032069a335c145027e04b4574433b86c21394295836906760bda20dc143028a281a126c129025a04ac51b40ab815609321f3c01b0ba904fe09c813f024e2a0a0a0c41b0ebd04ee0a083e713e204ec5524141962e28340a08a8e8bfb20bc41e882d13c22122000c0f300010f9e09a8137144503e633580f8848b34f412285fc83cf079c48741f782562bb2000c25700010176030805c82f3016c02b83e680bb01741f340ff81fe03b2097c1f702f204bc5018a7e8cdb281409a8a808cd727fc51d8135157516d60e380a4828f0aa415b88a6827b04f42da866b13de051c54c413d827a04ec09b813f13f504f66de8139027a27d2335c14519ba28622daca1119ba2a4a07ccb2f153a050450e40ad81f202b2191c323062516be2388473139112ce3ea87bb1c3a1f0212ecad716ce09745a9423b977a23fa11cc23b151a2a4411c8a92815b02b453c80f31521101e1c2830d870e0d0418840ab815616ba126c24d0b5d03e607a80f8849b02bc33541bb808206ec031423b861a08ec11e8b1281df117c20340ad81ee03d40778ad0814b00f4259409f83820714126409d813e027405480a313cd027650b809d14b9027e05280ad013e27aa07cc0f901e229ea2d7c5b50b5e2982280c5010bad19ae0508a5c8643010c190806281db031c076466980062032330c1f90cf11946165880c8c8b1104224892a8bfb331c01141f782f204ec322412f825604bc4f7417998d605e2000c1f7000109ae13588708be30e7c64981908b870f5c23645b1881e37fc5fd8c86854f14f4115844d054e16c2003c00701b916c60898291187a192223cca8515d604d450442bb889a11e2149c2930575148e09381211595146e16582cf10f913de239888e85770aec3e344e99b0e1942271c12902462a52259c0b500c5122e2458a4b13fa04b4505448b89162c3c0a18a8a891704a40988aca88fb01040df806288ef0b9c1c04463828204ec54d427f889a113c3c041d783ae284c59281411529075e13f813703ad101e232846317590e9e51c8ab9026a2cb21a2cb8715720e845c9402d855a00b215dc7ab05a21ee2149c2930575096612c8b8f08be2ca212cc45d08ca2cb2005c11304b10026004800b023d00b60e784db00590bd634783ee85771efc16587ae85270b3c16687a8851f2d145b3823d155d09fe23e8aae84e3074c167828e848b045414e41db957208f45a441d7952a04ec4fb41af8282283a0d0c02d0a3e35ca0cec2cb00a5023e61182df09960d140cd8d7a807308ac247400583420672001c3a70fda0b343f94001835e00142d8808f0002000c01c419d89fe122c183809905be08640ed81d70046039c6f8417f859e33aa0a4c58b04fe13d41498a5f092e061427184b3048a0524221880b18fe06740bf82bb114e2fc413842bb94b227b4476893b05ce0aea138c27f0526297c24b8185048a052434988790a7e214447f827102fe0c1c18188ed0a4e0bd4203893b17322d3423b8b9a89c712cc12284430d2613c42be853f0a7a21e445381dd123912ce12285fd0fae33f4014884a8577101c5a8427f848a09fa149c2bb048b0524349858d0be2))))) (q (q (q (ReplayFast.packedGroup 6 0x38d43eb42818a6a23b2118cbe511fe23b448e880b0cf2114429e832f02fe197c3488c670052149c43141fd8fe2090c41341fb848626f201cc03903f622a45f2889b0d76225444b832f08a210ac26b84fb113215bc34286090f8217a4161802f1472228426e8e0e83f700e444d88a9031e2f9444a81fb056e00a441741fb8856225c197845109ae1fbc0fe88a30602158c3f9856f0d0a183432b8ded06fa07ec13341fd8856135c3f78563030a0bf401482c10ade1a1433e860d0d12225c228832f192a277c1be865903fa1fca0c7c589114900e60c78039123e2f9414081f517ca0ac447084d7085615bc342890311e613bc144823112310a266858e1107690a0614488e1085621c414087cc876b1234141891685130ac463f88e109ae10ac2b7868511e62464277823188e638d43e641f590e2090c48d4039831e2f9414480390106063c5f282890562244421488ef09ae15bc34281f51202250c23984eb1c6a1f620facd0b1c221234141893c807300e4477891109ae10ac158856f0d060e5c27d85630b8a07d42a282311b5907d63df81f5111900e627d82b118fe0ed426b842b080a0e5c2b786850d0600e419784750b8a16bc4e484eb1c6a1f4a23ac4d7085615bc342860905e200bc1de80290f6d00e61cb898b0b8a15044c480390052215a202c4fb12f226942e2847309d6268c33d86851c6a1f7a1dac2b112b625c421483970b8a15044b6867b0d0600e401488528513063c5f2828905620f9422883b509ae10ac2c4856f0d0a0b0c3ea89df08e90ed62c488ea851314f4158856317ca130c26b842b095e13bc22883b5072e15bc342867d0d12325416189df080a0a242d443b589de16b443782cd192a0ed427b86908b5b135c63f890b0ade11cc34284f79c6a1f2a257c42b09ae0ac447884af0ade1a0c4368c7f11f6381c11580291075130e29e84fb0562158c46e84ef08a2237c2148397095e21ac63f82df11d2171418088e705d619ec41c86bf0d05124e2c4897c831f063c3ff8be5031e247c47982cf0562238421583b50ded063e0c786fb031e20340c787fb0986124c5f287f8892713bc15884d708561ff440384730ade1a14341867d09261012261c451056213d40c28ca917ca17143fc87fd100a0bc45c380290581124e7038689051232520fac1cf03e9063e0c784c3092616b427b88ef0a6b10b4659846902ea14d22d6c49317ca23bc2d684710c2a24f2249c2b1059e1624271810d1a66124c47544e3859e138a261c90107cb162447e437784560f92165c37712b50a2e27a8ca308d9063e26182cb17ca0ac414582e5031e13cc0e982b1059e114464a89e30d221bbc20284290a3712bc435428b851623bc27bc5ad08e6250a145c4f303a60ac429e82cf08a2325432f86910d1a2f041458e050a42101441c88e904ea0c0462644c389ea06146548be50b8a0b2c01482c1098623bc6d485ac89870ac429e84510cbe21145c342cb8052240415882cf11e2130c41d418f831e0ddc24985ad059613da1bbc51b08a621f20c7c1d30ac6220c4d2895b0a8a0b2c632818f09ae0dda37dc80d0b122022249c2b10856124a0f3c1e712891bde47085ad0ffd1bd6439845312091bbe3fe886f11be074c63284050bf51bae5c58b89075e2b6a374c90f0582212c5c580cf0dd2356455c4639859e18e2374c32308d9190647f89290c4f112c20645f18cfa18c43418563073e105c6744551873e044c22586c9081911ee154865e87cb033c2e8436d872e00e2175c5410c8211ec1b6407985d601e215cc6570c560ae21ddccc30b2a0742029cc2700a50bd620b839f0a6e112c180868b0be218dc32b85510c2d0ae61dd826680a71d9449a86e90a4a189c029866312d61bac01482b9058e0f9417a46eb8c4e25ac499810d057224843e885b1120d0bd637582410aca2454490884310ea24bc6c6839f0452200c6e682d105e91bae4998915124214bc47246e58666301c0c846278dd6014c68289311b0a14a416342ef8df20b641778d3d0dca189a06dc0db19e91bb611586d480a7014c49a46eb8a4a1ba2029c6e90a4a014a374c66512611b561cf866f0c911b26115866f8ad238ca206c113081919ae1cf8d1880a724cc44f86d5186e24c40298935120e24542688874898708ac26144d1885212ba261c42917cd014e2b186d50a52149c622847109a2014c63f84c31366268443089c7072e19bc11585411989130e2b1866b120e210c48a83970d9219ba029c4c3120e210c401842900a51b860c682668cdb0e5c68446018cda1b82249c3b50b590e5627d8d5a863f0c7c2498601072919ae29e853b1361197e167866b0cbd1b9e2ce83a28dab24cc158889e89c71b5464a41db83b62dba23cc47909c6284c09089f68b771aac02185ba8dc32a44507812915cd1b662ad85128daf36741b1414b886a341c0a54463948e2b1c09a8b36874f118c1d346d5978609c2231c463143604dc4fe46d380d604ba2f1c48503e21752263c02112c902865368b6f15c62d945ae8001814200020ccc1990d99130e44f8935059e200a22ecaff155e04a451743e79a9630a219eca25154e04a457a40858bc60f9c3d040278986131c19e8084804b009c01289f488b723b4494847f123908fe4fa823f143d03be22e80ef08b511760778b3908ba2cd2250c4a30942018a30cc6191ad5) (ReplayFast.packedGroup 6 0x25c02e834309f21e3c00785b70baa07c420081611b29025e1a1839109fe328c1c080e302160c1c6978290812b312c35b408580a6002c00280950186064c07e82e5010a11a4165843a810b315c0bb846707be072c042809702ae054c3d085951252044c5858b0d159e2c2420880c081fb066407e84688333064c0bb8391012a119c1ef827703960d94042c1e10109064e23580fd8806252462b8d53123a202c2e989288187002c0618bb902a61e3a061c00b00a6001462b806105ca030c2418cb3037a18fc67682c303ad030e0b48167018603f423c4095850e13fc2eb8199012a064c30842878606126c7044095833205dc04a84ff0bae119c31e849d090e2ed40e58c63012e1e820ccc46d012a06646a98949123a0fd449441bd82d603b40b4419989fe175c0cc863d0aa6173a0c9c49d0d9a06f42b04095868613fc2eb8381060e0c0c14881930c2213fc6a0809506860e042eb830705220a1c0c9c49d03261b32148c64708010a1e31e846c833312740cc417f802e05fc1394197832e1274244427393860a1c4e24219910e224c3f88889059e039a0e5cd5312922474405892911da0b3c20a85d281cf044c2e94005801619dc002405189ae10ac2b74005852222a4148800b00a6001448f8051062a020a028c05101ce0b2c04140e785ca0ac427c843b043211a4161807103960bcc3288b7a80a30ac4189821900a219c417489e106950146189800f0b7e1e3c676809505ca0e44241800d0586144c5bd8e25052601f46248d3f10f50016005829105620e4402880991b4e37cc61182df000a0e1c21d824b0682390c2ca808f0baa086c16180e717222e145c68b951bb62b841a883af12c5014648f805300c2093c1a58061061a31b44a381d109f224ac028884d1856321419285b5038e038c0ba827308da0d6e2f18262861b0ac412588ef09ae0c321a5c2b106de0fac007831305fa251c29b88ef1222135c2158397079a15bc341861f0c56372c13483b908aa17042d1430d8ade19f4318866b12550ba644889a90696114a148c00b00a60a441748315031d0ba627c818f083e0b2c0308895058601c417280030d762dec174847680c30b2c03042918016014c1c8830d0522369c6f98c2308761a9c10b846b063611a2148c2b105ca162414881f5121a134443b429180060ac427c82cb058601c414883ff08762dfa148c2b1001e0a442df8b7b11c2146c46f4315813213041c8848308c217d4355430d8562002c029839109f20dbc1ad80991b4e00146f98c230876092c18682c300e229ac18a8a37171a3574051839286b70ac42c4835b05960c4c1da891b101218e4486435b8b120d6c48d806180c210ec1be435b8b120ac41ad843b06fa0ed4475890d089a0b821bec46b02ea05dc2348391001a0f7c60f827709820d960ab815b04c10d6e2c4829100c223ac40484d7059e276460840618f1e02540078391090600342898db9044e389403086551ad631243344313885a362a165c4f90aa613841c8848306ca32c2148c4290856237a10fcc1f02a6130210cc2cb1021072e445887d0f7e0e7c3738d1882fb14cc44240518456044c20b82b1073e14dc36485f11922014201cc501000900b629e85411285002e6138053007205f4005802d1291036e5d980db19c500b601688a681170c04239839f0d16120437286370116072c32b86e1043100b6494802d02ff247408983f4805b24a448e811312fe13ec47f84ef0666103431b863b0b3a195c61d87d70cf2073c1ad82911276147c708802d177a25044768deb043d002e01c800b113a226c44b84ed0b3a1a1c3e085e71131002e0bf800b06f90a262e2893c82ff11d4005c17f082e0a24479800b0b3a0e8c3e642898226105c15884fb0b1219242ce8687074619ec3ea85c50fa505fe01c817f12261bd4166887282ff00e44898039005223d416083b5056213ec63f892508e60c040bf88e309c230ac623849f1a360c4c5a386db108105fe277884104921a1471a87ce82fb05f4453817d00a600e44a4828912fe247429e88ff0c4e1674349817f10150a264bf89ad103e14f40bf868d0c6619020bec05300720a24202818f11a2232c45e88d902fa105c0c8859d0d0e19ec46a861505ea228a249c26703ff07fc66a4405880a124c1bec37d123d0fce28e85170a3e19bc1f9437d882e24041be81908927101423ac039125510161588405082e044c23a844f0b122fac138880888eb124c158853d089a16245e58812880b00e41dac589124d0a26029828911360a2401c8897113a105c276859d0d0e149c45086bb0cf50a2601c8289123e2404495862706fb16741d187d885130ac401c828911e60d5e48987ff12060ccc22783990b3d0a2614484510a7a00a4158835710021f9c32d87fc86af11ec5e5884085130ac4118c53d11ea2c643fd40398072229c01c89490072247401c828904610bae4d3824311010a261448be511da23fc22882c3121e25141e686bb0fae01f45c98a3902f20222144c289123a314c47f8c950d1a2f0443c85810fad0a265f284fb05be0a244b089930b8a00a44db885b0b321f82144cc7f11fe13bc228890f047625041cb82eb10960aa437442318072229c01c823112910a0617883570c463332118c91d04620a0447f89d710160a2415687d68513114429e817f0d1a2f0434882cf1c0a)) (q (ReplayFast.packedGroup 6 0xc0434282b90d05014604288e30856238c163806f0f9e01f412d404f8b12158c7058c1505920b6416a80c1009e20fc47087ff12061b8c438891b0856135c12480cf0a7e08a42c286850d0619f4136826b0c12149c48b847109a60bc42478df507160e3c1cd839d018d013e64a868f0d1a165c02780511071013e29e8563049223ac43582290a4e013a060c3e5107623cc47888dd072e135c1de82f10a4e23e2042c2a5056e361442040738a7e05f202bc3cd0d5d00e65f080d300ae01ca002c0070cee00e44548039113600140038039010a369c3e08895113237cc44e8331057618dc304802f0a562282042c053000a001c26f8d23183e021401dc03b1a4500e60038677007102160058c1a8073001c0028053010a137c691803b0016307c0e382270132308c1c3836b0072020a042c053000a001c04280c109be348c60f803b038e002c06182270132308c1c3836b007207d2061c4df1a4600ec0058c1f038e0e4420881130a7a113432486350c56089c04c838705fa0c9460186110a9903060298005000e137c6918c1f0076071c005890d1c3a089c04c8c23070e0dac01c886e810b30d426f8d230076002c60f81c7044e0264611838706d600e435a403b983e071c1c8803a80bb120c006403b983e17d42ed8483001a13a41b5855e80571664491400b82f2347a003cc27000e0014029800b117a232c460802b11a2112c20889b90c6a187c29288d91b96033c0148836805723042178d811ca20fec29582f91162045c01488d5084e035c21888368017001c44d8053000a001c292800b113200ac01d85790c6a187c31b8609066614ac208805d199a225417888a080bb22bc469802f0f8900ae22684110aca1b4436788b9079a00ac219852d181a14ac41882a50922033c03d86af1b96033419b83350c361894116822f0452164c30185c70b720edc0a780f101b900ae4558ca50a5622da005c00b117e230c2178d811ca20fec29582f9115a045c01488c5084e035c21888348017002c2288899072e137c01584331ca214ac4678491119a0f3406888a309ea1bca015c451113a10bc1fd81170052035c0158427112900ae56580cf105d002e45988b5085e36041fd8e510a560be408b88ab005222dc06b8427086220c2003cc27000a014c01480950a4a001c0058981132a26fc4d7885d1ba20fa4208885f019e18d430f85ed074a153c1f64007812a1494003802b1206244c089839910be20fc02e85331235017615486c8800f001c04a8525010a20f44208113089a1044324805d0c6a18ac2fe884904d20bf41808bb3108d021629e80950a4a15a4154822b0182030c042840308660e5c49388e3079a0b742958922819b0f342e889d119e62792061c53d0226104436a40c1855214f447885511209025e0e78d9e812b10bc042c2bd1c7d002e0058085109a15a4154892b02260ccc20883f306ee251a005c859135226744bc82a9001500ae4b9885512fa00ac4bd405d8d8223c441d88f5054e23ca00bc8f110761f2446e859911f1001e02e8007101a1ff4400801700521f9a00bc7fb0af214941cc8411022608d4154822b0cde14cc04b400780ba001c48880950a4a14b460682a5010a005c4a34085930202144c2409583a6240427985ab11de025426d87d8810b263442b853707d1001e003803b8866393c71f402b8a660fa2003c05d000e14ac015803b0822109c4ae853d08a211ec014884e807700ec20a88de80770b3c4a9898f13320fc464a402b91e21044213894a800f017400382ad0a561f2401587cd059e14f41cb8c95050a1a444718577124500ae292802a800f00ec0428357000e13c41678c95199e1a443468bc11c0a14944b38e350fc500ee16781d3018200ec4a8898f065e044c22782210ce500ee1678ccf120900ae167899101821f740898285089e0882003c53304860b3c1cb84e308a20f3464a8111021e1a3c346861f0c56387c6e5802b04d20edc01d8233019a0bfc00340c1859e25d4073897280bb39442b4805d0182207440888170a4a0e5c213852b105200a44108537079a1fac11582dc818301742178d810a560be43fd87fd0ff2109c3ff880508a22fd202ec05d03a615a4292852b12222404279894711de247c49e84270501017602e8525085e0fec295810d04e217ec2fc80c1018614cc01480e309c6245c2bb88e081c723cc41d836d11f1030e1fd810d04e217ec29583f9065a030c271895f0aee26d2061c94d18ce261a060c8f109c6240a04bc8190fd214f437640959256244408981a0810b08c4479405d854a19fa00bc91f12562134005c5370aa1001600288a7002e19dc0054017800a002c0298017010a37cc0bf8da701320e1c6f9843b18460d041c8846b00ba141c36281970c210216029800b002e00e46d38099184637cc1c38341087601762ea8468802f0214002805d012e09cc04a8017022607f417584f1082208642d981fa812f0174029800b000a025c0ba81cb196231b40e88c85064a16d204bc05d010a014c005809708d610ec636806b0775025e326846b08da0a2c21d810b01c632c41ad81d080bb021400281e7010a014c005800500ba025c62b8469085a03043c7800f02b633b42ca82c30cf22dec47640c182ea05dc1a1839109fe35041c0815b02ae0c1c18182610c22072430c409780a6002c042846d00bb) (q (ReplayFast.packedGroup 6 0x34642687d90566002c03784590cc6137c27c83431ca2133406d88ef07c60af471740c991be01f43e54097899a036c15e8b9300f733ec361882e80df002c03d806f09f2162c6428cb10b8a086c24680970a4a24ec453884b06fe1f5a04bccb1094e13842ed84f9190a0e0c19c81ed044d01be292800b00f60344064806f0d7a162c22d88a70fae18ec6a9822b012d01be35e82c70b16116420c8439125223b422d87d700fa167451b8149059201ba071c147105e0ac442540d18a4a03442c5891c81a3149406840db823a332a068c3430abe1164657811d1a0e111c16086bb147203442c588ec81a301f42c587d68193162c425408b875a0ecc56f407b8016247c29287d9109a2524211862900cf019c341407396c600045ad40678c3e155c48840618192252202bc08f000a0a94029858f0016034c2b28061022614ac26f852501a201ec2778333005e039c2488057022e036c0788d8d0546022c03982c9082215f448480670ff9036e641817908d1022e07380f1054601cc164828480af1f2c20880e2805f0ccc27780610aca015c20a80e309b600bc481883d1212264448680fd073e064423882d909f6022c31a890b0c56336c06d886e805f01f426d8415066615e431b86350c12187c6f3802f021501ee292852b11e620ec47e88f10f92005c47c80cf079a104424884d503061abc6e5807b097a176431040d191ea244c4938905124600ac1e683970922034449284f505b61442015c02b11c5015e02b8de511bd045e1cf83991205044e2b8808e80af237c41c88e111c623ac06785ef00ad044641e890d04de21ba085c939108a109448b40e38faa1f343e580e300ad00ae3e788410056241207ec909107a2efc3fe40e38f62033c3e540dd8f760b443d640d39202213448f892b08960ccc2928911128e104406e40c7955a28b40a18b7881872ab457e812d16f10186030844f089a23ca042c085018604e40938a8081873764555408595ce2c840968a9080c3330447a400b80a6023c0058004807728946bb8b1a8017137c27c8d230076142c00581c7044e0214030409991de0b44435408f80a2013c281800480a300a4028408587220212038c4f900d631b4038408583b21be404c81eb033613043174061813207ac6118387041a085a02ec3a70af6075a028c05d009e0014030808f00a213e40698c1f18e6071c04284cb0ca50146039827d0aca2474425894510f209bc0288929073e11344ed8cdb0d1e030c40580c719d5023e02e894880c30174029804f000a252407182d5167a023c03040e3923a212c18a80fd128214f443c8565018e34a4494839f089a0fbc071868c811f0b541848115011d038e4a0847303290176027800500ba038c2c486df123613e415b8051076a14bc47583391b6e30ac0e3808481c7038c27c884d123e020c1cf82d501a60c2460f8c73021a071c0858085067223ba087c84110e609bc49340738a7a01ca042c5c907090176029804f000a02141f5841703de0172042c08505960b1c6c2824b00bb13e41658391090610ec06c846b058e01c40bb8ab7049a017410f8b048217104c12440fd8bb6297c24b82fb0981038e4958e0d0105032615b884c811b305c002404f800a305c014800501860234027894901c60322073c4c903be039a078c64f1b221324073cd1317f236da064c91d07d625fc1cf853d0191038e1f583fe8197073419985670196146428e865d10a1032e19985670d160a1431b85170ce9032647f8191050a18dc40586570c1a0ccc2b387d70196032430a893a81bb033c02b40cb92822ef424940c790160b4443c408d8052001404680c385b20b1c647408d8052013c061891f109a240404682b7082e13b42ce86870cf624f44a3861505ea250a046c41709da16743438c9f09560adc709867b0c5214c431b86570c1a112c19985470bb6023441283010c2e099c240837b0366028c18f408d8a8e105c276859d0d0e327c25582b70cf618dc32b860d1c26023429389c8811b112c19983010c2e099c66a837b0366023418f40c3809e001406188f3107e113c15b85891236031c47084e10bb6246429d80cb10e208a40c089028197113c16a8309120604342d887cc818f113c15b82e11205030e20b839f0a7a11342c480c709da0a1431b860d0cae032c36f87e705a220b406985db0186211a069c4c50ca5032e276859d0d0e18dc32b860d082e0adc64f867b099e034c2ed85270195034e40489390c2a030c49f40cb926e0c0413381ff1009031e41d844d0a7a0e7c2b382b70a2a0f943fd88dd09c2176c47d80c710da0b5418488f1021a16c43e440c789e20b4411485430a1d030e1808492809f0014029804f018624a201cc4db00fa0734159832f1436273c01c85a1097e27f430585df019604e41ac8dc10716087410240c39c16305416482d50186252460a82d90592382c2b2891d11fe23b440587d7192a0cbc34880c90a95030e4a48565123a23fc425890f10f214f464a8dc9019e0e5c114868f091e187c49d8dcb0a4e2512060c4e106d1013e0148005009e24ac028c11d058e34d2027c00500a6021402788f5076a2104489805105920b6416a8c95100221cc34685cb0b2e2494124824111c50146228853d00a213842ed8925018221cc2e58801058e0bba060c4e10bb624941ff8905072e030466f87ce8183) (ReplayFast.packedGroup 6 0x4d428980bd029a12842c88845063208e4080804481af020c08881e70bfa063c14680d681b7029c5f28348814f11b41ea8161023e10ec1bc8db709ea0b12036c16500d604bc679846c806f07ac34e806d000e029c01b83c102a2056414e403780da029c6c2817b086e305c4b486bd03f200dc5ca40a781c601b402d8d69005a001c06680a701ca05440ab81590b4a102409840a783d6001c36c83c080db07ac34e81f3000e03340368c17023a10dc073813d03f23214683406d83e6001c0f580cd01c6029c07580e902be160c06d81fb00d9036e0ae815f086e10f462484e118e2083c3218b251702299422f80db16f9029e071800703d603342a383ab03ea05ac035813b0076075c0da80a683eb001c06681f5027a01c461380e703f71a9c1fc40e782f6039a0fac0e303e60b24086840304b2227c49985f70fa107ce00380cd08120b1c09f41f181e2020c2218449021e2ee406941ed99da32141ca851083d7309c33141a5834a097456c825716ad05060a081e9877e18142b040e181c215ec14d4135956628cc09a8b2883cb102409f41e19a4a0362000c0010679077e1eb83c083b7131462f411f89f213042884001805e04dc08f8129140227a40008a208353144428984f50351076603581648007000c04141a584ba09541298ad4830312140d240e7806e039a098c18108ba0194098802e83a709f424581b30301074670b83c082872a9c512814316d901962828b6d16c629ac51b81b500c904c60da813108362a0a0e7ccb5188104c6098866113d106b610a81ac83970b940dcc64316cd06ce0878083088603c649880f1108506be13e83a702fa00ea092c5330a7e21da01dc03b1b56049209bca7d154629340008aa4822f045c09b8db481c303845564125824a2c6a0d0c11102fa0d120cdc27d03b617f20ccc60102fa048a0cbc06702fa0cf2089c07b0c86117207dcb6702262d7a013c027080103de07d80f7156903ce07b80f2832b34ac1a4412194422a8c09a8b1481e703cc53e40a7807602b4053812083270d4c55941919a6e091414f83050711014e51b8053160904ae5b68aab02562bea0c5c01b061d06263f68cf91011060e245817d030328ac0c08131025a27ca0c0ca0502862a02042c08502fb05f408740a784aa029a0bfc0eb01ca09ea0bec0d3089e020a0a7c10f082204420a4c18b0312016400c8bec824304845694147912e23f470e886c82830f741ed806281bf037c52a4037881e191201ac037006a295209ccd5b17a5049e5818a3502522ad207ecb6b15ba2d8407e8a68824b06bc548412194fa04d4500411f959a295c0008af0822f2a040928a908227299456c800116ad042e5808ab3025228ca06ec0dd0fb1040611c823f026a079454f40fd80022d62078c26f10e9033e067811080e729ac0398ae081cf0d3c5ca40e1964604d451640db86ea23da06bc8eb04de21aa069c6b111f9034657a8aa702422c6a066c0d901ae33cc070406d8582047c036813c80b7016c711409796da2bd40968aa680df2e4c1d88ae280cf2c1c55c81291471015e05c8cb506b9014e0948ab6809f04045fb8510805f2a94511812915e500b602481b8801736fc5fb4007801601bc0038c17005a01bc02980670016001c0278057181a149429588f3123e00bc489406f984e013c016806f0a4a246a037c04f0b1a247a033c02d0016014c2c7800680c324343038926809f309c04b804f00c221342c6884880c301bc0278459005a018404b83e30796034c222841d0aae186c34480cd0a7a163464a8067114a0b3416782fd060221dc4048bb3127d033606788a9128e15a411582a90ba2034406640d3896e2442030c04f00de00b403083cf01a6036c303858d1221036e2c6892a81a738a42c680d280c3013c037802d01b6018431a861f0aae149448640db80de013c0168097121a249c2ab811d0c4218243ea8421190223aa069c91111de1f642ab8ca7084101be027800b01b623d421f839f0816159c04b88fd079e20ec037802d11e2034c2ab80cf112e186c357863109721a6c68b810d05ae21b206dc04f0016025c037802d1b62225c069c83b04561b042b488fd079e116447883e3083a033c066837701a315c44ee406f8016013c22c80971a01013e046804f00de00b402b852b00a63034002858f0016034c01780978a4a00b2037c02d00ae14ac0298c0d000a163c015404f805a015c2958053181a002c00b402d984e00b4425800b009e00b42c5884c80c3102c0c8402d8016013c22c86630016013c35c8061005a162c48e82790476019c487402d80c2002c02786b91202247c4a1802d0602019c48840618016013c35c818505fa0504030858b123a243c29e80678aae18745ed40618016013c27a8061123e252414480670cf5002e33b806f0016025c48f858d1235025e005806f08b2198c26f84f901a2163429e844710921f5404b89270816036c475890d0aae186c318864908ae04340f988a481b70e7c20582b308fe01f429c86370c7611942ee85c70a22053c10d8dc103d212ec11b8494812f11641a183e30796025a068c00b00de116433184df09f21f644a3884d0a6e0f3c068892b01b623bc19c891107d222a40f682d281b710fc1cf840b079e14dc159847f00fa14e431b86350c7611942ee864b0b8e1444285814f043612340f4823d0ab1)))) (q (q (ReplayFast.packedGroup 6 0x17201ac05317c20004035805300d22f84000852b032a05242928cbd196a0a8403d819b006a0342034c05317c20004034806b857a305c2928571008901a60298be10002149407780f1022e0342029c001000e014c0668601025e048c34e805d83e232fc01a405382ca059c0588697027233b410584e503d9011e2c78094806f322c6c44035821e03c422080d2804f00d42c68026806b212415488a4804f16ac454400981d614ac26f85130a2231440df8c2f0d660f0a000c0070002002401f8035004e0f5c1df8561038e0c94017c6110b85009e1638027001200bc0ac8c1502ae054400080bb000e305c5f080eb03221af414f8cb5032d00be1638007004e305c0048be101d60004017815f0f36014a017c02700122f84000812f017232d41504027806a001c00480e5007e000401b80bb004e0f5c6888140804f001c004803702b2160c0a880e305822f84075802700ce017422e4027800e002401b81590b06055c0a880010176038c160803517c203ac1d58027008e025c0178083021e314c2bd84171729011e22c804715ea2dbc5b58b6714c6028c03483750121011e04186df019e10ec55c8c6d02f900de01a80070b86309c0038001001203a45f08035058203ac01b815f008e014e1d3805d03ad011e05c8de117ca341a01bc007000200245f082c101c603ac068812f027e020c05c80270dbe033c21d8ab909c2015c0be8509183d00d61638001000e00240728bf717c200d46c2804703c900d60048be1000e0394075803f000207ac0f2815f0b061e6c0118223044a0502012c1dd010607c4221811d021d00261638035004a0004035807300122f141c884f9063630ac60f86bd00e2092c260815300a5002601b802502ea000405d800700e60f540dd806b006a077c613809d02aa0994036811d00121af40b6814280db00dc0128175000202ec003807307aa06ec04e815504ca054c61380e3034a01b45b78b6b16ce298c2bd837510fd01b60718037004a05d400080bb000e01cc1ea81bb013a05541328153006a077c613808301a6028402185490d56070403640a18dbe033c0c98ab8813b00dc003806b006a077c61383fb013a077400480978256025c099814515010276003806b07f600d401b802502ea000405d807307aa06ec0ef8c2701c6025c131800880e701ac234803680db020c321828f0dbd01ae0038037010a009201acd59004b0b1c01b846b004a00d408e800703ba00dc00081e103be309c21d806b00e606ba035c0350f36000201ac007006e07840ec82c7025d009601b846b000200dc03580e30582001c0f080ad03be1164613806d17ca339c01d846d07aa0f6401285bb0f1e008c0b0859a804b04d401283a7000e309c1d580a1049e30042c383270d5605342b6831902c2027401a81b1036e048407c819f030100d601a85a70c2616f41ba80de8143008c0698223044a0dc41ba8549014a299a036c001087601b4039cd8f067231b465884a30b9101b6003803700d611b41ea837903be0f1c1878615096101ae160806c80cb1b4c0b24037800e00040f580cd0d3a0f0460c83dd006d011e21b8698806f079434c8437087a046c2c383f709c20f1c2ed8bf9006e157c0068cb0806f13840c3836680470b9432181d68003001c01b802302ea05dc00083d703d2129c2b04001858e0002004c083021e05f408882030dbd000e041810f01a6011c0884001806e008c0bb8007000203ac5f0815102ae05642c186bd001204c40e7802f00ca000a017caaf15fe04b45bf4009804600040a886bd17c200dc00383ab0012119c19e802f01ee01ca004c023000205640a8803702ee0024032ccb5053d00260038037004605dc0008151004e05642c1815717c203ac0718467023e073c677835f034206e2000c023006e001c03586bd001207740428e310002055415f8153028601940878417128a212c1378878800300dc01186bd000e02140bb817508d2144c0ed83d508fa0a7c679815b0001021623383c0801301ac35e8037004605dc0ba8007010a055415f81530142019435384690a260fe41ea80090496128c24840a1984e05dc0ba8467078a166c28983e7064a11f432180fa810b01ac35e8023000e00dc1d58d59067a00bc079807307f60ffc0294073836a009422c8467024e042c2aa831d015e1bc41e9406b806e008c0bb8175000e01ac6ac8085016e001c1fd8037004605dc0ba86bd012e11a4289811f07aa11f407e80a100e604dc1aa812d06ea295a042c06b08ce0f14289811f0c0a0c945f68499031501762bd8082808b0fec042852280470b1c00380370b86001c02281dd182e00dc02e8119022a047405380ab02be057469e802308d610ec642846d035e35241af82ec815700dc23580a7015a001c01b804500ba04740ee8c1708b210ec1a68c8509c20bbc0d781a91ab60d7c05586bd01fa02840be8b1b16d20c6412840a79aae017602281db0541011600380370b860114053815d02be001c61380eb01062f8407480e3006e01740868de107ce2f940e5864301ad029e0038c27008a03ac5f0813f025e01ac0b482e509f636dc0ca843a808b001c613804502ce05ac6ab806b074e075c2bd859b0105011601b846b000e00dc071806d021a355c0568161006a0b2461380db0076009409d81b5014e2f943c780d7179230042c383d902e6) (ReplayFast.packedGroup 6 0xf842ed85130caa1aac10481a30982131a007c00714be063427a8497185617140c2856b080611b421d83d707be0f842bf85db0a26133c10d86ab04121aec3c789650072043401280290ade0f44342867d0e8613c42f28bd5002609c410081cd0e75001e2b5845908da0f5c1ef83e1184e001c012800f004200dc191802b069a10b413f8299005a193c5fc80290ad60b1c0f78a6d14722e3c0408b8a805b0b0c35d8a6d171e2cb45c58ab9062e0dcc07a81708057001c2b5804708da0f7c00783e107ae15ac0128c270055008605a82090042058c13b826280571aac20185290a4e00b42b5802b07a1003e2b5846d07ae00940038c2707c20f2428986a7091a00342af800f008a011e706843a801f10b4007404588da0f7c1f080070a26129c02286a7001a157c2b583d7004a309c2018513091a17843bb856b0d7615bc025875b0eae1d9c3a180570edd01160ed851309f602a416f82111b6e362201bc4f9080d008605a820904ee097a003c0070ad6008420f801f13a5008623683e107be016c355800707ae00840de856d00ea03b4151402188da0f5c1f083df00b61aac0038c270ad6100c16480250e86007c21d827f0ab630ac273873d0ede1d740228762803f1a546c2400f8ec61d7c3b087690ede1d741cc85fe800f11b461383e107be0f5c2b58007083e274c3c782c30d76363c1a1800f19fe0c4402a801f004238ec08281ab004a157c00680630a26027c0e281a50eb600dc3a7400788da0f841ef8403000e10b4270803b0ad61aec61383d70052149c1d4856f0cfa18c4012804700a61d8c715875c800f11b41eb8c2707c20f7c003805b0d56156c10b856b0876100407f856c80b71b64236400785ca13ec355851303b60034003809280a7014c1d4856f121220f436e889900fe1f2a02bc5770d09014e15787c305561eca00ec75f003a1d5a01ac0350ed5007600e876a809f1bac045806e809b1d743b085cb0ed1012e3bf877105061e12023c7550e9606743ac404589b2032a01cc347080100de3a8874700621ce201ac7571c3a1d32005c76d00161dba016c4d909ae1cfa015c74300261a02013c94510f23874453400799da001c0438513034e084a012c459011d00764f0874c80270b3c3ab400b8b121daa004c01300960352003c0b900ae0222000c0070012157400040098002001c0ea82e70a25001e0038001001207140bf83c08013001c00480eb000e002407280011a9a144a004c3c1000d000e64b85128003001c00181dd0002002c0128047003a03ac292826105be0f1c628818100ee002410b8667040d0096003800303ba0af407580cd00ca001c000800b000603ac0ee80348007001c000800b0006149400bcd2309be307c6928391038e005c0bb831b0c0a0f140ab8386802f348c26f8c1f038e349423683d509d20c2c29584a8800700040058047004e00ac0aa80010072001c005817502a200b4022858301b2149426f80370a5611a419d83c700f230940418025002e031c0fb814f000602640c440378002137c013802b02aa00e4003800b02ea054401680450b060364292840308ce0f142df8079184a14ac0418037002e28b45bb8b75155a0e84064404588660d8419d83c08073009c015815100160004003803589be0af40428572805b009c05b802b800200b4005802702ee137c01a8d8d0016009c000817501b214940168c170306119c2198403010600dc01c852b002f005c227802a807328b457e8129155900de012817d0006020c0c480dd05a2026443b807d0aaa292201accef17da10cc00d833f0a561b5c234402d8002002c013817501b214940168c270106051c35a844f057a01ec033402d984e0004005802702ea0364292802d08ce020c0a385fd0d6a113c1018111018500b60008027001611a42198cee804f309c0058007004e0f641ea8001005a355c29284df006e06bc01c82951b2e00d401dc4fb0d56144201ac00b08d6100c01680010016355c2928037035e00e414a8c8b08b2020c012856501c2034c0be8189000613bc16880dd01321b2c01a40398002002c0168d570a4a00dc15e81ae806b1b1c01c882c805b00040058525004e33cc02281990866137c70780891b4613d402c852b0a19009e236800a804b0494041400b800214940128e17000e002c17181dd048e0af40138258804b001c5e4800b804a00d402d800b004a001c0a883c0804b000429280350cee002c0168d3b004a32f412380830cca0af408e8297124e29dc221814a804b002c0168d3b000200d400384df0cee01c401d83a70c1e01340d98025035a008a016c0350cee00b201ac0010a4a002c01a815103a2001a01ac0010a4a309c000800b005a34ec1e48247197a34040418035089219947288d0711d60e342314035848e3404041866500c22122016c0ef048d002e0008007006a00b433b8bb90a4a137c27c8071009e014c00581d280b730640fc89688017016c00582bc80b703940ab8bf7023d002e02d800b05b22f3a02dcbb9190a10d2016c0010a4a001c01a802d0b0605640e8402d800e000401a802d00a615c46ac83fb0305014e0008525006a001c6ac8e17078203940ac815717ee160c14e83e7022500b6016805b1ad234342d280e5078100d60008007006a19dc5dc852500e2033430081b3024500d6000805317c200d430081230a4a)) (q (ReplayFast.packedGroup 5 0xfc00582c30045009e692846b085e007c1ea84010086085c01f85b50059009601d811d004a19fc01482bc804b00ec5f2811d021a011c024816f0006020c0138589006a22944758877004a0b3425a84b2807700ec023c00302a2011c25680290002002a024c3c108ce2f3201dc08507f5001600080050a5a36c4028403380961d32006c00d0ac100964a2842b11d500362368003004a003405d80b308c10036083800d042e308c024402588da041c0818009000611a468f800d0a26085c0e28025009a1494029843b0802054408e876108a200ec1278275058200cc55c8b9315c6013c05f8321170d00ee2368d1f020e0034289803b0052017a029c0250eb90136613876f004b000c292802480971dbc0268742809317ac28940078a4a012423380070ed9012600180248043162c3b2401b804235bc00d403d807a11a2023c15102b213f200dcda309ca2fe419f801b06c614ac17b404580021d7a021c6a7080100de01b8044800f00dc0034041806e184201fc0370d5500f601b831a801b00dc006403b8c5a00de007869e8067038c3b680e300660aac3ab403381c61d22017c7650ede16343b5401580a214b4000401380021d22008c0010edd000e1eb80110b86158408380291792000a008c011094a129c017401187ae00da004c009008e1294253855b002218442364011802201245f64009808e1294253801308da1844023849f092214942168013184e116400a85cd006e359402880370012010c01e827f0d4600cc3504013808e127c24884a50482138429283c907ae0f842338c2707760094009869f0075004e216852518f200fc023848d04821d0c020800700261a9435486a10d5a14842ff40418ea61e9c3cb87870b961e9201fc047094a129c24f8525008200fc30885c3004a1244003876c807f010c01f85250f3a012a020c05308da0154020803f008e0f5c6b0826280271a9435486a300261a8202ac05308d61494029846d07ae001c012876c80a7011c25284a700a61842019c03314a60e844cf4053802217ca023c0530a26085c02380c109c20d8c28585271ade0bdc00d85f280a7144c023846f07be085c06084e106c6149c17b801b17f1012e012869e808f011c23383d703c6149422c804b000e014434f404b87ae078c292845900a21db2023c51309c2142c27d846d0bd631ba022c32b00c607240e14037807e2ec2016c16902ca03ac172402b886636dc29584911b42144c27a8d650652006c254805917d9008626f84331b6e14ac16d8490802711cc2a0866d0c2d003e0148000800f001c24b801309ea30ac007856b008d004e0038a5f030a125c23683d707be) (q (ReplayFast.packedGroup 4 0x1d843b1875b0a5e00a400940038ed6162400b4001802e15d4000800300410016002800708ce002c00684a5094e0102005cc270049001e015802707f90016002801b003d00166138005002238b401580390036002c00e846d12ca11ac003809b003204240194007800e05e2005c00b00560592005c45908da006c07f800b0022005469a401b9c1a006a015c00f023a0042012c00f00010076694801b801e0042002c4590009004e15a8012802b00a400d401180220004171801d002300543b2801100450056011852700121d6c3b3873d0ebe14a401887488017023400a40018002002a011c0010ed9006e00082c6802f309c3b74001800200a400940118b16309c0084001800208d429280228003005c60b8235004a08d400b804500022784171874c802f08d40008547005e309c00b85250a56006a011c0010ed5005e01480010a4a1dac3ad802300221d7c2958767194a1d844ab844f002d00460148010803710cc015801b0921009e23586a7007a085a011c0270b1e14b401140278052000404a8762804b00043ab4017802e1d72011c0010ec5007e613802508d610bc23683d5000634945f2801f004e03140118513005a0d241618093001600dc000402d97ca000c012846b08da10bc00f80270586190c172800b018a36240eb402399ce) (ReplayFast.packedGroup 0 0xf0046005c010873d000a000c00480170002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19543 : (runProg 6 (evenMask 217) (s19543,get4 s19543 0) p19543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h86 h96 h104 h106 h111 h120 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19543 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5239 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1151,Z6754,Z1151,Z1151⟩,(R (R (R Z2347 u105 105) u111 111) u125 125),Z3613⟩,⟨⟨Z250,(R Z5471 u106 106),Z250,Z250⟩,⟨(R Z1445 u96 96),Z7057,(R Z1445 u96 96),(R Z1445 u96 96)⟩,Z2635,Z3875⟩,⟨⟨(R u68 Z583 68),(R (R Z5607 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1782,(R Z7356 u104 104),Z1782,Z1782⟩,(R u117 Z2845 117),Z4478⟩,⟨⟨(R u65 Z849 65),Z5724,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7738 u111 111),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4850 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5302,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1208 u32 32) u56 56),Z6808,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,Z2363,Z3712⟩,⟨⟨(R u4 Z340 4),(R (R Z5515 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1498 u89 89) u125 125),Z7091,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u120 Z2704 120),(R Z4008 u78 78)⟩,⟨⟨Z653,(R (R Z5625 u32 32) u96 96),Z653,Z653⟩,⟨(R u68 Z1848 68),Z7440,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2928 57),Z4594⟩,⟨⟨Z961,(R Z5773 u106 106),Z961,Z961⟩,⟨Z2151,(R Z7803 u104 104),Z2151,Z2151⟩,Z3351,(R Z4887 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5344 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1310 u58 58),Z6858,(R Z1310 u58 58),(R Z1310 u58 58)⟩,Z2403,Z3756⟩,⟨⟨(R u1 Z392 1),(R Z5550 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z7149 u111 111),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u117 Z2737 117),Z4278⟩,⟨⟨Z669,(R (R Z5645 u32 32) u96 96),Z669,Z669⟩,⟨(R u117 Z1909 117),Z7503,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z3013 57),(R (R Z4767 u78 78) u86 86)⟩,⟨⟨(R u68 Z1008 68),Z5821,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R (R Z2238 u105 105) u111 111) u123 123),Z3430,(R (R (R Z5102 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5402,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1390 u89 89) u123 123),(R Z6976 u104 104),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,(R u64 Z2471 64),Z3808⟩,⟨⟨Z523,(R (R Z5589 u32 32) u96 96),Z523,Z523⟩,⟨Z1597,Z7253,Z1597,Z1597⟩,(R u120 (R u117 Z2782 117) 120),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R u79 Z745 79),Z5678,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1970,(R Z7646 u104 104),Z1970,Z1970⟩,(R (R Z3103 u123 123) u128 128),(R (R (R Z4829 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z1070 u86 86),Z6581,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2287,Z3536,(R Z5163 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5244 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1161,Z6770,Z1161,Z1161⟩,Z2351,Z3675⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z5486,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1458,Z7064,Z1458,Z1458⟩,(R (R Z2661 u113 113) u123 123),Z3880⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1805,Z7363,Z1805,Z1805⟩,(R u120 Z2892 120),Z4518⟩,⟨⟨(R Z915 u86 86),Z5742,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2029 u111 111),Z7749,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u64 Z3265 64),(R Z4858 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5311,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u57 Z1239 57),Z6831,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2367,Z3718⟩,⟨⟨(R u4 Z347 4),(R (R Z5520 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1506,Z7119,Z1506,Z1506⟩,Z2716,(R Z4032 u78 78)⟩,⟨⟨Z657,(R (R Z5630 u32 32) u96 96),Z657,Z657⟩,⟨(R u68 Z1860 68),(R Z7447 u104 104),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u122 (R u121 Z2976 121) 122),Z4614⟩,⟨⟨Z968,(R Z5787 u106 106),Z968,Z968⟩,⟨(R Z2162 u58 58),(R Z7812 u111 111),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3357,(R Z5058 u86 86)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5349 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u122 Z1327 122),(R Z6875 u111 111),(R u122 Z1327 122),(R u122 Z1327 122)⟩,Z2409,Z3776⟩,⟨⟨Z440,Z5557,Z440,Z440⟩,⟨Z1553,(R Z7164 u111 111),Z1553,Z1553⟩,(R u117 Z2745 117),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨Z675,(R (R Z5652 u32 32) u96 96),Z675,Z675⟩,⟨(R u117 Z1917 117),(R Z7528 u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u64 Z3057 64),(R (R (R Z4786 u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z1016 68),Z5856,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2242,Z3469,(R (R (R Z5116 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5429,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1394,(R Z6995 u104 104),Z1394,Z1394⟩,(R (R (R Z2501 u104 104) u111 111) u128 128),Z3833⟩,⟨⟨(R u79 Z532 79),(R (R Z5593 u32 32) u96 96),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u65 Z1692 65),Z7297,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2817 53),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z5685,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R Z1974 u104 104),Z7689,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 (R u53 Z3123 53) 57),(R (R (R Z4833 u32 32) u78 78) u96 96)⟩,⟨⟨Z1097,Z6721,Z1097,Z1097⟩,(R Z2294 u106 106),Z3550,Z5205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5257,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1177,Z6783,Z1177,Z1177⟩,Z2355,Z3690⟩,⟨⟨(R Z303 u15 15),Z5507,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1472,Z7071,Z1472,Z1472⟩,Z2681,Z3884⟩,⟨⟨Z607,(R (R (R Z5616 u32 32) u96 96) u106 106),Z607,Z607⟩,⟨Z1815,Z7400,Z1815,Z1815⟩,(R (R u120 (R Z2909 u104 104) 120) u128 128),Z4534⟩,⟨⟨Z938,(R Z5758 u106 106),Z938,Z938⟩,⟨Z2052,Z7759,Z2052,Z2052⟩,Z3317,(R (R Z4866 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5329,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1248 57),Z6840,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2382,Z3733⟩,⟨⟨(R u68 Z361 68),Z5531,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1510,Z7129,Z1510,Z1510⟩,(R u53 Z2725 53),(R (R (R Z4138 u32 32) u86 86) u96 96)⟩,⟨⟨Z661,(R (R Z5635 u32 32) u96 96),Z661,Z661⟩,⟨(R u53 Z1879 53),(R Z7462 u104 104),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u122 (R Z2998 u106 106) 122),Z4690⟩,⟨⟨(R u4 Z978 4),Z5797,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2198,(R Z7849 u111 111),Z2198,Z2198⟩,Z3385,(R (R (R Z5075 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5357,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1342,Z6894,Z1342,Z1342⟩,Z2418,Z3784⟩,⟨⟨Z462,Z5565,Z462,Z462⟩,⟨Z1571,Z7191,Z1571,Z1571⟩,(R u53 Z2758 53),Z4379⟩,⟨⟨(R u79 Z732 79),(R Z5663 u106 106),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1937,(R Z7561 u111 111),Z1937,Z1937⟩,(R u64 Z3069 64),(R Z4807 u78 78)⟩,⟨⟨(R u53 Z1036 53),Z6153,(R u53 Z1036 53),(R u53 Z1036 53)⟩,Z2254,Z3489,(R (R (R Z5120 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5434 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1419 u32 32),(R Z7010 u104 104),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3840⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1729,Z7322,Z1729,Z1729⟩,(R u53 Z2821 53),(R (R Z4459 u32 32) u96 96)⟩,⟨⟨(R Z780 u15 15),Z5701,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1982,Z7707,Z1982,Z1982⟩,(R u122 Z3203 122),(R Z4838 u78 78)⟩,⟨⟨Z1102,Z6736,Z1102,Z1102⟩,Z2319,Z3569,Z5220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5282,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,Z6789,Z1181,Z1181⟩,Z2359,Z3696⟩,⟨⟨(R u79 Z327 79),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1487,Z7078,Z1487,Z1487⟩,(R u120 Z2699 120),(R Z3986 u78 78)⟩,⟨⟨(R u79 Z639 79),(R (R Z5620 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u4 Z1831 4),(R Z7428 u104 104),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2921 57),(R Z4554 u106 106)⟩,⟨⟨Z952,(R Z5762 u106 106),Z952,Z952⟩,⟨(R u57 Z2089 57),Z7772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3333,(R Z4875 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5340 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1299,(R Z6845 u111 111),Z1299,Z1299⟩,(R Z2398 u78 78),Z3739⟩,⟨⟨(R u68 Z372 68),Z5539,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1520,(R Z7134 u111 111),Z1520,Z1520⟩,(R u53 Z2731 53),(R Z4186 u86 86)⟩,⟨⟨Z665,(R (R Z5640 u32 32) u96 96),Z665,Z665⟩,⟨(R u117 Z1900 117),(R Z7480 u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z3003 57),(R (R Z4753 u78 78) u86 86)⟩,⟨⟨(R u68 Z999 68),Z5809,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2213,Z3424,(R Z5088 u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5381 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1352,Z6934,Z1352,Z1352⟩,Z2454,Z3799⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5585,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u79 Z1593 79),Z7248,(R u79 Z1593 79),(R u79 Z1593 79)⟩,(R u53 Z2762 53),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u79 Z737 79),(R Z5670 u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1948,(R Z7591 u104 104),Z1948,Z1948⟩,(R Z3076 u58 58),(R Z4825 u78 78)⟩,⟨⟨(R u117 Z1064 117),Z6519,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2275,Z3527,(R (R (R Z5126 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5441 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1430,Z7038,Z1430,Z1430⟩,(R Z2581 u58 58),Z3866⟩,⟨⟨(R u4 Z563 4),(R (R Z5602 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1763 u106 106),Z7345,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u120 (R u117 Z2835 117) 120),(R (R Z4464 u32 32) u96 96)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5716 u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1995,(R Z7727 u111 111),Z1995,Z1995⟩,(R u64 Z3219 64),(R Z4846 u78 78)⟩,⟨⟨Z1137,Z6740,Z1137,Z1137⟩,(R (R (R Z2342 u105 105) u111 111) u125 125),Z3593,(R (R Z5235 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5240 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1155,Z6764,Z1155,Z1155⟩,Z2348,Z3620⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z5472 u106 106),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1446 u96 96),Z7058,(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2639,Z3876⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1797,Z7357,Z1797,Z1797⟩,(R u117 Z2846 117),Z4482⟩,⟨⟨Z882,Z5730,Z882,Z882⟩,⟨(R Z2026 u104 104),Z7743,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z4851 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5305,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u120 Z1215 120),Z6819,(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z2364,Z3713⟩,⟨⟨(R u4 Z341 4),(R (R Z5516 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1499 u89 89) u125 125),Z7097,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R u120 Z2705 120),(R (R Z4012 u78 78) u106 106)⟩,⟨⟨Z654,(R (R Z5626 u32 32) u96 96),Z654,Z654⟩,⟨(R u68 Z1853 68),(R Z7441 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R u57 Z2929 57) u58 58),Z4598⟩,⟨⟨Z964,(R Z5778 u106 106),Z964,Z964⟩,⟨(R Z2157 u58 58),(R (R Z7805 u104 104) u111 111),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3352,(R Z4893 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5345 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1311 u58 58),Z6859,(R Z1311 u58 58),(R Z1311 u58 58)⟩,Z2404,Z3757⟩,⟨⟨(R u65 Z415 65),Z5551,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z7153,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,(R u117 Z2740 117),Z4290⟩,⟨⟨Z670,(R (R Z5646 u32 32) u96 96),Z670,Z670⟩,⟨(R u117 Z1911 117),Z7514,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z3014 57),(R (R (R Z4771 u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z1012 68),Z5835,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R (R Z2239 u105 105) u123 123),Z3451,(R (R Z5105 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5406,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1391 u89 89) u123 123),Z6982,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,(R u64 Z2473 64),Z3809⟩,⟨⟨(R u79 Z525 79),(R (R Z5590 u32 32) u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u79 Z1598 79),(R Z7254 u111 111),(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R u117 Z2785 117),(R (R Z4435 u32 32) u96 96)⟩,⟨⟨(R u79 Z748 79),Z5679,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1971 u104 104),Z7648,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4830 u32 32) u78 78) u96 96)⟩,⟨⟨Z1082,(R Z6589 u111 111),Z1082,Z1082⟩,(R Z2289 u106 106),Z3538,(R Z5169 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5245 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1163,(R Z6776 u111 111),Z1163,Z1163⟩,Z2352,Z3677⟩,⟨⟨Z281,Z5487,Z281,Z281⟩,⟨Z1469,(R Z7065 u111 111),Z1469,Z1469⟩,(R (R Z2665 u113 113) u123 123),Z3881⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1808,Z7366,Z1808,Z1808⟩,(R (R u120 (R Z2906 u104 104) 120) u128 128),Z4522⟩,⟨⟨(R Z916 u86 86),Z5746,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2031,(R Z7751 u111 111),Z2031,Z2031⟩,(R u64 Z3267 64),(R (R Z4860 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5312,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 Z1242 57),Z6835,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2368,Z3719⟩,⟨⟨(R u4 Z351 4),Z5521,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1507,Z7124,Z1507,Z1507⟩,(R u53 Z2721 53),(R Z4046 u78 78)⟩,⟨⟨Z658,(R (R Z5631 u32 32) u96 96),Z658,Z658⟩,⟨(R u68 Z1864 68),Z7449,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u122 (R u121 Z2977 121) 122),Z4618⟩,⟨⟨Z969,(R Z5788 u106 106),Z969,Z969⟩,⟨Z2189,(R Z7824 u111 111),Z2189,Z2189⟩,Z3373,(R Z5059 u86 86)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5350 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u122 Z1330 122),(R Z6878 u111 111),(R u122 Z1330 122),(R u122 Z1330 122)⟩,Z2412,Z3778⟩,⟨⟨Z452,Z5558,Z452,Z452⟩,⟨Z1564,(R Z7167 u111 111),Z1564,Z1564⟩,(R u117 Z2751 117),(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z676,Z5655,Z676,Z676⟩,⟨Z1919,Z7531,Z1919,Z1919⟩,(R u64 Z3058 64),(R Z4798 u78 78)⟩,⟨⟨Z1023,Z5868,Z1023,Z1023⟩,Z2243,Z3471,(R (R (R (R Z5117 u32 32) u86 86) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5431 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1396,Z6997,Z1396,Z1396⟩,(R (R (R Z2504 u104 104) u111 111) u128 128),Z3835⟩,⟨⟨(R u79 Z538 79),(R (R Z5595 u32 32) u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u65 Z1698 65),Z7298,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2818 53),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z5691,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1975,(R Z7691 u104 104),Z1975,Z1975⟩,Z3158,(R (R (R Z4835 u32 32) u78 78) u96 96)⟩,⟨⟨Z1098,(R Z6725 u104 104),Z1098,Z1098⟩,Z2295,Z3563,Z5207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5265,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1178,Z6784,Z1178,Z1178⟩,Z2356,Z3691⟩,⟨⟨(R u79 Z315 79),Z5508,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1473,Z7072,Z1473,Z1473⟩,(R Z2692 u56 56),Z3885⟩,⟨⟨Z609,(R (R Z5617 u32 32) u96 96),Z609,Z609⟩,⟨Z1816,Z7401,Z1816,Z1816⟩,(R (R u120 (R Z2910 u104 104) 120) u128 128),Z4542⟩,⟨⟨Z947,(R Z5759 u106 106),Z947,Z947⟩,⟨(R Z2055 u56 56),(R Z7760 u111 111),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3319,(R (R Z4867 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5330 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1253 57),(R Z6842 u104 104),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2388,Z3735⟩,⟨⟨(R u68 Z365 68),(R Z5532 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1517,(R Z7131 u104 104),Z1517,Z1517⟩,(R u53 Z2726 53),(R Z4146 u86 86)⟩,⟨⟨Z662,(R (R Z5636 u32 32) u96 96),Z662,Z662⟩,⟨(R u53 Z1885 53),(R Z7465 u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z3000 57),Z4706⟩,⟨⟨(R u4 Z980 4),Z5801,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2207,Z3386,(R (R Z5078 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5362,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1346,(R Z6898 u111 111),Z1346,Z1346⟩,(R Z2423 u15 15),Z3786⟩,⟨⟨(R Z487 u78 78),Z5574,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1590,Z7192,Z1590,Z1590⟩,(R u53 Z2759 53),Z4386⟩,⟨⟨(R u79 Z733 79),(R Z5664 u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1939,Z7578,Z1939,Z1939⟩,(R u64 Z3070 64),(R Z4811 u78 78)⟩,⟨⟨(R u53 Z1038 53),Z6493,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2267,Z3491,(R (R (R Z5121 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5435 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1423,Z7011,Z1423,Z1423⟩,(R u57 (R u53 Z2518 53) 57),Z3854⟩,⟨⟨(R u4 Z554 4),(R (R Z5599 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1760 u106 106),Z7333,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2822 53),(R (R Z4461 u32 32) u96 96)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5708 u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1984,Z7708,Z1984,Z1984⟩,(R (R Z3208 u125 125) u128 128),(R (R Z4839 u78 78) u106 106)⟩,⟨⟨Z1129,Z6737,Z1129,Z1129⟩,Z2320,Z3586,(R (R Z5222 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5283,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,(R Z6790 u111 111),Z1182,Z1182⟩,Z2360,Z3707⟩,⟨⟨Z330,(R (R Z5512 u32 32) u96 96),Z330,Z330⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z7079 u111 111),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,Z2700,(R Z3988 u78 78)⟩,⟨⟨(R u79 Z640 79),(R (R Z5622 u32 32) u96 96),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u4 Z1834 4),Z7434,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2922 57),(R Z4562 u106 106)⟩,⟨⟨Z954,(R Z5766 u106 106),Z954,Z954⟩,⟨(R u57 Z2091 57),Z7792,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3335,(R Z4876 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5341 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1300,Z6846,Z1300,Z1300⟩,(R (R Z2399 u78 78) u106 106),Z3741⟩,⟨⟨(R u68 Z377 68),Z5540,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1533,Z7135,Z1533,Z1533⟩,(R u53 Z2732 53),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨Z666,(R (R Z5641 u32 32) u96 96),Z666,Z666⟩,⟨(R u117 Z1903 117),(R Z7483 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3010 57),(R (R Z4754 u78 78) u86 86)⟩,⟨⟨(R u68 Z1002 68),Z5810,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2215,Z3425,(R (R (R Z5089 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5388,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1353,Z6938,Z1353,Z1353⟩,(R u64 Z2460 64),Z3801⟩,⟨⟨Z493,Z5586,Z493,Z493⟩,⟨Z1594,Z7250,Z1594,Z1594⟩,(R u53 Z2763 53),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩,⟨⟨(R u79 Z739 79),(R Z5671 u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1949,Z7593,Z1949,Z1949⟩,(R u122 Z3092 122),(R (R (R Z4826 u32 32) u78 78) u96 96)⟩,⟨⟨(R u117 Z1065 117),(R Z6521 u111 111),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2276,Z3530,(R Z5132 u86 86)⟩⟩,⟨⟨⟨Z228,(R (R Z5442 u32 32) u96 96),Z228,Z228⟩,⟨(R Z1441 u96 96),Z7042,(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R Z2582 u58 58),Z3868⟩,⟨⟨(R u4 Z566 4),(R (R Z5603 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1764 u106 106),Z7349,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u120 (R u117 Z2836 117) 120),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),Z5717,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1998,Z7733,Z1998,Z1998⟩,(R u64 Z3221 64),(R Z4847 u78 78)⟩,⟨⟨Z1141,Z6744,Z1141,Z1141⟩,(R (R (R Z2344 u105 105) u111 111) u125 125),Z3594,(R (R Z5236 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5241 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1158,Z6768,Z1158,Z1158⟩,Z2349,Z3671⟩,⟨⟨(R Z276 u78 78),Z5478,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1447,Z7059,Z1447,Z1447⟩,Z2649,Z3877⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1802,Z7358,Z1802,Z1802⟩,(R u117 Z2847 117),Z4510⟩,⟨⟨Z885,Z5731,Z885,Z885⟩,⟨(R (R Z2027 u104 104) u111 111),Z7744,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z4853 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5306,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u120 Z1218 120),Z6829,(R u120 Z1218 120),(R u120 Z1218 120)⟩,Z2365,Z3715⟩,⟨⟨(R u4 Z345 4),(R (R Z5518 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1500,Z7108,Z1500,Z1500⟩,(R u120 Z2709 120),(R Z4016 u78 78)⟩,⟨⟨Z655,(R (R Z5627 u32 32) u96 96),Z655,Z655⟩,⟨(R u68 Z1854 68),Z7444,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u122 (R u121 Z2973 121) 122),Z4602⟩,⟨⟨Z966,(R Z5782 u106 106),Z966,Z966⟩,⟨(R Z2159 u58 58),(R Z7809 u111 111),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3353,(R Z4896 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5346 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1313 u58 58),(R Z6860 u111 111),(R Z1313 u58 58),(R Z1313 u58 58)⟩,Z2406,Z3763⟩,⟨⟨(R u65 Z418 65),Z5553,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z7155 u111 111),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,(R u117 Z2741 117),Z4310⟩,⟨⟨Z671,(R (R Z5650 u32 32) u96 96),Z671,Z671⟩,⟨(R u117 Z1913 117),Z7522,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z3015 57),(R Z4783 u78 78)⟩,⟨⟨(R u68 Z1013 68),Z5837,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R (R Z2240 u111 111) u123 123),Z3456,(R Z5112 u86 86)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5418 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1392 u123 123),Z6992,(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R u64 Z2474 64),Z3823⟩,⟨⟨(R u79 Z526 79),(R (R Z5591 u32 32) u96 96),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1601 u96 96),(R Z7269 u111 111),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u117 Z2787 117),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z5680,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R Z1972 u104 104),(R Z7649 u111 111),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u57 (R u53 Z3116 53) 57),(R (R (R Z4831 u32 32) u78 78) u96 96)⟩,⟨⟨Z1088,Z6673,Z1088,Z1088⟩,(R Z2291 u106 106),Z3540,(R Z5192 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5246 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1166,Z6781,Z1166,Z1166⟩,Z2353,Z3684⟩,⟨⟨Z291,Z5498,Z291,Z291⟩,⟨Z1470,Z7068,Z1470,Z1470⟩,Z2666,Z3882⟩,⟨⟨Z599,(R (R (R Z5614 u32 32) u96 96) u106 106),Z599,Z599⟩,⟨Z1813,(R Z7367 u111 111),Z1813,Z1813⟩,(R (R u120 Z2907 120) u128 128),Z4526⟩,⟨⟨Z917,Z5751,Z917,Z917⟩,⟨Z2032,(R Z7755 u104 104),Z2032,Z2032⟩,(R u64 Z3270 64),(R (R Z4861 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5314 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1244 57),(R Z6836 u111 111),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2376,Z3721⟩,⟨⟨(R u4 Z352 4),Z5523,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1508,(R Z7125 u111 111),Z1508,Z1508⟩,(R u53 Z2722 53),(R Z4048 u78 78)⟩,⟨⟨Z659,(R (R Z5632 u32 32) u96 96),Z659,Z659⟩,⟨Z1871,(R Z7450 u111 111),Z1871,Z1871⟩,(R u122 (R u121 Z2979 121) 122),Z4646⟩,⟨⟨(R u4 Z973 4),Z5794,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2194,(R (R Z7834 u104 104) u111 111),Z2194,Z2194⟩,Z3375,(R (R (R Z5060 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5351 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1335 u89 89),Z6891,(R Z1335 u89 89),(R Z1335 u89 89)⟩,Z2413,Z3780⟩,⟨⟨Z453,Z5560,Z453,Z453⟩,⟨Z1566,Z7178,Z1566,Z1566⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨Z677,Z5660,Z677,Z677⟩,⟨Z1924,Z7535,Z1924,Z1924⟩,(R u64 Z3059 64),(R (R (R Z4800 u32 32) u78 78) u96 96)⟩,⟨⟨(R u53 Z1027 53),Z5872,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2245,Z3472,(R (R (R Z5118 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5432 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1397,(R Z6998 u111 111),Z1397,Z1397⟩,(R (R (R Z2505 u104 104) u111 111) u128 128),Z3837⟩,⟨⟨Z543,(R (R Z5596 u32 32) u96 96),Z543,Z543⟩,⟨(R (R Z1706 u105 105) u113 113),Z7303,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u53 Z2819 53),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5697,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1976 u104 104),Z7693,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u64 Z3173 64),(R (R (R Z4836 u32 32) u78 78) u96 96)⟩,⟨⟨Z1100,Z6732,Z1100,Z1100⟩,Z2316,Z3566,(R (R Z5209 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5266,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1179,Z6785,Z1179,Z1179⟩,Z2357,Z3692⟩,⟨⟨(R u79 Z316 79),(R (R Z5509 u32 32) u96 96),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1476,Z7073,Z1476,Z1476⟩,(R u120 Z2693 120),Z3886⟩,⟨⟨(R u79 Z637 79),(R (R Z5618 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1818,Z7413,Z1818,Z1818⟩,(R (R u120 (R Z2911 u104 104) 120) u128 128),Z4546⟩,⟨⟨Z948,(R Z5760 u106 106),Z948,Z948⟩,⟨(R Z2056 u56 56),(R Z7763 u111 111),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3323,(R Z4868 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5331,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1288,Z6843,Z1288,Z1288⟩,(R (R Z2396 u78 78) u106 106),Z3737⟩,⟨⟨(R u68 Z366 68),Z5534,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1518,Z7132,Z1518,Z1518⟩,(R u53 Z2728 53),(R Z4154 u86 86)⟩,⟨⟨Z663,(R (R Z5637 u32 32) u96 96),Z663,Z663⟩,⟨(R u53 Z1888 53),(R Z7474 u104 104),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 Z3001 57),Z4726⟩,⟨⟨(R u4 Z987 4),Z5804,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2210,Z3413,(R Z5080 u86 86)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5364,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1347,Z6907,Z1347,Z1347⟩,(R Z2425 u15 15),Z3787⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5576,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u79 Z1591 79),Z7217,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u53 Z2760 53),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨(R u79 Z734 79),(R Z5665 u106 106),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1942,(R Z7585 u111 111),Z1942,Z1942⟩,(R u64 Z3071 64),(R Z4812 u78 78)⟩,⟨⟨(R u53 Z1039 53),Z6497,(R u53 Z1039 53),(R u53 Z1039 53)⟩,Z2273,Z3501,(R (R (R Z5124 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5436 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1424,(R Z7013 u111 111),Z1424,Z1424⟩,Z2560,Z3860⟩,⟨⟨(R u4 Z557 4),(R (R Z5600 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1761,Z7343,Z1761,Z1761⟩,(R u120 (R u117 Z2833 117) 120),(R (R Z4462 u32 32) u96 96)⟩,⟨⟨(R u79 Z791 79),(R Z5709 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1986,(R Z7709 u111 111),Z1986,Z1986⟩,Z3211,(R Z4841 u78 78)⟩,⟨⟨Z1134,Z6738,Z1134,Z1134⟩,Z2321,Z3589,Z5224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5284,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1183,Z6791,Z1183,Z1183⟩,Z2361,Z3708⟩,⟨⟨(R u4 Z335 4),(R (R Z5513 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1496 u89 89) u125 125),Z7080,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2701,(R (R (R Z3998 u32 32) u78 78) u96 96)⟩,⟨⟨(R u79 Z641 79),(R (R Z5623 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u4 Z1836 4),Z7435,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2926 57),(R Z4586 u106 106)⟩,⟨⟨Z956,(R Z5767 u106 106),Z956,Z956⟩,⟨(R u57 Z2093 57),(R Z7797 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3337,(R Z4881 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1302,Z6852,Z1302,Z1302⟩,(R (R Z2400 u78 78) u106 106),Z3750⟩,⟨⟨(R Z384 u104 104),Z5541,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z7141,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,(R u53 Z2735 53),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z667,(R (R Z5642 u32 32) u96 96),Z667,Z667⟩,⟨(R u117 Z1905 117),Z7491,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3011 57),(R (R (R (R Z4755 u32 32) u78 78) u86 86) u96 96)⟩,⟨⟨(R u68 Z1004 68),Z5814,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2224,Z3427,(R Z5100 u86 86)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5389,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1358,(R Z6940 u104 104),Z1358,Z1358⟩,(R u64 Z2462 64),Z3803⟩,⟨⟨(R Z514 u15 15),(R (R Z5587 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u79 Z1595 79),(R Z7251 u104 104),(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u120 (R u117 Z2780 117) 120),(R (R (R Z4431 u32 32) u96 96) u106 106)⟩,⟨⟨(R u79 Z742 79),Z5672,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1959,(R Z7594 u111 111),Z1959,Z1959⟩,(R u122 Z3094 122),(R (R (R Z4827 u32 32) u78 78) u96 96)⟩,⟨⟨(R u117 Z1067 117),Z6549,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2278,Z3531,(R (R Z5149 u86 86) u106 106)⟩⟩,⟨⟨⟨Z248,Z5453,Z248,Z248⟩,⟨(R Z1442 u96 96),Z7043,(R Z1442 u96 96),(R Z1442 u96 96)⟩,(R Z2585 u58 58),Z3873⟩,⟨⟨(R u68 Z574 68),(R (R Z5605 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1765,(R Z7350 u111 111),Z1765,Z1765⟩,(R u117 Z2843 117),(R (R Z4468 u32 32) u96 96)⟩,⟨⟨(R u1 Z819 1),Z5722,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2003,(R Z7735 u104 104),Z2003,Z2003⟩,Z3237,(R Z4848 u78 78)⟩,⟨⟨Z1143,(R Z6745 u111 111),Z1143,Z1143⟩,(R (R Z2345 u111 111) u125 125),Z3595,(R (R (R Z5237 u32 32) u96 96) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5242 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1160,Z6769,Z1160,Z1160⟩,Z2350,Z3674⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z5479,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1448,Z7060,Z1448,Z1448⟩,(R (R Z2660 u113 113) u123 123),Z3878⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1803,(R Z7359 u111 111),Z1803,Z1803⟩,(R u117 Z2848 117),(R Z4514 u106 106)⟩,⟨⟨(R Z913 u86 86),Z5740,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7745 u111 111),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z4857 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5310,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1229 u86 86) u96 96),Z6830,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,Z2366,Z3716⟩,⟨⟨(R u4 Z346 4),(R (R Z5519 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1505,Z7118,Z1505,Z1505⟩,(R u120 Z2710 120),(R Z4026 u78 78)⟩,⟨⟨Z656,(R (R Z5629 u32 32) u96 96),Z656,Z656⟩,⟨(R u68 Z1859 68),Z7445,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u122 (R u121 Z2974 121) 122),Z4610⟩,⟨⟨Z967,(R Z5786 u106 106),Z967,Z967⟩,⟨(R Z2161 u58 58),Z7810,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3355,(R Z4903 u78 78)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5347 u32 32) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1314 u58 58),(R (R Z6871 u104 104) u111 111),(R Z1314 u58 58),(R Z1314 u58 58)⟩,Z2407,Z3775⟩,⟨⟨(R u65 Z424 65),Z5556,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z7160 u104 104) u111 111),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,(R u117 Z2744 117),(R (R Z4317 u32 32) u96 96)⟩,⟨⟨Z672,(R (R Z5651 u32 32) u96 96),Z672,Z672⟩,⟨(R u117 Z1914 117),Z7524,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3052,(R Z4784 u78 78)⟩,⟨⟨(R u68 Z1015 68),Z5846,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R (R (R Z2241 u105 105) u111 111) u123 123),Z3458,(R Z5114 u86 86)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5428,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1393 u89 89) u123 123),Z6994,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,Z2493,Z3830⟩,⟨⟨(R u79 Z531 79),(R (R Z5592 u32 32) u96 96),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u65 Z1689 65),Z7296,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2806,(R (R Z4438 u32 32) u96 96)⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z5684,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R Z1973 u104 104),Z7688,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4832 u32 32) u78 78) u96 96)⟩,⟨⟨Z1093,Z6716,Z1093,Z1093⟩,(R Z2292 u106 106),Z3545,(R (R Z5195 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5256,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1176,Z6782,Z1176,Z1176⟩,Z2354,Z3689⟩,⟨⟨(R Z302 u15 15),Z5502,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1471,Z7070,Z1471,Z1471⟩,Z2668,Z3883⟩,⟨⟨Z605,(R (R (R Z5615 u32 32) u96 96) u106 106),Z605,Z605⟩,⟨Z1814,(R Z7392 u111 111),Z1814,Z1814⟩,(R u120 (R Z2908 u104 104) 120),Z4530⟩,⟨⟨Z935,(R Z5753 u106 106),Z935,Z935⟩,⟨Z2034,(R (R Z7756 u104 104) u111 111),Z2034,Z2034⟩,(R u64 Z3276 64),(R (R Z4865 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5327 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1245 57),Z6839,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2377,Z3729⟩,⟨⟨(R u4 Z353 4),Z5529,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1509,Z7128,Z1509,Z1509⟩,(R u53 Z2724 53),(R Z4126 u86 86)⟩,⟨⟨Z660,(R (R Z5633 u32 32) u96 96),Z660,Z660⟩,⟨(R u53 Z1874 53),Z7451,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u122 (R u121 Z2981 121) 122),Z4670⟩,⟨⟨(R u4 Z976 4),Z5795,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2196,(R (R Z7837 u104 104) u111 111),Z2196,Z2196⟩,Z3382,(R Z5072 u86 86)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5355,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1341,Z6893,Z1341,Z1341⟩,Z2415,Z3782⟩,⟨⟨Z459,Z5563,Z459,Z459⟩,⟨Z1568,Z7179,Z1568,Z1568⟩,Z2753,Z4377⟩,⟨⟨Z678,Z5661,Z678,Z678⟩,⟨Z1935,Z7542,Z1935,Z1935⟩,Z3062,(R (R Z4803 u78 78) u106 106)⟩,⟨⟨(R u53 Z1032 53),(R Z6017 u111 111),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2248,Z3475,(R (R (R Z5119 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5433 u32 32) u96 96) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1398,Z7009,Z1398,Z1398⟩,(R (R Z2506 u104 104) u128 128),Z3839⟩,⟨⟨(R u4 Z548 4),(R (R Z5597 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1712,(R Z7304 u111 111),Z1712,Z1712⟩,(R u53 Z2820 53),(R (R Z4458 u32 32) u96 96)⟩,⟨⟨Z758,Z5700,Z758,Z758⟩,⟨Z1977,(R Z7694 u111 111),Z1977,Z1977⟩,(R Z3183 u58 58),(R (R (R Z4837 u32 32) u78 78) u96 96)⟩,⟨⟨Z1101,Z6733,Z1101,Z1101⟩,Z2318,Z3568,Z5219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5276 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1180,(R Z6787 u104 104),Z1180,Z1180⟩,Z2358,Z3694⟩,⟨⟨(R u79 Z322 79),(R (R Z5510 u32 32) u96 96),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1481,Z7074,Z1481,Z1481⟩,(R u120 Z2697 120),(R (R Z3978 u78 78) u86 86)⟩,⟨⟨(R u79 Z638 79),(R (R Z5619 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u4 Z1825 4),Z7424,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2920 57),Z4550⟩,⟨⟨Z950,(R Z5761 u106 106),Z950,Z950⟩,⟨(R u57 Z2086 57),Z7769,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3331,(R Z4874 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5339,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1296,Z6844,Z1296,Z1296⟩,(R (R Z2397 u78 78) u106 106),Z3738⟩,⟨⟨(R u68 Z371 68),Z5536,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1519,Z7133,Z1519,Z1519⟩,(R u53 Z2729 53),(R Z4166 u86 86)⟩,⟨⟨Z664,(R (R Z5638 u32 32) u96 96),Z664,Z664⟩,⟨(R u53 Z1891 53),(R (R Z7476 u104 104) u111 111),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z3002 57),Z4730⟩,⟨⟨(R u4 Z990 4),Z5805,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2212,Z3417,(R Z5087 u86 86)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5372,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1349,Z6922,Z1349,Z1349⟩,(R Z2426 u15 15),Z3789⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5584,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1592,Z7238,Z1592,Z1592⟩,(R u53 Z2761 53),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R u79 Z736 79),(R Z5669 u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1945,Z7588,Z1945,Z1945⟩,Z3072,(R (R (R Z4813 u32 32) u78 78) u96 96)⟩,⟨⟨(R u117 Z1062 117),Z6517,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2274,Z3503,(R (R (R Z5125 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5440 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1429,(R Z7028 u111 111),Z1429,Z1429⟩,Z2576,Z3861⟩,⟨⟨(R u4 Z560 4),(R (R Z5601 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1762 u106 106),Z7344,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u120 (R u117 Z2834 117) 120),(R (R Z4463 u32 32) u96 96)⟩,⟨⟨(R u79 Z793 79),(R Z5715 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1990,(R Z7724 u111 111),Z1990,Z1990⟩,(R u64 Z3218 64),(R Z4843 u78 78)⟩,⟨⟨Z1135,Z6739,Z1135,Z1135⟩,Z2330,Z3591,Z5232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5290,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6796,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,Z2362,Z3710⟩,⟨⟨(R u4 Z339 4),(R (R Z5514 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1497 u125 125),Z7085,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u120 Z2703 120),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z650 u78 78),(R (R Z5624 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u4 Z1837 4),Z7436,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2927 57),Z4590⟩,⟨⟨Z958,(R Z5772 u106 106),Z958,Z958⟩,⟨(R u57 Z2095 57),(R Z7800 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3341,(R Z4882 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5343 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1305,Z6856,Z1305,Z1305⟩,Z2402,Z3754⟩,⟨⟨(R u1 Z389 1),(R Z5542 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1548 u86 86) u96 96),Z7148,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,(R u53 Z2736 53),Z4270⟩,⟨⟨Z668,(R (R Z5644 u32 32) u96 96),Z668,Z668⟩,⟨(R u117 Z1907 117),Z7492,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z3012 57),(R (R Z4756 u78 78) u86 86)⟩,⟨⟨(R u68 Z1006 68),Z5815,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R (R Z2236 u105 105) u111 111) u123 123),Z3428,(R Z5101 u86 86)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5391,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1389 u89 89) u123 123),Z6950,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,(R u64 Z2464 64),Z3806⟩,⟨⟨(R Z518 u15 15),(R (R (R Z5588 u32 32) u96 96) u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u79 Z1596 79),Z7252,(R u79 Z1596 79),(R u79 Z1596 79)⟩,(R u120 (R u117 Z2781 117) 120),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩,⟨⟨(R u79 Z743 79),Z5677,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1968,Z7643,Z1968,Z1968⟩,Z3098,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106)⟩,⟨⟨(R u117 Z1069 117),(R Z6557 u111 111),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2285,Z3534,(R (R Z5156 u86 86) u106 106)⟩⟩,⟨⟨⟨Z249,Z5463,Z249,Z249⟩,⟨(R Z1443 u96 96),Z7053,(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2634,Z3874⟩,⟨⟨(R u68 Z581 68),(R (R Z5606 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1776,Z7353,Z1776,Z1776⟩,(R u117 Z2844 117),Z4470⟩,⟨⟨(R u65 Z840 65),Z5723,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2016,Z7737,Z2016,Z2016⟩,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R (R Z4849 u78 78) u106 106)⟩,⟨⟨Z1146,Z6746,Z1146,Z1146⟩,(R (R Z2346 u105 105) u125 125),Z3596,(R (R Z5238 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19543 ok19543)
